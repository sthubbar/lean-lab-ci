#!/usr/bin/env python3
"""Tests for triad.py, written by AI. No network, no Lean, no tokens: repo_sync, the Jules API and the key file
are stubs, and triad.py runs from a temporary folder so it never writes into the repo.
Expected failures are real bugs, listed in research/cx/CX09/reports/triad.md.
python3 -m unittest scripts/test_cx09_triad.py"""
import base64, contextlib, datetime, io, json, os, sys, tempfile, types, unittest, urllib.parse
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
with open(os.path.join(ROOT, "triad.py"), encoding="utf-8") as _f: CODE = compile(_f.read(), "triad_under_test", "exec")

FAKE_JULES = '''SOURCE = "sources/fake"
def api(method, path, body=None): return CALLS(method, path, body)
a = sys.argv[1:]
raise SystemExit("the command part of jules_api must not run")
'''
TEMPLATE = "header not sent\n---\nTriad NN letter LETTER folder <F> paper <PAPER> target <SPEC>\n"


def b64(text): return base64.b64encode(text.encode()).decode()


def ago(hours):
    return (datetime.datetime.utcnow() - datetime.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%MZ")


class GitHub:
    """A dict of files and branches standing in for repo_sync.api."""
    def __init__(self):
        self.files, self.branches, self.compare, self.log, self.put_status = {}, [], {}, [], 200

    def api(self, method, path, body=None):
        self.log.append((method, path, body))
        path, _, query = path.partition("?")
        q = dict(urllib.parse.parse_qsl(query))
        if path == "branches":
            p = int(q["page"]); return 200, [{"name": n} for n in self.branches[(p - 1) * 100:p * 100]]
        if path.startswith("compare/main..."):
            br = urllib.parse.unquote(path[len("compare/main..."):])
            return (200, {"files": self.compare[br]}) if br in self.compare else (404, {})
        key = (q.get("ref", "main"), urllib.parse.unquote(path[len("contents/"):]))
        if method == "GET":
            return (200, {"content": b64(self.files[key]), "sha": "s"}) if key in self.files else (404, {})
        if self.put_status == 200: self.files[("main", key[1])] = base64.b64decode(body["content"]).decode()
        return self.put_status, {}


def fake_blank(src):
    """Stand-in for finish_rank.blank, which is on the PC only: comments become spaces, newlines kept.
    A "--" comment runs to the end of the line, so a "/-" after it opens nothing; "/- -/" blocks nest, as in Lean."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        if src.startswith("/-", i): depth += 1; out.append("  "); i += 2; continue
        if depth and src.startswith("-/", i): depth -= 1; out.append("  "); i += 2; continue
        c = src[i]; out.append(c if depth == 0 or c == "\n" else " "); i += 1
    return "".join(out)


class Triad(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        self.tmp = tmp.name; os.makedirs(os.path.join(self.tmp, "agents"))
        self.put_local("agents/TRIAD_TEMPLATE.md", TEMPLATE)
        self.put_local("jules_api.py", "import sys\n" + FAKE_JULES)
        self.gh = GitHub(); self.jules = []; self.jules_answers = []
        # judge_one imports finish_rank when it runs, after run_cmd returns, so the fake stays in place for the whole test
        rank = types.ModuleType("finish_rank"); rank.blank = fake_blank
        p = mock.patch.dict(sys.modules, {"finish_rank": rank}); p.start(); self.addCleanup(p.stop)

    def put_local(self, path, text):
        with open(os.path.join(self.tmp, path), "w") as f: f.write(text)

    def jules_api(self, method, path, body=None):
        self.jules.append((method, path, body))
        if self.jules_answers: return self.jules_answers.pop(0)
        return 200, {"id": f"sid{len(self.jules)}", "state": "QUEUED"}

    def run_cmd(self, *args):
        g = {"__name__": "triad_under_test", "__file__": os.path.join(self.tmp, "triad.py"), "CALLS": None}
        fake = types.ModuleType("repo_sync"); fake.api = self.gh.api
        jules_api = self.jules_api

        real_exec = exec

        def patched_exec(code, ns):
            ns["CALLS"] = jules_api; real_exec(code, ns)
        g["exec"] = patched_exec
        out = io.StringIO()
        with mock.patch.dict(sys.modules, {"repo_sync": fake}), mock.patch.object(sys, "argv", ["triad.py", *args]), \
             mock.patch.object(sys, "path", list(sys.path)), contextlib.redirect_stdout(out):
            try: real_exec(CODE, g)
            finally: self.out = out.getvalue()
        self.g = g
        return self.out

    def ledger(self, **kw):
        t = dict({"nn": "07", "folder": "Foo", "paper": "P1", "spec": "prove it", "state": "QUEUED", "round": 1, "attempts": {}}, **kw)
        self.put_local("agents/triads.json", json.dumps({"07": t}))
        return t

    def read(self):
        with open(os.path.join(self.tmp, "agents/triads.json")) as f: return json.load(f)["07"]

    def claim_text(self): return self.gh.files.get(("main", "CLAIMS/Foo/CLAIM"), "")


def attempt(sid, verdict="", why=()): return {"sid": sid, "started": "x", "verdict": verdict, "why": list(why)}


class LoadSave(Triad):
    def test_load_without_ledger_is_empty(self):
        self.run_cmd("status")
        self.assertEqual((self.g["load"](), self.out), ({}, ""))

    def test_save_writes_local_and_mirrors_with_sha(self):
        self.run_cmd("status")
        self.g["save"]({"01": {"nn": "01"}})
        self.assertEqual(self.g["load"](), {"01": {"nn": "01"}})
        self.assertEqual(json.loads(self.gh.files[("main", "agents/triads.json")]), {"01": {"nn": "01"}})
        self.assertNotIn("sha", self.gh.log[-1][2])
        self.g["save"]({})
        self.assertEqual((self.gh.log[-1][2]["sha"], self.gh.log[-1][2]["branch"]), ("s", "main"))

    def test_help_prints_the_docstring(self):
        self.assertIn("triad.py new NN", self.run_cmd())


class ReservedAndPrompt(Triad):
    def test_no_state_file_reserves_nothing(self):
        self.run_cmd("status")
        self.assertEqual(self.g["codex_reserved"](), set())

    def test_only_queued_codex_rows_are_reserved(self):
        self.put_local("PLATFORM_STATE.md", "| Codex | 1 | Foo | QUEUED |\n| Codex | 2 | Bar | DONE |\n| Jules | 3 | Baz | QUEUED |\n")
        self.run_cmd("status")
        self.assertEqual(self.g["codex_reserved"](), {"Foo"})

    def test_prompt_fills_every_slot_and_drops_the_header(self):
        self.run_cmd("status")
        t = {"nn": "07", "folder": "Foo", "paper": "P1", "spec": "prove it"}
        self.assertEqual(self.g["prompt"](t, "b"), "Triad 07 letter b folder Foo paper P1 target prove it")


class Claim(Triad):
    def claim(self, old):
        if old is not None: self.gh.files[("main", "CLAIMS/Foo/CLAIM")] = old
        self.run_cmd("status")
        return self.g["claim"]({"nn": "07", "folder": "Foo"})

    def puts(self): return [c for c in self.gh.log if c[0] == "PUT"]

    def test_free_folder_is_claimed(self):
        self.assertTrue(self.claim(None))
        self.assertTrue(self.claim_text().startswith("GEMINI triad07 "))

    def test_own_claim_is_not_rewritten(self):
        self.assertTrue(self.claim("GEMINI triad07 2000-01-01T00:00Z claimed\n"))
        self.assertEqual(self.puts(), [])

    def test_fresh_cloud_claim_refuses(self):
        self.assertFalse(self.claim(f"CLOUD abc {ago(1)}\n"))
        self.assertEqual(self.puts(), [])

    def test_stale_cloud_claim_is_appended_to(self):
        old = f"CLOUD abc {ago(5)}"
        self.assertTrue(self.claim(old))
        self.assertTrue(self.claim_text().startswith(old + "\nGEMINI triad07 "))

    def test_codex_claim_holds_48_hours(self):
        self.assertFalse(self.claim(f"CODEX abc {ago(47)}\n"))
        self.assertTrue(self.claim(f"CODEX abc {ago(49)}\n"))

    def test_released_claim_is_free(self):
        self.assertTrue(self.claim(f"CLOUD abc {ago(0)}\nRELEASED abc\n"))

    def test_claim_without_time_refuses(self):
        self.assertFalse(self.claim("CLOUD abc\n"))

    def test_rejected_write_is_false(self):
        self.gh.put_status = 409
        self.assertFalse(self.claim(None))


class Release(Triad):
    def release(self, old):
        if old is not None: self.gh.files[("main", "CLAIMS/Foo/CLAIM")] = old
        self.run_cmd("status")
        self.g["release"]({"nn": "07", "folder": "Foo"})

    def test_own_claim_is_released(self):
        self.release("GEMINI triad07 2000-01-01T00:00Z claimed\n")
        self.assertTrue(self.claim_text().splitlines()[-1].startswith("RELEASED GEMINI triad07 "))

    def test_other_claims_are_left_alone(self):
        for old in ("CLOUD abc 2000-01-01T00:00Z\n", "GEMINI triad070 2000-01-01T00:00Z\n", None):
            self.gh.files.clear(); self.release(old)
            self.assertEqual(self.claim_text(), old or "")


class Branches(Triad):
    def test_all_pages_are_read(self):
        self.gh.branches = [f"b{i}" for i in range(201)]
        self.run_cmd("status")
        self.assertEqual(self.g["branches"](), self.gh.branches)


D = "LeanLab/LeanLab/Foo/"
GOOD = "theorem triad07_main : 1 = 1 := rfl\n"


class Judge(Triad):
    def judge(self, lean=GOOD, gate="RESULT PASS\n", extra=(), old=()):
        br = "jules/x-555"
        files = [{"filename": D + "Triad07.lean", "status": "added"}]
        self.gh.files[(br, D + "Triad07.lean")] = lean
        if gate is not None:
            name = D + "build/GEMINI-triad07a-GATE.txt"
            files.append({"filename": name, "status": "added"}); self.gh.files[(br, name)] = gate
        self.gh.compare[br] = files + list(extra)
        self.run_cmd("status")
        return self.g["judge_one"]({"nn": "07", "folder": "Foo"}, "a", "555", ["main", br], old)

    def test_clean_attempt_passes(self):
        self.assertEqual(self.judge(), ("PASS", ["jules/x-555"]))

    def test_no_branch_or_only_old_branch_is_none(self):
        self.assertEqual(self.judge(old=["jules/x-555"]), ("NONE", ["no published branch"]))

    def test_compare_error_and_empty_branch_fail(self):
        self.run_cmd("status")
        t = {"nn": "07", "folder": "Foo"}
        self.assertEqual(self.g["judge_one"](t, "a", "555", ["j-555"])[0], "FAIL")
        self.gh.compare["j-555"] = []
        self.assertIn("changes no file", self.g["judge_one"](t, "a", "555", ["j-555"])[1][0])

    def test_outside_path_and_edited_file_fail(self):
        for name, status in (("README.md", "added"), (D + "Triad07.md", "modified")):
            v, why = self.judge(extra=[{"filename": name, "status": status}])
            self.assertEqual(v, "FAIL"); self.assertIn(name, why[1])

    def test_sorry_and_axiom_fail(self):
        for bad in ("theorem x : False := by sorry\n", "axiom cheat : False\n", "example := by native_decide\n"):
            v, why = self.judge(GOOD + bad)
            self.assertEqual(v, "FAIL", bad); self.assertIn("banned in Triad07.lean", why[1])

    def test_banned_words_inside_comments_pass(self):
        self.assertEqual(self.judge("/- sorry\n admit -/\n-- sorry\n" + GOOD)[0], "PASS")

    def test_missing_main_theorem_fails(self):
        self.assertIn("no theorem triad07_main", self.judge("theorem other : 1 = 1 := rfl\n")[1])

    def test_missing_or_failing_gate_fails(self):
        self.assertIn("no GATE file: the gate was not run", self.judge(gate=None)[1])
        v, why = self.judge(gate="RESULT FAIL build\nmore\n")
        # reworded in triad.py: the reason no longer quotes the gate's first line
        self.assertEqual((v, why[1]), ("FAIL", "its own gate file does not start with RESULT PASS"))

    @unittest.expectedFailure  # live: judge_one takes splitlines()[0] of an empty GATE file and crashes with IndexError
    def test_bug_empty_gate_file_fails_without_crash(self):
        self.assertEqual(self.judge(gate="")[0], "FAIL")

    # fixed: triad.py reads comments through finish_rank.blank, here the fake_blank above
    def test_bug_block_opener_in_line_comment_does_not_hide_sorry(self):
        self.assertEqual(self.judge("theorem triad07_main : False := by\n  -- /-\n  sorry\n  -- -/\n")[0], "FAIL")

    @unittest.expectedFailure  # live: BAN matches only a line that starts with axiom, so private axiom passes
    def test_bug_private_axiom_is_banned(self):
        self.assertEqual(self.judge("private axiom cheat : False\ntheorem triad07_main : False := cheat\n")[0], "FAIL")


class Commands(Triad):
    def test_new_writes_prompt_and_ledger_without_claim(self):
        self.run_cmd("new", "7", "Foo", "P1", "prove it")
        t = self.read()
        self.assertEqual((t["nn"], t["state"], t["round"], t["attempts"]), ("07", "QUEUED", 1, {}))
        with open(os.path.join(self.tmp, "agents/TRIAD_07.md")) as f: text = f.read()
        self.assertIn("Triad 07 letter LETTER folder Foo", text)
        self.assertEqual(self.gh.files[("main", "agents/TRIAD_07.md")], text)
        self.assertEqual(self.claim_text(), "")

    def test_new_refuses_existing_and_reserved(self):
        self.ledger()
        with self.assertRaisesRegex(SystemExit, "triad exists"): self.run_cmd("new", "7", "Foo", "P1", "s")
        self.put_local("PLATFORM_STATE.md", "| Codex | 1 | Bar | QUEUED |\n")
        with self.assertRaisesRegex(SystemExit, "reserved"): self.run_cmd("new", "8", "Bar", "P1", "s")

    def test_start_makes_three_attempts(self):
        self.ledger()
        self.run_cmd("start", "7")
        t = self.read()
        self.assertEqual((t["state"], sorted(t["attempts"])), ("RUNNING", ["a", "b", "c"]))
        body = self.jules[0][2]
        self.assertEqual((body["sourceContext"]["source"], body["automationMode"]), ("sources/fake", "AUTO_CREATE_PR"))
        self.assertIn("letter a", body["prompt"])

    def test_start_fills_only_missing_and_stops_on_error(self):
        self.ledger(attempts={"a": attempt("old")})
        self.jules_answers = [(429, {"error": "quota"})]
        # start now exits 1 when fewer than three attempts are running, so the caller sees the shortfall
        with self.assertRaises(SystemExit) as e: self.run_cmd("start", "7")
        self.assertEqual(e.exception.code, 1)
        self.assertEqual((len(self.jules), sorted(self.read()["attempts"]), self.read()["state"]), (1, ["a"], "RUNNING"))

    def test_start_exits_when_folder_is_claimed(self):
        self.ledger(); self.gh.files[("main", "CLAIMS/Foo/CLAIM")] = f"CLOUD abc {ago(0)}\n"
        with self.assertRaises(SystemExit): self.run_cmd("start", "7")
        self.assertEqual(self.jules, [])

    @unittest.expectedFailure  # live: start on a judged triad resets its state to RUNNING
    def test_bug_start_again_keeps_judged_state(self):
        self.ledger(state="WINNER-PENDING-MERGE", attempts={x: attempt(x, "PASS" if x == "a" else "FAIL") for x in "abc"})
        self.run_cmd("start", "7")
        self.assertEqual(self.jules, [])
        self.assertEqual(self.read()["state"], "WINNER-PENDING-MERGE")

    def test_adopt_sends_message_and_records_old_branches(self):
        self.ledger(); self.gh.branches = ["main", "jules/old-999"]
        self.run_cmd("adopt", "7", "b", "999")
        a = self.read()["attempts"]["b"]
        self.assertEqual((a["sid"], a["adopted"], a["old_branches"], self.read()["state"]), ("999", True, ["jules/old-999"], "RUNNING"))
        self.assertEqual(self.jules[0][1], "sessions/999:sendMessage")
        self.assertIn("git checkout -B triad07b origin/main", self.jules[0][2]["prompt"])

    def test_adopt_refuses_used_letter_and_skips_failed_send(self):
        self.ledger(attempts={"a": attempt("1")})
        with self.assertRaisesRegex(SystemExit, "attempt exists"): self.run_cmd("adopt", "7", "a", "2")
        self.jules_answers = [(500, {})]
        self.run_cmd("adopt", "7", "b", "2")
        self.assertEqual((sorted(self.read()["attempts"]), self.read()["state"]), (["a"], "QUEUED"))

    def test_judge_records_verdicts(self):
        self.ledger(attempts={"a": attempt("555")}, state="RUNNING")
        self.run_cmd("judge", "7")
        a = self.read()["attempts"]["a"]
        self.assertEqual((a["verdict"], a["why"], self.read()["state"]), ("NONE", ["no published branch"], "RUNNING"))
        self.assertIn("judged", a)

    def test_judge_pass_marks_winner_pending(self):
        br = "jules/x-555"; gate = D + "build/GEMINI-triad07a-GATE.txt"
        self.gh.branches = [br]
        self.gh.compare[br] = [{"filename": D + "Triad07.lean", "status": "added"}, {"filename": gate, "status": "added"}]
        self.gh.files[(br, D + "Triad07.lean")] = GOOD; self.gh.files[(br, gate)] = "RESULT PASS\n"
        self.ledger(attempts={"a": attempt("555")}, state="RUNNING")
        self.run_cmd("judge", "7")
        self.assertEqual(self.read()["state"], "WINNER-PENDING-MERGE")

    def test_round_messages_non_passing_attempts(self):
        self.ledger(attempts={"a": attempt("1", "PASS", ["br"]), "b": attempt("2", "FAIL", ["br", "no GATE file"])})
        self.run_cmd("round", "7")
        self.assertEqual([c[1] for c in self.jules], ["sessions/2:sendMessage"])
        self.assertIn("Round 2 of triad 07", self.jules[0][2]["prompt"])
        self.assertIn("attempt b: FAIL, no GATE file", self.jules[0][2]["prompt"])
        self.assertEqual(self.read()["round"], 2)

    def test_round_stops_after_three(self):
        self.ledger(round=3)
        with self.assertRaisesRegex(SystemExit, "3 rounds done"): self.run_cmd("round", "7")

    def test_drop_moves_attempt_to_dropped(self):
        self.ledger(attempts={"a": attempt("1", "FAIL")})
        self.run_cmd("drop", "7", "a")
        t = self.read()
        self.assertEqual((t["attempts"], t["dropped"][0]["letter"], t["dropped"][0]["sid"]), ({}, "a", "1"))

    @unittest.expectedFailure  # live: drop removes an attempt even when its verdict is PASS
    def test_bug_drop_keeps_a_passing_attempt(self):
        self.ledger(attempts={"a": attempt("1", "PASS")})
        with contextlib.suppress(SystemExit): self.run_cmd("drop", "7", "a")
        self.assertIn("a", self.read()["attempts"])

    def test_close_none_releases_and_winner_keeps_claim(self):
        claim = "GEMINI triad07 2000-01-01T00:00Z claimed\n"
        for winner, released in (("a", False), ("none", True)):
            self.ledger(); self.gh.files[("main", "CLAIMS/Foo/CLAIM")] = claim
            self.run_cmd("close", "7", winner)
            self.assertTrue(self.read()["state"].startswith(f"CLOSED {winner} "))
            self.assertEqual("RELEASED" in self.claim_text(), released)

    def test_status_prints_one_line_per_triad(self):
        self.ledger(attempts={"b": attempt("2"), "a": attempt("1", "PASS")})
        self.assertEqual(self.run_cmd("status"), "07 Foo QUEUED round 1 a:PASS b:-\n")


if __name__ == "__main__":
    unittest.main()

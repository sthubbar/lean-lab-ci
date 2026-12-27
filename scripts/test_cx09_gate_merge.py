#!/usr/bin/env python3
"""Tests for gate_merge.py, the merge gate. AI wrote this file.
No network, no Lean, no token: the GitHub API is an in-memory fake standing in for repo_sync, and dupnames is a stub.
The only real tool used is the local git merge-file. Nothing is written into the lab.
python3 -m unittest scripts/test_cx09_gate_merge.py"""
import base64, contextlib, hashlib, io, json, os, sys, tempfile, types, unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SCRIPT = os.path.join(ROOT, "gate_merge.py")
CODE = compile(open(SCRIPT, encoding="utf-8").read(), SCRIPT, "exec")


class GitHub:
    """Blobs, trees and commits in dicts, answering the calls gate_merge makes."""
    def __init__(self):
        self.blobs, self.trees, self.commits, self.refs = {}, {}, {}, {}
        self.calls, self.patch_replies, self.ref_replies, self.tree_limit, self.cmp = [], [], [], None, None

    def sha(self, kind, data):
        return hashlib.sha1((kind + json.dumps(data, sort_keys=True)).encode()).hexdigest()

    def blob(self, text):
        s = self.sha("blob", text); self.blobs[s] = text; return s

    def tree(self, files):
        """files: path -> (mode, blob sha)."""
        here, sub = {}, {}
        for p, v in files.items():
            if "/" in p:
                d, rest = p.split("/", 1); sub.setdefault(d, {})[rest] = v
            else: here[p] = (v[0], "blob", v[1])
        for d, f in sub.items(): here[d] = ("040000", "tree", self.tree(f))
        s = self.sha("tree", here); self.trees[s] = here; return s

    def flat(self, tree, prefix=""):
        out = {}
        for n, (mode, kind, sha) in self.trees[tree].items():
            if kind == "tree": out.update(self.flat(sha, prefix + n + "/"))
            else: out[prefix + n] = (mode, sha)
        return out

    def commit(self, files, parents=(), message="c"):
        full = {p: v if isinstance(v, tuple) else ("100644", self.blob(v)) for p, v in files.items()}
        c = {"tree": self.tree(full), "parents": list(parents), "message": message}
        s = self.sha("commit", c); self.commits[s] = c; return s

    def text(self, commit, path):
        return self.blobs[self.flat(self.commits[commit]["tree"])[path][1]]

    def api(self, method, path, body=None):
        self.calls.append((method, path, body))
        kind, _, rest = path.partition("/")[2].partition("/") if path.startswith("git/") else ("compare", "", path[8:])
        if path.startswith("compare/"): return 200, self.cmp
        if method == "GET" and kind in ("ref", "refs"):
            if self.ref_replies: return self.ref_replies.pop(0)
            name = rest[len("heads/"):]
            return (200, {"object": {"sha": self.refs[name]}}) if name in self.refs else (404, {})
        if method == "GET" and kind == "blobs": return 200, {"content": base64.b64encode(self.blobs[rest].encode()).decode()}
        if method == "GET" and kind == "trees":
            return 200, {"truncated": False, "tree": [{"path": n, "mode": m, "type": k, "sha": s} for n, (m, k, s) in self.trees[rest].items()]}
        if method == "GET" and kind == "commits": return 200, {"tree": {"sha": self.commits[rest]["tree"]}}
        if method == "POST" and kind == "blobs": return 201, {"sha": self.blob(base64.b64decode(body["content"]).decode())}
        if method == "POST" and kind == "trees":
            if self.tree_limit is not None and len(body["tree"]) > self.tree_limit: return 422, {"message": "timed out"}
            files = self.flat(body["base_tree"])
            for e in body["tree"]: files[e["path"]] = (e["mode"], e["sha"])
            return 201, {"sha": self.tree(files)}
        if method == "POST" and kind == "commits":
            s = self.sha("commit", body); self.commits[s] = dict(body); return 201, {"sha": s}
        if method == "PATCH":
            status = self.patch_replies.pop(0) if self.patch_replies else 200
            if status == 200: self.refs["main"] = body["sha"]
            return status, {}
        raise AssertionError(f"unexpected call {method} {path}")


class Gate(unittest.TestCase):
    BASE = {"LOG.md": "old line\n", "a.txt": "a\n"}

    def setUp(self):
        self.gh = GitHub(); self.dups = []
        self.tmp = tempfile.mkdtemp(prefix="cx09_gate_")  # left in place on purpose

    def scenario(self, main=None, branch=None, base=None, drop=(), main_drop=(), ahead=1):
        """base, then main and branch as changes on top of it; drop names files the branch deletes."""
        base = dict(self.BASE, **(base or {})); o = self.gh.commit(base)
        m = dict(base, **(main or {})); b = dict(base, **(branch or {}))
        for p in main_drop: m.pop(p)
        for p in drop: b.pop(p)
        self.head = self.gh.commit(m, [o]); self.tip = self.gh.commit(b, [o])
        self.gh.refs.update(main=self.head, work=self.tip)
        self.gh.cmp = {"merge_base_commit": {"sha": o}, "ahead_by": ahead, "commits": [{"sha": self.tip, "parents": [{"sha": o}]}]}

    def run_gate(self, *args):
        """Run the script; returns exit code, stdout, module globals."""
        repo_sync = types.ModuleType("repo_sync"); repo_sync.api = self.gh.api
        dupnames = types.ModuleType("dupnames")
        dupnames.dups = lambda text: self.dups
        dupnames.folder_imports = lambda text, p: []
        dupnames.decls = lambda text: []
        dupnames.clash = lambda a, b: []
        notes_guard = types.ModuleType("notes_guard")  # COORD1 2026-12-25: the PC-only helpers, stubbed as present and silent
        notes_guard.named = lambda p: False; notes_guard.cut = lambda p, m, b: ""
        import_health = types.ModuleType("import_health"); import_health.gate_problems = lambda out, M, bt: ([], "")
        g = {"__name__": "gate_merge", "__file__": os.path.join(self.tmp, "gate_merge.py")}
        out = io.StringIO(); code = None; cwd = os.getcwd(); os.chdir(self.tmp)
        try:
            with mock.patch.dict(sys.modules, {"repo_sync": repo_sync, "dupnames": dupnames, "notes_guard": notes_guard, "import_health": import_health}), \
                 mock.patch.object(sys, "argv", ["gate_merge.py", *(args or ("work", "GATE line"))]), \
                 mock.patch("time.sleep"), contextlib.redirect_stdout(out):
                try: exec(CODE, g)
                except SystemExit as e: code = e.code
        finally: os.chdir(cwd)
        return code, out.getvalue().strip(), g

    def merged(self, path):
        return self.gh.text(self.gh.refs["main"], path)

    def has(self, path):
        return path in self.gh.flat(self.gh.commits[self.gh.refs["main"]]["tree"])

    def writes(self):
        return [c for c in self.gh.calls if c[0] != "GET"]


class Functions(Gate):
    def load(self):
        self.scenario(ahead=0); return self.run_gate()[2]

    def test_three_way_merges_separate_hunks(self):
        f = self.load()["three_way"]
        self.assertEqual(f("1\n2\n3\n4\n5\n", "M\n2\n3\n4\n5\n", "1\n2\n3\n4\nB\n"), "M\n2\n3\n4\nB\n")

    def test_three_way_conflict_is_none(self):
        self.assertIsNone(self.load()["three_way"]("x\n", "m\n", "b\n"))

    def test_three_way_keeps_crlf_and_unicode(self):
        self.assertEqual(self.load()["three_way"]("a\r\n", "a\r\n", "\u2115\r\n"), "\u2115\r\n")

    def test_ls_reads_once_and_caches_on_disk(self):
        g = self.load(); t = self.gh.tree({"d/f": ("100644", "s1"), "g": ("100644", "s2")})
        first = g["ls"](t); self.assertEqual(first["g"], ["blob", "s2", "100644"]); self.assertEqual(first["d"][0], "tree")
        g["_mem"].clear(); self.gh.calls.clear()
        self.assertEqual(g["ls"](t), first); self.assertEqual(self.gh.calls, [])
        self.assertTrue(os.path.isfile(os.path.join(self.tmp, "RUNS", "tree_cache_mode", t + ".json")))

    def test_ls_refuses_truncated_and_failed_replies(self):
        g = self.load()
        for reply in ((200, {"truncated": True, "tree": []}), (500, {})):
            with mock.patch.object(g["R"], "api", return_value=reply), self.assertRaises(RuntimeError):
                g["ls"]("f" * 40)

    def test_tree_lookup(self):
        g = self.load(); t = g["LT"](self.gh.tree({"d/e/f.lean": ("100644", "s1"), "g": ("100644", "s2")}))
        self.assertEqual(t["d/e/f.lean"], "s1"); self.assertEqual(t["g"], "s2")
        self.assertIn("g", t); self.assertNotIn("d/e", t); self.assertNotIn("g/x", t); self.assertNotIn("no/such", t)
        self.assertEqual(t.get("no", "dflt"), "dflt")
        with self.assertRaises(KeyError): t["no"]
        self.assertIsNone(t.dsha("g"))

    def test_tdiff(self):
        g = self.load(); tree = lambda names: self.gh.tree({p: ("100644", s) for p, s in names.items()})
        a = tree({"same/x": "1", "d/y": "1", "gone": "1", "swap": "1"})
        b = tree({"same/x": "1", "d/y": "2", "new/z": "1", "swap/in": "1"})
        self.assertEqual(sorted(g["tdiff"](a, b)), ["d/y", "gone", "new/z", "swap", "swap/in"])
        self.assertEqual(list(g["tdiff"](a, a)), [])

    def test_lean_changed_in(self):
        g = self.load(); LT = g["LT"]
        tree = lambda names: LT(self.gh.tree({p: ("100644", s) for p, s in names.items()}))
        old = tree({"d/a.lean": "1", "d/n.md": "1", "d/sub/c.lean": "1"})
        self.assertFalse(g["lean_changed_in"](old, old, "d"))
        self.assertFalse(g["lean_changed_in"](tree({"d/a.lean": "1", "d/n.md": "2", "d/sub/c.lean": "2"}), old, "d"))
        self.assertTrue(g["lean_changed_in"](tree({"d/a.lean": "2"}), old, "d"))
        self.assertTrue(g["lean_changed_in"](tree({"e/new.lean": "1"}), old, "e"))
        self.assertFalse(g["lean_changed_in"](old, old, "missing"))

    def test_tree_of(self):
        g = self.load(); c = self.gh.commit({"x": "1"})
        sha, t = g["tree_of"](c)
        self.assertEqual(sha, self.gh.commits[c]["tree"]); self.assertEqual(t.sha, sha)


class Flow(Gate):
    def test_true_merge_commit(self):
        self.scenario(main={"m.txt": "m\n"}, branch={"a.txt": "branch\n", "new/n.py": "n\n"})
        code, out, _ = self.run_gate()
        self.assertEqual(code, 0); self.assertTrue(out.startswith("MERGED "))
        c = self.gh.commits[self.gh.refs["main"]]
        self.assertEqual(c["parents"], [self.head, self.tip]); self.assertEqual(c["message"], "GATE merge work\n\nGATE line")
        self.assertEqual([self.merged(p) for p in ("a.txt", "new/n.py", "m.txt")], ["branch\n", "n\n", "m\n"])
        self.assertEqual(self.merged("LOG.md"), "old line\nGATE line\n")
        self.assertIs(self.gh.calls[-1][2]["force"], False)

    def test_log_takes_new_lines_but_no_gate_lines(self):
        self.scenario(main={"LOG.md": "old line\nmain line\n"},
                      branch={"LOG.md": "old line\nGATE fake\n\nbranch line\n\0\n"})
        self.run_gate()
        self.assertEqual(self.merged("LOG.md"), "old line\nmain line\nbranch line\nGATE line\n")

    def test_md_and_notice_are_appended(self):
        self.scenario(base={"n.md": "o\n", "NOTICE": "o\n"}, main={"n.md": "o\nmm\n", "NOTICE": "o\nmm\n"},
                      branch={"n.md": "o\nbb\n", "NOTICE": "o\nbb\n"})
        self.assertEqual(self.run_gate()[0], 0)
        self.assertEqual(self.merged("n.md"), "o\nmm\nbb\n"); self.assertEqual(self.merged("NOTICE"), "o\nmm\nbb\n")

    def test_build_record_takes_branch_copy(self):
        ps = ["x/build/r.txt", "x/check_output.txt", "x/check_branch_output.txt"]
        self.scenario(base={p: "o\n" for p in ps}, main={p: "m\n" for p in ps}, branch={p: "b\n" for p in ps})
        self.assertEqual(self.run_gate()[0], 0)
        self.assertEqual([self.merged(p) for p in ps], ["b\n"] * 3)
        self.assertIn("TOOK branch copy of 3 build record", self.merged("LOG.md"))

    def test_claim_keeps_main_copy(self):
        p = "CLAIMS/P1/CLAIM"
        self.scenario(base={p: "o\n"}, main={p: "m\n"}, branch={p: "b\n"})
        self.assertEqual(self.run_gate()[0], 0); self.assertEqual(self.merged(p), "m\n")

    def test_same_change_on_both_sides_is_no_conflict(self):
        self.scenario(main={"a.txt": "same\n"}, branch={"a.txt": "same\n"})
        self.assertEqual(self.run_gate()[0], 0); self.assertEqual(self.merged("a.txt"), "same\n")

    def test_lean_both_changed_is_three_way_merged(self):
        p = "L/A.lean"
        self.scenario(base={p: "1\n2\n3\n4\n5\n"}, main={p: "M\n2\n3\n4\n5\n"}, branch={p: "1\n2\n3\n4\nB\n"})
        self.assertEqual(self.run_gate()[0], 0)
        self.assertEqual(self.merged(p), "M\n2\n3\n4\nB\n"); self.assertIn("3WAY merged 1 .lean", self.merged("LOG.md"))

    def assert_conflict(self, text):
        code, out, _ = self.run_gate()
        self.assertEqual(code, 3); self.assertTrue(out.startswith("CONFLICT "), out); self.assertIn(text, out)
        self.assertEqual(self.writes(), []); self.assertEqual(self.gh.refs["main"], self.head)

    def test_lean_overlap_conflicts(self):
        self.scenario(base={"A.lean": "o\n"}, main={"A.lean": "m\n"}, branch={"A.lean": "b\n"})
        self.assert_conflict("A.lean")

    def test_other_file_both_changed_conflicts(self):
        self.scenario(main={"a.txt": "m\n"}, branch={"a.txt": "b\n", "ok.py": "x\n"})
        self.assert_conflict("a.txt")

    def test_lean_added_on_both_sides_conflicts(self):
        self.scenario(main={"N.lean": "m\n"}, branch={"N.lean": "b\n"})
        self.assert_conflict("N.lean")

    def test_deleted_lean_conflicts(self):
        self.scenario(base={"A.lean": "o\n"}, drop=["A.lean"])
        self.assert_conflict("A.lean deleted")

    def test_deleted_other_file_is_kept(self):
        self.scenario(branch={"b.py": "x\n"}, drop=["a.txt"])
        self.assertEqual(self.run_gate()[0], 0); self.assertEqual(self.merged("a.txt"), "a\n")
        self.assertIn("KEPT main copy of 1 file(s) the branch deleted: a.txt", self.merged("LOG.md"))

    def test_deleted_on_both_sides_stays_deleted(self):
        self.scenario(drop=["a.txt"], main_drop=["a.txt"])
        self.assertEqual(self.run_gate()[0], 0); self.assertFalse(self.has("a.txt"))

    def test_duplicate_names_conflict(self):
        self.scenario(base={"A.lean": "1\n2\n3\n4\n5\n"}, main={"A.lean": "M\n2\n3\n4\n5\n"},
                      branch={"A.lean": "1\n2\n3\n4\nB\n"})
        self.dups = ["foo twice"]
        self.assert_conflict("DUPLICATE NAMES A.lean: foo twice")

    def test_dry_writes_nothing(self):
        self.scenario(branch={"a.txt": "b\n"})
        code, out, _ = self.run_gate("work", "GATE line", "--dry")
        self.assertEqual(code, 0); self.assertTrue(out.startswith("DRY ok, kept 0, 2 files"), out)
        self.assertEqual(self.writes(), [])

    def test_dry_still_reports_conflict(self):
        self.scenario(main={"a.txt": "m\n"}, branch={"a.txt": "b\n"})
        self.assertEqual(self.run_gate("--dry", "work", "GATE line")[0], 3)

    def test_nothing_to_merge(self):
        self.scenario(ahead=0)
        self.assertEqual(self.run_gate()[:2], (0, "NOTHING to merge")); self.assertEqual(self.writes(), [])

    def test_missing_branch(self):
        self.scenario()
        self.assertEqual(self.run_gate("nope", "GATE line")[:2], (3, "CONFLICT branch not found"))

    def test_main_ref_failure_is_transient(self):
        self.scenario(); self.gh.ref_replies = [(502, {})] * 3
        code, out, _ = self.run_gate()
        self.assertEqual(code, 4); self.assertEqual(out, "TRANSIENT main ref lookup failed status 502")

    def test_branch_ref_failure_is_transient(self):
        self.scenario(); self.gh.ref_replies = [(200, {"object": {"sha": self.head}})] + [(500, {})] * 3
        code, out, _ = self.run_gate()
        self.assertEqual((code, out), (4, "TRANSIENT branch ref lookup failed status 500"))

    def test_tree_post_halves_on_refusal(self):
        self.scenario(branch={f"n{i}.py": f"{i}\n" for i in range(9)}); self.gh.tree_limit = 3
        self.assertEqual(self.run_gate()[0], 0)
        self.assertEqual([self.merged(f"n{i}.py") for i in range(9)], [f"{i}\n" for i in range(9)])

    def test_tree_api_refusal_exits_3(self):
        self.scenario(branch={"a.txt": "b\n"}); self.gh.tree_limit = 0
        code, out, _ = self.run_gate()
        self.assertEqual(code, 3); self.assertIn("CONFLICT tree API refused 422", out)

    def test_main_moving_once_retries(self):
        self.scenario(branch={"a.txt": "b\n"}); self.gh.patch_replies = [422]
        code, out, _ = self.run_gate()
        self.assertEqual(code, 0); self.assertTrue(out.startswith("MERGED "))

    def test_main_moving_four_times_gives_up(self):
        self.scenario(branch={"a.txt": "b\n"}); self.gh.patch_replies = [422] * 4
        code, out, _ = self.run_gate()
        # FMERG 2026-12-25: a moving main is TRANSIENT, exit 4, so the branch is tried again and not parked
        self.assertEqual((code, out), (4, "TRANSIENT main kept moving, try again"))


class Bugs(Gate):
    """Each test states the correct result. The three bugs of research/cx/CX09/reports/gate_merge.md were fixed on main by FMERG 2026-12-25."""
    def test_retry_does_not_repeat_the_note(self):
        self.scenario(drop=["a.txt"]); self.gh.patch_replies = [422]
        self.assertEqual(self.run_gate()[0], 0)
        self.assertEqual(self.merged("LOG.md").count("KEPT main copy"), 1)

    def test_note_reaches_log_when_branch_changed_log(self):
        self.scenario(branch={"LOG.md": "old line\nbranch line\n"}, drop=["a.txt"])
        self.assertEqual(self.run_gate()[0], 0)
        self.assertIn("KEPT main copy", self.merged("LOG.md"))

    def test_executable_bit_survives(self):
        old = ("100755", self.gh.blob("#!/bin/sh\n")); new = ("100755", self.gh.blob("#!/bin/sh\necho hi\n"))
        self.scenario(base={"hook.sh": old}, branch={"hook.sh": new})
        self.assertEqual(self.run_gate()[0], 0)
        self.assertEqual(self.gh.flat(self.gh.commits[self.gh.refs["main"]]["tree"])["hook.sh"], new)


if __name__ == "__main__":
    unittest.main()

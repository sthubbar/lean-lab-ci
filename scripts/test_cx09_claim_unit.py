#!/usr/bin/env python3
"""Unit tests for claim_unit.py, the file claim gate. Written by AI.
The GitHub API is faked in memory: no network and no token.
Run: python3 -m unittest scripts/test_cx09_claim_unit.py
"""
import base64, builtins, contextlib, datetime, glob, io, json, os, runpy, sys, types, unittest
import urllib.error, urllib.request
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "claim_unit.py")
API = "https://api.github.com/repos/sthubbar/lean-lab/"


def stamp(hours_ago=0):
    return (datetime.datetime.utcnow() - datetime.timedelta(hours=hours_ago)).strftime("%Y-%m-%dT%H:%MZ")


class Reply(io.BytesIO):
    def __init__(self, status, data):
        super().__init__(json.dumps(data).encode()); self.status = status


def http_error(code):
    return urllib.error.HTTPError(API, code, "fake", {}, io.BytesIO(b'{"message":"fake"}'))


class FakeHub:
    """files maps a repo path to its text. The sha is the text itself, so a stale sha is refused."""
    def __init__(self, files=None):
        self.files = dict(files or {}); self.puts = []; self.calls = []
        self.get_errors = {}; self.put_errors = []; self.before_put = []

    def urlopen(self, req, timeout=None):
        url = req.full_url; m = req.get_method()
        assert url.startswith(API), url
        p = url[len(API):]; self.calls.append((m, p))
        if p.startswith("git/trees/"):
            return Reply(200, {"tree": [{"path": k} for k in sorted(self.files)]})
        path = p[len("contents/"):].split("?")[0]
        if m == "GET":
            if path in self.get_errors: raise http_error(self.get_errors[path])
            if path not in self.files: raise http_error(404)
            t = self.files[path]
            return Reply(200, {"content": base64.b64encode(t.encode()).decode(), "sha": "sha:" + t})
        body = json.loads(req.data); self.puts.append((path, body))
        if self.before_put: self.before_put.pop(0)(self)
        if self.put_errors: raise http_error(self.put_errors.pop(0))
        if path in self.files and body.get("sha") != "sha:" + self.files[path]: raise http_error(409)
        new = path not in self.files
        self.files[path] = base64.b64decode(body["content"]).decode()
        return Reply(201 if new else 200, {})


def fake_git(files):
    """git fetch, ls-tree -r origin/main and cat-file --batch over a dict of path to text, as claim_unit ls calls them."""
    sha = {p: f"{i:040x}" for i, p in enumerate(sorted(files))}
    def fake(cmd, input=None, **kw):
        out = b""
        if "ls-tree" in cmd:
            pre = cmd[-1]
            out = "".join(f"100644 blob {sha[p]}\t{p}\n" for p in sorted(files) if p.startswith(pre)).encode()
        elif "cat-file" in cmd:
            back = {v: k for k, v in sha.items()}
            for h in input.decode().split():
                b = files[back[h]].encode(); out += f"{h} blob {len(b)}\n".encode() + b + b"\n"
        return types.SimpleNamespace(returncode=0, stdout=out, stderr=b"")
    return fake


def run(hub, *argv):
    """Run the script once. Returns exit code, stdout and the script globals."""
    real_open = builtins.open
    fake = lambda p, *a, **k: io.StringIO("token\n") if p == "fake-token" else real_open(p, *a, **k)
    out = io.StringIO(); code = 0; g = None
    with mock.patch.object(glob, "glob", return_value=["fake-token"]), mock.patch("builtins.open", fake), \
         mock.patch.object(urllib.request, "urlopen", hub.urlopen), \
         mock.patch.object(sys, "argv", ["claim_unit.py", *argv]), contextlib.redirect_stdout(out):
        try: g = runpy.run_path(SCRIPT)
        except SystemExit as e: code = e.code or 0
    return code, out.getvalue(), g


class Base(unittest.TestCase):
    def load(self, hub):
        g = run(hub)[2]
        p = mock.patch.object(urllib.request, "urlopen", hub.urlopen); p.start(); self.addCleanup(p.stop)
        return g


class Live(Base):
    def setUp(self):
        self.live = run(FakeHub())[2]["live"]

    def test_empty_and_released(self):
        self.assertFalse(self.live(""))
        self.assertFalse(self.live(f"RELEASED CLOUD t1 {stamp()} by holder"))

    def test_line_without_time_is_live(self):
        self.assertTrue(self.live("CLOUD task01 file claim"))

    def test_four_hours_for_claude(self):
        self.assertTrue(self.live(f"CLOUD t1 {stamp(3.5)} x"))
        self.assertFalse(self.live(f"CLOUD t1 {stamp(4.5)} x"))
        self.assertFalse(self.live(f"PC t1 {stamp(4.5)} x"))

    def test_forty_eight_hours_for_other_agents(self):
        for who in ("CODEX", "GEMINI", "GROK", "ARISTOTLE"):
            self.assertTrue(self.live(f"{who} t1 {stamp(47)} x"), who)
            self.assertFalse(self.live(f"{who} t1 {stamp(49)} x"), who)


class Paths(Base):
    def setUp(self):
        self.path = run(FakeHub())[2]["path"]

    def test_unit_and_folder(self):
        self.assertEqual(self.path("F/Stem"), "CLAIMS/F/Stem/CLAIM")
        self.assertEqual(self.path("/F/"), "CLAIMS/F/CLAIM")

    def test_alias_also_with_slashes(self):
        u = "ChenDoubleSieve/SPLIT-proposition2_H"
        for v in (u, "/" + u + "/"):
            self.assertEqual(self.path(v), f"CLAIMS/{u}_cap/CLAIM")
        self.assertEqual(self.path(u[:-1] + "h"), "CLAIMS/ChenDoubleSieve/SPLIT-proposition2_h/CLAIM")


class Holder(Base):
    def test_missing_is_free(self):
        g = self.load(FakeHub())
        self.assertEqual(g["holder"]("F/A"), (None, None))

    def test_own_claim_and_last_line_wins(self):
        line = f"CLOUD t2 {stamp()} x"
        g = self.load(FakeHub({"CLAIMS/F/A/CLAIM": f"RELEASED CLOUD t1 {stamp()}\n{line}\n\n"}))
        self.assertEqual(g["holder"]("F/A"), ("F/A", line))

    def test_folder_claim_blocks_units(self):
        line = f"PC t1 {stamp()} audit"
        g = self.load(FakeHub({"CLAIMS/F/CLAIM": line + "\n"}))
        for u in ("F/A", "F/DECOMPOSE", "F"):
            self.assertEqual(g["holder"](u), ("F", line), u)
        self.assertEqual(g["holder"]("G/A"), (None, None))

    def test_decompose_blocks_only_decompose(self):
        g = self.load(FakeHub({"CLAIMS/F/DECOMPOSE/CLAIM": f"PC t1 {stamp()} x\n"}))
        self.assertEqual(g["holder"]("F/DECOMPOSE")[0], "F/DECOMPOSE")
        self.assertEqual(g["holder"]("F/A"), (None, None))


class Write(Base):
    def test_new_file_has_no_sha(self):
        hub = FakeHub(); g = self.load(hub)
        self.assertEqual(g["write"]("F/A", "one", "msg", lambda last: True), 201)
        self.assertEqual(hub.files["CLAIMS/F/A/CLAIM"], "one\n")
        self.assertNotIn("sha", hub.puts[0][1])
        self.assertEqual((hub.puts[0][1]["branch"], hub.puts[0][1]["message"]), ("main", "msg"))

    def test_append_adds_missing_newline(self):
        hub = FakeHub({"CLAIMS/F/A/CLAIM": "old"}); g = self.load(hub)
        self.assertEqual(g["write"]("F/A", "new", "m", lambda last: True), 200)
        self.assertEqual(hub.files["CLAIMS/F/A/CLAIM"], "old\nnew\n")

    def test_retry_keeps_the_other_line(self):
        hub = FakeHub({"CLAIMS/F/A/CLAIM": "old\n"}); g = self.load(hub)
        hub.before_put.append(lambda h: h.files.update({"CLAIMS/F/A/CLAIM": "old\nRELEASED other\n"}))
        self.assertEqual(g["write"]("F/A", "new", "m", lambda last: True), 200)
        self.assertEqual(hub.files["CLAIMS/F/A/CLAIM"], "old\nRELEASED other\nnew\n")

    def test_gives_up_after_three_tries(self):
        hub = FakeHub(); hub.put_errors = [500, 500, 500]; g = self.load(hub)
        self.assertEqual(g["write"]("F/A", "one", "m", lambda last: True), 500)
        self.assertEqual(len(hub.puts), 3)


class Commands(Base):
    def test_free(self):
        code, out, _ = run(FakeHub(), "free", "F/A")
        self.assertEqual((code, out), (0, "FREE F/A\n"))

    def test_free_when_held(self):
        line = f"GROK t1 {stamp(10)} x"
        code, out, _ = run(FakeHub({"CLAIMS/F/A/CLAIM": line + "\n"}), "free", "F/A")
        self.assertEqual((code, out), (3, f"HELD F/A | {line}\n"))

    def test_claim_writes_line(self):
        hub = FakeHub()
        code, out, _ = run(hub, "claim", "F/A", "CLOUD task01")
        self.assertEqual((code, out), (0, "claim F/A 201\n"))
        self.assertRegex(hub.files["CLAIMS/F/A/CLAIM"], r"^CLOUD task01 \d{4}-\d\d-\d\dT\d\d:\d\dZ file claim at start\n$")
        self.assertEqual(run(hub, "free", "F/A")[0], 3)

    def test_claim_takes_over_stale(self):
        hub = FakeHub({"CLAIMS/F/A/CLAIM": f"CLOUD old {stamp(5)} x\n"})
        self.assertEqual(run(hub, "claim", "F/A", "CLOUD new")[0], 0)
        self.assertEqual(len(hub.files["CLAIMS/F/A/CLAIM"].splitlines()), 2)

    def test_claim_refused(self):
        hub = FakeHub({"CLAIMS/F/CLAIM": f"PC t1 {stamp()} x\n"})
        code, out, _ = run(hub, "claim", "F/A", "CLOUD t2")
        self.assertEqual(code, 3); self.assertTrue(out.startswith("REFUSED F |"), out)
        self.assertEqual(hub.puts, [])

    def test_release(self):
        hub = FakeHub({"CLAIMS/F/A/CLAIM": f"CLOUD t1 {stamp()} x\n"})
        code, out, _ = run(hub, "release", "F/A", "CLOUD t1", "lead")
        self.assertEqual((code, out), (0, "release F/A 200\n"))
        self.assertRegex(hub.files["CLAIMS/F/A/CLAIM"].splitlines()[-1], r"^RELEASED CLOUD t1 \S+Z by lead$")
        self.assertEqual(run(hub, "free", "F/A")[0], 0)

    def test_release_skips_other_holder(self):
        for who in ("CLOUD t2", "CLOUD t"):
            hub = FakeHub({"CLAIMS/F/A/CLAIM": f"CLOUD t1 {stamp()} x\n"})
            code, out, _ = run(hub, "release", "F/A", who)
            self.assertEqual(code, 0); self.assertTrue(out.startswith("skip F/A"), out)
            self.assertEqual(hub.puts, [])

    def test_ls_lists_live_only(self):
        files = {"CLAIMS/F/A/CLAIM": f"PC a {stamp()}\n", "CLAIMS/F/B/CLAIM": f"RELEASED PC b {stamp()}\n",
                 "CLAIMS/G/CLAIM": f"PC g {stamp()}\n", "CLAIMS/old/F/CLAIM": f"PC o {stamp()}\n",
                 "CLAIMS/F/NOTE": "x", "other/CLAIM": "x"}
        # ls reads origin/main of the local clone with git ls-tree and git cat-file since lrefresh 20261215T1150Z, so git is faked here
        with mock.patch("subprocess.run", fake_git(files)):
            out = run(FakeHub(files), "ls")[1]
            self.assertEqual([x.split(" |")[0] for x in out.splitlines()], ["F/A", "G"])
            out = run(FakeHub(files), "ls", "F")[1]
            self.assertEqual([x.split(" |")[0] for x in out.splitlines()], ["F/A"])

    def test_no_command_prints_usage(self):
        hub = FakeHub()
        self.assertIn("claim_unit.py free", run(hub)[1])
        self.assertEqual(hub.calls, [])


class Bugs(Base):
    """The defects of research/cx/CX09/reports/claim_unit.md, all fixed on main by 2026-12-27; the tests stay as guards."""

    def test_claim_lost_race_is_refused(self):
        hub = FakeHub()
        hub.before_put.append(lambda h: h.files.update({"CLAIMS/F/A/CLAIM": f"PC rival {stamp()} x\n"}))
        self.assertEqual(run(hub, "claim", "F/A", "CLOUD t1")[0], 3)

    def test_release_does_not_free_a_takeover(self):
        hub = FakeHub({"CLAIMS/F/A/CLAIM": f"CLOUD t1 {stamp(5)} x\n"})
        taken = f"CLOUD t1 {stamp(5)} x\nPC rival {stamp()} x\n"
        hub.before_put.append(lambda h: h.files.update({"CLAIMS/F/A/CLAIM": taken}))
        run(hub, "release", "F/A", "CLOUD t1")
        self.assertEqual(hub.files["CLAIMS/F/A/CLAIM"], taken)

    def test_api_error_is_not_free(self):
        hub = FakeHub({"CLAIMS/F/A/CLAIM": f"PC t1 {stamp()} x\n"})
        hub.get_errors["CLAIMS/F/A/CLAIM"] = 500
        try: code = run(hub, "free", "F/A")[0]
        except Exception: code = 1
        self.assertNotEqual(code, 0)

    def test_failed_claim_write_is_not_success(self):
        hub = FakeHub(); hub.put_errors = [500, 500, 500]
        self.assertNotEqual(run(hub, "claim", "F/A", "CLOUD t1")[0], 0)


if __name__ == "__main__":
    unittest.main()

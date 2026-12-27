#!/usr/bin/env python3
"""Tests for scripts/axiom_receipts_run.py. AI wrote this file. No network, no Lean: lake and subprocess are stubs.
python3 -m unittest scripts/test_cx09_axiom_receipts_run.py"""
import builtins, contextlib, io, os, subprocess, sys, tempfile, unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
_cwd = os.getcwd()
import axiom_receipts_run as ar   # the import changes directory into LeanLab/
os.chdir(_cwd)


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)


class Groups(unittest.TestCase):
    def test_four_groups_hold_84_distinct_modules(self):
        mods = [m for v in ar.G.values() for m in v.split()]
        self.assertEqual(sorted(ar.G), ["C", "K", "M", "U"])
        self.assertEqual((len(mods), len(set(mods))), (84, 84))

    def test_check_file_names_the_module_three_times(self):
        s = ar.CHK.replace("%s", "T.A")
        self.assertEqual(s.count("LeanLab.T.A"), 3)
        self.assertNotIn("%s", s)


class Folder(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory(); self.addCleanup(t.cleanup)
        for n in ("B", "A", "sub/C"): write(t.name, f"LeanLab/T/{n}.lean", "theorem x : True := trivial\n")
        write(t.name, "LeanLab/T/S.lean", "theorem y : True := by sorry\n")
        write(t.name, "LeanLab/T/W.lean", "def sorryFree := 1\n")
        write(t.name, "LeanLab/T/note.md", "text\n")
        for d in ("old", "_old", "Old", "retired", "archive", "archived", "build", "work", ".lake"):
            write(t.name, f"LeanLab/T/{d}/Dead.lean", "def d := 1\n")
        old = os.getcwd(); self.addCleanup(os.chdir, old); os.chdir(t.name)

    def test_live_sorry_free_files_in_order(self):
        self.assertEqual(ar.folder("dir:T"), ["T.A", "T.B", "T.W", "T.sub.C"])

    def test_shards_partition_the_list(self):
        a, b, c = (ar.folder(f"dir:T:{i}/3") for i in (1, 2, 3))
        self.assertEqual((a, b, c), (["T.A", "T.sub.C"], ["T.B"], ["T.W"]))

    def test_subfolder(self):
        self.assertEqual(ar.folder("dir:T/sub"), ["T.sub.C"])


class Run(unittest.TestCase):
    def call(self, left):
        p = subprocess.CompletedProcess([], 3, "out", "err")
        with mock.patch.object(ar.subprocess, "run", return_value=p) as r:
            res = ar.run(["lake", "x"], left)
        return r.call_args[0][0], res

    def test_returns_code_and_both_streams(self):
        cmd, res = self.call(100.9)
        self.assertEqual(cmd, ["timeout", "-k", "10", "100", "lake", "x"])
        self.assertEqual(res, (3, "outerr"))

    def test_time_is_clamped(self):
        self.assertEqual(self.call(10 ** 6)[0][3], str(ar.EACH))
        self.assertEqual(self.call(-50)[0][3], "5")


class Main(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory(); self.addCleanup(t.cleanup)
        self.chk = os.path.join(t.name, "chk.lean")

    def main(self, results, mods="T.A", now=None):
        real = builtins.open
        def fake_open(p, *a, **k):
            return real(self.chk if p == "/tmp/chk.lean" else p, *a, **k)
        out = io.StringIO()
        with mock.patch.dict(ar.G, {"X": mods}), mock.patch.object(ar, "open", fake_open, create=True), \
             mock.patch.object(ar, "run", side_effect=results) as r, \
             mock.patch.object(ar, "T0", ar.time.time() if now is None else now), contextlib.redirect_stdout(out):
            ar.main(["X"])
        self.run_mock = r
        return out.getvalue()

    def total(self, out, clean=0, bad=0, not_=0):
        self.assertEqual(out.strip().splitlines()[-1], str("TOTAL %s" % {"clean": clean, "bad": bad, "not": not_}))

    def test_clean_receipt(self):
        out = self.main([(0, ""), (0, "RECEIPT LeanLab.T.A theorems 2 bad 0\n")])
        self.assertIn("RECEIPT LeanLab.T.A theorems 2 bad 0 |", out)
        self.total(out, clean=1)
        self.assertEqual(self.run_mock.call_args_list[0][0][0], ["lake", "build", "LeanLab.T.A"])
        self.assertEqual(self.run_mock.call_args_list[1][0][0], ["lake", "env", "lean", "/tmp/chk.lean"])
        with open(self.chk) as f: self.assertIn("import LeanLab.T.A\n", f.read())

    def test_bad_receipt(self):
        out = self.main([(0, ""), (0, "BAD T.x [sorryAx]\nRECEIPT LeanLab.T.A theorems 2 bad 1\n")])
        self.assertIn("BAD T.x [sorryAx]", out)
        self.total(out, bad=1)

    def test_build_error_is_not_built(self):
        out = self.main([(1, "info\nA.lean:1: error: nope\n")])
        self.assertIn("NOT BUILT T.A rc 1 A.lean:1: error: nope", out)
        self.assertNotIn("RECEIPT", out)
        self.total(out, not_=1)
        self.assertEqual(self.run_mock.call_count, 1)

    def test_timeout_and_memory_kills_are_not_run(self):
        for res in ((124, ""), (137, ""), (-9, ""), (1, "exit code 137"), (1, "Killed")):
            with self.subTest(res=res):
                out = self.main([res])
                self.assertIn("NOT RUN T.A rc %d" % res[0], out)
                self.total(out, not_=1)

    def test_check_without_receipt_line_is_not_run(self):
        out = self.main([(0, ""), (1, "no module")])
        self.assertIn("NOT RUN T.A check rc 1 no module", out)
        self.total(out, not_=1)

    def test_failed_check_is_never_counted_clean(self):
        out = self.main([(0, ""), (1, "RECEIPT LeanLab.T.A theorems 2 bad 0\n")])
        self.total(out, not_=1)

    def test_total_time_limit_skips_every_module(self):
        out = self.main([], mods="T.A T.B", now=ar.time.time() - ar.TOTAL)
        self.assertIn("NOT RUN T.A total time limit", out)
        self.assertIn("NOT RUN T.B total time limit", out)
        self.total(out, not_=2)

    def test_dir_argument_uses_folder(self):
        with mock.patch.object(ar, "folder", return_value=[]) as f, contextlib.redirect_stdout(io.StringIO()) as out:
            ar.main(["dir:T:1/2"])
        f.assert_called_once_with("dir:T:1/2")
        self.assertIn("0 modules", out.getvalue())

    @unittest.expectedFailure  # live: with 200 BAD theorems the first BAD line is not in the output
    def test_every_bad_theorem_is_printed(self):
        lines = ["BAD T.theorem_number_%03d [sorryAx]" % i for i in range(200)]
        out = self.main([(0, ""), (0, "\n".join(lines) + "\nRECEIPT LeanLab.T.A theorems 200 bad 200\n")])
        self.assertIn(lines[0], out)


if __name__ == "__main__":
    unittest.main()

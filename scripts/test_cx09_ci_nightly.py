#!/usr/bin/env python3
"""Tests for scripts/ci_nightly.py, job CX09. Written by AI. No network, no Lean: lake and subprocess are stubs.
python3 -m unittest scripts/test_cx09_ci_nightly.py"""
import contextlib, io, os, runpy, sys, tempfile, types, unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ci_nightly

SCRIPT = os.path.join(HERE, "ci_nightly.py")


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)


def read(path):
    with open(path, encoding="utf-8") as f: return f.read()


class Proc:
    """Stands in for a Popen of lake build."""
    def __init__(self, lines=(), rc=0):
        self.stdout = iter(lines); self.rc = rc

    def wait(self):
        return self.rc


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.t = self.tmp.name; self.src = os.path.join(self.t, "src"); os.makedirs(self.src)
        self.out = os.path.join(self.t, "out")
        p = mock.patch.object(ci_nightly, "LEAN", self.src); p.start(); self.addCleanup(p.stop)
        self.log = io.StringIO()
        r = contextlib.redirect_stdout(self.log); r.__enter__(); self.addCleanup(r.__exit__, None, None, None)

    def tree(self, **sizes):
        for folder, n in sizes.items(): write(self.src, f"{folder}/M.lean", "x" * n)


class Modules(Base):
    def test_names_and_sizes_of_nested_files(self):
        write(self.src, "A/x.lean", "abc"); write(self.src, "A/Sub/Deep/y.lean", "abcde")
        m = ci_nightly.modules()
        self.assertEqual(sorted(m), ["A"])
        self.assertEqual(sorted(m["A"]), [(3, "LeanLab.A.x"), (5, "LeanLab.A.Sub.Deep.y")])

    def test_skips_old_build_lake_at_any_depth(self):
        for p in ("A/keep.lean", "A/old/a.lean", "A/build/b.lean", "A/.lake/c.lean", "A/S/old/d.lean", "old/e.lean", "build/f.lean"):
            write(self.src, p, "x")
        self.assertEqual(ci_nightly.modules(), {"A": [(1, "LeanLab.A.keep")]})

    def test_skips_top_level_and_other_files(self):
        for p in ("top.lean", "A/notes.md", "A/x.lean.bak", "B/build.log"): write(self.src, p, "x")
        self.assertEqual(ci_nightly.modules(), {})

    def test_folder_named_like_old_is_kept(self):
        write(self.src, "Older/x.lean", "x")
        self.assertEqual(sorted(ci_nightly.modules()), ["Older"])


class Plan(Base):
    def test_greedy_largest_first_onto_lightest(self):
        self.tree(A=10, B=7, C=6, D=2)
        self.assertEqual(ci_nightly.plan(2)[1], [["A", "D"], ["B", "C"]])

    def test_equal_sizes_go_by_name_then_group_index(self):
        self.tree(c=4, a=4, b=4)
        self.assertEqual(ci_nightly.plan(3)[1], [["a"], ["b"], ["c"]])

    def test_folder_size_is_sum_of_its_files(self):
        for p in ("A/1.lean", "A/2.lean", "A/3.lean"): write(self.src, p, "x" * 4)
        self.tree(B=10, C=1)
        self.assertEqual(ci_nightly.plan(2)[1], [["A"], ["B", "C"]])

    def test_more_groups_than_folders_and_one_group(self):
        self.tree(B=2, A=1)
        self.assertEqual(ci_nightly.plan(4)[1], [["B"], ["A"], [], []])
        self.assertEqual(ci_nightly.plan(1)[1], [["A", "B"]])

    def test_every_folder_in_exactly_one_group(self):
        self.tree(**{f"F{i}": i + 1 for i in range(11)})
        m, g = ci_nightly.plan(4)
        self.assertEqual(sorted(f for fs in g for f in fs), sorted(m))

    def test_empty_tree(self):
        self.assertEqual(ci_nightly.plan(3), ({}, [[], [], []]))


class Report(Base):
    def test_all_ok_in_nested_artifact_folders(self):
        self.tree(A=2, B=1)
        write(self.out, "art0/g0.tsv", "A\tOK\t\n"); write(self.out, "art1/deeper/g1.tsv", "B\tOK\t\n")
        self.assertEqual(ci_nightly.report(self.out, 2), 0)
        self.assertEqual(self.log.getvalue(), "NIGHTLY RESULT folders OK 2, FAIL or UNFINISHED 0, no result 0, of 2\n")

    def test_fail_and_unfinished_listed_sorted(self):
        self.tree(A=3, B=2, C=1)
        write(self.out, "g0.tsv", "C\tFAIL\tboom\nB\tUNFINISHED\tdeadline\nA\tOK\t\n")
        self.assertEqual(ci_nightly.report(self.out, 1), 1)
        s = self.log.getvalue()
        self.assertIn("folders OK 1, FAIL or UNFINISHED 2, no result 0, of 3", s)
        self.assertLess(s.index("NIGHTLY UNFINISHED B: deadline"), s.index("NIGHTLY FAIL C: boom"))
        self.assertIn("NIGHTLY FIRST FAILING FOLDER B\n", s)

    def test_missing_folders_name_their_groups(self):
        self.tree(A=3, B=2, C=1)
        self.assertEqual(ci_nightly.report(self.out, 3), 1)
        s = self.log.getvalue()
        self.assertIn("no result 3, of 3", s)
        self.assertIn("groups 0,1,2: A B C", s)
        self.assertNotIn("FIRST FAILING", s)

    @unittest.expectedFailure  # research/cx/CX09/reports/ci_nightly.md
    def test_truncated_line_counts_as_bad(self):
        self.tree(A=1)
        write(self.out, "g0.tsv", "A")
        self.assertEqual(ci_nightly.report(self.out, 1), 1)
        self.assertIn("folders OK 0, FAIL or UNFINISHED 1", self.log.getvalue())

    def test_missing_list_is_cut_at_400_characters(self):
        names = [f"Folder{i:03d}" for i in range(100)]
        self.tree(**{n: 1 for n in names})
        self.assertEqual(ci_nightly.report(self.out, 1), 1)
        line = self.log.getvalue().splitlines()[-1]
        self.assertTrue(line.endswith(": " + " ".join(names)[:400]))


class Lake(Base):
    def run_lake(self, lines, rc=0, env=None):
        with mock.patch.object(ci_nightly.subprocess, "Popen", return_value=Proc(lines, rc)) as p:
            return ci_nightly.lake(["LeanLab.A.x", "LeanLab.A.y"], env), p

    def test_command_and_directory(self):
        res, p = self.run_lake([], 0, {"K": "v"})
        self.assertEqual(res, (0, []))
        a, k = p.call_args
        self.assertEqual(a[0], ["lake", "build", "LeanLab.A.x", "LeanLab.A.y"])
        self.assertEqual((k["cwd"], k["env"], k["stderr"]), ("LeanLab", {"K": "v"}, ci_nightly.subprocess.STDOUT))

    def test_hides_only_success_lines(self):
        self.run_lake(["✔ [1/2] Built a\n", "⚠ [2/2] warning b\n", "info: c\n"])
        self.assertEqual(self.log.getvalue(), "⚠ [2/2] warning b\ninfo: c\n")

    def test_keeps_first_three_errors_squeezed_and_cut(self):
        lines = ["error:   a \t  b\n", "error: " + "z" * 500 + "\n", "x.lean:1:1: error: c\n", "error: d\n"]
        (rc, errs), _ = self.run_lake(lines, 1)
        self.assertEqual(rc, 1)
        self.assertEqual(errs, ["error: a b", ("error: " + "z" * 500)[:200], "x.lean:1:1: error: c"])
        self.assertIn("error: d", self.log.getvalue())


class Group(Base):
    def run_group(self, results, n=1, i=0, clock=None):
        calls = []; it = iter(results)

        def fake(mods, env=None, limit=None):
            # ci_nightly.lake gained a limit argument, the time left before the deadline
            calls.append((mods, env, limit)); return next(it)
        now = iter(clock) if clock else None
        with mock.patch.object(ci_nightly, "lake", fake), mock.patch.object(ci_nightly.threading, "Thread") as th, \
             mock.patch.object(ci_nightly, "time", types.SimpleNamespace(time=(lambda: next(now)) if now else (lambda: 0.0))):
            ci_nightly.group(i, n, self.out)
        th.assert_called_once_with(target=ci_nightly.heartbeat, daemon=True)
        th.return_value.start.assert_called_once_with()
        return calls

    def tsv(self, i=0):
        return read(os.path.join(self.out, f"g{i}.tsv"))

    def test_ok_and_fail_both_built(self):
        write(self.src, "A/b.lean", "xx"); write(self.src, "A/a.lean", "xx"); self.tree(B=1)
        calls = self.run_group([(1, ["error: one\there", "error: two"]), (0, [])])
        self.assertEqual([c[0] for c in calls], [["LeanLab.A.a", "LeanLab.A.b"], ["LeanLab.B.M"]])
        self.assertEqual(self.tsv(), "A\tFAIL\terror: one here; error: two\nB\tOK\t\n")
        s = self.log.getvalue()
        self.assertIn("NIGHTLY GROUP 0 of 1: 2 folders, 3 modules", s)
        self.assertIn("NIGHTLY FAIL A 2 modules 0 s: error: one\there".replace("\t", " "), s)
        self.assertIn("NIGHTLY OK B 1 modules 0 s\n", s)

    def test_fail_without_error_lines_shows_rc(self):
        self.tree(A=1)
        self.run_group([(3, [])])
        self.assertEqual(self.tsv(), "A\tFAIL\trc 3\n")

    def test_ok_with_error_text_leaves_reason_empty(self):
        self.tree(A=1)
        self.run_group([(0, ["error: noise"])])
        self.assertEqual(self.tsv(), "A\tOK\t\n")

    def test_killed_build_is_retried_once_serially(self):
        for rc in (137, 143, -9, -15):
            self.tree(A=1)
            calls = self.run_group([(rc, []), (0, [])])
            self.assertEqual(len(calls), 2, rc)
            self.assertIsNone(calls[0][1])
            self.assertEqual(calls[1][1]["LEAN_NUM_THREADS"], "1")
            self.assertEqual(calls[1][1].get("PATH"), os.environ.get("PATH"))
            self.assertEqual(self.tsv(), "A\tOK\t\n")

    def test_killed_twice_is_fail_with_second_rc(self):
        self.tree(A=1)
        self.assertEqual(len(self.run_group([(137, []), (143, [])])), 2)
        self.assertEqual(self.tsv(), "A\tFAIL\trc 143\n")

    def test_only_its_own_folders(self):
        self.tree(A=2, B=1)
        calls = self.run_group([(0, [])], n=2, i=1)
        self.assertEqual(calls[0][0], ["LeanLab.B.M"])
        self.assertEqual(self.tsv(1), "B\tOK\t\n")

    def test_empty_group_writes_empty_file(self):
        self.tree(A=1)
        self.assertEqual(self.run_group([], n=2, i=1), [])
        self.assertEqual(self.tsv(1), "")

    def test_deadline_marks_rest_unfinished_and_report_fails(self):
        self.tree(A=3, B=2, C=1)
        d = ci_nightly.DEADLINE
        # t0, check A, start A, end A, check B, check C
        calls = self.run_group([(0, [])], clock=[0, 0, 0, 5, d + 1, d + 2])
        self.assertEqual(len(calls), 1)
        self.assertEqual(self.tsv(), "A\tOK\t\nB\tUNFINISHED\tdeadline\nC\tUNFINISHED\tdeadline\n")
        self.assertIn("NIGHTLY UNFINISHED B deadline", self.log.getvalue())
        self.assertEqual(ci_nightly.report(self.out, 1), 1)

    def test_exactly_at_deadline_still_builds(self):
        self.tree(A=1)
        d = ci_nightly.DEADLINE
        self.assertEqual(len(self.run_group([(0, [])], clock=[0, d, d, d])), 1)


class Heartbeat(Base):
    class Stop(Exception):
        pass

    def beat(self, meminfo):
        slept = []; vals = iter(meminfo)

        def sleep(s):
            if len(slept) == len(meminfo): raise self.Stop
            slept.append(s)

        def fake_open(p, *a, **k):
            self.assertEqual(p, "/proc/meminfo"); return io.StringIO(next(vals))
        disk = types.SimpleNamespace(f_bavail=7, f_frsize=1 << 30)
        with mock.patch.object(ci_nightly, "time", types.SimpleNamespace(sleep=sleep)), \
             mock.patch.object(ci_nightly, "open", fake_open, create=True), \
             mock.patch.object(ci_nightly.os, "statvfs", return_value=disk, create=True), \
             mock.patch.object(ci_nightly.os, "getloadavg", return_value=(1.25, 0, 0), create=True):
            with self.assertRaises(self.Stop): ci_nightly.heartbeat()
        self.assertEqual(set(slept), {5})
        return self.log.getvalue().splitlines()

    def mem(self, mb):
        return f"MemTotal: 9999999 kB\nMemAvailable:   {mb * 1024} kB\n"

    def test_one_line_per_twelve_samples_with_window_minimum(self):
        first = [900] * 12; first[3] = 100
        second = [500] * 11 + [800]
        lines = self.beat([self.mem(x) for x in first + second])
        self.assertEqual(lines, ["NIGHTLY HEARTBEAT mem_free_mb 900 min_1m 100 disk_free_gb 7 load 1.2",
                                 "NIGHTLY HEARTBEAT mem_free_mb 800 min_1m 500 disk_free_gb 7 load 1.2"])

    def test_silent_before_twelfth_sample(self):
        self.assertEqual(self.beat([self.mem(1)] * 11), [])

    def test_no_memavailable_reports_minus_one(self):
        lines = self.beat(["MemTotal: 1 kB\n"] * 12)
        self.assertIn("mem_free_mb -1 min_1m -1", lines[0])


class Main(Base):
    """Runs the script as __main__ in the temp dir, where its relative LEAN path holds a tiny tree."""
    def setUp(self):
        super().setUp()
        old = os.getcwd(); os.chdir(self.t); self.addCleanup(os.chdir, old)
        write(self.t, "LeanLab/LeanLab/A/x.lean", "xx"); write(self.t, "LeanLab/LeanLab/B/y.lean", "x")

    def main(self, *args):
        with mock.patch.object(sys, "argv", ["ci_nightly.py", *args]):
            runpy.run_path(SCRIPT, run_name="__main__")
        return self.log.getvalue()

    def test_plan(self):
        self.assertEqual(self.main("plan", "3"), "0\t1\tA\n1\t1\tB\n2\t0\t\n")

    def test_group(self):
        # lake now arms a threading.Timer per build; Timer subclasses Thread, so it is faked too
        with mock.patch("subprocess.Popen", return_value=Proc()) as p, mock.patch("threading.Thread"), mock.patch("threading.Timer"):
            self.main("group", "1", "2", self.out)
        self.assertEqual(p.call_args[0][0], ["lake", "build", "LeanLab.B.y"])
        self.assertEqual(read(os.path.join(self.out, "g1.tsv")), "B\tOK\t\n")

    def test_report_exit_codes(self):
        with self.assertRaises(SystemExit) as e: self.main("report", self.out, "2")
        self.assertEqual(e.exception.code, 1)
        write(self.out, "g0.tsv", "A\tOK\t\nB\tOK\t\n")
        with self.assertRaises(SystemExit) as e: self.main("report", self.out, "2")
        self.assertEqual(e.exception.code, 0)


if __name__ == "__main__":
    unittest.main()

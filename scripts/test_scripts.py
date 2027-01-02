#!/usr/bin/env python3
"""Tests for the scripts in scripts/ and the claim paths. No network, no Lean: lake, elan and curl are stubs.
python3 scripts/test_scripts.py"""
import builtins, collections, contextlib, glob, io, os, runpy, shutil, subprocess, sys, tempfile, unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import ci_nightly, finish_rank, seal_check, vacuity_check


# An inherited GIT_DIR or GIT_INDEX_FILE would point these commits and pushes at the real repository.
for _k in [k for k in os.environ if k.startswith("GIT_")]: del os.environ[_k]


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)


def git(cwd, *a):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", *a],
                          cwd=cwd, check=True, capture_output=True, text=True).stdout


class Repo(unittest.TestCase):
    """A throwaway repo with a bare remote, scripts/ copied in, and stub tools on PATH."""
    FILES = {"LeanLab/LeanLab/T/A.lean": "namespace T\n/-- LEAF -/\ntheorem a (n : Nat) : n = n := by sorry\nend T\n"}

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        t = self.tmp.name; remote = os.path.join(t, "remote.git"); self.repo = os.path.join(t, "repo")
        git(t, "init", "-q", "--bare", "-b", "main", remote); git(t, "clone", "-q", remote, self.repo)
        git(self.repo, "checkout", "-q", "-B", "main")
        for n in os.listdir(HERE):
            if os.path.isfile(os.path.join(HERE, n)):
                os.makedirs(os.path.join(self.repo, "scripts"), exist_ok=True)
                shutil.copy(os.path.join(HERE, n), os.path.join(self.repo, "scripts", n))
        write(self.repo, ".gitignore", "__pycache__/\n")
        for p, s in self.FILES.items(): write(self.repo, p, s)
        self.commit("base"); git(self.repo, "push", "-q", "origin", "main"); git(self.repo, "checkout", "-q", "-b", "work")
        self.bin = os.path.join(t, "bin"); os.makedirs(self.bin)
        self.stub("lake", 'if [ "$1" = env ]; then grep "#print" "$3" | while read _ _ n; do echo "\'$n\' does not depend on any axioms"; done; fi')

    def commit(self, msg):
        git(self.repo, "add", "-A"); git(self.repo, "commit", "-qm", msg)

    def stub(self, name, body):
        p = os.path.join(self.bin, name)
        with open(p, "w") as f: f.write("#!/bin/sh\n" + body + "\n")
        os.chmod(p, 0o755)

    def run_in(self, *cmd):
        home = os.path.join(self.tmp.name, "home"); os.makedirs(home, exist_ok=True)
        e = dict(os.environ, HOME=home, PATH=self.bin + os.pathsep + os.environ["PATH"])
        for k in ("CHECK_ROOT", "CHECK_BASE"): e.pop(k, None)
        return subprocess.run(list(cmd), cwd=self.repo, capture_output=True, text=True, env=e)


class Seal(Repo):
    def seal(self, text):
        write(self.repo, "LeanLab/LeanLab/T/A.lean", text); self.commit("change")
        return self.run_in("python3", "scripts/seal_check.py").stdout.strip().splitlines()[-1]

    def test_filling_a_proof_passes(self):
        self.assertEqual(self.seal(self.FILES["LeanLab/LeanLab/T/A.lean"].replace("by sorry", "rfl")), "SEAL PASS")

    def test_changing_a_statement_fails(self):
        self.assertEqual(self.seal(self.FILES["LeanLab/LeanLab/T/A.lean"].replace("n = n", "True")), "SEAL FAIL 1")

    def test_adding_an_axiom_fails(self):
        self.assertIn("SEAL FAIL", self.seal(self.FILES["LeanLab/LeanLab/T/A.lean"] + "axiom cheat : False\n"))

    def test_parser_ignores_comments_and_strings(self):
        d = seal_check.decls('/- theorem no : True -/\ndef s := "/-"\ntheorem yes (x : Nat := 1) : True := trivial\n')
        self.assertEqual(sorted(k[0] for k in d), ["s", "yes"])
        self.assertEqual(d[("yes", "theorem")], "theorem yes (x : Nat := 1) : True")


class CheckBranch(Repo):
    def close(self):
        write(self.repo, "LeanLab/LeanLab/T/A.lean", self.FILES["LeanLab/LeanLab/T/A.lean"].replace("by sorry", "rfl"))
        write(self.repo, "LeanLab/LeanLab/T/PROGRESS.md", "done\n"); write(self.repo, "LeanLab/LeanLab/T/STATEMENTS.md", "twin\n")
        write(self.repo, "LOG.md", "CODEX task1 done\n"); self.commit("close")

    def test_rerun_with_the_report_still_untracked_passes(self):
        self.close()
        for _ in range(2):
            p = self.run_in("bash", "scripts/check_branch.sh", "T", "CODEX-task1")
            self.assertTrue(p.stdout.startswith("RESULT PASS"), p.stdout + p.stderr)

    def test_clean_run_passes(self):
        self.close()
        p = self.run_in("bash", "scripts/check_branch.sh", "T", "CODEX-task1")
        self.assertTrue(p.stdout.startswith("RESULT PASS"), p.stdout + p.stderr)

    def test_outside_file_fails(self):
        self.close(); write(self.repo, "stray.md", "x\n")
        p = self.run_in("bash", "scripts/check_branch.sh", "T", "CODEX-task1")
        self.assertIn("outside files stray.md", p.stdout)


class TriadGate(Repo):
    def test_new_files_pass_and_edits_fail(self):
        write(self.repo, "LeanLab/LeanLab/T/Triad01.lean", "namespace T\ntheorem triad01_main : True := trivial\nend T\n")
        write(self.repo, "LeanLab/LeanLab/T/Triad01.md", "TWIN x\nPAGE 1\nINSTANCE y\n"); self.commit("triad")
        p = self.run_in("bash", "scripts/triad_gate.sh", "T", "01", "a")
        self.assertIn("RESULT PASS", p.stdout, p.stdout + p.stderr)
        p = self.run_in("bash", "scripts/triad_gate.sh", "T", "01", "a")
        self.assertIn("RESULT PASS", p.stdout, "a rerun must not fail on its own log: " + p.stdout)
        write(self.repo, "LeanLab/LeanLab/T/A.lean", "-- edited\n")
        p = self.run_in("bash", "scripts/triad_gate.sh", "T", "01", "a")
        self.assertIn("RESULT FAIL", p.stdout)


class Vacuity(Repo):
    def test_changed_lab_file_is_found_beside_a_root_lean_file(self):
        write(self.repo, "root.lean", "-- a stray file at the root\n"); self.commit("root file")
        git(self.repo, "push", "-q", "origin", "work:main")
        write(self.repo, "LeanLab/LeanLab/T/B.lean", "theorem b (h : 1 = 2) : True := trivial\n"); self.commit("new")
        p = self.run_in("python3", "scripts/vacuity_check.py")
        self.assertIn("LeanLab/LeanLab/T/B.lean", p.stdout, p.stdout + p.stderr)

    def test_parser(self):
        ts, _ = vacuity_check.theorems("theorem t (h : 0 < 1) : ∀ n : Nat, n = n := fun _ => rfl\n")
        self.assertEqual((ts[0].name, ts[0].bad), ("t", None))
        self.assertEqual(vacuity_check.skeleton("∀ n : Nat, n = n"), "∀ n : Nat, False")
        self.assertIsNone(vacuity_check.skeleton("a ↔ b"))


class AgentSetup(Repo):
    FILES = {"LeanLab/lean-toolchain": "leanprover/lean4:v1.0.0\n"}

    def test_setup_with_stub_tools_is_repeatable(self):
        os.makedirs(os.path.join(self.tmp.name, "home", ".elan", "toolchains", "leanprover--lean4---v1.0.0"))
        self.stub("elan", ""); self.stub("lake", ""); self.stub("curl", "exit 1")
        for _ in range(2):
            p = self.run_in("bash", "scripts/agent_setup.sh")
            self.assertEqual(p.returncode, 0, p.stderr); self.assertIn("Mathlib cache: ok", p.stdout)
        with open(os.path.join(self.tmp.name, "home", ".bashrc")) as f: self.assertEqual(f.read().count("elan/bin"), 1)


class Mountain(Repo):
    def test_open_and_cited(self):
        write(self.repo, "LeanLab/LeanLab/T/C.lean", "/-- Cited from the paper. -/\ntheorem c : True := by sorry\n"); self.commit("cited")
        p = self.run_in("python3", "scripts/mountain.py", "HEAD")
        self.assertIn("WARNING mountain.py: ROUTE rows unreadable", p.stdout)  # split_mode.py lives on the PC only
        self.assertEqual(p.stdout.strip().splitlines()[-1], "OPEN 1 CITED 1 FILES 1 ROUTE rows kept OPEN 0", p.stderr)

    def test_route_row_stays_open(self):
        write(self.repo, "LeanLab/LeanLab/T/C.lean", "/-- Cited from the paper. -/\ntheorem c : True := by sorry\n"); self.commit("cited")
        write(self.repo, "scripts/split_mode.py", "def route_units(): return {('T/C', 'c')}\n")
        p = self.run_in("python3", "scripts/mountain.py", "HEAD")
        self.assertEqual(p.stdout.strip(), "OPEN 2 CITED 0 FILES 2 ROUTE rows kept OPEN 1", p.stderr)

    def test_help_and_bad_ref_write_nothing(self):
        for arg in ("--help", "nosuchref"):
            self.run_in("python3", "scripts/mountain.py", arg)
            self.assertFalse(os.path.exists(os.path.join(self.repo, "MOUNTAIN.md")))


class HaveCopy(Repo):
    FILES = {"papers/Wu1993.pdf": "x", "copies/P0001.txt": "Teräväinen, almost primes\n",
             "PAPERS.md": "| P0001 | Teräväinen 2016 almost primes |\n"}

    def have(self, *w):
        return self.run_in("python3", "scripts/have_copy.py", *w)

    def test_hits_and_misses(self):
        self.assertEqual(self.have("wu", "1993").returncode, 0)
        self.assertEqual(self.have("Teravainen", "2016").returncode, 0)
        self.assertEqual(self.have("wu", "2004").returncode, 1)
        self.assertEqual(self.have().returncode, 2)


class Nightly(unittest.TestCase):
    def test_plan_and_report(self):
        with tempfile.TemporaryDirectory() as t:
            for p in ("A/x.lean", "B/y.lean", "B/old/z.lean", "top.lean"): write(t, p, "x")
            with mock.patch.object(ci_nightly, "LEAN", t), contextlib.redirect_stdout(io.StringIO()):
                m, groups = ci_nightly.plan(2)
                self.assertEqual(sorted(m), ["A", "B"]); self.assertEqual(len(m["B"]), 1)
                self.assertEqual(groups, [["A"], ["B"]])
                out = os.path.join(t, "out"); write(out, "g0.tsv", "A\tOK\t\n")
                self.assertEqual(ci_nightly.report(out, 2), 1)
                write(out, "g1.tsv", "B\tOK\t\n")
                self.assertEqual(ci_nightly.report(out, 2), 0)


class FinishRank(unittest.TestCase):
    def test_sorry_count_reaches_through_references(self):
        with tempfile.TemporaryDirectory() as t:
            write(t, "LeanLab/LeanLab/T/A.lean", "namespace T\ntheorem leaf (n : Nat) : n = n := by sorry\ntheorem top (n : Nat) : n = n := leaf n\n-- sorry\nend T\n")
            ix = finish_rank.Index(t)
            r = finish_rank.measure(ix, ix.find("T.top", "T"))
            self.assertEqual((r["total"], r["open"]), (1, 1))

    def test_blank_keeps_length(self):
        s = 'a -- b\n/- c /- d -/ -/ "e"\n'
        b = finish_rank.blank(s)
        self.assertEqual(len(b), len(s)); self.assertNotIn("c", b); self.assertNotIn("e", b)


class Claims(unittest.TestCase):
    def test_capital_split_unit_has_its_own_folder(self):
        real_open = builtins.open
        fake = lambda p, *a, **k: io.StringIO("token") if p == "fake-token" else real_open(p, *a, **k)
        with mock.patch.object(glob, "glob", return_value=["fake-token"]), mock.patch("builtins.open", fake), \
             mock.patch.object(sys, "argv", ["claim_unit.py"]), contextlib.redirect_stdout(io.StringIO()):
            g = runpy.run_path(os.path.join(ROOT, "claim_unit.py"))
        a = g["path"]("ChenDoubleSieve/SPLIT-proposition2_H"); b = g["path"]("ChenDoubleSieve/SPLIT-proposition2_h")
        self.assertNotEqual(a.lower(), b.lower())

    def test_no_tracked_paths_differ_only_by_case(self):
        names = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True).stdout.decode().split("\0")
        seen = collections.defaultdict(set)
        for p in names:
            parts = p.split("/")
            for i in range(1, len(parts) + 1):
                s = "/".join(parts[:i]); seen[s.lower()].add(s)
        self.assertEqual([sorted(v) for v in seen.values() if len(v) > 1], [])


class WindowsNames(unittest.TestCase):
    def test_reserved_and_invalid_names(self):
        for p in ("Tasks/W1/CON.md", "research/w1/con/x.tsv", "a/Nul", "a/com1.txt", "a/b./c", "a/b ", "a/b:c", "a\\b"):
            self.assertTrue(seal_check.WIN_BAD.search(p), p)
        for p in ("Tasks/W1/CONS.md", "Tasks/W1/CON-handover.txt", "research/w1/w10fix-CON-1/x", "a/.github", "a/console.lean"):
            self.assertFalse(seal_check.WIN_BAD.search(p), p)

if __name__ == "__main__":
    unittest.main()

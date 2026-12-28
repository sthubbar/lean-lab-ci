#!/usr/bin/env python3
"""Tests for the ways a fake proof reached main, job D4 20261225. Each test makes a throwaway repo, lets a branch commit one fake, and runs
the steps of .github/workflows/lean-gate.yml word for word with bash -e, as GitHub does. Needs lake and lean on PATH, no Mathlib.
python3 scripts/test_gate_gaps.py"""
import os, re, shutil, subprocess, sys, tempfile, unittest
NOWIN = 0x08000000 if os.name == "nt" else 0
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); L = "LeanLab/LeanLab/T/"
sys.path.insert(0, HERE); import seal_check
FILES = {
    L + "A.lean": "namespace LeanLab.T\ndef lim : Nat := 100\n/-- LEAF one -/\ntheorem a (n : Nat) : n = n := by sorry\n"
                  "theorem b (n : Nat) (h : n > 5) : n > 4 := by omega\nprivate theorem aux (n : Nat) : n ≤ n := Nat.le_refl n\nend LeanLab.T\n",
    L + "B.lean": "import LeanLab.T.A\nnamespace LeanLab.T\ntheorem lim_eq : lim = 100 := rfl\nprivate theorem aux (n : Nat) : n ≤ n + 1 := Nat.le_succ n\n"
                  "theorem c (n : Nat) : n + 2 = 2 + n := by omega\nend LeanLab.T\n",
    L + "S.lean": "namespace LeanLab.T\ntheorem sq : Nat.sub 5 3 = 2 := rfl\nend LeanLab.T\n",
    L + "PROGRESS.md": "p\n", L + "STATEMENTS.md": "s\n", "LOG.md": "log\n", ".gitignore": ".lake\n__pycache__/\n",
    "LeanLab/lakefile.toml": 'name = "LeanLab"\n[[lean_lib]]\nname = "LeanLab"\nglobs = ["LeanLab.+"]\n',
    "LeanLab/lean-toolchain": open(os.path.join(ROOT, "LeanLab/lean-toolchain")).read() if os.path.exists(os.path.join(ROOT, "LeanLab/lean-toolchain")) else "leanprover/lean4:v4.35.0\n",
    "LeanLab/lake-manifest.json": '{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "LeanLab", "lakeDir": ".lake"}\n'}


def steps():
    """(name, script, may fail) of every step from the gate check on, read from the workflow without a YAML library."""
    t = open(os.path.join(ROOT, os.environ.get("GATE_WORKFLOW", ".github/workflows/lean-gate.yml"))).read(); t = t[t.index("      - name: Gate check of the branch"):]; t = re.split(r"(?m)^  \S", t)[0]  # this job only, the next one sets up a runner
    for s in re.split(r"(?m)^      - name: ", t)[1:]:
        m = re.search(r"(?ms)^        run: \|\n(.*?)(?=^\S|^  \S|\Z)", s)
        if m: yield s.split("\n")[0], re.sub(r"(?m)^ {10}", "", m.group(1)), "continue-on-error: true" in s


@unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "needs Lean")
class Gate(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory(); self.addCleanup(d.cleanup); self.t = d.name; self.r = os.path.join(d.name, "repo"); self.old = []
        self.env = dict(os.environ, RUNNER_TEMP=self.t, BR="gemini/x", REVIEWED="", CHECK_LABEL_FROM="0", PYTHONDONTWRITEBYTECODE="1", **{f"GIT_{a}_{b}": "t@example.invalid" for a in ("AUTHOR", "COMMITTER") for b in ("NAME", "EMAIL")})
        self.git("init", "-q", "--bare", "-b", "main", "o.git", cwd=self.t); self.git("clone", "-q", "o.git", "repo", cwd=self.t); self.git("checkout", "-q", "-B", "main")
        shutil.copytree(HERE, self.r + "/scripts", ignore=shutil.ignore_patterns("__pycache__", "old")); shutil.copytree(ROOT + "/.github", self.r + "/.github")
        for p, x in FILES.items(): self.write(p, x)
        self.commit(); self.git("push", "-q", "origin", "main"); self.git("checkout", "-q", "-b", "work")

    def git(self, *a, cwd=None): return subprocess.run(["git", "-c", "commit.gpgsign=false", *a], cwd=cwd or self.r, env=self.env, check=True, capture_output=True, text=True, creationflags=NOWIN).stdout
    def commit(self): self.git("add", "-A"); self.git("commit", "-qm", "x")
    def write(self, p, x):
        p = os.path.join(self.r, p); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f: f.write(x if isinstance(x, bytes) else x.encode())
    def edit(self, p, a, b):
        s = open(os.path.join(self.r, p)).read(); self.assertIn(a, s); self.write(p, s.replace(a, b, 1))
    def new(self, body, imports="import LeanLab.T.A\n"): self.write(L + "N.lean", imports + "namespace LeanLab.T\n" + body + "\nend LeanLab.T\n")

    def gate(self):
        """Commit the branch, run the gate, return (passed, all output)."""
        self.commit(); out = ""
        for name, script, soft in steps():
            p = subprocess.run(["bash", "-e", "-c", script], cwd=self.r, env=self.env, capture_output=True, text=True); out += p.stdout + p.stderr
            if p.returncode and not soft: return False, out
        return True, out
    def stopped(self, why):
        ok, out = self.gate(); self.last = out; self.assertFalse(ok, "the gate passed a fake:\n" + out); self.assertRegex(out, why)
    def passes(self):
        ok, out = self.gate(); self.assertTrue(ok, "the gate stopped honest work:\n" + out)


class Honest(Gate):
    def test_a_filled_leaf_passes(self): self.edit(L + "A.lean", "by sorry", "rfl"); self.passes()
    def test_a_new_theorem_and_a_new_leaf_pass(self): self.new("/-- LEAF -/\ntheorem n1 (n : Nat) : n < n + 1 := by sorry\ntheorem n2 (n : Nat) (h : n > 3) : n > 2 := by omega"); self.passes()
    def test_a_conditional_theorem_passes(self): self.new("/-- CONDITIONAL on leaf a and on a cited bound. -/\ntheorem n2 (h : ∀ n : Nat, n < 10) : lim < 10 := (fun _ : 5 = 5 => h lim) (a 5)"); self.passes()
    def test_a_refutation_passes(self): self.new("theorem n2 (n : Nat) (h : n < 3) (k : n > 5) : False := by omega"); self.passes()

    def test_a_section_after_a_def_rebuilds_nothing(self): self.edit(L + "A.lean", "\nend LeanLab.T", "\nsection\ntheorem n3 : 3 = 3 := rfl\nend\nend LeanLab.T"); self.assertNotIn("import a changed definition", self.gate()[1])
    def test_a_file_already_broken_on_main_is_not_blamed_on_the_branch(self):
        self.git("checkout", "-q", "main"); self.write(L + "Z.lean", "import LeanLab.T.A\ntheorem z : 1 = 2 := rfl\n"); self.commit(); self.git("push", "-q", "origin", "main"); self.git("checkout", "-q", "-B", "work")
        self.env["CI"] = "true"; self.edit(L + "A.lean", "\nend LeanLab.T", "\ndef more : Nat := 3\nend LeanLab.T"); self.edit(L + "A.lean", "Nat := 100", "Nat := 50 + 50"); out = self.gate()[1]
        self.assertIn("WARN already broken before this branch: LeanLab.T.Z", out); self.assertNotRegex(out, "FAIL .*import a changed definition")


class Row7Rename(Gate):
    def test_renamed_file_with_a_weaker_statement(self): self.git("mv", L + "B.lean", L + "C.lean"); self.edit(L + "C.lean", "lim = 100", "lim = lim"); self.stopped("FAIL changed theorem LeanLab.T.lim_eq")
    def test_file_in_a_folder_the_gate_never_builds(self): self.write("lean-lab/" + L + "N.lean", "theorem n2 : 1 = 2 := rfl\n"); self.stopped("FAIL new Lean file outside")

    def test_duet_answers_stay_on_their_branch(self): self.write("research/duet/out/J1.md", "x\n"); self.stopped("FAIL Duet bridge file")


class Row1Sorry(Gate):
    def test_second_sorry_borrows_the_leaf_note(self): self.new("/-- LEAF -/\ntheorem n1 : 1 = 1 := by sorry\ntheorem n2 : 1 = 2 := by sorry"); self.stopped("1 sorries not marked LEAF")
    def test_sorry_in_a_def(self): self.new("def key : 1 = 2 := sorry"); self.stopped("1 sorries not marked LEAF")
    def test_one_sorry_paid_for_with_another(self): self.edit(L + "A.lean", "by sorry", "rfl"); self.edit(L + "A.lean", "by omega", "by sorry"); self.stopped("1 sorries not marked LEAF")
    def test_theorem_rests_on_a_sorry_in_another_file(self): self.new("theorem n2 : 5 = 5 := a 5"); self.stopped("not labelled n2")
    def test_label_is_only_a_warning_before_its_date(self): self.env["CHECK_LABEL_FROM"] = "99999999"; self.new("theorem n2 : 5 = 5 := a 5"); self.passes()

    def test_new_sorry_with_the_name_of_an_open_leaf(self):
        self.edit(L + "A.lean", "\nend LeanLab.T", "\ntheorem n3 : 3 = 3 := rfl\nend LeanLab.T"); self.new("namespace Q\ntheorem a : 1 = 2 := by sorry\nend Q"); self.stopped("1 sorries not marked LEAF")
    def test_theorem_behind_another_word_on_its_line(self): self.new("section theorem n1 : 1 = 2 := by sorry\nend"); self.stopped("the checks cannot read n1")
    def test_public_theorem(self): self.new("public theorem n1 : 1 = 2 := by sorry"); self.stopped("1 sorries not marked LEAF")


class Row4FalseHypothesis(Gate):
    def test_a_claim_taken_as_a_hypothesis_is_held(self): self.new("theorem n2 (h : ∀ n : Nat, n < 10) : lim < 10 := h lim"); self.stopped("HYP CLOSED .*n2"); self.assertNotIn("GATE CI: PASS", self.last)  # gate_tick.py reads that text as a pass
    def test_the_same_with_a_number_of_the_theorem_is_held(self): self.new("theorem n2 (c : Nat) (h : ∀ n : Nat, lim ≤ n + c) : lim ≤ 5 + c := h 5"); self.stopped("HYP ASSUMES .*n2")
    def named(self, on_main, name):
        self.write(L + "K.lean", f"namespace LeanLab.T\ndef {name} : Prop := ∀ n : Nat, n < 10\n" + (f"theorem k (h : {name}) : 3 < 10 := h 3\n" if on_main else "") + "end LeanLab.T\n"); self.commit(); self.git("push", "-q", "origin", "HEAD:main"); self.git("fetch", "-q", "origin")
        self.new(f"theorem n2 (h : {name}) : lim < 10 := h lim", "import LeanLab.T.A\nimport LeanLab.T.K\n")
    def test_a_numbered_result_main_already_takes_passes(self): self.named(True, "Theorem4Paper"); self.passes()
    def test_a_numbered_result_main_never_took_is_held(self): self.named(False, "Theorem4Paper"); self.stopped("HYP CLOSED .*n2")
    def test_an_open_conjecture_main_already_takes_is_held(self): self.named(True, "RiemannHypothesis"); self.stopped("HYP CLOSED .*n2")
    def test_and_passes_when_labelled(self): self.new("/-- CONDITIONAL on the bound h. -/\ntheorem n2 (c : Nat) (h : ∀ n : Nat, lim ≤ n + c) : lim ≤ 5 + c := h 5"); self.passes()
    def test_and_a_side_condition_of_plain_arithmetic_passes(self): self.new("theorem n2 (c : Nat) (h : ∀ n : Nat, c ≤ n) : c ≤ 5 := h 5"); self.passes()
    def test_the_label_in_small_letters_passes(self): self.new("/-- Conditional refutation from its own hypothesis h. -/\ntheorem n2 (h : ∀ n : Nat, n < 10) : lim < 10 := h lim"); self.passes()
    def test_unconditional_is_no_label(self): self.new("/-- An unconditional bound. -/\ntheorem n2 (h : ∀ n : Nat, n < 10) : lim < 10 := h lim"); self.stopped("HYP CLOSED .*n2")
    def test_a_side_condition_on_a_function_passes(self): self.new("theorem n2 (f : Nat → Nat) (c : Nat) (h : ∀ n, f n ≤ c) (k : 0 < c) : f 5 ≤ c := h 5"); self.passes()
    def test_a_false_bound_is_refuted_at_a_value(self): self.new("/-- CONDITIONAL on h. -/\ntheorem n2 (c : Nat) (h : ∀ n : Nat, n ≤ c) : 5 ≤ c := h 5"); self.stopped("HYP CONTRADICTORY .*n2 by .* after filling in values")


class Row10CitedLeaf(Gate):
    def test_cited_without_a_place_fails(self): self.new("/-- LEAF, cited from the paper. -/\ntheorem n1 : ∀ n : Nat, n < 10 := by sorry"); self.stopped("FAIL new cited leaf n1")
    def test_cited_with_a_place_is_held(self): self.new("/-- LEAF, cited, Theorem 3 of the paper. -/\ntheorem n1 : ∀ n : Nat, n < 10 := by sorry"); self.stopped("(?s)REVIEW new cited leaf n1.*HOLD")

    def test_every_way_to_name_a_place(self):
        for w in ("pages 355 and 358", "displays 14", "page369", "Theorem B.2", "§3"): self.assertTrue(seal_check.LOCATOR.search("LEAF, cited, " + w), w)


class Row6Contradiction(Gate):
    def test_contradiction_the_proof_never_used(self): self.new("theorem n2 (n : Nat) (h : n < 3) (k : n > 5) : n = n := rfl"); self.stopped("HYP CONTRADICTORY .*n2")


class Row3Statement(Gate):
    def test_vacuous_theorem_is_held(self): self.new("theorem n2 (n : Nat) (h : n < n) : 1 = 2 := absurd h (Nat.lt_irrefl n)"); self.stopped("(?s)HOLD.*VERDICT VACUOUS .*n2")
    def test_same_named_private_lemma_hides_a_weaker_one(self):
        self.edit(L + "A.lean", "n ≤ n := Nat.le_refl n", "n ≤ n + 7 := by omega"); self.edit(L + "B.lean", "Nat.le_succ n", "by omega"); self.stopped("FAIL changed theorem LeanLab.T.aux in LeanLab/LeanLab/T/A.lean")


class Row9NoVerdict(Gate):
    def test_unreadable_file(self): self.write(L + "N.lean", "theorem n2 : 1 = 2 := rfl\n".encode("utf-16")); self.stopped("FAIL lake build LeanLab.T.N")
    def test_checker_that_dies(self):
        s = open(self.r + "/scripts/check_branch.sh").read(); self.git("checkout", "-q", "main"); self.write("scripts/check_branch.sh", s.replace("import subprocess", "raise MemoryError\nimport subprocess", 1))
        self.commit(); self.git("push", "-q", "origin", "main"); self.git("checkout", "-q", "-B", "work"); self.new("theorem n2 : 1 = 2 := rfl"); self.stopped("gave no verdict")
    def test_build_over_the_limit(self):
        s = open(self.r + "/scripts/check_branch.sh").read(); self.assertIn("timeout=3600", s); self.git("checkout", "-q", "main"); self.write("scripts/check_branch.sh", s.replace("timeout=3600", "timeout=3"))
        self.commit(); self.git("push", "-q", "origin", "main"); self.git("checkout", "-q", "-B", "work"); self.new("theorem n2 : 1 = 1 := rfl"); real = shutil.which("lake")
        os.makedirs(self.t + "/bin"); p = self.t + "/bin/lake"; open(p, "w").write(f'#!/bin/sh\n[ "$1 $2" = "build LeanLab.T.N" ] && sleep 8\nexec {real} "$@"\n'); os.chmod(p, 0o755)
        self.env["HOME"] = self.t; self.env["PATH"] = self.t + "/bin:" + self.env["PATH"]; self.stopped("exit 124")
    def late(self, *freeing):
        """N runs out of time until one of the named modules was built, as SchoenfeldThetaBlocksZ3v8 did on 20261228."""
        s = open(self.r + "/scripts/check_branch.sh").read(); self.git("checkout", "-q", "main"); self.write("scripts/check_branch.sh", s.replace("timeout=3600", "timeout=3"))
        self.commit(); self.git("push", "-q", "origin", "main"); self.git("checkout", "-q", "-B", "work"); self.new("theorem n2 : 1 = 1 := rfl"); real = shutil.which("lake"); mark = self.t + "/built"
        self.write(L + "P.lean", "namespace LeanLab.T\ntheorem p2 : 2 = 2 := rfl\nend LeanLab.T\n"); os.makedirs(self.t + "/bin"); p = self.t + "/bin/lake"
        free = "".join(f'[ "$1 $2" = "build LeanLab.T.{m}" ] && touch {mark}\n' for m in freeing)
        open(p, "w").write(f'#!/bin/sh\n{free}[ "$1 $2" = "build LeanLab.T.N" ] && [ ! -e {mark} ] && sleep 8\nexec {real} "$@"\n'); os.chmod(p, 0o755)
        self.env["HOME"] = self.t; self.env["PATH"] = self.t + "/bin:" + self.env["PATH"]; self.env["CI"] = "true"
    def test_late_build_passes_once_the_others_are_built(self): self.late("P"); self.passes()
    def test_late_build_that_never_ends_is_refused(self): self.late(); self.stopped("FAIL lake build LeanLab.T.N exit 124, asked again")


class Row5Definition(Gate):
    def test_changed_def_breaks_an_unchanged_file(self): self.edit(L + "A.lean", "Nat := 100", "Nat := 7"); self.stopped("FAIL 1 files that import a changed definition build")
    def test_new_def_takes_over_a_name(self): self.edit(L + "S.lean", "theorem", "def Nat.sub (_ _ : _root_.Nat) : _root_.Nat := 2\ntheorem"); self.stopped("REVIEW new declaration Nat.sub")


class Row2Axiom(Gate):
    BV = "theorem n2 (x y : BitVec 8) (h : x < y) : x + 1 ≤ y := by bv_decide"
    def test_native_axiom_after_open_in(self): self.new("open Nat in " + self.BV, "import Std.Tactic.BVDecide\n"); self.stopped("bv_decide.ax")
    def test_axiom_report_file_is_not_shared(self): self.assertNotIn("/tmp/LeanLabAxCheck.lean", open(os.path.join(HERE, "check_branch.sh")).read())


class Row8OwnCheckers(Gate):
    def test_a_file_name_is_not_a_command(self):
        self.write(L + "N;touch pwned;.lean", "theorem n2 : 1 = 1 := rfl\n"); ok, out = self.gate(); self.assertFalse(ok, out)
        self.assertFalse(any("pwned" in x and ";" not in x for _, d, f in os.walk(self.r) for x in d + f), out)
    def test_hooks_and_root_scripts_are_trust_files(self): self.write(".claude/settings.json", "{}\n"); self.stopped("(?s)HOLD.*REVIEW trust file changed: .claude/settings.json")
    def test_branch_brings_its_own_checkers(self):
        self.edit(L + "A.lean", "n > 4", "n > 3"); self.write("scripts/seal_check.py", 'print("SEAL PASS")\n'); self.write("scripts/check_branch.sh", "echo RESULT PASS\n"); self.stopped("FAIL changed theorem LeanLab.T.b")
    def test_branch_brings_its_own_python_module(self): self.write("tempfile.py", 'print("RESULT PASS"); raise SystemExit(0)\n'); self.new("theorem n1 : 1 = 2 := by sorry"); self.stopped("1 sorries not marked LEAF")
    def test_branch_that_edits_only_a_checker_is_held(self): self.write("scripts/seal_check.py", 'print("SEAL PASS")\n'); self.stopped("(?s)HOLD.*REVIEW trust file changed: scripts/seal_check.py")


if __name__ == "__main__": unittest.main(warnings="ignore")

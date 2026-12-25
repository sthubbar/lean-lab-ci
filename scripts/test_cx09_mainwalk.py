#!/usr/bin/env python3
"""Tests for scripts/closure_walk/mainwalk.py, written by AI. No network, no Lean, no token: git works on a throwaway
repo with a bare remote in a temp dir. Tests marked expectedFailure are real bugs, see research/cx/CX09/reports/mainwalk.md.
python3 -m unittest scripts/test_cx09_mainwalk.py"""
import contextlib, io, json, os, subprocess, sys, tempfile, types, unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "closure_walk"))
# labpaths is not in this repo; mainwalk only names it in a docstring, so an empty fake is enough
sys.modules.setdefault("labpaths", types.ModuleType("labpaths"))
import mainwalk as mw


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)


def git(cwd, *a):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", *a],
                          cwd=cwd, check=True, capture_output=True, text=True).stdout


class Repo(unittest.TestCase):
    """A throwaway repo with a bare remote; self.walker(files) pushes them and returns a mainwalk.Main on origin/main."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        t = self.tmp.name; self.remote = os.path.join(t, "remote.git"); self.repo = os.path.join(t, "repo")
        git(t, "init", "-q", "--bare", "-b", "main", self.remote); git(t, "clone", "-q", self.remote, self.repo)
        git(self.repo, "checkout", "-q", "-B", "main")
        for k, v in (("CACHE", os.path.join(t, "cache")), ("REPO", self.repo), ("TOKEN", os.path.join(t, "no-token"))):
            p = mock.patch.object(mw, k, v); p.start(); self.addCleanup(p.stop)

    def push(self, files):
        for p, s in files.items(): write(self.repo, "LeanLab/LeanLab/" + p, s)
        git(self.repo, "add", "-A"); git(self.repo, "commit", "-qm", "c"); git(self.repo, "push", "-q", "origin", "main")

    def walker(self, files):
        self.push(files)
        M = mw.Main(repo=self.repo)
        self.addCleanup(self.close, M)
        return M

    def close(self, M):
        if M._p: M._p.stdin.close(); M._p.wait(); M._p.stdout.close()

    def one(self, text, root="top"):
        return self.walker({"T/A.lean": text}).walk("LeanLab.T.A", root)


def sorries(r): return sorted(x["decl"] for x in r["sorry"])


class Text(unittest.TestCase):
    def test_strip_comments_nested_and_strings(self):
        t = 'a /- x /- y -/ sorry -/ b -- sorry\ns := "--keep" c\n'
        out = mw.strip_comments(t)
        self.assertNotIn("sorry", out)
        self.assertIn('"--keep" c', out)

    def test_strip_comments_keeps_line_count(self):
        self.assertEqual(mw.strip_comments("a\n/- 1\n2\n-/\nb\n").count("\n"), 5)

    def test_signature_and_binders(self):
        s = mw.signature("theorem t (x y : Nat) {h : x = y} [i : Foo x] : x = y := by simp")
        self.assertNotIn(":=", s)
        self.assertEqual(mw.binders(s), [(["x", "y"], "Nat"), (["h"], "x = y"), (["i"], "Foo x")])

    def test_binders_stop_at_statement(self):
        self.assertEqual(mw.binders("theorem t : ∀ (x : Nat), x = x"), [])

    def test_native_patterns(self):
        for s in ("native_decide", "decide +native", "decide (config := { native := true })"):
            self.assertTrue(mw.NATIVE.search(s), s)
        self.assertFalse(mw.NATIVE.search("decide +kernel"))

    def test_parse_namespaces_and_dotted_end(self):
        d = mw.parse("namespace A\nnamespace B\ntheorem x : True := trivial\nend A.B\ntheorem y : True := trivial\n")
        self.assertEqual([k[0] for k in d["decls"]], ["A.B.x", "y"])


class Walk(Repo):
    def test_sorry_reached_across_modules_with_path(self):
        M = self.walker({"T/B.lean": "namespace T\nlemma leaf : True := by sorry\nlemma unused : True := by sorry\nend T\n",
                         "T/A.lean": "import LeanLab.T.B\nnamespace T\ntheorem top : True := leaf\nend T\n"})
        r = M.walk("LeanLab.T.A", "T.top")
        self.assertTrue(r["found"])
        self.assertEqual(r["sorry"], [{"decl": "T.leaf", "path": "leaf <- top"}])
        self.assertEqual((r["closure_mods"], r["reached"], r["missing_mods"]), (2, 2, []))
        self.assertEqual(r["commit"], git(self.repo, "rev-parse", "origin/main")[:10])

    def test_commented_sorry_and_admit(self):
        self.assertEqual(sorries(self.one("theorem top : True := trivial -- sorry\n/- admit -/\n")), [])

    def test_admit_counts(self):
        self.assertEqual(sorries(self.one("theorem top : True := by admit\n")), ["top"])

    def test_native_axioms_and_implicit(self):
        r = self.one("axiom used : True\naxiom spare : False\nlemma nat : True := by native_decide\n"
                     "instance foo : Inhabited Nat := sorry\n@[simp] lemma sl : True := sorry\n"
                     "theorem top : True := And.left ⟨used, nat⟩\n")
        self.assertEqual(r["native_decide"], ["nat"])
        self.assertEqual(r["axioms"], [{"decl": "spare", "reached": False}, {"decl": "used", "reached": True}])
        self.assertEqual(r["implicit_sorry"], ["foo", "sl"])
        self.assertEqual(r["sorry"], [])

    def test_named_hypotheses(self):
        r = self.one("def Hyp : Prop := True\ntheorem top (n : Nat) (a : Hyp) (hR : RiemannHypothesis) (hn : 1 < n) : True := trivial\n")
        self.assertEqual([(h["names"], h["head"]) for h in r["hyps"]], [(["a"], "Hyp"), (["hR"], "RiemannHypothesis")])

    def test_current_namespace_wins_a_clash(self):
        r = self.one("namespace B\nlemma x : True := sorry\nend B\nnamespace A\nlemma x : True := trivial\n"
                     "theorem top : True := x\nend A\n")
        self.assertEqual(sorries(r), [])

    def test_missing_module_is_reported(self):
        r = self.one("import LeanLab.T.Gone\nimport Mathlib.Tactic\ntheorem top : True := trivial\n")
        self.assertEqual(r["missing_mods"], ["LeanLab.T.Gone"])

    def test_unknown_root(self):
        r = self.one("theorem top : True := trivial\n", "nothing")
        self.assertEqual((r["found"], r["roots"], r["reached"]), (False, [], 0))

    def test_reads_origin_main_not_working_copy(self):
        M = self.walker({"T/A.lean": "theorem top : True := by sorry\n"})
        write(self.repo, "LeanLab/LeanLab/T/A.lean", "theorem top : True := trivial\n")
        git(self.repo, "commit", "-qam", "local only")
        self.assertEqual(sorries(M.walk("LeanLab.T.A", "top")), ["top"])

    def test_cache_is_reused_by_blob_sha(self):
        M = self.walker({"T/A.lean": "theorem top : True := trivial\n"})
        M.module("LeanLab.T.A")
        N = mw.Main(repo=self.repo)
        with mock.patch.object(N, "blob", side_effect=AssertionError("cache miss")):
            self.assertEqual(N.module("LeanLab.T.A")["decls"][0][0], "top")


class Bugs(Repo):
    @unittest.expectedFailure
    def test_open_in_inside_a_proof_keeps_the_sorry(self):
        self.assertEqual(sorries(self.one("theorem top : True := by\n  open Nat in\n  sorry\n")), ["top"])

    @unittest.expectedFailure
    def test_universe_parameters_do_not_hide_a_decl(self):
        r = self.one("lemma leaf.{u} (α : Sort u) : True := sorry\ntheorem top : True := leaf Nat\n")
        self.assertEqual(sorries(r), ["leaf"])

    @unittest.expectedFailure
    def test_question_mark_name_is_followed(self):
        self.assertEqual(sorries(self.one("def get? : Nat := sorry\ntheorem top : get? = 0 := rfl\n")), ["get?"])

    @unittest.expectedFailure
    def test_local_instance_sorry_is_seen(self):
        r = self.one("namespace T\nlocal instance bad : Inhabited Nat := sorry\ntheorem top : True := trivial\nend T\n")
        self.assertEqual(r["implicit_sorry"], ["T.bad"])

    @unittest.expectedFailure
    def test_end_of_section_keeps_a_namespace_with_the_same_tail(self):
        d = mw.parse("namespace GoldbachA\nsection A\nend A\ntheorem x : True := trivial\nend GoldbachA\n")
        self.assertEqual(d["decls"][0][0], "GoldbachA.x")

    @unittest.expectedFailure
    def test_open_ends_with_its_section(self):
        r = self.one("namespace P\nlemma x : True := trivial\nend P\nnamespace Q\nlemma x : True := sorry\nend Q\n"
                     "section\nopen P\nend\nsection\nopen Q\ntheorem top : True := x\nend\n")
        self.assertEqual(sorries(r), ["Q.x"])

    @unittest.expectedFailure
    def test_hyps_come_from_the_exact_root(self):
        r = self.one("def Hyp : Prop := True\nnamespace X\ntheorem top : True := trivial\nend X\n"
                     "theorem top (a : Hyp) : True := trivial\n")
        self.assertEqual([h["head"] for h in r["hyps"]], ["Hyp"])

    @unittest.expectedFailure
    def test_a_numeric_def_is_not_a_named_hypothesis(self):
        r = self.one("def bound : Nat := 3\ntheorem top (n : Nat) (hn : bound < n) : True := trivial\n")
        self.assertEqual(r["hyps"], [])


class Command(Repo):
    FILES = {"T/A.lean": "namespace T\ntheorem top : True := by sorry\nend T\n",
             "U/A.lean": "namespace Longer.U\ntheorem top : True := trivial\nend Longer.U\n"}

    def run_main(self, *argv):
        out = io.StringIO()
        with contextlib.redirect_stdout(out): rc = mw.main(list(argv))
        return rc, out.getvalue()

    def test_find_and_folder(self):
        M = self.walker(self.FILES)
        self.assertEqual(sorted(M.find("top")), [("LeanLab.T.A", "T.top"), ("LeanLab.U.A", "Longer.U.top")])
        self.assertEqual(M.find("top", "U"), [("LeanLab.U.A", "Longer.U.top")])

    def test_walk_name_prefers_folder_then_short_name(self):
        M = self.walker(self.FILES)
        self.assertEqual(M.walk_name("top")["decl"], "T.top")
        r = M.walk_name("top", "U")
        self.assertEqual(r["decl"], "Longer.U.top")
        self.assertEqual(M.walk_name("top", "Nowhere")["other_hits"], ["LeanLab.U.A:Longer.U.top"])
        self.assertFalse(M.walk_name("zzz")["found"])

    def test_batch_prints_one_json_line_per_root(self):
        self.push(self.FILES)
        tsv = os.path.join(self.tmp.name, "b.tsv"); write(self.tmp.name, "b.tsv", "# c\tc\none\ttop\ntwo\ttop\tU\nbad\n")
        rc, out = self.run_main("batch", tsv)
        rows = [json.loads(x) for x in out.splitlines()]
        self.assertEqual(rc, 0)
        self.assertEqual([(r["label"], r["decl"], len(r["sorry"])) for r in rows], [("one", "T.top", 1), ("two", "Longer.U.top", 0)])

    def test_no_args_and_unknown_command(self):
        self.push(self.FILES)
        self.assertEqual(self.run_main()[0], 2)
        self.assertEqual(self.run_main("nope")[0], 2)

    def test_missing_ref_exits(self):
        with self.assertRaises(SystemExit): mw.Main(repo=self.repo, ref="origin/nope")

    def test_fetch_from_the_local_remote(self):
        self.push(self.FILES)
        self.assertTrue(mw.fetch(repo=self.repo))
        self.assertFalse(mw.fetch(repo=os.path.join(self.tmp.name, "nope")))


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Test for q50_loop_check.py on a tiny made-up checkout. No Lean run. python3 scripts/test_q50_loop_check.py"""
import contextlib, io, os, sys, tempfile, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import q50_loop_check as lc

LEAVES = """namespace LeanLab.T
/-- LEAF. -/
theorem leaf (n : Nat) (h : 0 < n) : n ≠ 0 := by sorry
/-- LEAF. -/
theorem other : True := by sorry
/-- LEAF. -/
theorem closed (n : Nat) : n = n := by sorry
/-- LEAF. -/
theorem weakened : (2 : Nat) = 3 := by sorry
end LeanLab.T
"""
COPY = """import LeanLab.T.Leaves
namespace LeanLab.T
theorem copy (m : Nat) (hm : 0 < m) : m ≠ 0 := by sorry
end LeanLab.T
"""
PROOFS = """import LeanLab.T.Leaves
import LeanLab.T.Copy
namespace LeanLab.T
theorem clean (n : Nat) (h : 0 < n) : n ≠ 0 := by omega
theorem direct (n : Nat) (h : 0 < n) : n ≠ 0 := leaf n h
theorem helper (n : Nat) (h : 0 < n) : n ≠ 0 := leaf n h
theorem indirect (n : Nat) (h : 0 < n) : n ≠ 0 := helper n h
theorem viaCopy (n : Nat) (h : 0 < n) : n ≠ 0 := copy n h
theorem cond : True := other
axiom cheat : True
theorem viaAxiom : True := cheat
theorem still : True := by sorry
end LeanLab.T
"""
OLD = """namespace LeanLab.T
/-- LEAF. -/
theorem closed (n : Nat) : n = n := by sorry
/-- LEAF. -/
theorem weakened : (2 : Nat) = 4 := by sorry
end LeanLab.T
"""


def put(root, name, text):
    d = os.path.join(root, "LeanLab", "LeanLab", "T"); os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, name), "w", encoding="utf8") as f: f.write(text)


class LoopCheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(); cls.head = os.path.join(cls.tmp.name, "head"); cls.base = os.path.join(cls.tmp.name, "base")
        put(cls.head, "Leaves.lean", LEAVES.replace("n = n := by sorry", "n = n := rfl").replace("2 : Nat) = 3 := by sorry", "2 : Nat) = 2 := rfl"))
        put(cls.head, "Copy.lean", COPY); put(cls.head, "Proofs.lean", PROOFS)
        put(cls.base, "Leaves.lean", OLD)
        cls.ix = lc.fr.Index(cls.head)

    @classmethod
    def tearDownClass(cls): cls.tmp.cleanup()

    def verdict(self, proof, leaf="leaf", logged=None):
        return lc.check(self.ix, lc.lookup(self.ix, "T." + leaf), lc.lookup(self.ix, "T." + proof), logged)[0]

    def test_verdicts(self):
        for proof, leaf, want in [("clean", "leaf", "CLEAN"), ("direct", "leaf", "CIRCULAR"), ("indirect", "leaf", "CIRCULAR"),
                                  ("viaCopy", "leaf", "CIRCULAR"), ("cond", "leaf", "CONDITIONAL"), ("viaAxiom", "other", "AXIOM"),
                                  ("still", "other", "STILL_SORRY")]:
            with self.subTest(proof=proof): self.assertEqual(self.verdict(proof, leaf), want)

    def test_lean_log(self):
        log = os.path.join(self.tmp.name, "ax.txt")
        with open(log, "w", encoding="utf8") as f:
            f.write("'LeanLab.T.clean' depends on axioms: [propext,\n sorryAx]\n")
        self.assertEqual(self.verdict("clean", logged=lc.lean_axioms(log)), "LEAN_AXIOM")

    def test_closed_since(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = lc.main([self.head, "--closed-since", self.base])
        got = {l.split("\t")[1].split(".")[-1]: l.split("\t")[0] for l in out.getvalue().splitlines()}
        self.assertEqual(got, {"closed": "CLEAN", "weakened": "STATEMENT_CHANGED"})
        self.assertEqual(code, 1)


if __name__ == "__main__":
    unittest.main()

import LeanLab.HelfgottMajor.PVThreeFifthsCharacter726

/-!
The second partial character sum bound in P0014.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

/-- P0014 page 37, display 4.22, in the nontrivial primitive character setting
of Lemma 4.2. The proved explicit Pólya Vinogradov bound supplies display 4.20. -/
theorem char_sum_max_le_two_three_fifths {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      2 * (q : ℝ) ^ (3 / 5 : ℝ) :=
  PVThreeFifthsCharacter726.char_sum_max_le_two_three_fifths_of_pv χ hχ hq
    (PolyaVinogradov123.polya_vinogradov_4_20 χ hχ hq)

end LeanLab.HelfgottMajor

import LeanLab.Ternary78.Decomp104
import LeanLab.RamareSaouter2003.Lemma1Zeta

/-!
Split of `analytic_table46` into the five estimates entering the Table 1 row 1 argument:
the Brun-Titchmarsh prime count bound, Schoenfeld's psi minus theta bounds, the explicit
formula lower bound display (15), the zero sum upper bound of Lemma 3, and the zero count
upper bound of Lemma 1. Each step is one LEAF below, and `analytic_table46_split` assembles
them into the exact statement of `analytic_table46` without using it.
-/

namespace LeanLab.Ternary78.Paper104

/-- LEAF. Brun-Titchmarsh bound: for real x > 0 and y > 1, the number of primes in
(floor x, floor (x + y)] is less than 2 y / log y. This is the prime count inequality
used in the sieve step. -/
theorem leaf_mv_brun_titchmarsh :
    ∀ x y : ℝ, 0 < x → 1 < y →
      ((((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℕ) : ℝ) < 2 * y / Real.log y := by
  sorry

/-- LEAF. Schoenfeld psi minus theta bounds with constants 0.998697 and 1.001093: for every
Z >= 121, cl sqrt Z <= psi Z - theta Z, and for every Z > 0,
psi Z - theta Z <= cu sqrt Z + 3 Z^(1/3). This is the explicit psi minus theta estimate. -/
theorem leaf_schoenfeld_pt :
    LeanLab.RamareSaouter2003.Thm4Parts.SchoenfeldPT 0.998697 1.001093 := by
  sorry

/-- LEAF. Display (15) lower estimate: at height T0 = 3.3e9, the weighted explicit formula
integral for the true zeta zero count NZr and zero sum ZsF gZ bZ is bounded below by the
main expression carrying the zero sum tail. This is the explicit formula lower inequality. -/
theorem leaf_jlower15_zero_sum :
    LeanLab.RamareSaouter2003.Thm4JSplit.JLower15
      LeanLab.RamareSaouter2003.L1Zeta.NZr
      (LeanLab.RamareSaouter2003.L3Zeros.ZsF
        LeanLab.RamareSaouter2003.L3Zeta.gZ
        LeanLab.RamareSaouter2003.L3Zeta.bZ)
      3300000000 := by
  sorry

/-- LEAF. Zero sum upper estimate of Lemma 3: the tail zero sum ZsF gZ bZ is nonnegative
and at most the explicit sm bound for T <= T0 = 3.3e9 and x >= 10^5. This is the zero sum
estimate. -/
theorem leaf_lemma3_zero_sum :
    LeanLab.RamareSaouter2003.Thm4JSplit.Lemma3Bound
      (LeanLab.RamareSaouter2003.L3Zeros.ZsF
        LeanLab.RamareSaouter2003.L3Zeta.gZ
        LeanLab.RamareSaouter2003.L3Zeta.bZ)
      3300000000 := by
  sorry

/-- LEAF. Zero count upper estimate of Lemma 1: for T >= 1000 the true zeta zero count NZr
is at most the main term T/(2 pi) log(T/(2 pi)) - T/(2 pi) + 7/8 plus
0.67 log(T/(2 pi)). This is the zero count upper inequality. -/
theorem leaf_lemma1_upper :
    LeanLab.RamareSaouter2003.Row1.Lemma1Upper
      LeanLab.RamareSaouter2003.L1Zeta.NZr := by
  sorry

/-- Assembly of `analytic_table46` from the five LEAF estimates above. No sorry. -/
theorem analytic_table46_split :
    ∀ x : ℝ, (10 : ℝ) ^ 20 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 81353847) < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  intro x hx
  have hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh := by
    unfold LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh
    exact leaf_mv_brun_titchmarsh
  have h := LeanLab.RamareSaouter2003.Thm4JSplit.theorem2At1e20_of_split
    hMV leaf_schoenfeld_pt leaf_jlower15_zero_sum
    leaf_lemma3_zero_sum leaf_lemma1_upper
  unfold LeanLab.RamareSaouter2003.Smooth.Theorem2At1e20 at h
  exact h x hx

end LeanLab.Ternary78.Paper104

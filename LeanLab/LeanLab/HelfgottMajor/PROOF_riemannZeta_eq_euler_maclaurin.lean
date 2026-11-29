import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-!
# Proof of the first order Euler Maclaurin formula for `ζ`, burst 20261129 S3

The split file `SPLIT_norm_LFunctionTrivChar_one_ge_near_one`, namespace
`LeanLab.HelfgottMajor.SplitPrincipalLowerEM`, carries the LEAF `riemannZeta_eq_euler_maclaurin`,
Titchmarsh, The Theory of the Riemann Zeta Function, section 2.1, the derivation of display
2.1.5 with lower limit `N` in place of `1`: for `N ≥ 1`, `Re s > 0`, `s ≠ 1`,
`ζ(s) = ∑_{1 ≤ n ≤ N} n^{-s} + N^{1-s}/(s - 1) - s ∫_N^∞ {x} x^{-s-1} dx`.
It is used in the Helfgott arXiv 1305.2897v4 major arcs lane to bound `(s - 1) ζ(s)` below.

This file proves it, `riemannZeta_eq_euler_maclaurin_proved`, with the parent statement copied
verbatim, from the ported `Zeta0EqZeta` of `LeanLab.PNTPort.StrongPNT.ZetaBounds`, which gives
`ζ(s) = riemannZeta0 N s` on `Re s > 0`, `s ≠ 1`, `N > 0`, and the algebra
`⌊x⌋ + 1/2 - x = 1/2 - {x}`, `∫_N^∞ x^{-s-1} dx = N^{-s}/s`, and the vanishing of the `n = 0`
term `1/0^s` for `s ≠ 0`. The parent module is not imported, since its import chain is long, so
the statement match is textual: the two statements differ only in the theorem name.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_em

open Real Complex MeasureTheory

/-- Proof of `SplitPrincipalLowerEM.riemannZeta_eq_euler_maclaurin`, statement verbatim: the first
order Euler Maclaurin formula, Titchmarsh section 2.1 display 2.1.5 with lower limit `N`, from
`Zeta0EqZeta` of the PNT port. Proved, no sorry. -/
theorem riemannZeta_eq_euler_maclaurin_proved (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc (1 : ℕ) N, 1 / (n : ℂ) ^ s) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hN0 : 0 < N := hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsub' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [← Zeta0EqZeta hN0 hs hs1, riemannZeta0_apply]
  have hre : (-s - 1).re < -1 := by simp; linarith
  have hP : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hre hNr
  have hF := integrableOn_of_Zeta0_fun hN0 hs
  have hpt : ∀ x : ℝ, ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) =
      (1 / 2 : ℂ) * (x : ℂ) ^ (-s - 1) - ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    intro x
    rw [neg_add', Int.fract]
    push_cast
    ring
  have hG : IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (N : ℝ)) := by
    have h2 := (hP.const_mul (1 / 2 : ℂ)).sub hF
    refine IntegrableOn.congr_fun h2 (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hpt x]
    ring
  have hint : (∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) =
      (1 / 2 : ℂ) * ((N : ℂ) ^ (-s) / s) -
        ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    simp_rw [hpt]
    rw [integral_sub (hP.const_mul (1 / 2 : ℂ)) hG, integral_const_mul,
      integral_Ioi_cpow_of_lt hre hNr]
    have h3 : -s - 1 + 1 = -s := by ring
    rw [h3, neg_div_neg_eq, Complex.ofReal_natCast]
  have hsum : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.Icc (1 : ℕ) N, 1 / (n : ℂ) ^ s := by
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [Complex.zero_cpow hs0]
  rw [hint, hsum]
  field_simp
  ring

end LeanLab.HelfgottMajor.B1129S3_em

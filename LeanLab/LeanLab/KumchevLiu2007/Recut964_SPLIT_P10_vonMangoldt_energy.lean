import LeanLab.KumchevLiu2007.SPLIT_KUML_leaf_conductor_log_budget
import LeanLab.Linnik.ExplicitFormula.Page
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15, hypothesis A2.2.
Liu and Zhan, Archiv der Mathematik 69, 1997, pages 388 and 389, Lemma 5.1.
Below the growing height cutoff, the classical region and Siegel's theorem
supply the gap. Above it, lift the character to three times its modulus
and use Khale. This also covers the primitive character of modulus one.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Recut964

open Filter
open LeanLab.PNTPort.DirichletZF
open LeanLab.Linnik.ExplicitFormula

/-- LEAF: HARD. CITED. Tanmay Khale, An Explicit Vinogradov-Korobov Zero-Free
Region for Dirichlet L-Functions, Quarterly Journal of Mathematics 75,
2024, pages 299 to 332, DOI 10.1093/qmath/haae010. Theorem 1.1,
display 1.2 on page 1 of arXiv 2210.06457v1, includes imprimitive characters
and both signs of the ordinate. We use a weak inequality at zeros. -/
theorem leaf_khale_high_zero_gap :
    ∀ (Q : ℕ) [NeZero Q], 3 ≤ Q → ∀ (χ : DirichletCharacter ℂ Q) (ρ : ℂ),
      χ.LFunction ρ = 0 → 10 ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / ((21 / 2 : ℝ) * Real.log (Q : ℝ) +
        (123 / 2 : ℝ) * (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
          Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ))) := by
  sorry

/-- LEAF: EASY. Khale, arXiv 2210.06457v1, page 3, formula for induced
characters after display 2.2. A zero away from one survives change of level. -/
theorem leaf_zero_lifts_to_multiple {q Q : ℕ} [NeZero q] [NeZero Q]
    (hdiv : q ∣ Q) (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hρ1 : ρ ≠ 1) (hzero : χ.LFunction ρ = 0) :
    (DirichletCharacter.changeLevel hdiv χ).LFunction ρ = 0 := by
  rw [DirichletCharacter.LFunction_changeLevel hdiv χ (Or.inr hρ1), hzero, zero_mul]

/-- LEAF: EASY. Khale, arXiv 2210.06457v1, page 1, display 1.2.
At the lifted modulus the denominator is positive and its two terms
together cost at most 72 times the three quarters power of the ambient log. -/
theorem leaf_lifted_khale_denominator (B : ℝ) (hB : 0 < B) :
    ∀ᶠ y : ℝ in atTop, ∀ q t : ℝ, 1 ≤ q → q ≤ Real.log y ^ (B + 1) →
      10 ≤ t → t ≤ y →
      let D := (21 / 2 : ℝ) * Real.log (3 * q) +
        (123 / 2 : ℝ) * (Real.log t ^ (2 / 3 : ℝ) *
          Real.log (Real.log t) ^ (1 / 3 : ℝ))
      0 < D ∧ D ≤ 72 * Real.log y ^ (3 / 4 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop
    (s := (1 / 12 : ℝ)) (1 / 3) (by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards
    [LeanLab.KumchevLiu2007.KUML.ConductorLogBudget.target B 3 hB (by norm_num),
      Real.tendsto_log_atTop.eventually hsmall] with y hqbudget hsmall
  intro q t hq hqy ht hty
  have hLt : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hLy : Real.log t ≤ Real.log y := Real.log_le_log (by linarith) hty
  have hyL : 0 < Real.log y := by linarith
  have hyLL := Real.log_nonneg (show 1 ≤ Real.log y by linarith)
  have hsmall' : Real.log (Real.log y) ^ (1 / 3 : ℝ) ≤
      Real.log y ^ (1 / 12 : ℝ) := by
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hyLL _),
      Real.norm_of_nonneg (Real.rpow_nonneg hyL.le _)] using hsmall
  have htLL := Real.log_nonneg hLt
  have hheight : Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ) ≤
      Real.log y ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ Real.log y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 12 : ℝ) :=
        mul_le_mul
          (Real.rpow_le_rpow (by linarith) hLy (by norm_num))
          ((Real.rpow_le_rpow htLL (Real.log_le_log (by linarith) hLy) (by norm_num)).trans
            hsmall')
          (Real.rpow_nonneg htLL _) (Real.rpow_nonneg hyL.le _)
      _ = _ := by rw [← Real.rpow_add hyL]; norm_num
  have hlogq : 0 < Real.log (3 * q) := Real.log_pos (by linarith)
  have hheight0 : 0 ≤ Real.log t ^ (2 / 3 : ℝ) *
      Real.log (Real.log t) ^ (1 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg htLL _)
  dsimp
  constructor
  · linarith
  · linarith [hqbudget q hq hqy]

/-- LEAF: EASY. Davenport, Multiplicative Number Theory, second edition,
chapter 13, pages 86 and 87. Use the existing zeta zero-free box with height equal to the
exponential of the three quarters power of the ambient log. -/
theorem leaf_zeta_gap_below_growing_cutoff :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ ρ : ℂ, riemannZeta ρ = 0 →
      |ρ.im| ≤ Real.exp (Real.log y ^ (3 / 4 : ℝ)) →
      ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  obtain ⟨c, hc, hbox⟩ := page_zeta_box
  refine ⟨c, hc, ?_⟩
  have hgrow := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
    Real.tendsto_log_atTop
  filter_upwards [hgrow.eventually_ge_atTop (1 : ℝ)] with y hy
  change 1 ≤ Real.log y ^ (3 / 4 : ℝ) at hy
  intro ρ hρ ht
  have hT : 2 ≤ Real.exp (Real.log y ^ (3 / 4 : ℝ)) :=
    (by linarith : (2 : ℝ) ≤ Real.log y ^ (3 / 4 : ℝ) + 1).trans (Real.add_one_le_exp _)
  apply le_of_lt
  by_contra! h
  exact hbox hT ρ (by rwa [Real.log_exp]) ht hρ

/-- LEAF: MEDIUM. Davenport, Multiplicative Number Theory, second edition,
chapter 14, page 93, display 6, and chapter 21, page 131.
The classical region with Siegel's bound works up to
the growing cutoff. Its logarithmic height and exceptional-zero terms
both give the required ambient gap for a nonprincipal character. -/
theorem leaf_nonprincipal_gap_below_growing_cutoff (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 →
      |ρ.im| ≤ Real.exp (Real.log y ^ (3 / 4 : ℝ)) →
      ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  let δ : ℝ := (3 / 4) / (B + 1)
  have hB1 : 0 < B + 1 := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs, hgap⟩ := zero_free_siegel δ hδ
  obtain ⟨K, hK, hbudget⟩ := page_log_Bt_le
  let c := min (s / K) s
  have hc : 0 < c := lt_min (div_pos hs hK) hs
  refine ⟨c, hc, ?_⟩
  have hgrow := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
    Real.tendsto_log_atTop
  filter_upwards [LeanLab.KumchevLiu2007.KUML.ConductorLogBudget.target B 1 hB le_rfl,
    hgrow.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with y hcond hU1 hL1
  intro q _ hq χ hχ ρ hρ ht
  let U := Real.log y ^ (3 / 4 : ℝ)
  change 1 ≤ U at hU1
  have hU : 0 < U := by linarith
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hqT : (q : ℝ) ≤ Real.exp U := by
    rw [← Real.exp_log hq0]
    apply Real.exp_le_exp.mpr
    simpa only [one_mul, U] using hcond q hq1 hq
  have hT : 2 ≤ Real.exp U :=
    (by linarith : (2 : ℝ) ≤ U + 1).trans (Real.add_one_le_exp _)
  have hBt : Real.log (Bt q ρ.im) ≤ K * U := by
    simpa only [Real.log_exp] using hbudget hT hqT ht
  have hordinary : c / U ≤ s / Real.log (Bt q ρ.im) := by
    calc
      _ ≤ (s / K) / U := div_le_div_of_nonneg_right (min_le_left _ _) hU.le
      _ = s / (K * U) := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_left hs.le (Real.log_pos (one_lt_Bt ρ.im)) hBt
  have hL : 0 ≤ Real.log y := by linarith
  have hpower := Real.rpow_le_rpow_of_nonpos hq0 hq (neg_nonpos.mpr hδ.le)
  rw [← Real.rpow_mul hL, show (B + 1) * (-δ) = -(3 / 4 : ℝ) by
    dsimp [δ]
    field_simp [hB1.ne']] at hpower
  have hexceptional : c / U ≤ s * (q : ℝ) ^ (-δ) := by
    calc
      _ = c * Real.log y ^ (-(3 / 4) : ℝ) := by rw [Real.rpow_neg hL, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul (min_le_right _ _) hpower (Real.rpow_nonneg hL _) hs.le
  linarith [hgap q χ hχ ρ hρ, le_min hordinary hexceptional]

/-- The sealed zero-free gap for the P10 square energy route.
CONDITIONAL on Khale's Theorem 1.1. -/
theorem leaf_P10_zero_free_log_power (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  obtain ⟨a, ha, hnonprincipal⟩ := leaf_nonprincipal_gap_below_growing_cutoff B hB
  obtain ⟨b, hb, hzeta⟩ := leaf_zeta_gap_below_growing_cutoff
  let c : ℝ := min (1 / 72) (min a b)
  refine ⟨c, lt_min (by norm_num) (lt_min ha hb), ?_⟩
  have hgrow := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
    Real.tendsto_log_atTop
  filter_upwards [hnonprincipal, hzeta, leaf_lifted_khale_denominator B hB,
    hgrow.eventually_ge_atTop (9 : ℝ)] with y hn hz hbudget hU9
  intro q _ hq χ hχ ρ hzero _ hβ ht
  let U := Real.log y ^ (3 / 4 : ℝ)
  change 9 ≤ U at hU9
  have hU : 0 < U := by linarith
  by_cases hlow : |ρ.im| ≤ Real.exp U
  · by_cases hprincipal : χ = 1
    · have hqone : q = 1 := by
        rw [DirichletCharacter.isPrimitive_def, hprincipal, DirichletCharacter.conductor_one] at hχ
        exact hχ.symm
      subst q
      rw [DirichletCharacter.LFunction_modOne_eq] at hzero
      have hcb : c / U ≤ b / U :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hU.le
      linarith [hz ρ hzero hlow]
    · have hca : c / U ≤ a / U :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hU.le
      linarith [hn q hq χ hprincipal ρ hzero hlow]
  · have ht10 : 10 ≤ |ρ.im| := by
      linarith [Real.add_one_le_exp U, lt_of_not_ge hlow]
    have hqnat : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast hqnat
    let Q := 3 * q
    have hQ : 3 ≤ Q := by dsimp [Q]; omega
    have : NeZero Q := ⟨by omega⟩
    have hdiv : q ∣ Q := ⟨3, by dsimp [Q]; omega⟩
    have hρ1 : ρ ≠ 1 := by
      intro h
      simp [h] at hβ
    have hlift := leaf_zero_lifts_to_multiple hdiv χ hρ1 hzero
    have hhigh := leaf_khale_high_zero_gap Q hQ
      (DirichletCharacter.changeLevel hdiv χ) ρ hlift ht10
    have hcast : (Q : ℝ) = 3 * (q : ℝ) := by simp [Q]
    rw [hcast] at hhigh
    obtain ⟨hD, hDle⟩ := hbudget q |ρ.im| hqreal hq ht10 ht
    have hratio : c / U ≤ 1 / (72 * U) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hU.le
    have hcmp := hratio.trans (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hD hDle)
    linarith

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Recut964

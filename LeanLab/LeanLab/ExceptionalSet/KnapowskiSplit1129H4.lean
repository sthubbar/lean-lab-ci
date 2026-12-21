import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
import LeanLab.ExceptionalSet.KnapowskiSplit1129H3

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_LSeries1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    LSeries (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s = riemannZeta s * χ₁.LFunction s := by
  intro knapA1129
  set g : ℕ → ℂ := fun n => χ₁ ((n : ℕ) : ZMod m) with hg
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ 1 := by
    intro n _
    rcases ks1129_knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [hg, h]
  have hgs : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have hcoef : LSeries.convolution g (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
    rw [hg]
    exact ks1129_knapA_convolution1129 χ₁ hq
  have hzeta : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
    rw [LSeries_congr (f := fun _ : ℕ => (1 : ℂ))
      (g := fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) (fun {n} hn => ?_) s,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    show (1 : ℂ) = ((ArithmeticFunction.zeta n : ℕ) : ℂ)
    rw [ArithmeticFunction.zeta_apply]
    simp [hn]
  have hL : LSeries g s = χ₁.LFunction s :=
    (DirichletCharacter.LFunction_eq_LSeries χ₁ hs).symm
  have hconv := LSeries_convolution' hgs h1s
  rw [hcoef] at hconv
  rw [hconv, hL, hzeta, mul_comm]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_summable1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    LSeriesSummable (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s := by
  intro knapA1129
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖χ₁ ((n : ℕ) : ZMod m)‖ ≤ 1 := by
    intro n _
    rcases ks1129_knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [h]
  have hgs : LSeriesSummable (fun n => χ₁ ((n : ℕ) : ZMod m)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have h := LSeriesSummable.convolution hgs h1s
  rwa [ks1129_knapA_convolution1129 χ₁ hq] at h


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_mellinConvergent_exp1129 {σ : ℝ} (hσ : 0 < σ) : MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) (σ : ℂ) := by
  have h := Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  exact mul_comm _ _


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_mellin_exp_eq_Gamma1129 {w : ℂ} (hw : 0 < w.re) : mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) w = Complex.Gamma w := by
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hw]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_verticalIntegrable_exp1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) : Complex.VerticalIntegrable (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) σ := by
  have hfun : (fun y : ℝ => mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) (↑σ + ↑y * Complex.I))
      = fun y : ℝ => Complex.Gamma (↑σ + ↑y * Complex.I) := by
    funext y
    refine ks1129_mellin_exp_eq_Gamma1129 ?_
    simp
    linarith
  unfold Complex.VerticalIntegrable
  rw [hfun]
  exact ks1129_integrable_Gamma_vertical1129 hσ


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_exp_eq_integral1129 {σ x : ℝ} (hσ : 1 / 2 ≤ σ) (hx : 0 < x) : (Real.exp (-x) : ℂ) = 1 / (2 * (π : ℂ)) *
      ∫ y : ℝ, ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  have hσ0 : 0 < σ := by linarith
  have h := mellinInv_mellin_eq σ (fun y : ℝ => (Real.exp (-y) : ℂ)) hx
    (ks1129_mellinConvergent_exp1129 hσ0) (ks1129_verticalIntegrable_exp1129 hσ) (by fun_prop)
  have hfun : (fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    funext y
    rw [ks1129_mellin_exp_eq_Gamma1129 (by
      have : (((σ : ℂ) + (y : ℂ) * Complex.I)).re = σ := by simp
      linarith)]
  rw [← h, mellinInv]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
  rw [hfun]
  congr 1 <;> simp [mul_comm]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_mellin_term1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {β₁ Y : ℝ}
    (hβ1 : β₁ < 1) (hY : 0 < Y) {n : ℕ} (hn : n ≠ 0) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        ((Y : ℂ) ^ (-(((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          Complex.Gamma (((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
  intro knapA1129
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (((n : ℕ)) : ℂ) ≠ 0 := by
    have h : ((n : ℝ)) ≠ 0 := ne_of_gt hnpos
    exact_mod_cast h
  have hσ : 1 / 2 ≤ 2 - β₁ := by linarith
  have hYn : (0 : ℝ) < Y * (n : ℝ) := mul_pos hY hnpos
  have hm := ks1129_exp_eq_integral1129 (σ := 2 - β₁) (x := Y * (n : ℝ)) hσ hYn
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hW
  set c : ℂ := ((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) with hc
  have hmain : ∀ t : ℝ, c * (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)) =
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
    intro t
    have hsplit : (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t))) =
        ((Y : ℂ) ^ (-(W t))) * ((((n : ℝ)) : ℂ) ^ (-(W t))) := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := Y) (b := (n : ℝ)) hY.le hnpos.le (-(W t))
      simpa using h
    have hcp : ((((n : ℝ) ^ (-β₁) : ℝ)) : ℂ) = (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) := by
      rw [Complex.ofReal_cpow hnpos.le]
      norm_num
    have hcomb : (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) * ((((n : ℝ)) : ℂ) ^ (-(W t))) =
        (((n : ℕ) : ℂ)) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← Complex.cpow_add _ _ (by simpa using hnC)]
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hc, hcp, hsplit, ← hcomb]
    ring
  have hcast : ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ)
      = c * (Real.exp (-(Y * n)) : ℂ) := by
    rw [hc]
    push_cast
    ring
  rw [hcast, hm]
  rw [show c * (1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)))
      = 1 / (2 * (π : ℂ)) * (c * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t))) by ring]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => hmain t)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
set_option maxHeartbeats 1600000 in
theorem ks1129_leaf_d72_mellin_1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m)
    (β₁ Y : ℝ), χ₁ * χ₁ = 1 → β₁ < 1 → 0 < Y →
      (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
  intro knapMellin1129 knapA1129
  intro m hm0 χ₁ β₁ Y hq hβ1 hY
  haveI : NeZero m := hm0
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I with hW
  set g : ℕ → ℝ → ℂ := fun n t =>
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) with hg
  -- (1) the identity term by term
  have hterm : ∀ n : ℕ, n ≠ 0 →
      (((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, g n t := by
    intro n hn
    have h := ks1129_mellin_term1129 (χ₁ := χ₁) (β₁ := β₁) (Y := Y) hβ1 hY (n := n) hn
    simpa [hg, hW, knapA1129] using h
  have hzero : ∀ t : ℝ, g 0 t = 0 := by
    intro t; simp [hg, ks1129_knapA_zero1129, knapA1129]
  have hterm0 : (((knapA1129 χ₁ 0 * (((0 : ℕ) : ℝ)) ^ (-β₁) * Real.exp (-(Y * ((0 : ℕ) : ℝ))) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, g 0 t := by
    simp [hzero, ks1129_knapA_zero1129, knapA1129]
  -- (2) `a_n ≥ 0` and `a_n ≤ n`
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases ks1129_knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  -- (3) the real series is summable
  obtain ⟨K, hK⟩ : ∃ K : ℕ, -β₁ ≤ (K : ℝ) := exists_nat_ge (-β₁)
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul (K + 1) hY
  have hreal_summ : Summable (fun n : ℕ =>
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
    · exact mul_nonneg (mul_nonneg (ks1129_knapA_nonneg1129 χ₁ hq n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [ks1129_knapA_zero1129, knapA1129]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hp : (n : ℝ) ^ (-β₁) ≤ (n : ℝ) ^ K := by
          rw [← Real.rpow_natCast (n : ℝ) K]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hK
        have ha0 : 0 ≤ knapA1129 χ₁ n := ks1129_knapA_nonneg1129 χ₁ hq n
        have hK0 : 0 ≤ (n : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg n) K
        have step1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ (n : ℝ) * (n : ℝ) ^ K := by
          have h1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ knapA1129 χ₁ n * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hp ha0
          have h2 : knapA1129 χ₁ n * (n : ℝ) ^ K ≤ (n : ℝ) * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right (ha_le n) hK0
          linarith
        calc knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))
            ≤ ((n : ℝ) * (n : ℝ) ^ K) * Real.exp (-(Y * n)) :=
              mul_le_mul_of_nonneg_right step1 (Real.exp_pos _).le
          _ = (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n)) := by
              rw [pow_succ]; ring
  -- (4) `∑ a_n n^(-2)` is summable, from the L-series at `s = 2`
  have hLs := ks1129_knapA_summable1129 (m := m) (χ₁ := χ₁) hq (s := (2 : ℂ)) (by norm_num)
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) (2 : ℂ) n‖ =
        knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [LSeries.term, ks1129_knapA_zero1129]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ks1129_knapA_nonneg1129 χ₁ hq n)]
      have h2 : ((2 : ℂ)).re = 2 := by simp
      rw [h2, Real.rpow_neg (le_of_lt hnpos), div_eq_mul_inv]
  have hb_summable : Summable (fun n : ℕ => knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) :=
    hLs.norm.congr hterm_norm
  -- (5) continuity and integrability of the integrand
  have hWcont : Continuous W := by
    have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul_const Complex.I
    have h2 : Continuous fun t : ℝ =>
        (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
    simpa [hW] using h2
  have hGcont : Continuous fun t : ℝ => Complex.Gamma (W t) := by
    have h := ks1129_continuous_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hYcont : Continuous fun t : ℝ => (Y : ℂ) ^ (-(W t)) := by
    have h := ks1129_continuous_cpow_vertical1129 (Y := Y) (β₁ := β₁) hY
    simpa [hW] using h
  have hcontg : ∀ n : ℕ, Continuous fun t : ℝ => g n t := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hzz : (fun t : ℝ => g 0 t) = fun _ => 0 := by
        funext t; simp [hg, ks1129_knapA_zero1129, knapA1129]
      rw [hzz]; exact continuous_const
    · have hnc : ((n : ℕ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]; exact hn.ne'
      have hN : Continuous fun t : ℝ =>
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
        have hfun : ∀ t : ℝ,
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) =
              Complex.exp (Complex.log ((n : ℕ) : ℂ) *
                (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
          intro t
          rw [Complex.cpow_def_of_ne_zero hnc]
        simp only [hfun]
        refine Complex.continuous_exp.comp ?_
        have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
          Complex.continuous_ofReal.mul_const Complex.I
        have h2 : Continuous fun t : ℝ => ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
          h1.const_add _
        exact continuous_const.mul h2.neg
      have hshape : (fun t : ℝ => g n t) = fun t =>
          ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
            ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
              (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        funext t; simp [hg]
      rw [hshape]
      exact (hYcont.mul hGcont).mul (continuous_const.mul hN)
  have hGint : MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma (W t)) := by
    have h := ks1129_integrable_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hGnorm_int : MeasureTheory.Integrable (fun t : ℝ => ‖Complex.Gamma (W t)‖) :=
    hGint.norm
  have hYnorm : ∀ t : ℝ, ‖(Y : ℂ) ^ (-(W t))‖ = Y ^ (β₁ - 2) := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    congr 1
    simp [hW]
  have hNnorm : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      ‖(((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))‖ =
        (n : ℝ) ^ (-2 : ℝ) := by
    intro n hn t
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcast : (((n : ℕ) : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    congr 1
    simp
  have hbound : ∀ (n : ℕ) (t : ℝ), ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖ := by
    intro n t
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [hg, ks1129_knapA_zero1129, knapA1129]
    · have han : 0 ≤ knapA1129 χ₁ n := ks1129_knapA_nonneg1129 χ₁ hq n
      have hgv : g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
          ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        simp [hg]
      rw [hgv]
      simp only [norm_mul, hYnorm t, hNnorm n hn.ne' t, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg han]
      refine le_of_eq ?_
      ring
  have hIntg : ∀ n : ℕ, MeasureTheory.Integrable (fun t : ℝ => g n t) := by
    intro n
    have hb : MeasureTheory.Integrable (fun t : ℝ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖) :=
      hGnorm_int.const_mul _
    refine MeasureTheory.Integrable.mono' hb ((hcontg n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    exact hbound n t
  have hint_le : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
        ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := by
    intro n
    calc ∫ t : ℝ, ‖g n t‖ ≤
          ∫ t : ℝ, (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ‖Complex.Gamma (W t)‖ :=
          MeasureTheory.integral_mono_ae (hIntg n).norm (hGnorm_int.const_mul _)
            (Filter.Eventually.of_forall fun t => hbound n t)
      _ = (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := MeasureTheory.integral_const_mul _ _
  have hSumm : Summable (fun n : ℕ => ∫ t : ℝ, ‖g n t‖) := by
    have hprod : Summable (fun n : ℕ =>
        Y ^ (β₁ - 2) * (knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ))) :=
      hb_summable.mul_left (Y ^ (β₁ - 2))
    have hbJ : Summable (fun n : ℕ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
          ∫ t : ℝ, ‖Complex.Gamma (W t)‖) := by
      refine (hprod.mul_right (∫ t : ℝ, ‖Complex.Gamma (W t)‖)).congr fun n => ?_
      ring
    exact Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun t => norm_nonneg _)
      hint_le hbJ
  -- (6) the pointwise identity
  have hpoint : ∀ t : ℝ, ∑' n : ℕ, g n t =
      knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
    intro t
    have hs : (1 : ℝ) < (2 + ((t : ℝ) : ℂ) * Complex.I).re := by simp
    have hL := ks1129_knapA_LSeries1129 (m := m) (χ₁ := χ₁) hq
      (s := (2 + ((t : ℝ) : ℂ) * Complex.I)) hs
    have hsplit : ∀ n : ℕ, g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [hg, ks1129_knapA_zero1129, knapA1129]
      · simp only [hg, Complex.cpow_neg, div_eq_mul_inv]
    have hf0 : ((fun n : ℕ => ((knapA1129 χ₁ n : ℝ) : ℂ)) 0) = 0 := by
      simp [ks1129_knapA_zero1129, knapA1129]
    have hsum_eq : ∑' n : ℕ, (((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        riemannZeta (2 + ((t : ℝ) : ℂ) * Complex.I) *
          χ₁.LFunction (2 + ((t : ℝ) : ℂ) * Complex.I) := by
      rw [← hL, LSeries_def₀ hf0]
    rw [funext hsplit, tsum_mul_left, hsum_eq]
    have hA : (Y : ℂ) ^ (-(W t)) =
        (Y : ℂ) ^ ((β₁ : ℂ) - (2 + ((t : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    have hB : Complex.Gamma (W t) =
        Complex.Gamma ((2 + ((t : ℝ) : ℂ) * Complex.I) - (β₁ : ℂ)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hA, hB]
    unfold knapMellin1129
    ring
  -- (7) assembly
  have hchain : (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∑' n : ℕ, ∫ t : ℝ, g n t := by
    rw [Complex.ofReal_tsum]
    rw [tsum_congr fun n => ?_]
    · rw [tsum_mul_left]
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; exact hterm0
      · exact hterm n hn.ne'
  rw [hchain, MeasureTheory.integral_tsum_of_summable_integral_norm hIntg hSumm]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_norm_gamma_shifted_negative (β t : ℝ) (hlo : 3 / 4 ≤ β) (hhi : β < 1) : ‖Gamma ((-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ))‖ ≤
      8 * Real.sqrt (2 * π) * (1 + |t|) * Real.exp (-(π * |t| / 2)) := by
  let z : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ)
  have hre : z.re = -1 / 2 - β := by norm_num [z]
  have him : z.im = t := by norm_num [z]
  have h1re : 0 < -(z.re) := by rw [hre]; linarith
  have h2re : 0 < -((z + 1).re) := by simp only [add_re, hre, one_re]; linarith
  have h1 : (5 / 4 : ℝ) ≤ ‖z‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h1re), hre]; linarith) (abs_re_le_norm z)
  have h2 : (1 / 4 : ℝ) ≤ ‖z + 1‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h2re), add_re, hre, one_re]; linarith) (abs_re_le_norm (z + 1))
  have h1n : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2n : z + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  let w := z + 1 + 1
  have hwre : w.re = 3 / 2 - β := by simp only [w, add_re, hre, one_re]; ring
  have hwim : w.im = t := by simp [w, him]
  have hb : ‖Gamma w‖ ≤ Real.sqrt (2 * π) * ‖w + 1‖ * Real.exp (-(π * |t| / 2)) := by
    have h := LeanLab.Linnik1951.ks1129_gamma_absolute_decay442 w
      (by rw [hwre]; linarith) (by rw [hwre]; linarith)
    simpa only [hwim] using h
  have hwb : ‖w + 1‖ ≤ 2 * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im (w + 1)).trans ?_
    simp only [add_re, hwre, one_re, add_im, hwim, one_im, add_zero,
      abs_of_pos (by linarith : 0 < 3 / 2 - β + 1)]
    linarith [abs_nonneg t]
  have hΓeq : ‖Gamma w‖ = ‖z + 1‖ * ‖z‖ * ‖Gamma z‖ := by
    dsimp [w]
    rw [Gamma_add_one (z + 1) h2n, Gamma_add_one z h1n, norm_mul, norm_mul]
    ring
  have hmul : (1 / 4 : ℝ) ≤ ‖z + 1‖ * ‖z‖ := by
    have ht := mul_le_mul h2 h1 (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (z + 1))
    linarith
  have hΓ : (1 / 4 : ℝ) * ‖Gamma z‖ ≤ Real.sqrt (2 * π) * (2 * (1 + |t|)) *
      Real.exp (-(π * |t| / 2)) :=
    (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans
      (hΓeq ▸ hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwb (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
  change ‖Gamma z‖ ≤ _
  linarith



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_changeLevel_euler_bound {q m : ℕ} [NeZero q] [NeZero m]
    (hqm : q ∣ m) (ψ : DirichletCharacter ℂ q) (s : ℂ) (hs : -1 / 2 ≤ s.re) : ‖∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖ ≤ 2 * (m / q : ℕ) := by
  classical
  let P := m.primeFactors.filter (fun p => ¬ p ∣ q)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬ p ∣ q :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hdiv : ∏ p ∈ P, p ∣ m / q := by
    refine (Finset.prod_dvd_prod_of_subset _ _ id (show P ⊆ (m / q).primeFactors from ?_)).trans
      (Nat.prod_primeFactors_dvd _)
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hm : q * (m / q) = m := Nat.mul_div_cancel' hqm
    rw [← hm] at hpm
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1, ((hP p hp).1.dvd_mul.mp hpm).resolve_left
      (hP p hp).2, by
      intro hz
      rw [hz, mul_zero] at hm
      exact NeZero.ne m hm.symm⟩
  have hnorm (p : ℕ) (hp : p ∈ P) :
      ‖1 - ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 + Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_le
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ψ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (hP p hp).1.pos, neg_re, Real.sqrt_eq_rpow]
        exact add_le_add_right ((mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))) 1
  have heuler : (∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) =
      ∏ p ∈ P, (1 - ψ p * (p : ℂ) ^ (-s)) := by
    rw [show P = m.primeFactors.filter (fun p => ¬ p ∣ q) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : p ∣ q
    · have hn : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
        exact not_not_intro h
      simp [h, MulChar.map_nonunit _ hn]
    · simp [h]
  have hfac (p : ℕ) (hp : p ∈ P) : 1 + Real.sqrt (p : ℝ) ≤ (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
    by_cases he : p = 2
    · subst p
      have : Real.sqrt 2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
      norm_num
      linarith
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by
        have := (hP p hp).1.two_le
        omega)
      have hr : Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 :=
        Real.sqrt_le_iff.2 ⟨by linarith, by
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith) (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]⟩
      simp [he]
      linarith
  rw [heuler, norm_prod]
  calc
    _ ≤ ∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact fun p hp => (hnorm p hp).trans (hfac p hp)
    _ = (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ P, (p : ℝ)) :=
      Finset.prod_mul_distrib
    _ ≤ 2 * (m / q : ℕ) := by
      have hconst : (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) ≤ 2 := by
        rw [← Finset.prod_filter]
        by_cases hmem : 2 ∈ P
        · have he : P.filter (fun p => p = 2) = {2} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · exact And.right
            · rintro rfl
              exact ⟨hmem, rfl⟩
          simp [he]
        · have he : P.filter (fun p => p = 2) = ∅ := Finset.filter_eq_empty_iff.mpr (by
            intro p hp h
            exact hmem (h ▸ hp))
          rw [he]
          norm_num
      have hp : (∏ p ∈ P, p) ≤ m / q := by
        apply Nat.le_of_dvd _ hdiv
        exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hqm)
          (Nat.pos_of_ne_zero (NeZero.ne q))
      gcongr
      rw [← Nat.cast_prod]
      exact_mod_cast hp



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_norm_gammaReal_left_ratio (s : ℂ) (hs : s.re = -1 / 2) (a : ℕ)
    (ha : a = 0 ∨ a = 1) : ‖Gammaℝ (1 - s + a) / Gammaℝ (s + a)‖ ≤ 1 + |s.im| := by
  let z := s + (a : ℂ)
  have hzre : z.re = -1 / 2 + (a : ℝ) := by simp [z, hs]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_re] at hzre
    rcases ha with rfl | rfl <;> norm_num at hzre
  have hΓ0 : Gammaℝ z ≠ 0 := by
    intro hzero
    obtain ⟨n, hz⟩ := Gammaℝ_eq_zero_iff.mp hzero
    have hre := congrArg Complex.re hz
    simp [hzre] at hre
    rcases ha with rfl | rfl <;> push_cast at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ (n : ℝ) by
        rcases n.eq_zero_or_pos with rfl | hn
        · norm_num at hre
        · exact_mod_cast hn]
  have hrel : 1 - s + (a : ℂ) = conj z + 2 := by
    apply Complex.ext
    · simp [z, hs]
      ring
    · simp [z]
  rw [hrel, Gammaℝ_add_two ((map_ne_zero _).2 hz0), norm_div, norm_div, norm_div, norm_mul,
    Gammaℝ_conj, norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hnorm : ‖z‖ ≤ 1 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rcases ha with rfl | rfl <;> norm_num [z, hs]
  change ‖Gammaℝ z‖ * ‖conj z‖ / 2 / π / ‖Gammaℝ z‖ ≤ _
  rw [norm_conj, show ‖Gammaℝ z‖ * ‖z‖ / 2 / π / ‖Gammaℝ z‖ = ‖z‖ / (2 * π) by
    field_simp [norm_ne_zero_iff.mpr hΓ0, Real.pi_ne_zero]]
  exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hnorm


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_norm_primitive_rootNumber {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  classical
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hp, Real.sqrt_sq (norm_nonneg _)]
  have hq : ‖((q : ℂ)) ^ ((1 / 2 : ℂ))‖ = Real.sqrt q := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Real.sqrt_eq_rpow]
    norm_num
  have hI : ‖(Complex.I) ^ (if χ.Even then 0 else 1)‖ = 1 := by
    split_ifs <;> simp
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hτ, hq, hI, div_one]
  exact div_self (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))).ne'


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_quadratic_LFunction_fe {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hds : 0 < (1 - s).re) (hs : s ≠ 0 ∨ q ≠ 1)
    (a : ℕ) (hpar : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) : χ.LFunction s =
      (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber * χ.LFunction (1 - s) *
        (Gammaℝ (1 - s + a) / Gammaℝ (s + a)) := by
  have hInv : χ⁻¹ = χ := (eq_inv_of_mul_eq_one_left hχ).symm
  have hF (w : ℂ) : χ.gammaFactor w = Gammaℝ (w + a) := by
    rcases hpar with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · simp [he.gammaFactor_def]
    · simp [ho.gammaFactor_def]
  have ha0 : 0 < (1 - s + (a : ℂ)).re := by
    rw [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hds (Nat.cast_nonneg _)
  have hdual : χ.completedLFunction (1 - s) = χ.LFunction (1 - s) * Gammaℝ (1 - s + a) := by
    have hd0 : 1 - s ≠ 0 := by intro hz; rw [hz, zero_re] at hds; exact (lt_irrefl 0) hds
    have h := χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl hd0)
    rw [hF, eq_div_iff (Gammaℝ_ne_zero_of_re_pos ha0)] at h
    exact h.symm
  have hfe := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hInv, hdual] at hfe
  rw [χ.LFunction_eq_completed_div_gammaFactor s hs, hF, hfe]
  simp only [div_eq_mul_inv]
  ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_primitive_quadratic_LFunction_left_bound {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) : ‖χ.LFunction s‖ ≤ (q : ℝ) * Z * (1 + |s.im|) := by
  have hds : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hs0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; norm_num at hs
  have hq : ‖(q : ℂ) ^ (1 - s - 1 / 2)‖ = (q : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    simp [hs]
    norm_num
  have hdLine : 1 - s = (3 : ℂ) / 2 + I * (-(s.im) : ℝ) := by
    apply Complex.ext <;> norm_num [hs]
  have hd : ‖χ.LFunction (1 - s)‖ ≤ Z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hds]; norm_num), hdLine]
    exact norm_LSeries_le_Z (fun n => χ.norm_le_one _) (-s.im)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  rw [ks1129_quadratic_LFunction_fe hp hχ s (by rw [hds]; norm_num) (.inl hs0) a hp',
    norm_mul, norm_mul, norm_mul, hq, ks1129_norm_primitive_rootNumber hp, mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (ks1129_norm_gammaReal_left_ratio s hs a (hp'.imp And.right And.right))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Z_pos.le)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_quadratic_primitiveCharacter_sq {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1) : χ.primitiveCharacter * χ.primitiveCharacter = 1 := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_mul, map_one, DirichletCharacter.changeLevel_primitiveCharacter, hχ]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_quadratic_LFunction_left_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) : ‖χ.LFunction s‖ ≤ 2 * (m : ℝ) * Z * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro he; rw [he, one_re] at hs; norm_num at hs
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have he : (q : ℝ) * (m / q : ℕ) = m := by
    exact_mod_cast Nat.mul_div_cancel' hq
  have hψ := ks1129_primitive_quadratic_LFunction_left_bound χ.primitiveCharacter_isPrimitive
    (ks1129_quadratic_primitiveCharacter_sq χ hχ) s hs
  have hf := ks1129_changeLevel_euler_bound hq ψ s (le_of_eq hs.symm)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hs1), norm_mul]
  calc
    _ ≤ ((q : ℝ) * Z * (1 + |s.im|)) * (2 * ↑(m / q)) :=
      mul_le_mul hψ hf (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z_pos.le) (by positivity))
    _ = _ := by
      rw [show (q : ℝ) * Z * (1 + |s.im|) * (2 * ↑(m / q)) =
        2 * ((q : ℝ) * ↑(m / q)) * Z * (1 + |s.im|) by ring, he]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_gammaReal_ratio_bounded_on_real (a : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  let f := fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)
  have hc : ContinuousOn (fun u => ‖f u‖) K := by
    intro u hu
    have hz : 0 < (1 - (u : ℂ) + (a : ℂ)).re := by
      have hu' : u ≤ 0 := hu.2
      simp
      linarith [Nat.cast_nonneg (α := ℝ) a]
    have hInv : Continuous (fun w : ℂ => (Gammaℝ w)⁻¹) :=
      differentiable_Gammaℝ_inv.continuous
    have hdu : ContinuousAt (fun u : ℝ => (Gammaℝ (1 - (u : ℂ) + a))⁻¹) u :=
      (hInv.comp (by fun_prop)).continuousAt
    have hn : ContinuousAt (fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a)) u := by
      have h := hdu.inv₀ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
      change ContinuousAt (fun y : ℝ => ((Gammaℝ (1 - (y : ℂ) + a))⁻¹)⁻¹) u at h
      simpa only [inv_inv] using h
    have hd : Continuous (fun u : ℝ => (Gammaℝ ((u : ℂ) + a))⁻¹) :=
      hInv.comp (by fun_prop)
    exact (hn.mul hd.continuousAt).norm.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖f u₀‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_norm_LFunction_real_ge_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (u : ℝ) (hu : 1 ≤ u) : ‖χ.LFunction (u : ℂ)‖ ≤ u * (Real.log q + 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hu0 : 0 < u := one_pos.trans_le hu
  have hA (t : ℝ) (ht : 0 ≤ t) : ‖A χ t‖ ≤ t := by
    unfold A
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
      _ ≤ t := by simpa using Nat.floor_le ht
  let f : ℝ → ℂ := fun t => A χ t * (t : ℂ) ^ (-((u : ℂ) + 1))
  have hfn (t : ℝ) (ht : 1 < t) : ‖f t‖ ≤ ‖A χ t‖ * t ^ (-2 : ℝ) := by
    rw [show f t = A χ t * (t : ℂ) ^ (-((u : ℂ) + 1)) from rfl,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp only [neg_re, add_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
      (norm_nonneg _)
  have hfmeas : Measurable f := (measurable_A χ).mul (by fun_prop)
  have hshort (t : ℝ) (ht : t ∈ Ioc 1 (q : ℝ)) : ‖f t‖ ≤ t⁻¹ := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have htiden : t * t ^ (-2 : ℝ) = t⁻¹ := by
      calc
        _ = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = t⁻¹ := by rw [← Real.rpow_add ht0]; norm_num [Real.rpow_neg_one]
    exact (hfn t ht.1).trans ((mul_le_mul_of_nonneg_right (hA t ht0.le) (by positivity)).trans_eq htiden)
  have htail (t : ℝ) (ht : t ∈ Ioi (q : ℝ)) : ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (hfn t (hq1.trans_lt ht)).trans (mul_le_mul_of_nonneg_right (norm_A_le hχ _) (by
      have ht0 : 0 ≤ t := hq0.le.trans ht.le
      positivity))
  have hshortI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 (q : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hq1] at ht
    exact (continuousAt_inv₀ (ne_of_gt (zero_lt_one.trans_le ht.1))).continuousWithinAt
  have htailI : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-2 : ℝ)) (Ioi (q : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hq0).const_mul _
  have hmS : ∀ᵐ t ∂volume.restrict (Ioc 1 (q : ℝ)), ‖f t‖ ≤ t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono hshort
  have hmT : ∀ᵐ t ∂volume.restrict (Ioi (q : ℝ)), ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono htail
  have hs1 : IntegrableOn f (Ioc 1 (q : ℝ)) := hshortI.mono' hfmeas.aestronglyMeasurable hmS
  have ht1 : IntegrableOn f (Ioi (q : ℝ)) := htailI.mono' hfmeas.aestronglyMeasurable hmT
  have hfirst : ‖∫ t in Ioc 1 (q : ℝ), f t‖ ≤ Real.log q := by
    have h := norm_integral_le_of_norm_le hshortI hmS
    have he : (∫ t in Ioc 1 (q : ℝ), t⁻¹) = Real.log q := by
      rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one hq0, div_one]
    rwa [he] at h
  have hsecond : ‖∫ t in Ioi (q : ℝ), f t‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le htailI hmT
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq0] at h
    norm_num [Real.rpow_neg_one, hq0.ne'] at h
    exact h
  rw [LFunction_eq_integral hχ (by simpa using hu0), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0.le]
  change u * ‖∫ t in Ioi (1 : ℝ), f t‖ ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hq1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs1 ht1]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hu0.le



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_quadratic_LFunction_real_left_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ ≠ 1 → χ * χ = 1 → ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖χ.LFunction (u : ℂ)‖ ≤ C * m := by
  obtain ⟨B₀, hB₀, h₀⟩ := ks1129_gammaReal_ratio_bounded_on_real 0
  obtain ⟨B₁, hB₁, h₁⟩ := ks1129_gammaReal_ratio_bounded_on_real 1
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨2 * (25 / 4 * B), by positivity, ?_⟩
  intro m _ χ hχ hχ2 u hu₀ hu₁
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have hψ : ψ ≠ 1 := by
    intro hh
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, show χ.primitiveCharacter = 1 from hh, map_one]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hqne : q ≠ 1 := hψ ∘ DirichletCharacter.level_one' ψ
  have he : (q : ℝ) * (m / q : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hq
  have h2 := ks1129_quadratic_primitiveCharacter_sq χ hχ2
  have him : (1 - (u : ℂ)).re = 1 - u := by simp
  have hlog : Real.log q + 1 ≤ 5 * (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ))
    rw [Real.log_rpow hq0] at hlog'
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    linarith
  have hdual : ‖ψ.LFunction (1 - (u : ℂ))‖ ≤ (25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring]
    refine (ks1129_norm_LFunction_real_ge_one hψ (1 - u) (by linarith)).trans ?_
    have hlog0 : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hq1]
    calc
      _ ≤ (5 / 4) * (5 * (q : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by linarith) hlog hlog0 (by norm_num)
      _ = _ := by ring
  have hpow : ‖(q : ℂ) ^ (1 - (u : ℂ) - 1 / 2)‖ ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (ψ.Even ∧ a = 0) ∨ (ψ.Odd ∧ a = 1) := by
    rcases ψ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  have hG : ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
    rcases hp' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (h₀ u hu₀ hu₁).trans (le_max_left _ _)
    · exact (h₁ u hu₀ hu₁).trans (le_max_right _ _)
  have hP : ‖ψ.LFunction (u : ℂ)‖ ≤ (25 / 4 * B) * q := by
    rw [ks1129_quadratic_LFunction_fe χ.primitiveCharacter_isPrimitive h2 (u : ℂ)
      (by rw [him]; linarith) (.inr hqne) a hp', norm_mul, norm_mul, norm_mul,
      ks1129_norm_primitive_rootNumber χ.primitiveCharacter_isPrimitive, mul_one]
    calc
      _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) * ((25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ)) * B := by
        gcongr
      _ = (25 / 4 * B) * q := by
        calc
          _ = (25 / 4 * B) * ((q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; norm_num
  have hE := ks1129_changeLevel_euler_bound hq ψ (u : ℂ) (by simpa using (show -1 / 2 ≤ u by linarith))
  have hu1 : (u : ℂ) ≠ 1 := by exact_mod_cast (show u ≠ 1 by linarith)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hu1), norm_mul]
  calc
    _ ≤ (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) :=
      mul_le_mul hP hE (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) =
        2 * (25 / 4 * B) * ((q : ℝ) * ↑(m / q)) by ring, he]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_zeta_left_bound (s : ℂ) (hs : s.re = -1 / 2) : ‖riemannZeta s‖ ≤ Z * (1 + |s.im|) := by
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  have h := ks1129_primitive_quadratic_LFunction_left_bound hp (one_mul _) s hs
  simpa using h


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_zeta_real_bounded : ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖riemannZeta (u : ℂ)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  have hc : ContinuousOn (fun u : ℝ => ‖riemannZeta (u : ℂ)‖) K := by
    intro u hu
    have hneq : (u : ℂ) ≠ 1 := by
      exact_mod_cast (show u ≠ 1 from ne_of_lt ((show u ≤ 0 from hu.2).trans_lt zero_lt_one))
    exact (((differentiableAt_riemannZeta hneq).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm).continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖riemannZeta (u₀ : ℂ)‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951
open MeasureTheory Set Complex
theorem ks1129_exp_decay_cubic_integrable473 (δ : ℝ) (hδ : 0 < δ) : Integrable (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) := by
  have hk (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) (Ioi 0) := by
    apply (((hk 3).add ((hk 2).const_mul 3)).add ((hk 1).const_mul 3)).add (hk 0) |>.congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only [Pi.add_apply]
    rw [abs_of_pos (show 0 < t from ht)]
    ring
  have hc : IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) (Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3)
      (Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Iic_union_Ioi, integrableOn_univ] using hn.union hp


end LeanLab.Linnik1951

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
theorem ks1129_shiftedBoundAux1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  intro knapMellin1129
  have hgI := LeanLab.Linnik1951.ks1129_exp_decay_cubic_integrable473 (Real.pi / 2) (by positivity)
  obtain ⟨CL, hCL, hL⟩ := ks1129_quadratic_LFunction_real_left_bound
  obtain ⟨CZ, hCZ, hZ⟩ := ks1129_zeta_real_bounded
  let g := fun t : ℝ => Real.exp (-((Real.pi / 2) * |t|)) * (1 + |t|) ^ 3
  let G := 8 * Real.sqrt (2 * Real.pi)
  let A := 2 * G * Z ^ 2
  let J := ∫ t : ℝ, g t
  have hGpos : 0 < G := by dsimp [G]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity [Z_pos]
  have hJ0 : 0 ≤ J := integral_nonneg (fun t => by dsimp [g]; positivity)
  refine ⟨CZ * CL + A * J, 1, by positivity, ?_⟩
  intro m _ χ β hm hχ hχ2 hβ0 hβ1 X hX
  have hX1 : 1 ≤ X := hm.trans hX
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  let Y := X ^ (-3 / 2 : ℝ)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  let s := fun t : ℝ => (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs (t : ℝ) : (s t).re = -1 / 2 := by norm_num [s]
  have hsIm (t : ℝ) : (s t).im = t := by norm_num [s]
  have hy (t : ℝ) : ‖(Y : ℂ) ^ ((β : ℂ) - s t)‖ ≤ X ^ (-15 / 8 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, sub_re, ofReal_re, hs]
    calc
      _ ≤ Y ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith)
      _ = _ := by dsimp [Y]; rw [← Real.rpow_mul hX0.le]; norm_num
  have hgn (t : ℝ) : ‖Gamma (s t - (β : ℂ))‖ ≤
      G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    ks1129_norm_gamma_shifted_negative β t hβ0 hβ1
  have hintegrand (t : ℝ) : ‖knapMellin1129 χ β Y (s t)‖ ≤
      (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t := by
    have hζ := ks1129_zeta_left_bound (s t) (hs t)
    have hχL := ks1129_quadratic_LFunction_left_bound χ hχ2 (s t) (hs t)
    rw [hsIm] at hζ hχL
    unfold knapMellin1129; rw [ norm_mul,  norm_mul,  norm_mul]
    calc
      _ ≤ X ^ (-15 / 8 : ℝ) * (G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) *
          (Z * (1 + |t|)) * (2 * (m : ℝ) * Z * (1 + |t|)) := by
        have hZpos := Z_pos
        gcongr <;> first | exact hy t | exact hgn t
      _ = _ := by
        dsimp [A, g]
        rw [show -(Real.pi * |t| / 2) = -((Real.pi / 2) * |t|) by ring]
        ring
  have hInt : ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := by
    have hi : Integrable (fun t : ℝ => (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t) :=
      hgI.const_mul _
    have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hintegrand)
    rwa [integral_const_mul] at h
  have hscale : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hPow : (m : ℝ) * X ^ (-15 / 8 : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ X * X ^ (-15 / 8 : ℝ) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (-7 / 8 : ℝ) := by
        calc
          _ = X ^ (1 : ℝ) * X ^ (-15 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hInt' : ‖1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      (A * J) * X ^ (-1 / 2 : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hscale
      _ ≤ A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := hInt
      _ = (A * J) * ((m : ℝ) * X ^ (-15 / 8 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hβx : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hR : ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)‖ ≤
      (CZ * CL) * X ^ (-1 / 2 : ℝ) := by
    rw [hβx, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    have hZr := hZ (β - 1) (by linarith) (by linarith)
    have hLr := hL m χ hχ hχ2 (β - 1) (by linarith) (by linarith)
    have hYm : Y * (m : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hX hY0.le).trans_eq ?_
      dsimp [Y]
      calc
        _ = X ^ (-3 / 2 : ℝ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num
    calc
      _ ≤ Y * CZ * (CL * (m : ℝ)) := by gcongr
      _ = (CZ * CL) * (Y * (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYm (by positivity)
  change ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1) +
      1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hR hInt').trans_eq (by ring))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_leaf_d72_shifted_bound_1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  intro knapMellin1129
  exact (
ks1129_shiftedBoundAux1129


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_leaf_d72_tail82_1129 :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∃ c₃₉ K : ℝ, 0 < c₃₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      χ₁ * χ₁ = 1 → 0 ≤ β₁ → ∀ X : ℝ, K ≤ X →
        Summable (fun n : ℕ =>
          knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))) ∧
        ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
            knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤
          c₃₉ / X := by
  intro knapA1129
  refine ⟨(Nat.factorial 14 : ℝ) * (π ^ 2 / 6), 1, by positivity, ?_⟩
  intro m hm0 χ₁ β₁ hq hβ0 X hX
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY14 : (X ^ (-3 / 2 : ℝ)) ^ 14 * X ^ 21 = 1 := by
    rw [← Real.rpow_natCast (X ^ (-3 / 2 : ℝ)) 14, ← Real.rpow_mul hX0.le,
      ← Real.rpow_natCast X 21, ← Real.rpow_add hX0]
    norm_num
  set Y : ℝ := X ^ (-3 / 2 : ℝ) with hY
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases ks1129_knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;>
              simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hterm : ∀ n : ℕ, 0 ≤ knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ∧
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ≤
        (n : ℝ) ^ 1 * Real.exp (-Y * n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ks1129_knapA_zero1129, knapA1129]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp1 : (n : ℝ) ^ (-β₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hp0 : 0 ≤ (n : ℝ) ^ (-β₁) := (Real.rpow_pos_of_pos (by linarith) _).le
    have ha0 := ks1129_knapA_nonneg1129 χ₁ hq n
    have he0 := Real.exp_pos (-(Y * n))
    refine ⟨by positivity, ?_⟩
    have : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ n :=
      (mul_le_of_le_one_right ha0 hp1).trans (ha_le n)
    rw [pow_one, show -Y * n = -(Y * n) by ring]
    exact mul_le_mul_of_nonneg_right this he0.le
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-Y * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 hY0
  have hfs := Summable.of_nonneg_of_le (fun n => (hterm n).1) (fun n => (hterm n).2) hsumm
  refine ⟨hfs, ?_⟩
  have hbound : ∀ n : ℕ, (if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) ≤
        (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) := by
    intro n
    split_ifs with hn
    · have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
      have h1 := (hterm n).2
      rw [pow_one, show -Y * n = -(Y * n) by ring] at h1
      refine h1.trans ?_
      have hE : 0 < Real.exp (Y * n) := Real.exp_pos _
      have hexp := Real.pow_div_factorial_le_exp (Y * n) (by positivity) 14
      have hn11 : X ^ 22 ≤ (n : ℝ) ^ 11 := by
        have := pow_le_pow_left₀ (by positivity) hn.le 11
        calc X ^ 22 = (X ^ 2) ^ 11 := by ring
          _ ≤ _ := this
      have key : X * (n : ℝ) ^ 3 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
        have h1 : (Y * n) ^ 14 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
          rw [div_le_iff₀ (by positivity)] at hexp; linarith
        have h3 : X ≤ Y ^ 14 * (n : ℝ) ^ 11 := by
          calc X = Y ^ 14 * X ^ 21 * X := by rw [hY14]; ring
            _ = Y ^ 14 * X ^ 22 := by ring
            _ ≤ Y ^ 14 * (n : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hn11 (by positivity)
        have h2 : X * (n : ℝ) ^ 3 ≤ (Y * n) ^ 14 := by
          have e : (Y * n) ^ 14 = Y ^ 14 * (n : ℝ) ^ 11 * (n : ℝ) ^ 3 := by ring
          rw [e]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
      rw [Real.exp_neg]
      have e1 : (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) =
          (Nat.factorial 14 : ℝ) / (X * (n : ℝ) ^ 2) := by field_simp
      have e2 : (n : ℝ) * (Real.exp (Y * n))⁻¹ * (X * (n : ℝ) ^ 2) =
          X * (n : ℝ) ^ 3 / Real.exp (Y * n) := by field_simp
      rw [e1, le_div_iff₀ (by positivity), e2, div_le_iff₀ hE]
      exact key
    · positivity
  have hzs : HasSum (fun n : ℕ => (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2))
      ((Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6)) := hasSum_zeta_two.mul_left _
  have hgs : Summable (fun n : ℕ => if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [(hterm n).1, le_rfl])
      hbound hzs.summable
  calc _ ≤ ∑' n : ℕ, (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hbound hgs hzs.summable
    _ = (Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6) := hzs.tsum_eq
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_display21_absorb_task814 {S ℓ D c₅ δ X E : ℝ}
    (hS : 1 ≤ S) (hc₅ : 0 < c₅) (hδ : 0 ≤ δ) (hX : 0 < X) (hlog : 0 < Real.log X)
    (hpage : c₅ / X ≤ δ) (h73 : S / Real.log X * E < ℓ + 1 / X)
    (hL : ℓ ≤ D * δ * S) : E < (D + 1 / c₅) * (δ * Real.log X) := by
  have hS0 : 0 < S := by linarith
  have hδX : 1 / X ≤ δ / c₅ := by
    rw [div_le_div_iff₀ hX hc₅]
    simpa [mul_comm] using (div_le_iff₀ hX).1 hpage
  have hδS : δ ≤ δ * S := le_mul_of_one_le_right hδ hS
  have hErr : 1 / X ≤ (1 / c₅) * (δ * S) := calc
    _ ≤ δ / c₅ := hδX
    _ = (1 / c₅) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδS (by positivity)
  have hmain : S / Real.log X * E < (D + 1 / c₅) * (δ * S) := calc
    _ < ℓ + 1 / X := h73
    _ ≤ D * δ * S + (1 / c₅) * (δ * S) := add_le_add hL hErr
    _ = _ := by ring
  rw [show S / Real.log X * E = S * E / Real.log X by ring, div_lt_iff₀ hlog] at hmain
  apply lt_of_mul_lt_mul_left _ hS0.le
  calc
    S * E < (D + 1 / c₅) * (δ * S) * Real.log X := hmain
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped ComplexOrder Topology in
theorem ks1129_leaf_display73_L_nonneg_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (hq : χ * χ = 1) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    0 ≤ (χ.LFunction 1).re := by
  intro knapA1129
  have habscissa : LSeries.abscissaOfAbsConv (fun n => (knapA1129 χ n : ℂ)) ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
    intro y hy
    exact ks1129_knapA_summable1129 χ hq (by simpa using hy)
  have hright (x : ℝ) (hx : 1 < x) : 0 ≤ (χ.LFunction (x : ℂ)).re := by
    have hpos : 0 < LSeries (fun n => (knapA1129 χ n : ℂ)) (x : ℂ) := by
      apply LSeries.positive
      · intro n
        exact Complex.zero_le_real.mpr (ks1129_knapA_nonneg1129 χ hq n)
      · simp [ks1129_knapA_one1129, knapA1129]
      · exact habscissa.trans_lt (by exact_mod_cast hx)
    rw [ks1129_knapA_LSeries1129 χ hq (show 1 < (x : ℂ).re by simpa using hx)] at hpos
    have hRe := (Complex.lt_def.mp hpos).1
    rw [Complex.zero_re, Complex.mul_re, riemannZeta_im_eq_zero_of_one_lt hx,
      zero_mul, sub_zero] at hRe
    exact (pos_of_mul_pos_right hRe (riemannZeta_re_pos_of_one_lt hx).le).le
  have hcont : ContinuousAt (fun x : ℝ => (χ.LFunction (x : ℂ)).re) 1 := by
    have hL : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
    have hReal : ContinuousAt Complex.ofReal (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hL.comp hReal)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hev : ∀ᶠ x : ℝ in 𝓝[Set.Ioi 1] 1, 0 ≤ (χ.LFunction (x : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with x hx
    exact hright x hx
  simpa using ge_of_tendsto hlim hev


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_display73_of_window_task814 {S P T ℓ B Q b X c₈ c₃₆ lam : ℝ}
    (hS : 0 < S) (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hX : 0 < X) (hlog : 1 ≤ Real.log X) (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam)
    (hcount : S * P ≤ Q * T)
    (hwindow : T ≤ ℓ * ((b + 2) * Real.log X) + B / X)
    (hP : Real.exp (-(c₃₆ * lam)) < P) : S / Real.log X * Real.exp (-((c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈) * lam)) <
      ℓ + 1 / X := by
  let L := Real.log X
  let A := max (b + 2) B
  let D := max 1 (Q * A)
  have hL : 0 < L := by dsimp [L]; linarith
  have hA : 0 ≤ A := hB.trans (le_max_right _ _)
  have hD : 1 ≤ D := le_max_left _ _
  have hsum : 0 ≤ L * (ℓ + 1 / X) := by positivity
  have hℓ' : ℓ * ((b + 2) * L) ≤ A * (L * ℓ) := by
    calc
      _ = (b + 2) * (L * ℓ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hB' : B / X ≤ A * (L * (1 / X)) := by
    calc
      B / X = B * (1 / X) := by ring
      _ ≤ A * (1 / X) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hlog) hA
  have hT : T ≤ A * (L * (ℓ + 1 / X)) := by
    calc
      _ ≤ ℓ * ((b + 2) * L) + B / X := hwindow
      _ ≤ A * (L * ℓ) + A * (L * (1 / X)) := add_le_add hℓ' hB'
      _ = _ := by ring
  have hmain : S * Real.exp (-(c₃₆ * lam)) < D * (L * (ℓ + 1 / X)) := calc
    _ < S * P := mul_lt_mul_of_pos_left hP hS
    _ ≤ Q * T := hcount
    _ ≤ Q * (A * (L * (ℓ + 1 / X))) := mul_le_mul_of_nonneg_left hT hQ
    _ = (Q * A) * (L * (ℓ + 1 / X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsum
  let E := Real.exp (-((c₃₆ + Real.log D / c₈) * lam))
  have hshift : E * D ≤ Real.exp (-(c₃₆ * lam)) := ks1129_exp_shift1129 hc₈ hlam hD
  have hprod : D * (S * E) < D * (L * (ℓ + 1 / X)) := calc
    _ = S * (E * D) := by ring
    _ ≤ S * Real.exp (-(c₃₆ * lam)) := mul_le_mul_of_nonneg_left hshift hS.le
    _ < _ := hmain
  change S / L * E < ℓ + 1 / X
  calc
    _ = (S * E) / L := by ring
    _ < _ := (div_lt_iff₀ hL).2
      (by simpa [mul_comm L] using lt_of_mul_lt_mul_left hprod (by linarith))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_gamma_lower1129 {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) : 3 / (4 * δ) ≤ Real.Gamma δ := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub δ
  have hπ := Real.pi_pos
  have hsin0 : 0 < Real.sin (π * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
  have hsin1 : Real.sin (π * δ) ≤ π * δ := Real.sin_le (by positivity)
  have hG1 : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos (by linarith)
  -- `Γ(2 - δ) ≤ 1` by convexity between `Γ(1) = Γ(2) = 1`
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) h0.le (show 0 ≤ 1 - δ by linarith)
    (show δ + (1 - δ) = 1 by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  have h2 : δ * 1 + (1 - δ) * 2 = (1 - δ) + 1 := by ring
  rw [h2, Real.Gamma_add_one (by linarith)] at hconv
  have hG1' : Real.Gamma (1 - δ) ≤ 4 / 3 := by nlinarith
  have hprod : 1 / δ ≤ Real.Gamma δ * Real.Gamma (1 - δ) := by
    rw [hrefl, div_le_div_iff₀ h0 hsin0]; nlinarith
  have hGδ : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos h0
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ Real.Gamma δ * Real.Gamma (1 - δ) * δ := by
    rw [div_le_iff₀ h0] at hprod; linarith
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_display82_head_task814 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {β X : ℝ} (hX : 1 ≤ X) (hβ : β ≤ 1) (hsmall : (1 - β) * Real.log X ≤ 1) : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, a n / n) * Real.exp 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn, hnX⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have han := ha n
  have hnX' : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hnX
  have hnlog : Real.log (n : ℝ) ≤ 2 * Real.log X := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnX'
  have hnδ : (n : ℝ) ^ (1 - β) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hnlog (sub_nonneg.mpr hβ)
    nlinarith only [h, hsmall]
  have hnβ : (n : ℝ) ^ (-β) = (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β) := by
    rw [show -β = -1 + (1 - β) by ring, Real.rpow_add hn0, Real.rpow_neg_one]
  have hdamp : Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    _ ≤ a n * (n : ℝ) ^ (-β) := mul_le_of_le_one_right (mul_nonneg han (by positivity)) hdamp
    _ = a n / n * (n : ℝ) ^ (1 - β) := by rw [hnβ, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnδ (div_nonneg han hn0.le)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_display81_residue_upper_task814 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ha0 : a 0 = 0) {X β ℓ C c₃₉ : ℝ}
    (hX : 1 ≤ X) (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hsmall : (1 - β) * Real.log X ≤ 1)
    (hℓ : 0 ≤ ℓ) (hc₃₉ : 0 ≤ c₃₉)
    (hsum : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-β) *
      Real.exp (-(X ^ (-3 / 2 : ℝ) * n))))
    (htail : ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
      a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤ c₃₉ / X)
    (hresidue : |∑' n : ℕ, a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
      (X ^ (-3 / 2 : ℝ)) ^ (β - 1) * Real.Gamma (1 - β) * ℓ| ≤ C * X ^ (-1 / 2 : ℝ)) : ℓ ≤ 4 / 3 * (1 - β) *
      (Real.exp 2 * (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, a n / n) + (c₃₉ + C) * X ^ (-1 / 2 : ℝ)) := by
  have hX0 : 0 < X := by positivity
  have hδ : 0 < 1 - β := sub_pos.mpr hβ1
  let f : ℕ → ℝ := fun n => a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))
  let H := Finset.Icc 1 ⌊X ^ 2⌋₊
  let S := ∑ n ∈ H, a n / n
  have hcut : ∑' n : ↥((↑H : Set ℕ)ᶜ), f n = ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then f n else 0) := by
    rw [_root_.tsum_subtype]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst n
      simp [Set.indicator_apply, f, ha0]
    · have hn1 : 1 ≤ n := by omega
      have htest : n ∈ (↑H : Set ℕ)ᶜ ↔ X ^ 2 < (n : ℝ) := by
        change n ∉ Finset.Icc 1 ⌊X ^ 2⌋₊ ↔ _
        simp only [Finset.mem_Icc, hn1, true_and, not_le, Nat.floor_lt (sq_nonneg X)]
      simp only [Set.indicator_apply, htest]
  have hsplit := (show Summable f from hsum).sum_add_tsum_compl (s := H)
  rw [hcut] at hsplit
  change (∑' n : ℕ, if X ^ 2 < (n : ℝ) then f n else 0) ≤ c₃₉ / X at htail
  have hhead : ∑ n ∈ H, f n ≤ S * Real.exp 2 :=
    ks1129_leaf_display82_head_task814 a ha hX hβ1.le hsmall
  have hInv : 1 / X ≤ X ^ (-1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    simpa only [Real.rpow_neg_one, one_div] using h
  have htail' : c₃₉ / X ≤ c₃₉ * X ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hInv hc₃₉
  have hM : (X ^ (-3 / 2 : ℝ)) ^ (β - 1) * Real.Gamma (1 - β) * ℓ ≤
      Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ) := by
    have hlow := (abs_le.mp hresidue).1
    change -(C * X ^ (-1 / 2 : ℝ)) ≤ (∑' n, f n) - _ at hlow
    linarith only [hlow, hsplit, htail, htail', hhead,
      show (c₃₉ + C) * X ^ (-1 / 2 : ℝ) = c₃₉ * X ^ (-1 / 2 : ℝ) + C * X ^ (-1 / 2 : ℝ) by ring,
      mul_comm S (Real.exp 2)]
  have hY : 1 ≤ (X ^ (-3 / 2 : ℝ)) ^ (β - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)) (by linarith)
  have hGamma : 3 / (4 * (1 - β)) ≤ Real.Gamma (1 - β) :=
    ks1129_gamma_lower1129 hδ (by linarith)
  have hG : 3 / (4 * (1 - β)) * ℓ ≤
      Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ) := by
    apply le_trans _ hM
    apply mul_le_mul_of_nonneg_right _ hℓ
    calc
      3 / (4 * (1 - β)) ≤ Real.Gamma (1 - β) := hGamma
      _ ≤ _ := le_mul_of_one_le_left (Real.Gamma_pos_of_pos hδ).le hY
  change ℓ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ))
  calc
    ℓ = (4 / 3 * (1 - β)) * (3 / (4 * (1 - β)) * ℓ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped Classical
theorem ks1129_display72_to_21_of_window_task814
    (hWindow : (let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
∃ B : ℝ, 0 < B ∧
      ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {a b X : ℝ},
        χ ≠ 1 → χ * χ = 1 → 6 ≤ a → a ≤ b → 3 ≤ X → (m : ℝ) ≤ X →
        ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ n / n ≤
          max (χ.LFunction 1).re 0 * ((b + 2) * Real.log X) + B / X)) :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro posPrimePowSum1129 knapA1129
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  obtain ⟨B, hB, hWindow⟩ := hWindow
  obtain ⟨K₁, hCount⟩ := ks1129_leaf_d72_count_1129 a b ha hab
  obtain ⟨C, K₂, hC, hMellin⟩ := ks1129_display81_of_leaves1129 ks1129_leaf_d72_mellin_1129
    ks1129_leaf_d72_contour_shift_1129 ks1129_leaf_d72_shifted_bound_1129
  obtain ⟨c₃₉, K₃, hc₃₉, hTail⟩ := ks1129_leaf_d72_tail82_1129
  obtain ⟨c₅, hc₅, hPage⟩ := ks1129_page_real_zero_lower1129
  let Q := 2 * ((b + 2) / a)
  let c₃₈ := c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈
  let D := 4 / 3 * (Real.exp 2 + c₃₉ + C)
  let K : ℝ := max 3 (max K₁ (max K₂ K₃))
  have hQ : 0 ≤ Q := by
    have ha₀ : 0 < a := by linarith
    have hb₀ : 0 < b + 2 := by linarith
    dsimp [Q]
    positivity
  have hc₃₈ : 0 < c₃₈ := add_pos_of_pos_of_nonneg hc₃₆
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) hc₈.le)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₅ : 0 < D + 1 / c₅ := by positivity
  refine ⟨min (1 / 4) (1 / (D + 1 / c₅)), c₃₈, K,
    lt_min (by norm_num) (by positivity), hc₃₈, ?_⟩
  intro m hm0 χ β hKm hβ1 hχ hq hzero X lam hmX hlam hP
  let _ : NeZero m := hm0
  have hKX := hKm.trans hmX
  have hm3 : (3 : ℝ) ≤ m := (le_max_left _ _).trans hKm
  have hX3 := hm3.trans hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith only [Real.exp_one_lt_d9, hX3]
  let E := Real.exp (-(c₃₈ * lam))
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := by
    dsimp only [E]
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hc₃₈ (hc₈.trans_le hlam))
  have hsmallE : min (1 / 4 : ℝ) (1 / (D + 1 / c₅)) * E < 1 / 4 := calc
    _ ≤ (1 / 4 : ℝ) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
    _ < (1 / 4 : ℝ) * 1 := mul_lt_mul_of_pos_left hE1 (by norm_num)
    _ = _ := by ring
  change min (1 / 4 : ℝ) (1 / (D + 1 / c₅)) * E < (1 - β) * Real.log X
  by_cases hβ : β < 3 / 4
  · have hg : 1 / 4 < 1 - β := by linarith
    exact hsmallE.trans (hg.trans_le (le_mul_of_one_le_right (sub_nonneg.mpr hβ1.le) hlog))
  by_cases hs : (1 - β) * Real.log X ≤ 1
  · have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hKX
    have hK₂ : K₂ ≤ (m : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hKm
    have hK₃ : K₃ ≤ X :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hKX
    let S := ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ n / n
    let ℓ := (χ.LFunction 1).re
    have hS : 1 ≤ S := by
      have h1 : 1 ∈ Finset.Icc 1 ⌊X ^ 2⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
        exact_mod_cast one_le_pow₀ (n := 2) hX1
      have hSum := Finset.single_le_sum (f := fun n : ℕ => knapA1129 χ n / n)
        (fun n _ => div_nonneg (ks1129_knapA_nonneg1129 χ hq n) (Nat.cast_nonneg n)) h1
      simpa [S, ks1129_knapA_one1129, knapA1129] using hSum
    have hℓ : 0 ≤ ℓ := ks1129_leaf_display73_L_nonneg_task814 χ hχ hq
    have hwindow := hWindow χ hχ hq ha hab hX3 hmX
    rw [max_eq_left hℓ] at hwindow
    have h73 : S / Real.log X * E < ℓ + 1 / X :=
      ks1129_leaf_display73_of_window_task814 (by linarith) hℓ hB.le hQ hX0 hlog hc₈ hlam
        (hCount m hm0 χ hq X hK₁) hwindow hP
    obtain ⟨hsum, htail⟩ := hTail m hm0 χ β hq (by linarith) X hK₃
    have hresidue := hMellin m hm0 χ β hK₂ hχ hq (le_of_not_gt hβ) hβ1 hzero X hmX
    have hL₁ := ks1129_leaf_display81_residue_upper_task814 (knapA1129 χ) (ks1129_knapA_nonneg1129 χ hq)
      (ks1129_knapA_zero1129 χ) hX1 (le_of_not_gt hβ) hβ1 hs hℓ hc₃₉.le hsum htail hresidue
    have herror : X ^ (-1 / 2 : ℝ) ≤ S :=
      (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)).trans hS
    have hL : ℓ ≤ D * (1 - β) * S := calc
      _ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ)) := hL₁
      _ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * S) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left herror (add_nonneg hc₃₉.le hC.le)))
          (by positivity)
      _ = _ := by dsimp only [D]; ring
    have hPageX : c₅ / X ≤ 1 - β :=
      (div_le_div_of_nonneg_left hc₅.le (by linarith) hmX).trans (hPage m hm0 χ β hχ hβ1 hzero)
    have hmain := ks1129_leaf_display21_absorb_task814 hS hc₅ (sub_nonneg.mpr hβ1.le) hX0
      (by linarith) hPageX h73 hL
    calc
      _ ≤ (1 / (D + 1 / c₅)) * E := mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le
      _ < (1 / (D + 1 / c₅)) * ((D + 1 / c₅) * ((1 - β) * Real.log X)) :=
        mul_lt_mul_of_pos_left hmain (by positivity)
      _ = _ := by field_simp
  · linarith only [hsmallE, lt_of_not_ge hs]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_display73_cutoffs_task814 {a b X : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) (hX : 3 ≤ X) : let u := ⌈X ^ a⌉₊ - 1
    ⌈X ^ a⌉₊ = u + 1 ∧ X ^ (5 : ℕ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ (b + 2) := by
  let u := ⌈X ^ a⌉₊ - 1
  change ⌈X ^ a⌉₊ = u + 1 ∧ X ^ (5 : ℕ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ (b + 2)
  have hX1 : 1 ≤ X := by linarith
  have hceil : ⌈X ^ a⌉₊ = u + 1 := by
    have hpos : 0 < ⌈X ^ a⌉₊ := Nat.lt_ceil.mpr (by norm_num; positivity)
    dsimp [u]
    omega
  have hu_lt : (u : ℝ) < X ^ a := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ X ^ a by positivity)
    rw [hceil] at h
    push_cast at h
    linarith
  have h5 : 1 ≤ X ^ (5 : ℕ) := one_le_pow₀ hX1
  have h56 : X ^ (5 : ℕ) + 1 ≤ X ^ (6 : ℕ) := calc
    X ^ (5 : ℕ) + 1 ≤ 2 * X ^ (5 : ℕ) := by linarith
    _ ≤ X * X ^ (5 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have h6a : X ^ (6 : ℕ) ≤ X ^ a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by simpa using ha)
  have hu5 : X ^ (5 : ℕ) ≤ (u : ℝ) := by
    have h := Nat.le_ceil (X ^ a)
    rw [hceil] at h
    push_cast at h
    linarith
  exact ⟨hceil, hu5, hu_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))⟩


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_character_prefix_bound_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (k : ℕ) : |∑ n ∈ Finset.range k, (χ (n : ZMod m)).re| ≤ (m : ℝ) := by
  let f (n : ℕ) := (χ (n : ZMod m)).re
  have hperiod (q n : ℕ) : f (m * q + n) = f n := by
    simp [f, Nat.cast_add, Nat.cast_mul]
  have hresidue : (∑ n ∈ Finset.range m, f n) = ∑ z : ZMod m, (χ z).re := by
    apply Finset.sum_bij (fun (n : ℕ) _ => (n : ZMod m))
    · simp
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val hab
    · intro z _
      exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    · intro n _
      rfl
  have hfirst : (∑ n ∈ Finset.range m, f n) = 0 := by
    rw [hresidue, ← Complex.re_sum, MulChar.sum_eq_zero_of_ne_one hχ, Complex.zero_re]
  have hblocks (q : ℕ) : (∑ n ∈ Finset.range (m * q), f n) = 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]; simpa only [hperiod] using hfirst
  have hsplit : k = m * (k / m) + k % m := by simpa [add_comm] using (Nat.mod_add_div k m).symm
  change |∑ n ∈ Finset.range k, f n| ≤ (m : ℝ)
  conv_lhs => rw [hsplit, Finset.sum_range_add, hblocks, zero_add]
  simp only [hperiod]
  calc
    _ ≤ ∑ n ∈ Finset.range (k % m), |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (k % m), (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
    _ = (k % m : ℕ) := by simp
    _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne m))).le


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_weighted_prefix_interval_task814 (c w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ k, |∑ i ∈ Finset.range k, c i| ≤ B) (hw : ∀ i, 0 ≤ w i)
    (hmono : Antitone w) (u v : ℕ) : |∑ i ∈ Finset.Ioc u v, w i * c i| ≤ 2 * B * w (u + 1) := by
  by_cases huv : u < v
  · let F (k : ℕ) := ∑ i ∈ Finset.range k, c i
    have htel : ∑ i ∈ Finset.Ioc u (v - 1), (w i - w (i + 1)) = w (u + 1) - w v := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ v)]
      calc
        _ = -(∑ i ∈ Finset.Ico (u + 1) v, (w (i + 1) - w i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub _ (by omega), neg_sub]
    have hs : |∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F (i + 1)| ≤
        B * (w (u + 1) - w v) := calc
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), |(w (i + 1) - w i) * F (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), B * (w i - w (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hmono (Nat.le_succ i)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hi), neg_sub, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hc (i + 1)) (sub_nonneg.mpr hi)
      _ = _ := by rw [← Finset.mul_sum, htel]
    have hb (i k : ℕ) : |w i * F k| ≤ B * w i := by
      rw [abs_mul, abs_of_nonneg (hw i), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hc k) (hw i)
    have hparts := Finset.sum_Ioc_by_parts w c huv
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    change |w v * F (v + 1) - w (u + 1) * F (u + 1) -
      ∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F (i + 1)| ≤ _
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hb v (v + 1))
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hb (u + 1) (u + 1))
    obtain ⟨h₄, h₅⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith only [h₀, h₃, h₅], by linarith only [h₁, h₂, h₄]⟩
  · have he : Finset.Ioc u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hn
      exact huv (h₀.trans_le h₁)
    rw [he, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw _)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Filter in
open scoped Topology in
theorem ks1129_leaf_character_L_one_approx_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (u : ℕ) : |(χ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 u, (χ (n : ZMod m)).re / (n : ℝ)| ≤
      2 * (m : ℝ) / (u + 1) := by
  let c (n : ℕ) : ℝ := (χ (n : ZMod m)).re
  let F (s : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 u, (n : ℝ) ^ (-s) * c n
  have hright (s : ℝ) (hs : 1 < s) :
      |(χ.LFunction (s : ℂ)).re - F s| ≤ 2 * (m : ℝ) / (u + 1) := by
    let w (n : ℕ) : ℝ := if n = 0 then 1 else (n : ℝ) ^ (-s)
    have hw (n : ℕ) : 0 ≤ w n := by
      dsimp only [w]
      split <;> positivity
    have hmono : Antitone w := by
      intro i j hij
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · simp [w, hj]
        · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
          simpa [w, hj] using Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith : -s ≤ 0)
      · have hj : j ≠ 0 := by omega
        have hi0 : 0 < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        simp only [w, hi, hj, ite_false]
        exact Real.rpow_le_rpow_of_nonpos hi0 (by exact_mod_cast hij) (by linarith)
    have hvariant : 2 * (m : ℝ) * w (u + 1) ≤ 2 * (m : ℝ) / (u + 1) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu1 : 1 ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos u
      simp only [w, Nat.add_one_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have hfinite (v : ℕ) (huv : u ≤ v) :
        |(∑ n ∈ Finset.Icc 1 v, w n * c n) - (∑ n ∈ Finset.Icc 1 u, w n * c n)| ≤
          2 * (m : ℝ) / (u + 1) := by
      have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
      have he := Finset.sum_Ioc_consecutive (fun i => w i * c i) (Nat.zero_le u) huv
      rw [hIcc, hIcc, ← he, add_sub_cancel_left]
      exact (ks1129_leaf_weighted_prefix_interval_task814 c w (Nat.cast_nonneg m)
        (ks1129_leaf_character_prefix_bound_task814 χ hχ) hw hmono u v).trans hvariant
    have hsC : 1 < (s : ℂ).re := by simpa using hs
    have hterm (n : ℕ) (hn : 0 < n) :
        (LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) n).re = w n * c n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [LSeries.term_def, ite_eq_right hn.ne', div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0,
        Complex.re_mul_ofReal]
      simp only [w, hn.ne', ite_false, c]
      ring
    have hterm₀ : LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) 0 = 0 := by simp
    have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod m)) (s : ℂ) :=
      ZMod.LSeriesSummable_of_one_lt_re χ hsC
    have hconverges : Tendsto (fun v : ℕ => ∑ n ∈ Finset.Icc 1 v, w n * c n)
        atTop (𝓝 (χ.LFunction (s : ℂ)).re) := by
      have hT := (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
      have hRe := Complex.continuous_re.continuousAt.tendsto.comp hT
      rw [χ.LFunction_eq_LSeries hsC]
      refine hRe.congr fun v => ?_
      change (∑ n ∈ Finset.range (v + 1), LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) n).re = _
      rw [Complex.re_sum, Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le v),
        Finset.sum_insert (by simp), hterm₀, Complex.zero_re, zero_add]
      exact Finset.sum_congr rfl fun n hn => hterm n (Finset.mem_Icc.mp hn).1
    have hFu : F s = ∑ n ∈ Finset.Icc 1 u, w n * c n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have h := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [w, h]
    apply le_of_tendsto ((hconverges.sub_const (F s)).abs)
    filter_upwards [eventually_ge_atTop u] with v hv
    rw [hFu]
    exact hfinite v hv
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact ((Real.continuous_const_rpow (ne_of_gt hn0)).comp continuous_neg).mul continuous_const
  have hcont : ContinuousAt (fun s : ℝ => (χ.LFunction (s : ℂ)).re) 1 := by
    have hL : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
    have hReal : ContinuousAt Complex.ofReal (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hL.comp hReal)
  have hlim := ((hcont.sub hF.continuousAt).abs.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ioi 1] 1, |(χ.LFunction (s : ℂ)).re - F s| ≤ 2 * (m : ℝ) / (u + 1) := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs
    exact hright s hs
  have h := le_of_tendsto hlim hev
  simpa [F, c, Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using h


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_divisor_floor_tail_task814 (c : ℕ → ℝ) (U N : ℕ) : ∑ d ∈ Finset.Ioc U N, c d * ((N / d : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ioc 0 (N / (U + 1)), ∑ d ∈ Finset.Ioc U (N / k), c d := by
  let V := N / (U + 1)
  calc
    _ = ∑ d ∈ Finset.Ioc U N, ∑ k ∈ Finset.Ioc 0 V, if k * d ≤ N then c d else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : U + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hd0 : 0 < d := by omega
      have hsub : N / d ≤ V := Nat.div_le_div_left hdU (Nat.succ_pos U)
      have hset : (Finset.Ioc 0 V).filter (fun k => k * d ≤ N) = Finset.Ioc 0 (N / d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_div_iff_mul_le hd0]
        omega
      rw [← Finset.sum_filter, hset]
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ k ∈ Finset.Ioc 0 V, ∑ d ∈ Finset.Ioc U N, if k * d ≤ N then c d else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1
      have hsub : N / k ≤ N := Nat.div_le_self _ _
      have hset : (Finset.Ioc U N).filter (fun d => k * d ≤ N) = Finset.Ioc U (N / k) := by
        ext d
        rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, mul_comm k d, ← Nat.le_div_iff_mul_le hk0]
        omega
      rw [← Finset.sum_filter, hset]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_divisor_floor_prefix_task814 (c : ℕ → ℝ) {U N : ℕ} (hUN : U ≤ N)
    {m ℓ : ℝ} (hm : 0 ≤ m) (hc : ∀ n, |c n| ≤ 1)
    (hPrefix : ∀ k, |∑ i ∈ Finset.range k, c i| ≤ m)
    (hApprox : |ℓ - ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ)| ≤ 2 * m / (U + 1)) : |∑ d ∈ Finset.Ioc 0 N, c d * ((N / d : ℕ) : ℝ) - ℓ * (N : ℝ)| ≤
      U + 4 * m * (N : ℝ) / (U + 1) := by
  let F : ℝ := ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ)
  let f (d : ℕ) := c d * ((N / d : ℕ) : ℝ)
  have hfloor (d : ℕ) : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    have hf := Nat.floor_le (show 0 ≤ (N : ℝ) / d by positivity)
    have ht := Nat.lt_floor_add_one ((N : ℝ) / d)
    rw [abs_of_nonpos (sub_nonpos.mpr hf)]
    linarith
  have hF : (∑ d ∈ Finset.Ioc 0 U, c d * ((N : ℝ) / d)) = F * (N : ℝ) := by
    rw [show F = ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ) by rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hhead : |(∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)| ≤ (U : ℝ) := by
    rw [← hF, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 U, |f d - c d * ((N : ℝ) / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ioc 0 U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [show f d - c d * ((N : ℝ) / d) = c d * (((N / d : ℕ) : ℝ) - (N : ℝ) / d) by
          dsimp [f]; ring, abs_mul]
        simpa using mul_le_mul (hc d) (hfloor d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = _ := by simp
  have hmain : |(F - ℓ) * (N : ℝ)| ≤ 2 * m * (N : ℝ) / (U + 1) := by
    rw [abs_mul, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N), abs_sub_comm F ℓ]
    calc
      _ ≤ (2 * m / (U + 1)) * (N : ℝ) := mul_le_mul_of_nonneg_right hApprox (by positivity)
      _ = _ := by ring
  have htail : |∑ d ∈ Finset.Ioc U N, f d| ≤ 2 * m * (N : ℝ) / (U + 1) := by
    change |∑ d ∈ Finset.Ioc U N, c d * ((N / d : ℕ) : ℝ)| ≤ _
    rw [ks1129_leaf_divisor_floor_tail_task814]
    calc
      _ ≤ ∑ k ∈ Finset.Ioc 0 (N / (U + 1)), |∑ d ∈ Finset.Ioc U (N / k), c d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ioc 0 (N / (U + 1)), (2 * m) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa using ks1129_leaf_weighted_prefix_interval_task814 c (fun _ => 1) hm hPrefix
          (fun _ => by norm_num) antitone_const U (N / k)
      _ = ((N / (U + 1) : ℕ) : ℝ) * (2 * m) := by simp [nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (U + 1)) * (2 * m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_div_le (m := N) (n := U + 1) (α := ℝ))
      _ = _ := by ring
  change |(∑ d ∈ Finset.Ioc 0 N, f d) - ℓ * (N : ℝ)| ≤ _
  rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le U) hUN,
    show (∑ d ∈ Finset.Ioc 0 U, f d) + (∑ d ∈ Finset.Ioc U N, f d) - ℓ * (N : ℝ) =
      ((∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)) + ((F - ℓ) * (N : ℝ)) +
        (∑ d ∈ Finset.Ioc U N, f d) by ring]
  calc
    _ ≤ |(∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)| + |(F - ℓ) * (N : ℝ)| +
          |∑ d ∈ Finset.Ioc U N, f d| := by
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (U : ℝ) + (2 * m * (N : ℝ) / (U + 1)) + (2 * m * (N : ℝ) / (U + 1)) :=
      add_le_add (add_le_add hhead hmain) htail
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_knapowski_divisor_prefix_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    |∑ n ∈ Finset.Ioc 0 N, knapA1129 χ n - (χ.LFunction 1).re * N| ≤
      5 * (m : ℝ) * Real.sqrt N := by
  intro knapA1129
  let c (n : ℕ) := (χ (n : ZMod m)).re
  let U := N.sqrt
  let f : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else c n, by simp⟩
  have hf (n : ℕ) : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = knapA1129 χ n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d hd => by
      simp [f, c, (Nat.pos_of_mem_divisors hd).ne']
  have hconv : ∑ n ∈ Finset.Ioc 0 N, knapA1129 χ n =
      ∑ d ∈ Finset.Ioc 0 N, c d * ((N / d : ℕ) : ℝ) := by
    simp_rw [← hf]
    rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
    exact Finset.sum_congr rfl fun d hd => by simp [f, (Finset.mem_Ioc.mp hd).1.ne']
  have happrox := ks1129_leaf_character_L_one_approx_task814 χ hχ U
  have hIcc : Finset.Icc 1 U = Finset.Ioc 0 U := Finset.Icc_add_one_left_eq_Ioc 0 U
  rw [hIcc] at happrox
  have hcoeff (n : ℕ) : |c n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hfloor := ks1129_leaf_divisor_floor_prefix_task814 c (Nat.sqrt_le_self N) (Nat.cast_nonneg m)
    hcoeff (ks1129_leaf_character_prefix_bound_task814 χ hχ) happrox
  have hU₂ : (U : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (show U ^ 2 ≤ N by simpa [U, pow_two] using Nat.sqrt_le N)
  have hU₂' : (N : ℝ) ≤ ((U : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show N ≤ (U + 1) ^ 2 by simpa [U, pow_two] using (Nat.lt_succ_sqrt N).le)
  have hlow : (U : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (Nat.cast_nonneg U) (Nat.cast_nonneg N)).2 hU₂
  have hhigh : Real.sqrt (N : ℝ) ≤ (U : ℝ) + 1 := (Real.sqrt_le_left (by positivity)).2 hU₂'
  have hquot : (N : ℝ) / (U + 1) ≤ Real.sqrt N := by
    rw [div_le_iff₀ (by positivity : 0 < (U : ℝ) + 1)]
    calc
      (N : ℝ) = Real.sqrt N * Real.sqrt N := by rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg N)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg _)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [hconv]
  calc
    _ ≤ (U : ℝ) + 4 * (m : ℝ) * (N : ℝ) / (U + 1) := hfloor
    _ = (U : ℝ) + (4 * (m : ℝ)) * ((N : ℝ) / (U + 1)) := by ring
    _ ≤ Real.sqrt N + 4 * (m : ℝ) * Real.sqrt N :=
      add_le_add hlow (mul_le_mul_of_nonneg_left hquot (by positivity))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg (N : ℝ))]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_reciprocal_sqrt_step_task814 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : (x⁻¹ - y⁻¹) * Real.sqrt x ≤ 2 * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by
  let r := Real.sqrt x
  let s := Real.sqrt y
  have hr : 0 < r := Real.sqrt_pos_of_pos hx
  have hrs : r ≤ s := Real.sqrt_le_sqrt hxy
  have hs : 0 < s := hr.trans_le hrs
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx.le
  have hs2 : s ^ 2 = y := Real.sq_sqrt (hx.le.trans hxy)
  change (x⁻¹ - y⁻¹) * r ≤ 2 * (r⁻¹ - s⁻¹)
  rw [← hr2, ← hs2]
  have hdiff : 0 ≤ r⁻¹ - s⁻¹ := sub_nonneg.mpr (inv_anti₀ hr hrs)
  have hscale : r * s⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    exact hrs
  calc
    _ = (r⁻¹ - s⁻¹) * (1 + r * s⁻¹) := by field_simp; ring
    _ ≤ (r⁻¹ - s⁻¹) * 2 := mul_le_mul_of_nonneg_left (by linarith) hdiff
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_reciprocal_sqrt_window_task814 (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |∑ i ∈ Finset.range (n + 1), c i| ≤ C * Real.sqrt n)
    {u v : ℕ} (hu : 0 < u) : |∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)| ≤ 4 * C / Real.sqrt u := by
  by_cases huv : u < v
  · let F (n : ℕ) := ∑ i ∈ Finset.range (n + 1), c i
    let w (n : ℕ) : ℝ := (n : ℝ)⁻¹
    let z (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
    have hw (n : ℕ) : 0 ≤ w n := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hz (n : ℕ) : 0 ≤ z n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hmono {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : z j ≤ z i :=
      inv_anti₀ (Real.sqrt_pos_of_pos (by exact_mod_cast hi))
        (Real.sqrt_le_sqrt (by exact_mod_cast hij))
    have hwz (n : ℕ) (hn : 0 < n) : w n * Real.sqrt n = z n := by
      let r := Real.sqrt (n : ℝ)
      have hr : 0 < r := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
      change (n : ℝ)⁻¹ * r = r⁻¹
      rw [show (n : ℝ) = r ^ 2 from (Real.sq_sqrt (Nat.cast_nonneg n)).symm]
      field_simp
    have hcut (p q : ℕ) (hqp : q ≤ p) (huq : u ≤ q) : |w p * F q| ≤ C * z u := by
      rw [abs_mul, abs_of_nonneg (hw p)]
      calc
        _ ≤ w p * (C * Real.sqrt q) := mul_le_mul_of_nonneg_left (hc q) (hw p)
        _ ≤ w p * (C * Real.sqrt p) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast hqp)) hC) (hw p)
        _ = C * z p := by rw [← hwz p (hu.trans_le (huq.trans hqp))]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono hu (huq.trans hqp)) hC
    have htel : ∑ i ∈ Finset.Ioc u (v - 1), (z i - z (i + 1)) = z (u + 1) - z v := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ v)]
      calc
        _ = -(∑ i ∈ Finset.Ico (u + 1) v, (z (i + 1) - z i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub _ (by omega), neg_sub]
    have hs : |∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F i| ≤ 2 * C * z u := calc
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), |(w (i + 1) - w i) * F i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), 2 * C * (z i - z (i + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi0 : 0 < (i : ℝ) := by exact_mod_cast hu.trans (Finset.mem_Ioc.mp hi).1
        have hi' : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
        have hw' : w (i + 1) ≤ w i := inv_anti₀ hi0 hi'
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hw'), neg_sub]
        calc
          _ ≤ (w i - w (i + 1)) * (C * Real.sqrt i) :=
            mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hw')
          _ = C * ((w i - w (i + 1)) * Real.sqrt i) := by ring
          _ ≤ C * (2 * (z i - z (i + 1))) :=
            mul_le_mul_of_nonneg_left (ks1129_leaf_reciprocal_sqrt_step_task814 hi0 hi') hC
          _ = _ := by ring
      _ = 2 * C * (z (u + 1) - z v) := by rw [← Finset.mul_sum, htel]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (hz v)).trans (hmono hu (Nat.le_succ u))) (by positivity)
    have hparts := Finset.sum_Ioc_by_parts w c huv
    simp only [smul_eq_mul] at hparts
    have hsum : (∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)) = ∑ n ∈ Finset.Ioc u v, w n * c n :=
      Finset.sum_congr rfl fun n _ => by dsimp [w]; rw [div_eq_mul_inv, mul_comm]
    rw [hsum, hparts, div_eq_mul_inv]
    change |w v * F v - w (u + 1) * F u -
      ∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F i| ≤ 4 * C * z u
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hcut v v le_rfl huv.le)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hcut (u + 1) u (Nat.le_succ u) le_rfl)
    obtain ⟨h₄, h₅⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith only [h₀, h₃, h₅], by linarith only [h₁, h₂, h₄]⟩
  · have he : Finset.Ioc u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hn
      exact huv (h₀.trans_le h₁)
    rw [he, Finset.sum_empty, abs_zero]
    positivity


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_reciprocal_window_log_task814 {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) : ∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹ ≤ Real.log v - Real.log u := by
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hu.trans_le huv
  have hUV : (u : ℝ) ≤ v := by exact_mod_cast huv
  calc
    _ = ∑ n ∈ Finset.Ico u v, ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_Ico_add' (fun (i : ℕ) => (i : ℝ)⁻¹) u v (c := 1),
        Finset.Ico_add_one_add_one_eq_Ioc]
    _ ≤ ∫ x in (u : ℝ)..(v : ℝ), x⁻¹ := (inv_antitoneOn_Icc_right hu0).sum_le_integral_Ico huv
    _ = _ := by
      rw [integral_inv, Real.log_div hv0.ne' hu0.ne']
      rw [Set.uIcc_of_le hUV]
      simp [not_le.mpr hu0]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
theorem ks1129_leaf_display73_window_direct_task814 :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∃ B : ℝ, 0 < B ∧
      ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {a b X : ℝ},
        χ ≠ 1 → χ * χ = 1 → 6 ≤ a → a ≤ b → 3 ≤ X → (m : ℝ) ≤ X →
        ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ n / n ≤
          max (χ.LFunction 1).re 0 * ((b + 2) * Real.log X) + B / X := by
  intro knapA1129
  refine ⟨20, by norm_num, ?_⟩
  intro m hm χ a b X hχ _ ha hab hX hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  let u := ⌈X ^ a⌉₊ - 1
  let v := ⌊X ^ (b + 2)⌋₊
  obtain ⟨hceil, hu5, huvR⟩ := ks1129_leaf_display73_cutoffs_task814 ha hab hX
  have huv : u ≤ v := Nat.le_floor huvR
  have hu1 : (1 : ℝ) ≤ u := (one_le_pow₀ hX1).trans hu5
  have hu : 0 < u := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hu1)
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hu.trans_le huv
  let ℓ := (χ.LFunction 1).re
  let c (n : ℕ) : ℝ := if n = 0 then 0 else knapA1129 χ n - ℓ
  have hprefix (N : ℕ) : |∑ i ∈ Finset.range (N + 1), c i| ≤ (5 * (m : ℝ)) * Real.sqrt N := by
    have he : ∑ i ∈ Finset.range (N + 1), c i = (∑ i ∈ Finset.Ioc 0 N, knapA1129 χ i) - ℓ * N := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
        Finset.sum_insert (by simp), show c 0 = 0 by simp [c], zero_add, Finset.Icc_add_one_left_eq_Ioc]
      calc
        _ = ∑ i ∈ Finset.Ioc 0 N, (knapA1129 χ i - ℓ) :=
          Finset.sum_congr rfl fun i hi => by simp [c, (Finset.mem_Ioc.mp hi).1.ne']
        _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
    rw [he]
    exact ks1129_leaf_knapowski_divisor_prefix_task814 χ hχ N
  have hSqrt : X ^ 2 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg u)]
    calc
      (X ^ 2) ^ 2 = X ^ (4 : ℕ) := by ring
      _ ≤ X ^ (5 : ℕ) := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ _ := hu5
  have herr : |∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)| ≤ 20 / X := calc
    _ ≤ 4 * (5 * (m : ℝ)) / Real.sqrt u := ks1129_leaf_reciprocal_sqrt_window_task814 c (by positivity) hprefix hu
    _ = (20 * (m : ℝ)) / Real.sqrt u := by ring
    _ ≤ (20 * X) / (X ^ 2) := by gcongr
    _ = _ := by field_simp
  have hlogv : Real.log (v : ℝ) ≤ (b + 2) * Real.log X := by
    rw [← Real.log_rpow hX0]
    exact Real.log_le_log hv0 (Nat.floor_le (by positivity))
  have hH : (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) ≤ (b + 2) * Real.log X := by
    have hlogu := Real.log_nonneg hu1
    linarith only [ks1129_leaf_reciprocal_window_log_task814 hu huv, hlogv, hlogu]
  have hmain : ℓ * (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) ≤ max ℓ 0 * ((b + 2) * Real.log X) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => by positivity)).trans
      (mul_le_mul_of_nonneg_left hH (le_max_right _ _))
  change ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ v, knapA1129 χ n / n ≤ max ℓ 0 * ((b + 2) * Real.log X) + 20 / X
  rw [hceil, Finset.Icc_add_one_left_eq_Ioc]
  have he : ∑ n ∈ Finset.Ioc u v, knapA1129 χ n / n =
      (∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)) + ℓ * (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := (hu.trans (Finset.mem_Ioc.mp hn).1).ne'
    simp [c, hn0, div_eq_mul_inv]
    ring
  linarith only [he, hmain, (abs_le.mp herr).2]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
theorem ks1129_leaf_knapowski_display64_1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|)) := by
  intro primePowSum1129
  exact LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129.ks1129_knapowski_display64_of_lemma_i_and_sections1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129.ks1129_knapowski_lemma_i1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129.ks1129_knapowski_sections3to6_824

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical
theorem ks1129_leaf_knapowski_display72_to_21_1129 :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro posPrimePowSum1129
  exact LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814.ks1129_display72_to_21_of_window_task814 LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814.ks1129_leaf_display73_window_direct_task814

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
theorem ks1129_leaf_knapowski_sections7to8_1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro primePowSum1129
  exact LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129.ks1129_knapowski_sections7to8_of_one1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129.ks1129_leaf_knapowski_display72_to_21_1129

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
Huxley 1972 displays 3.3 to 3.6. The Dirichlet convolution and the two local pole calculations.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Complex Filter Set Topology
open scoped LSeries.notation ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Huxley 1972 page 166, displays 3.2 to 3.4. Multiplying by the truncated
Möbius series kills the coefficients from two up to the truncation point. -/
theorem huxley_display33_901 (X : ℕ) (hX : 1 ≤ X) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s * (∑ m ∈ Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-s)) =
      1 + ∑' n : ℕ, if X < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) * (n : ℂ) ^ (-s)
        else 0 := by
  classical
  let c (n : ℕ) : ℂ := if n ≤ X then (μ n : ℂ) else 0
  let f : ℕ → ℂ := 1 ⍟ c
  let g (n : ℕ) : ℂ := if X < n then
    (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) * (n : ℂ) ^ (-s) else 0
  let a (n : ℕ) : ℂ := if n = 1 then 1 else 0
  have hsupport (n : ℕ) (hn : n ∉ Finset.Icc 1 X) : LSeries.term c s n = 0 := by
    by_cases hn0 : n = 0
    · simp [hn0]
    have hNX : ¬ n ≤ X := fun h => hn (mem_Icc.mpr ⟨by omega, h⟩)
    rw [LSeries.term_of_ne_zero hn0]
    simp [c, hNX]
  have hc : LSeriesSummable c s := summable_of_ne_finset_zero hsupport
  have ht : LSeries c s = ∑ m ∈ Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-s) := by
    unfold LSeries
    rw [tsum_eq_sum hsupport]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm₁, hmX⟩ := mem_Icc.mp hm
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg]
    simp [c, hmX, div_eq_mul_inv]
  have hfold (n : ℕ) : f n = ∑ d ∈ n.divisors, c d := by
    simp only [f, LSeries.convolution_def, Pi.one_apply, one_mul]
    rw [Nat.sum_divisorsAntidiagonal' (fun _ d => c d)]
  have hterm (n : ℕ) : LSeries.term f s n = a n + g n := by
    by_cases hn : n = 0
    · simp [a, g, hn]
    rw [LSeries.term_of_ne_zero hn, hfold, div_eq_mul_inv, ← Complex.cpow_neg]
    by_cases hb : X < n
    · have hn1 : n ≠ 1 := by omega
      simp [a, g, hb, hn1, c, Finset.sum_filter]
    · have hnX : n ≤ X := by omega
      have hsum : (∑ d ∈ n.divisors, c d) = ∑ d ∈ n.divisors, (μ d : ℂ) :=
        sum_congr rfl fun d hd => by simp [c, (Nat.divisor_le hd).trans hnX]
      have hmu : (∑ d ∈ n.divisors, (μ d : ℂ)) = a n := by
        have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        have hh := congrArg (fun x : ℤ => (x : ℂ)) h
        simpa only [Int.cast_sum, apply_ite, Int.cast_one, Int.cast_zero, a] using hh
      rw [hsum, hmu]
      by_cases hn1 : n = 1
      · subst n
        have hg1 : g 1 = 0 := ite_eq_right (not_lt.mpr hX)
        simp [a, hg1]
      · simp [a, g, hb, hn1]
  have hf : LSeriesSummable f s := (LSeriesSummable_one_iff.mpr hs).convolution hc
  have ha : Summable a := summable_of_ne_finset_zero (s := {1}) (by simp [a])
  have hg : Summable g :=
    (Summable.sub (show Summable (LSeries.term f s) from hf) ha).congr fun n => by
      simp [hterm]
  have ha1 : ∑' n, a n = 1 := by
    rw [tsum_eq_single 1 (by simp [a])]
    simp [a]
  rw [← LSeries_one_eq_riemannZeta hs, ← ht,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) hc]
  change (∑' n, LSeries.term f s n) = 1 + ∑' n, g n
  simp_rw [hterm]
  rw [ha.tsum_add hg, ha1]

#print axioms huxley_display33_901

/-- Huxley 1972 page 166, after display 3.5. At a zeta zero, the Gamma pole
at zero is removed by replacing the zeta factor with its divided difference. -/
theorem huxley_gamma_at_zeta_zero901 (ρ : ℂ) (hρ : riemannZeta ρ = 0) :
    let F (w : ℂ) := riemannZeta (ρ + w)
    let G (w : ℂ) := dslope F 0 w * Gamma (w + 1)
    DifferentiableOn ℂ G {w : ℂ | -1 < w.re ∧ ρ + w ≠ 1} ∧
      ∀ w : ℂ, w ≠ 0 → G w = F w * Gamma w := by
  intro F G
  have hρ1 : ρ ≠ 1 := by
    intro hh
    have h := riemannZeta_ne_zero_of_one_le_re (s := ρ) (by simp [hh])
    exact h hρ
  let U : Set ℂ := {w | ρ + w ≠ 1}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_const.add continuous_id)
  have hU0 : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds (by simpa [U] using hρ1)
  have hdiff : DifferentiableOn ℂ F U := by
    intro w hw
    exact ((differentiableAt_riemannZeta hw).comp w
      (differentiableAt_id.const_add ρ)).differentiableWithinAt
  have hds : DifferentiableOn ℂ (dslope F 0) U := (Complex.differentiableOn_dslope hU0).mpr hdiff
  have hF0 : F 0 = 0 := by simpa [F] using hρ
  constructor
  · refine (hds.mono (fun _ hw => hw.2)).mul ?_
    intro w hw
    have hG : DifferentiableAt ℂ Gamma (w + 1) := by
      apply differentiableAt_Gamma
      intro n hn
      have h := congrArg Complex.re hn
      simp at h
      linarith [hw.1, Nat.cast_nonneg (α := ℝ) n]
    exact (hG.comp w (differentiableAt_id.add_const 1)).differentiableWithinAt
  · intro w hw
    dsimp only [G]
    rw [Gamma_add_one _ hw, ← mul_assoc, mul_comm (dslope F 0 w) w]
    have h := sub_smul_dslope F (0 : ℂ) w
    simp only [sub_zero, smul_eq_mul, hF0] at h
    rw [h]

/-- Huxley 1972 page 166, display 3.6. The shifted zeta pole has a residue
obtained by evaluating the other factors at the pole. -/
theorem huxley_display36_residue901 (ρ : ℂ) (hρ : riemannZeta ρ = 0) (Y : ℝ)
    (hY : 0 < Y) (M : ℂ → ℂ) (hM : ContinuousAt M 1) :
    let p : ℂ := 1 - ρ
    Tendsto (fun w : ℂ => (w - p) * riemannZeta (ρ + w) * M (ρ + w) *
      (Y : ℂ) ^ w * Gamma w) (𝓝[≠] p) (𝓝 (M 1 * (Y : ℂ) ^ p * Gamma p)) := by
  intro p
  have heq : ρ + p = 1 := by dsimp [p]; ring
  have hshift : Tendsto (fun w : ℂ => ρ + w) (𝓝[≠] p) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : ContinuousAt (fun w : ℂ => ρ + w) p := continuousAt_const.add continuousAt_id
      rw [← heq]
      exact h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
      intro h
      apply hw
      linear_combination h - heq
  have hp : 0 < p.re := by
    have h := lt_of_not_ge (fun hs => riemannZeta_ne_zero_of_one_le_re hs hρ)
    simpa [p] using sub_pos.mpr h
  have hGammaDiff : DifferentiableAt ℂ Gamma p := by
    apply differentiableAt_Gamma
    intro n hn
    have h := congrArg Complex.re hn
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  let hYne : NeZero (Y : ℂ) := ⟨hY0⟩
  have hYcont : ContinuousAt (fun w : ℂ => (Y : ℂ) ^ w) p :=
    (differentiableAt_const_cpow_of_neZero (Y : ℂ) p).continuousAt
  have hres : Tendsto (fun w : ℂ => (w - p) * riemannZeta (ρ + w)) (𝓝[≠] p) (𝓝 1) := by
    apply (riemannZeta_residue_one.comp hshift).congr'
    refine Eventually.of_forall fun w => ?_
    change (ρ + w - 1) * riemannZeta (ρ + w) = (w - p) * riemannZeta (ρ + w)
    rw [show ρ + w - 1 = w - p by dsimp [p]; ring]
  have hm := hM.tendsto.comp (hshift.mono_right nhdsWithin_le_nhds)
  have h := ((hres.mul hm).mul (hYcont.tendsto.mono_left nhdsWithin_le_nhds)).mul
    (hGammaDiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [one_mul, Function.comp_apply] using h

#print axioms huxley_gamma_at_zeta_zero901
#print axioms huxley_display36_residue901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Real
open scoped ArithmeticFunction.Moebius

/-- Huxley 1972 page 166, display 3.4. The elementary divisor bound for
the truncated Möbius coefficients. -/
theorem huxley_mobius_coefficient_bound901 (X n : ℕ) :
    ‖∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)‖ ≤ n := by
  calc
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ X), ‖(μ d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors.filter (fun d => d ≤ X), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ ≤ (n.divisors.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n

#print axioms huxley_mobius_coefficient_bound901

/-- Huxley 1972 page 167, display 3.10. The part of the smoothed series beyond
$100Y\log T$ has norm less than one tenth under the elementary coefficient bound. -/
theorem huxley_display310_901 (T Y : ℝ) (hT : 2 ≤ T) (hY : 1 ≤ Y) (hYT : Y ≤ T ^ 2)
    (ρ : ℂ) (hρ : 0 ≤ ρ.re) (X : ℕ) :
    ‖∑' n : ℕ, if 100 * log T * Y < n then
      (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) *
        (n : ℂ) ^ (-ρ) * (exp (-(n : ℝ) / Y) : ℂ) else 0‖ < 1 / 10 := by
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)
  have hb (n : ℕ) : ‖b n‖ ≤ n := huxley_mobius_coefficient_bound901 X n
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := by linarith
  let v := 1 / (4 * Y)
  let q := exp (-v)
  let K := 4 * Y * (T ^ (50 : ℕ))⁻¹
  let f (n : ℕ) : ℂ := if 100 * log T * Y < n then
    b n * (n : ℂ) ^ (-ρ) * (exp (-(n : ℝ) / Y) : ℂ) else 0
  have hv : 0 < v := by dsimp [v]; positivity
  have hq : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu (n : ℕ) : ‖f n‖ ≤ K * q ^ n := by
    dsimp only [f]
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by
        have hn0 : 0 < (n : ℝ) :=
          (by positivity [log_pos (show 1 < T by linarith)] : 0 < 100 * log T * Y).trans hn
        exact_mod_cast (show 1 ≤ n by exact Nat.pos_of_ne_zero (by
          intro he; rw [he] at hn0; norm_num at hn0))
      have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
      have hnρ : (n : ℝ) ^ (-ρ.re) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hρ)
      have htail : exp (-(n : ℝ) / (2 * Y)) ≤ (T ^ (50 : ℕ))⁻¹ := by
        have he : exp (50 * log T) = T ^ (50 : ℕ) := by
          rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hT0]
        rw [← he, ← exp_neg]
        apply exp_le_exp.mpr
        have h := (lt_div_iff₀ (show 0 < 2 * Y by positivity)).mpr
          (show 50 * log T * (2 * Y) < (n : ℝ) by linarith)
        simpa only [neg_div] using neg_le_neg h.le
      have hnexp : (n : ℝ) ≤ 4 * Y * exp ((n : ℝ) * v) := by
        have h := Real.add_one_le_exp ((n : ℝ) * v)
        have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * Y)
        have he : 4 * Y * ((n : ℝ) * v) = n := by dsimp [v]; field_simp
        linarith
      have hsplit :
          exp ((n : ℝ) * v) * exp (-(n : ℝ) / Y) =
            exp (-(n : ℝ) / (2 * Y)) * q ^ n := by
        dsimp [q]
        rw [← exp_nat_mul, ← exp_add, ← exp_add]
        congr 1
        dsimp [v]
        field_simp
        ring
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
        Complex.neg_re, Complex.norm_of_nonneg (exp_pos _).le]
      calc
        _ ≤ (n : ℝ) * exp (-(n : ℝ) / Y) :=
          mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hnρ).trans (hb n))
            (exp_pos _).le
        _ ≤ 4 * Y * exp ((n : ℝ) * v) * exp (-(n : ℝ) / Y) :=
          mul_le_mul_of_nonneg_right hnexp (exp_pos _).le
        _ = 4 * Y * (exp (-(n : ℝ) / (2 * Y)) * q ^ n) := by rw [mul_assoc, hsplit]
        _ ≤ K * q ^ n := by
          dsimp [K]
          rw [mul_assoc (4 * Y)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail
            (show 0 ≤ q ^ n by positivity)) (show 0 ≤ 4 * Y by positivity)
    · simp only [norm_zero]
      positivity
  have hs : Summable fun n : ℕ => K * q ^ n := (summable_geometric_of_lt_one hq hq1).mul_left K
  have hf : Summable fun n : ℕ => ‖f n‖ := hs.of_nonneg_of_le (fun n => norm_nonneg _) hu
  have hgeom : (1 - q)⁻¹ ≤ 1 + 4 * Y := by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr hq1)]
    have hqle : q ≤ (1 + v)⁻¹ := by
      dsimp [q]
      rw [exp_neg]
      exact inv_anti₀ (by positivity) (by simpa [add_comm] using add_one_le_exp v)
    have hm := mul_le_mul_of_nonneg_left hqle (show 0 ≤ 1 + 4 * Y by positivity)
    have hId : (1 + 4 * Y) * (1 + v)⁻¹ = 4 * Y := by
      dsimp [v]
      have hh : 0 < 4 * Y + 1 := by positivity
      field_simp
      ring
    rw [hId] at hm
    nlinarith
  change ‖∑' n, f n‖ < 1 / 10
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' n, K * q ^ n := hf.tsum_le_tsum hu hs
    _ = K * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
    _ ≤ K * (1 + 4 * Y) := mul_le_mul_of_nonneg_left hgeom hK
    _ ≤ 20 * (T ^ (4 : ℕ)) * (T ^ (50 : ℕ))⁻¹ := by
      dsimp [K]
      have hYsq : Y ^ 2 ≤ (T ^ 2) ^ 2 := pow_le_pow_left₀ hY0.le hYT 2
      rw [← pow_mul] at hYsq
      have hpoly : 4 * Y * (1 + 4 * Y) ≤ 20 * T ^ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hY) hY0.le]
      rw [show 4 * Y * (T ^ (50 : ℕ))⁻¹ * (1 + 4 * Y) =
        (4 * Y * (1 + 4 * Y)) * (T ^ (50 : ℕ))⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = 20 / T ^ (46 : ℕ) := by
      rw [← div_eq_mul_inv]
      field_simp
    _ < 1 / 10 := by
      apply (div_lt_iff₀ (pow_pos hT0 _)).2
      have hbig := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hT 46
      norm_num at hbig
      linarith

#print axioms huxley_display310_901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset Real
open scoped ArithmeticFunction.Moebius

/-- Huxley 1972 page 167, displays 3.12 and 3.15. If the shifted integral and
the two errors meet their bounds, one block must exceed the detector threshold. -/
theorem huxley_display315_901 {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (L Y : ℝ) (hL : 0 < L) (hY : 8 ≤ Y) (hcard : (S.card : ℝ) ≤ 2 * L)
    (I R E : ℂ) (hI : ‖I‖ ≤ 1 / 3) (hR : ‖R‖ ≤ 1 / 10) (hE : ‖E‖ ≤ 1 / 10)
    (heq : (exp (-1 / Y) : ℂ) + (∑ j ∈ S, a j) + E = I + R) :
    ∃ j ∈ S, (6 * L)⁻¹ < ‖a j‖ := by
  by_contra! hsmall
  have hscale : 0 < 6 * L := by positivity
  have hsum : ‖∑ j ∈ S, a j‖ ≤ 1 / 3 := by
    calc
      _ ≤ ∑ j ∈ S, ‖a j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, (6 * L)⁻¹ := Finset.sum_le_sum hsmall
      _ = (S.card : ℝ) * (6 * L)⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ (2 * L) * (6 * L)⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_pos.mpr hscale).le
      _ = _ := by field_simp; norm_num
  have hEq : (exp (-1 / Y) : ℂ) = (I + R) - (∑ j ∈ S, a j) - E := by
    linear_combination heq
  have hupper : exp (-1 / Y) ≤ 1 / 3 + 1 / 10 + 1 / 3 + 1 / 10 := by
    calc
      _ = ‖(exp (-1 / Y) : ℂ)‖ := (Complex.norm_of_nonneg (exp_pos _).le).symm
      _ ≤ ‖I‖ + ‖R‖ + ‖∑ j ∈ S, a j‖ + ‖E‖ := by
        rw [hEq]
        linarith only [norm_sub_le ((I + R) - ∑ j ∈ S, a j) E,
          norm_sub_le (I + R) (∑ j ∈ S, a j), norm_add_le I R]
      _ ≤ _ := by linarith
  have hY0 : 0 < Y := by linarith
  have hdiv : 1 / Y ≤ 1 / 8 := (div_le_iff₀ hY0).2 (by linarith)
  have hlower := add_one_le_exp (-1 / Y)
  simp only [neg_div] at hupper hlower
  linarith

#print axioms huxley_display315_901

end LeanLab.LPZ2007

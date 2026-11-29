import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
import LeanLab.Perelli1996.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
Montgomery and Vaughan 1975, page 364, display 6.10 tilde.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset MeasureTheory
open LeanLab.Perelli1996.Kernel (norm_T_le_inv)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma3MVSplit (Ttilde)
open Lemma3MV617Integral (eC_add cont_eC)

/-- P0015 page 364 display 6.10 tilde. Partial summation preserves the
reciprocal bound of the finite exponential kernel under decreasing
nonnegative real weights bounded by one. -/
theorem norm_weighted_kernel731 (a M : ℕ) (w : ℕ → ℝ)
    (hw : Antitone w) (hw0 : ∀ k < M, 0 ≤ w k) (hw1 : w 0 ≤ 1)
    {η : ℝ} (hη : η ≠ 0) (hhalf : |η| ≤ 1 / 2) :
    ‖∑ k ∈ range M, w k • LeanLab.Perelli1996.Kernel.e (((a + k : ℕ) : ℝ) * η)‖ ≤ 1 / (2 * |η|) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [range_zero, sum_empty, norm_zero]
    positivity
  let b : ℕ → ℂ := fun k => LeanLab.Perelli1996.Kernel.e (((a + k : ℕ) : ℝ) * η)
  let K : ℝ := 1 / (2 * |η|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlast : 0 ≤ w (M - 1) := hw0 _ (by omega)
  have hpartial (j : ℕ) : ‖∑ k ∈ range j, b k‖ ≤ K := norm_T_le_inv a j hη hhalf
  have hdiff (j : ℕ) : 0 ≤ w j - w (j + 1) := sub_nonneg.mpr (hw (Nat.le_succ _))
  change ‖∑ k ∈ range M, w k • b k‖ ≤ K
  rw [sum_range_by_parts]
  calc
    _ ≤ ‖w (M - 1) • ∑ k ∈ range M, b k‖ +
          ‖∑ j ∈ range (M - 1), (w (j + 1) - w j) • ∑ k ∈ range (j + 1), b k‖ :=
      norm_sub_le _ _
    _ ≤ w (M - 1) * K + ∑ j ∈ range (M - 1), (w j - w (j + 1)) * K := by
      apply add_le_add
      · simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlast] using
          mul_le_mul_of_nonneg_left (hpartial M) hlast
      · refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (hdiff j)]
        exact mul_le_mul_of_nonneg_left (hpartial (j + 1)) (hdiff j)
    _ = w 0 * K := by
      have ht : (∑ j ∈ range (M - 1), (w j - w (j + 1))) = w 0 - w (M - 1) := by
        exact sum_range_sub' w (M - 1)
      rw [← sum_mul, ht]
      ring
    _ ≤ K := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 hK

/-- P0015 page 364 display 6.10 tilde. The exceptional model polynomial
has the same reciprocal bound as the ordinary exponential kernel. -/
theorem norm_Ttilde_le_inv731 (β P X : ℝ) (hβ : β ≤ 1) {η : ℝ}
    (hη : η ≠ 0) (hhalf : |η| ≤ 1 / 2) :
    ‖Ttilde β P X η‖ ≤ 1 / (2 * |η|) := by
  let A := ⌊P⌋₊
  let B := ⌊X⌋₊
  have hset : Ioc A B = Ico (A + 1) (B + 1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  have he (k : ℕ) : eC (η * k) = LeanLab.Perelli1996.Kernel.e ((k : ℝ) * η) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    push_cast
    congr 1
    ring
  unfold Ttilde
  rw [norm_neg, show Ioc ⌊P⌋₊ ⌊X⌋₊ = Ioc A B from rfl, hset, sum_Ico_eq_sum_range]
  have hlen : B + 1 - (A + 1) = B - A := by omega
  rw [hlen]
  simp only [he, ← Complex.real_smul]
  have hw : Antitone (fun k : ℕ => (((A + 1 + k : ℕ) : ℝ) ^ (β - 1))) := by
    intro i j hij
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast (show (1 : ℕ) ≤ A + 1 + i by omega)
    · exact_mod_cast (Nat.add_le_add_left hij (A + 1))
    · linarith
  have hA : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos A)
  exact norm_weighted_kernel731 (A + 1) (B - A)
    (fun k => (((A + 1 + k : ℕ) : ℝ) ^ (β - 1))) hw (fun k _ => by positivity)
    (by simpa only [Nat.add_zero] using Real.rpow_le_one_of_one_le_of_nonpos hA (sub_nonpos.mpr hβ))
    hη hhalf

/-- P0015 page 364 display 6.10 tilde. An inverse square bound on a
periodic integrand bounds the cost of completing the central arc to a
full period. -/
theorem norm_arc_sub_period731 {f : ℝ → ℂ} (hc : Continuous f)
    (hp : Function.Periodic f 1) {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 1 / 2)
    (hbound : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 / 2 → ‖f x‖ ≤ (1 / 4 : ℝ) * (x ^ 2)⁻¹) :
    ‖(∫ x in (-t)..t, f x) - ∫ x in (0 : ℝ)..1, f x‖ ≤ 1 / (2 * t) := by
  have htail {g : ℝ → ℂ} (hg : Continuous g)
      (hgB : ∀ x ∈ Set.Icc t (1 / 2 : ℝ), ‖g x‖ ≤ (1 / 4 : ℝ) * (x ^ 2)⁻¹) :
      ‖∫ x in t..(1 / 2 : ℝ), g x‖ ≤ 1 / (4 * t) := by
    have hno : (0 : ℝ) ∉ Set.uIcc t (1 / 2) := by
      rw [Set.uIcc_of_le ht₂]
      exact fun h => (not_le_of_gt ht) h.1
    have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume t (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      exact pow_ne_zero _ (fun hx0 => hno (hx0 ▸ hx))
    refine (intervalIntegral.norm_integral_le_integral_norm ht₂).trans ?_
    refine (intervalIntegral.integral_mono_on ht₂ (hg.norm.intervalIntegrable _ _)
      (hint.const_mul _) hgB).trans ?_
    have hz := integral_zpow (a := t) (b := (1 / 2 : ℝ)) (n := (-2 : ℤ))
      (Or.inr ⟨by norm_num, hno⟩)
    norm_num [zpow_neg, zpow_ofNat] at hz
    rw [intervalIntegral.integral_const_mul, hz]
    rw [show 1 / (4 * t) = (1 / 4 : ℝ) * t⁻¹ by field_simp]
    linarith
  have hright := htail hc (fun x hx =>
    hbound x (ne_of_gt (ht.trans_le hx.1)) (by rw [abs_of_pos (ht.trans_le hx.1)]; exact hx.2))
  have hleft := htail (hc.comp continuous_neg) (fun x hx => by
    simpa only [Function.comp_apply, neg_sq] using hbound (-x) (neg_ne_zero.mpr (ne_of_gt (ht.trans_le hx.1)))
      (by rw [abs_neg, abs_of_pos (ht.trans_le hx.1)]; exact hx.2))
  simp only [Function.comp_apply] at hleft
  rw [intervalIntegral.integral_comp_neg] at hleft
  rw [← neg_div] at hleft
  have hper : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] using
      hp.intervalIntegral_add_eq (-1 / 2) 0
  rw [← hper]
  have hpieces : ((∫ x in (-1 / 2 : ℝ)..(-t), f x) + ∫ x in (-t)..t, f x) +
      (∫ x in t..(1 / 2 : ℝ), f x) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← hpieces, show
    (∫ x in (-t)..t, f x) - (((∫ x in (-1 / 2 : ℝ)..(-t), f x) + ∫ x in (-t)..t, f x) +
      (∫ x in t..(1 / 2 : ℝ), f x)) =
      -((∫ x in (-1 / 2 : ℝ)..(-t), f x) + ∫ x in t..(1 / 2 : ℝ), f x) by abel, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq ?_)
  field_simp
  ring

/-- P0015 page 364 display 6.10 tilde. Completing the product of two
model polynomials to a full period costs at most half the reciprocal
arc radius. The two printed cases set both exponents equal or set one
equal to one. -/
theorem model_product_arc_error731 (β β' P X : ℝ) (hβ : β ≤ 1) (hβ' : β' ≤ 1)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 1 / 2) :
    ‖(∫ x in (-t)..t, Ttilde β P X x * Ttilde β' P X x * eC (-(x * m))) -
      ∫ x in (0 : ℝ)..1, Ttilde β P X x * Ttilde β' P X x * eC (-(x * m))‖ ≤ 1 / (2 * t) := by
  have h1 (k : ℕ) : Function.Periodic (fun x : ℝ => eC (x * (k : ℝ))) 1 := by
    intro x
    change eC ((x + 1) * k) = eC (x * k)
    rw [add_mul, one_mul, ← eC_add]
    have he : eC (k : ℝ) = 1 := by
      unfold eC
      push_cast
      rw [show 2 * ↑Real.pi * Complex.I * (k : ℂ) =
        (k : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [he, mul_one]
  have hT (b : ℝ) : Function.Periodic (Ttilde b P X) 1 := by
    intro x
    unfold Ttilde
    congr 1
    exact sum_congr rfl (fun k _ => congrArg (fun z : ℂ => _ * z) (h1 k x))
  have hE : Function.Periodic (fun x : ℝ => eC (-(x * m))) 1 := by
    intro x
    change eC (-((x + 1) * m)) = eC (-(x * m))
    have ha : -((x + 1) * m) = (-x - 1) * m := by ring
    rw [ha]
    simpa only [neg_mul] using (h1 m).sub_eq (-x)
  refine norm_arc_sub_period731 ?_ ?_ ht ht₂ ?_
  · unfold Ttilde eC
    fun_prop
  · exact ((hT β).mul (hT β')).mul hE
  · intro x hx hx₂
    rw [norm_mul, norm_mul, show ‖eC (-(x * m))‖ = 1 by simp [eC, Complex.norm_exp], mul_one]
    refine (mul_le_mul (norm_Ttilde_le_inv731 β P X hβ hx hx₂)
      (norm_Ttilde_le_inv731 β' P X hβ' hx hx₂) (norm_nonneg _) (by positivity)).trans_eq ?_
    have hx0 : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp
    rw [sq_abs]
    ring

/-- P0015 page 364 display 6.10 tilde. The square and mixed arc
errors have the exact types of the two existing leaves. -/
theorem mv_610_tilde_proved731 :
    (type_of% @Lemma3MV617Integral.mv_610_tilde_sq) ∧
      (type_of% @Lemma3MV617Integral.mv_610_tilde_cross) := by
  have hArc (θ X : ℝ) (hθ : 0 < θ) (hθ₁ : θ < 6 / 100) (hX : 16 ≤ X)
      (q m : ℕ) (hq : 1 ≤ q) (β β' : ℝ) (hβ : β ≤ 1) (hβ' : β' ≤ 1) :
      let P := X ^ θ
      let t := P / (q * X)
      ‖(∫ x in (-t)..t, Ttilde β P X x * Ttilde β' P X x * eC (-(x * m))) -
        ∫ x in (0 : ℝ)..1, Ttilde β P X x * Ttilde β' P X x * eC (-(x * m))‖ ≤ q * (X / P) := by
    dsimp only
    have hX₀ : 0 < X := by linarith
    have hP : 0 < X ^ θ := Real.rpow_pos_of_pos hX₀ _
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
    have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hP2 : (X ^ θ) ^ (2 : ℕ) ≤ X := by
      rw [← Real.rpow_mul_natCast hX₀.le]
      calc
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
        _ = _ := Real.rpow_one X
    have h2P : 2 * X ^ θ ≤ X := by nlinarith
    have ht : 0 < X ^ θ / (q * X) := by positivity
    have ht₂ : X ^ θ / (q * X) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hq₁ hX₀.le]
    refine (model_product_arc_error731 β β' _ X hβ hβ' m ht ht₂).trans ?_
    have heq : 1 / (2 * (X ^ θ / (q * X))) = (q : ℝ) * (X / X ^ θ) / 2 := by
      field_simp
    rw [heq]
    linarith [show 0 ≤ (q : ℝ) * (X / X ^ θ) by positivity]
  constructor
  · refine ⟨1, by norm_num, fun θ hθ hθ₁ => ⟨16, ?_⟩⟩
    intro X hX β hβ q hq _ m _ _
    simpa only [Lemma3MV617Integral.arcTt, Lemma3MV617Integral.ItildeInt, pow_two, one_mul] using
      hArc θ X hθ hθ₁ hX q m hq β β hβ hβ
  · refine ⟨1, by norm_num, fun θ hθ hθ₁ => ⟨16, ?_⟩⟩
    intro X hX β hβ q hq _ m _ _
    have hT (η : ℝ) : Lemma2MVSplit.T (X ^ θ) X η = -Ttilde 1 (X ^ θ) X η := by
      simp [Lemma2MVSplit.T, Ttilde]
    unfold Lemma3MV617Integral.arcTTt Lemma3MV617Integral.Jtilde
    simp_rw [hT, neg_mul, intervalIntegral.integral_neg, neg_sub_neg, one_mul]
    rw [norm_sub_rev]
    exact hArc θ X hθ hθ₁ hX q m hq 1 β le_rfl hβ

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

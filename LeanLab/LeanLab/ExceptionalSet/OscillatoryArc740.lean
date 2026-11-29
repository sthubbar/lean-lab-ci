import Mathlib
/-!
Pintz and Althöfer page 8, the truncated beta integral in display 4.14.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.BG2026
open Real Set MeasureTheory

/-- The finite arc profile has an inverse frequency bound uniform in the cut width.
The two endpoints cost twice X squared and the integral of the derivative costs
at most four times pi squared times X squared. -/
theorem oscillatory_arc_integral_bound {X B n : ℝ} (hX : 0 < X) (hB : 0 ≤ B) (hn : 0 < n) :
    ‖∫ t in (-B)..B, Complex.exp (((-2 * π * n * t : ℝ) : ℂ) * Complex.I) *
      (1 / (((1/X : ℝ) : ℂ) - ((2*π*t : ℝ) : ℂ)*Complex.I)^2)‖
        ≤ (2 + 4*π^2) * X^2 / (2*π*n) := by
  let c := 1/X
  let d : ℂ := -((2*π : ℝ) : ℂ)*Complex.I
  let w : ℂ := (n:ℂ)*d
  let z (t : ℝ) : ℂ := (c:ℂ) + d * (t:ℂ)
  let f (t : ℝ) := (z t ^ 2)⁻¹
  let v (t : ℝ) := Complex.exp (w * (t:ℂ))
  let g (t : ℝ) := -(2*d) / z t ^ 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hzre (t : ℝ) : (z t).re = c := by simp [z, d, Complex.mul_re, Complex.mul_im]
  have hzim (t : ℝ) : (z t).im = -(2*π*t) := by simp [z, d, Complex.mul_re, Complex.mul_im]
  have hzlo (t : ℝ) : c ≤ ‖z t‖ := by simpa [hzre, abs_of_pos hc] using Complex.abs_re_le_norm (z t)
  have hz (t : ℝ) : z t ≠ 0 := norm_pos_iff.mp (hc.trans_le (hzlo t))
  have hd : ‖d‖ = 2*π := by simp [d, abs_of_pos pi_pos]
  have hw : ‖w‖ = 2*π*n := by simp [w, hd, abs_of_pos hn]; ring
  have hvn (t : ℝ) : ‖v t‖ = 1 := by
    dsimp only [v]
    rw [Complex.norm_exp]
    simp [w, d, Complex.mul_re, Complex.mul_im]
  have hz' (t : ℝ) : HasDerivAt z d t := by
    simpa [z] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul d |>.const_add (c:ℂ)
  have hf' (t : ℝ) : HasDerivAt f (g t) t := by
    convert ((hz' t).pow 2).inv (pow_ne_zero 2 (hz t)) using 1
    dsimp [g]
    field_simp
  have hv' (t : ℝ) : HasDerivAt v (w * v t) t := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w).cexp using 1 <;> simp [v, mul_comm]
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz' t).continuousAt
  have hgc : Continuous g := continuous_const.div (hzc.pow 3) (fun t => pow_ne_zero 3 (hz t))
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv' t).continuousAt
  have hfn (t : ℝ) : ‖f t‖ ≤ X^2 := by
    have hh : 1 ≤ X * ‖z t‖ := by have h := hzlo t; dsimp [c] at h; rw [div_le_iff₀ hX] at h; linarith
    dsimp only [f]
    rw [norm_inv, norm_pow, inv_le_iff_one_le_mul₀ (sq_pos_of_pos (hc.trans_le (hzlo t)))]
    nlinarith only [one_le_pow₀ hh (n := 2)]
  have hgn (t : ℝ) : ‖g t‖ ≤ 4*π*X*(c^2+t^2)⁻¹ := by
    have hzq : c^2 + t^2 ≤ ‖z t‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
      have hh : 1 ≤ (2*π)^2 := by nlinarith [pi_gt_three]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
    have hzqpos : 0 < c^2+t^2 := by positivity
    have hxden := mul_le_mul (hzlo t) hzq hzqpos.le (norm_nonneg _)
    have hcx : c*X = 1 := by dsimp [c]; field_simp
    dsimp only [g]
    rw [norm_div, norm_neg, norm_mul, hd, Complex.norm_two, norm_pow, div_le_iff₀ (pow_pos (hc.trans_le (hzlo t)) 3)]
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hzqpos]
    have hh := mul_le_mul_of_nonneg_left hxden (show 0 ≤ 4*π*X by positivity)
    linear_combination hh - (4*π*(c^2+t^2))*hcx
  have hab : -B ≤ B := by linarith
  have hgint : ‖∫ t in (-B)..B, g t * v t‖ ≤ 4*π^2*X^2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hden : Continuous (fun t : ℝ => (c^2+t^2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ fun t => (by positivity : 0 < c^2+t^2).ne'
    calc _ ≤ ∫ t in (-B)..B, 4*π*X*(c^2+t^2)⁻¹ := by
              apply intervalIntegral.integral_mono_on hab ((hgc.mul hvc).norm.intervalIntegrable _ _)
                ((continuous_const.mul hden).intervalIntegrable _ _)
              intro t ht
              simpa only [Pi.mul_apply, norm_mul, hvn, mul_one] using hgn t
      _ = (4*π*X)*c⁻¹*(arctan (B/c)-arctan (-B/c)) := by
              rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc.ne']; ring
      _ ≤ _ := by
              have hb := arctan_lt_pi_div_two (B/c)
              have ha := neg_pi_div_two_lt_arctan (-B/c)
              have he : c⁻¹ = X := by simp [c]
              rw [he]
              nlinarith only [mul_le_mul_of_nonneg_left (show arctan (B/c)-arctan (-B/c) ≤ π by linarith)
                (show 0 ≤ (4*π*X)*X by positivity)]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -B) (b := B)
      (fun t _ => hf' t) (fun t _ => hv' t) (hgc.intervalIntegrable _ _) ((continuous_const.mul hvc).intervalIntegrable _ _)
  have halg : w * (∫ t in (-B)..B, v t * f t) =
      f B * v B - f (-B) * v (-B) - ∫ t in (-B)..B, g t * v t := by
    rw [← hparts, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hm := congrArg norm halg
  rw [norm_mul, hw] at hm
  have hbd (t : ℝ) : ‖f t * v t‖ ≤ X^2 := by simpa only [norm_mul, hvn, mul_one] using hfn t
  have heq (t : ℝ) : Complex.exp (((-2*π*n*t : ℝ) : ℂ)*Complex.I) *
      (1 / (((1/X : ℝ) : ℂ) - ((2*π*t : ℝ) : ℂ)*Complex.I)^2) = v t * f t := by
    dsimp [v, f, z, w, d, c]
    push_cast
    congr 2 <;> ring
  simp_rw [heq]
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm, hm]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hbd B) (hbd (-B)))) hgint).trans_eq ?_)
  ring

open Finset

/-- Squaring an inverse frequency envelope costs at most the reciprocal cutoff
in the tail energy over all integer frequencies above the cutoff. -/
theorem integer_inverse_frequency_energy (M : ℕ) (hM : 1 ≤ M) (H : ℝ) (f : ℤ → ℝ)
    (hf : ∀ n : ℤ, (M : ℤ) < n → 0 ≤ f n ∧ f n ≤ H / (n : ℝ)) :
    (∑' n : ℤ, if (M : ℤ) < n then f n ^ 2 else 0) ≤ H^2/M := by
  classical
  apply Real.tsum_le_of_sum_le (fun n => by positivity)
  intro S
  rw [← sum_filter]
  let T := S.filter ((M : ℤ) < ·)
  let J := S.sup Int.toNat + 1
  let idx (n : ℤ) := n.toNat - (M+1)
  let g (j : ℕ) := H^2 * ((1:ℝ)/((M:ℝ)+j) - 1/((M:ℝ)+j+1))
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hgn (j : ℕ) : 0 ≤ g j := by
    apply mul_nonneg (sq_nonneg _)
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hid (n : ℤ) (hn : n ∈ T) : ((M:ℤ)+idx n+1) = n := by
    have h := (mem_filter.mp hn).2
    dsimp [idx]
    omega
  have hpt (n : ℤ) (hn : n ∈ T) : f n ^ 2 ≤ g (idx n) := by
    obtain ⟨h₁,h₂⟩ := hf n (mem_filter.mp hn).2
    have hr : (n:ℝ) = (M:ℝ)+idx n+1 := by exact_mod_cast (hid n hn).symm
    refine (pow_le_pow_left₀ h₁ h₂ 2).trans ?_
    rw [hr]
    let a := (M:ℝ)+(idx n:ℝ)
    have ha : 0 < a := by dsimp [a]; positivity
    change (H/(a+1))^2 ≤ H^2*(1/a-1/(a+1))
    field_simp
    nlinarith only [sq_nonneg H]
  have hsub : T.image idx ⊆ range J := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    have hh := le_sup (f := Int.toNat) (mem_filter.mp hn).1
    apply Finset.mem_range.mpr
    dsimp [J, idx]
    omega
  calc ∑ n ∈ T, f n^2 ≤ ∑ n ∈ T, g (idx n) := sum_le_sum hpt
    _ = ∑ j ∈ T.image idx, g j := by
      symm
      apply sum_image
      intro n hn m hm he
      have hn' := hid n hn
      have hm' := hid m hm
      omega
    _ ≤ ∑ j ∈ range J, g j := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hgn j)
    _ = H^2*(1/(M:ℝ)-1/((M:ℝ)+J)) := by
      rw [mul_sub]
      have he (k : ℕ) : ∑ j ∈ range k, g j = H^2/M - H^2/((M:ℝ)+k) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, ih]
          simp only [g, Nat.cast_succ]
          ring
      rw [he]
      ring
    _ ≤ _ := by
      rw [mul_sub, mul_one_div]
      exact sub_le_self _ (by positivity)

end LeanLab.ExceptionalSet.BG2026

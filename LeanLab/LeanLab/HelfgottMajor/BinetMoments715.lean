import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
The moments in Binet's second formula for the digamma function.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BinetMoments715
open Real MeasureTheory Set Filter

/-- Integrating the geometric series gives the positive moments of the Binet kernel. -/
theorem planck_moment (m : ℕ) (hm : 1 ≤ m) :
    IntegrableOn (fun x : ℝ => x ^ m / (exp (2 * π * x) - 1)) (Ioi 0) ∧
    ∫ x : ℝ in Ioi 0, x ^ m / (exp (2 * π * x) - 1) =
      (m.factorial : ℝ) / (2 * π) ^ (m+1) * ∑' i : ℕ, 1 / (i : ℝ) ^ (m+1) := by
  let F := fun (i : ℕ) (x : ℝ) => x ^ m * exp (-((((i:ℝ)+1) * (2*π)) * x))
  let C := (m.factorial : ℝ) / (2 * π) ^ (m + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hi (i : ℕ) : ∫ x : ℝ in Ioi 0, F i x = C * (1 / ((i:ℝ)+1)^(m+1)) := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := ((m+1:ℕ):ℝ)) (r := ((i:ℝ)+1)*(2*π))
      (by exact_mod_cast Nat.zero_lt_succ m) (by positivity)
    rw [show ((m+1:ℕ):ℝ) - 1 = (m:ℝ) by push_cast; ring] at h
    simp only [rpow_natCast, Nat.cast_succ, Gamma_nat_eq_factorial] at h
    dsimp [F, C]
    rw [h, ← Nat.cast_succ m, rpow_natCast, div_pow, one_pow, mul_pow]
    field_simp
  have hs : Summable (fun i : ℕ => 1 / (i:ℝ)^(m+1)) := summable_one_div_nat_pow.mpr (by omega)
  have hs' : Summable (fun i : ℕ => 1 / ((i:ℝ)+1)^(m+1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  have hi' (i : ℕ) : IntegrableOn (F i) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hi]
    positivity
  have hsF : Summable (fun i : ℕ => ∫ x in Ioi (0:ℝ), ‖F i x‖) := by
    refine (hs'.mul_left C).congr (fun i => ?_)
    rw [← hi i]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    change F i x = ‖F i x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F i x by dsimp [F]; positivity)]
  have hg (x : ℝ) (hx : x ∈ Ioi 0) : x ^ m / (exp (2*π*x)-1) = ∑' i : ℕ, F i x := by
    have hx0 : 0 < x := hx
    let u := 2*π*x
    have hu : 0 < u := by dsimp [u]; positivity
    have hlt : exp (-u) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have hterm (i : ℕ) : F i x = (x^m * exp (-u)) * exp (-u)^i := by
      rw [← exp_nat_mul, mul_assoc, ← exp_add]
      dsimp [F,u]
      congr 2 <;> ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hlt]
    change x^m / (exp u - 1) = _
    have hne : exp u - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hu)).ne'
    rw [exp_neg] at hlt ⊢
    field_simp
  have value : ∫ x : ℝ in Ioi 0, x ^ m / (exp (2*π*x)-1) =
      C * ∑' i : ℕ, 1 / (i:ℝ)^(m+1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg,
      ← integral_tsum_of_summable_integral_norm hi' hsF]
    simp_rw [hi]
    rw [tsum_mul_left]
    congr 1
    have hsplit := hs.sum_add_tsum_nat_add 1
    simpa using hsplit
  refine ⟨Integrable.of_integral_ne_zero ?_, value⟩
  rw [value]
  apply (mul_pos hC _).ne'
  exact hs.tsum_pos (by intro i; positivity) 1 (by norm_num)


/-- The even zeta values evaluate the moments of odd index. -/
theorem planck_odd_moment (k : ℕ) :
    2 * (∫ x : ℝ in Ioi 0, x ^ (2*k+1) / (exp (2*π*x)-1)) =
      (-1 : ℝ)^k * (bernoulli (2*k+2) : ℝ) / (2*k+2) := by
  have h := (hasSum_zeta_nat (k := k+1) (by omega)).tsum_eq
  rw [show 2*(k+1)=2*k+1+1 by omega,
    show 2*k+1+1-1=2*k+1 by omega] at h
  rw [(planck_moment (2*k+1) (by omega)).2, h]
  simp only [Nat.factorial_succ (2*k+1), Nat.cast_mul, Nat.cast_succ,
    pow_succ (-1 : ℝ), mul_neg, neg_neg, mul_one]
  rw [mul_pow, pow_succ (2:ℝ) (2*k+1)]
  field_simp
  ring
end LeanLab.HelfgottMajor.BinetMoments715

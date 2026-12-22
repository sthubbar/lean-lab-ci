/-
AI wrote this Lean code. Binary Goldbach is open.
P0024 page 6 Section 3 lambda bound unconditionally.
-/
import LeanLab.PlattTrudgian2014.Lambda
import LeanLab.PlattTrudgian2014.LambdaBounds
import LeanLab.PlattTrudgian2014.Decomp125

namespace LeanLab.PlattTrudgian2014

open MeasureTheory
open Finset

private theorem even_taylor_pair289 (y : ℝ) (K : ℕ) :
    (∑ j ∈ range (2 * K), y ^ j / j.factorial) +
      (∑ j ∈ range (2 * K), (-y) ^ j / j.factorial) =
        2 * ∑ j ∈ range K, y ^ (2 * j) / (2 * j).factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega]
    simp only [sum_range_succ]
    have he : (-y) ^ (2 * K) = y ^ (2 * K) := by simp [pow_mul]
    have ho : (-y) ^ (2 * K + 1) = -(y ^ (2 * K + 1)) := by simp [pow_succ, he]
    rw [he, ho]
    simp only [neg_div]
    linarith

private theorem exp_taylor_cutoff289 (y A : ℝ) (hA : 0 ≤ A) (hy : |y| ≤ A)
    (K : ℕ) (hK : A ≤ K) :
    Real.exp y ≤ (∑ j ∈ range (2 * K), y ^ j / j.factorial) +
      2 * A ^ (2 * K) / (2 * K).factorial := by
  have hratio : ‖(y : ℂ)‖ / (2 * K + 1 : ℕ) ≤ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 * K + 1 : ℕ))]
    push_cast
    linarith
  have hz := Complex.exp_bound' (x := (y : ℂ)) (n := 2 * K) hratio
  have he : ((Real.exp y - ∑ j ∈ range (2 * K), y ^ j / j.factorial : ℝ) : ℂ) =
      Complex.exp (y : ℂ) - ∑ j ∈ range (2 * K), (y : ℂ) ^ j / j.factorial := by
    push_cast
    rfl
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at hz
  have hu := (abs_le.mp hz).2
  have hp := pow_le_pow_left₀ (abs_nonneg y) hy (2 * K)
  have hd : (0 : ℝ) < (2 * K).factorial := by positivity
  have hm := div_le_div_of_nonneg_right hp hd.le
  simp only [Complex.norm_real, Real.norm_eq_abs] at hu
  simp only [mul_div_assoc] at *
  linarith

private theorem norm_even_taylor_cutoff289 (y A : ℝ) (hy : 0 ≤ y) (hyA : y ≤ A)
    (K : ℕ) (hK : A ≤ K) :
    Real.exp y ≤ 2 * (∑ j ∈ range K, y ^ (2 * j) / (2 * j).factorial) +
      4 * A ^ (2 * K) / (2 * K).factorial := by
  have hA := hy.trans hyA
  have hp := exp_taylor_cutoff289 y A hA (by rwa [abs_of_nonneg hy]) K hK
  have hn := exp_taylor_cutoff289 (-y) A hA (by simpa [abs_of_nonneg hy] using hyA) K hK
  have he := even_taylor_pair289 y K
  simp only [mul_div_assoc] at *
  linarith [Real.exp_pos (-y)]

private theorem central_binomial_square289 (n : ℕ) :
    ((4 : ℝ) ^ n) ^ 2 ≤ (4 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hr : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hr2 := congrArg (fun x : ℝ => (4 * (n : ℝ) + 5) * x ^ 2) hr
    have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    apply (mul_le_mul_iff_right₀ hn).mp
    push_cast
    rw [show (4 : ℝ) ^ (n + 1) = 4 ^ n * 4 from pow_succ _ _]
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity :
      (0 : ℝ) ≤ 16 * ((n : ℝ) + 1) ^ 2), sq_nonneg (Nat.centralBinom n : ℝ)]

private theorem central_binomial_sqrt289 (n : ℕ) :
    (4 : ℝ) ^ n ≤ 2 * Real.sqrt ((n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
  have hs := central_binomial_square289 n
  have hc : (0 : ℝ) ≤ Nat.centralBinom n := Nat.cast_nonneg _
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  have hsqmul := congrArg (fun x : ℝ => 4 * x * (Nat.centralBinom n : ℝ) ^ 2) hsq
  have hp : (0 : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by positivity
  nlinarith [sq_nonneg (Nat.centralBinom n : ℝ)]

private theorem cutoff_sqrt289 (A : ℝ) (hA : 0 ≤ A) :
    Real.sqrt ((2 * ⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.sqrt A) := by
  have hf := Nat.floor_le hA
  have hs := Real.sq_sqrt hA
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · push_cast
    nlinarith [Real.sqrt_nonneg A]

private theorem phase_mul289 (u v : ℝ) : phase u * phase v = phase (u + v) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_star289 (u : ℝ) : star (phase u) = phase (-u) := by
  change (starRingEnd ℂ) (phase u) = phase (-u)
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem phase_prod289 {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∏ i ∈ s, phase (u i)) = phase (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, phase_mul289]

private theorem phase_integer_integral289 (k : ℤ) :
    (∫ x : ℝ in 0..1, (phase ((k : ℝ) * x)).re) = if k = 0 then 1 else 0 := by
  have he (x : ℝ) : (phase ((k : ℝ) * x)).re =
      Real.cos ((2 * Real.pi * k) * x) := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  simp_rw [he]
  by_cases hk : k = 0
  · simp [hk]
  · have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left Real.cos
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkr)]
    have hs : Real.sin (2 * Real.pi * k) = 0 := by
      convert Real.sin_int_mul_pi (2 * k) using 1 <;> push_cast <;> ring
    simp [integral_cos, hs, hk]

private theorem G_power_tuples289 (L a : ℕ) (x : ℝ) :
    (G L x) ^ a = ∑ u : Fin a → Fin L,
      phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ)) : ℝ) * x) := by
  have hg : G L x = ∑ j : Fin L, phase ((2 : ℝ) ^ (j : ℕ) * x) := by
    rw [G_eq_sum_phase]
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  rw [hg, Fintype.sum_pow]
  apply sum_congr rfl
  intro u hu
  rw [phase_prod289]
  congr 1
  push_cast
  rw [sum_mul]

private theorem mixed_power_integral289 (L a b : ℕ) :
    0 ≤ ∫ x : ℝ in 0..1, ((G L x) ^ a * (star (G L x)) ^ b).re := by
  have he (x : ℝ) : (G L x) ^ a * (star (G L x)) ^ b =
      ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L,
        phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ) : ℤ) -
          (∑ i : Fin b, (2 : ℕ) ^ (v i : ℕ) : ℤ) : ℝ) * x) := by
    rw [show (star (G L x)) ^ b = star ((G L x) ^ b) by simp]
    rw [G_power_tuples289 L a x, G_power_tuples289 L b x]
    simp_rw [star_sum, phase_star289]
    rw [sum_mul]
    apply sum_congr rfl
    intro u hu
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [phase_mul289]
    congr 1
    push_cast
    ring
  simp_rw [he, Complex.re_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_nonneg
    intro u hu
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_nonneg
      intro v hv
      simp only [← Int.cast_sub]
      rw [phase_integer_integral289]
      split_ifs <;> norm_num
    · intro v hv
      exact (by fun_prop : Continuous (fun x : ℝ =>
        (phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ) : ℤ) -
          (∑ i : Fin b, (2 : ℕ) ^ (v i : ℕ) : ℤ) : ℝ) * x)).re)).intervalIntegrable _ _
  · intro u hu
    exact (by fun_prop : Continuous (fun x : ℝ =>
      ∑ v : Fin b → Fin L, (phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ) : ℤ) -
        (∑ i : Fin b, (2 : ℕ) ^ (v i : ℕ) : ℤ) : ℝ) * x)).re)).intervalIntegrable _ _

private theorem real_power_binomial289 (z : ℂ) (n : ℕ) :
    (2 : ℝ) ^ n * z.re ^ n =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (z ^ k * (star z) ^ (n - k)).re := by
  have hz : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have h := congrArg Complex.re (add_pow z (star z) n)
  rw [hz] at h
  rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow, Complex.re_sum] at h
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, zero_mul, sub_zero, mul_comm] using h

private theorem real_power_integral_binomial289 (L n : ℕ) :
    (2 : ℝ) ^ n * (∫ x : ℝ in 0..1, (G L x).re ^ n) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
        (∫ x : ℝ in 0..1, ((G L x) ^ k * (star (G L x)) ^ (n - k)).re) := by
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [real_power_binomial289]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul]
  · intro k hk
    exact (by fun_prop : Continuous (fun x : ℝ =>
      (n.choose k : ℝ) * ((G L x) ^ k * (star (G L x)) ^ (n - k)).re)).intervalIntegrable _ _

private theorem mixed_power_middle289 (z : ℂ) (j : ℕ) :
    (z ^ j * (star z) ^ j).re = ‖z‖ ^ (2 * j) := by
  change (z ^ j * ((starRingEnd ℂ) z) ^ j).re = _
  rw [← mul_pow, Complex.mul_conj]
  simp only [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
    Complex.ofReal_re, pow_mul]

private theorem even_middle_moment289 (t : ℝ) (ht : 0 ≤ t) (L j : ℕ) :
    (Nat.centralBinom j : ℝ) * (∫ x : ℝ in 0..1, (t * ‖G L x‖) ^ (2 * j)) ≤
      (4 : ℝ) ^ j * (∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) := by
  have hs := single_le_sum (s := range (2 * j + 1))
    (f := fun k => ((2 * j).choose k : ℝ) *
      (∫ x : ℝ in 0..1, ((G L x) ^ k * (star (G L x)) ^ (2 * j - k)).re))
    (fun k hk => mul_nonneg (Nat.cast_nonneg _) (mixed_power_integral289 L k _))
    (show j ∈ range (2 * j + 1) by simp; omega)
  rw [← real_power_integral_binomial289] at hs
  have he : 2 * j - j = j := by omega
  simp_rw [he, mixed_power_middle289] at hs
  have hp : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
  rw [hp] at hs
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hc : (Nat.centralBinom j : ℝ) = ((2 * j).choose j : ℝ) := rfl
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg ht (2 * j))]

private theorem real_power_integral_nonneg289 (t : ℝ) (ht : 0 ≤ t) (L n : ℕ) :
    0 ≤ ∫ x : ℝ in 0..1, (t * (G L x).re) ^ n := by
  have hs : 0 ≤ (2 : ℝ) ^ n * (∫ x : ℝ in 0..1, (G L x).re ^ n) := by
    rw [real_power_integral_binomial289]
    exact sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _)
      (mixed_power_integral289 L k (n - k))
  have hi : 0 ≤ ∫ x : ℝ in 0..1, (G L x).re ^ n :=
    (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ n)).mp hs
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  exact mul_nonneg (pow_nonneg ht n) hi

private theorem real_exp_integral_series289 (t : ℝ) (L : ℕ) :
    HasSum (fun n : ℕ => (∫ x : ℝ in 0..1, (t * (G L x).re) ^ n) / n.factorial)
      (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) := by
  have hexp (u : ℝ) : HasSum (fun n : ℕ => u ^ n / n.factorial) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  let A : ℝ := |t| * L
  have hA : 0 ≤ A := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hmajor (x : ℝ) : |t * (G L x).re| ≤ A := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_G_le L x)) (abs_nonneg _)
  have hb (n : ℕ) (x : ℝ) : ‖(t * (G L x).re) ^ n / n.factorial‖ ≤ A ^ n / n.factorial := by
    have hf : |(n.factorial : ℝ)| = (n.factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg n.factorial)
    rw [Real.norm_eq_abs, abs_div, abs_pow, hf]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmajor x) n)
      (Nat.cast_nonneg _)
  simp_rw [← intervalIntegral.integral_div]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n (_ : ℝ) => A ^ n / (n.factorial : ℝ))
  · intro n
    exact (by fun_prop : Continuous (fun x : ℝ =>
      (t * (G L x).re) ^ n / (n.factorial : ℝ))).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun x hx => hb n x
  · exact Filter.Eventually.of_forall fun x hx => (hexp A).summable
  · exact continuous_const.intervalIntegrable 0 1
  · exact Filter.Eventually.of_forall fun x hx => hexp (t * (G L x).re)

private theorem finite_even_real_sum289 (t : ℝ) (ht : 0 ≤ t) (L K : ℕ) :
    (∑ j ∈ range K,
      (∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) / (2 * j).factorial) ≤
        ∫ x : ℝ in 0..1, Real.exp (t * (G L x).re) := by
  have hs := real_exp_integral_series289 t L
  rw [← hs.tsum_eq]
  have hi : Function.Injective (fun j : ℕ => 2 * j) := by
    intro a b h
    dsimp only at h
    omega
  calc
    _ = ∑ n ∈ (range K).image (fun j => 2 * j),
        (∫ x : ℝ in 0..1, (t * (G L x).re) ^ n) / n.factorial := by
      rw [sum_image (fun a ha b hb h => hi h)]
    _ ≤ _ := hs.summable.sum_le_tsum _ (fun n hn =>
      div_nonneg (real_power_integral_nonneg289 t ht L n) (Nat.cast_nonneg _))

private theorem real_sum_integral_zero289 (L : ℕ) :
    (∫ x : ℝ in 0..1, (G L x).re) = 0 := by
  simp only [G_eq_sum_phase, Complex.re_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_eq_zero
    intro j _
    have he (x : ℝ) : (phase ((2 : ℝ) ^ j * x)).re =
        Real.cos ((2 * Real.pi * (2 : ℝ) ^ j) * x) := by
      unfold phase
      rw [Complex.exp_ofReal_mul_I_re]
      congr 1
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity :
      2 * Real.pi * (2 : ℝ) ^ j ≠ 0)]
    have hs : Real.sin (2 * Real.pi * (2 : ℝ) ^ j) = 0 := by
      convert Real.sin_nat_mul_pi (2 * 2 ^ j) using 1 <;> push_cast <;> ring
    simp [integral_cos, hs]
  · intro j _
    exact (by fun_prop : Continuous (fun x : ℝ => (phase ((2 : ℝ) ^ j * x)).re)).intervalIntegrable _ _

private theorem real_exp_moment_one_le289 (t : ℝ) (L : ℕ) :
    1 ≤ ∫ x : ℝ in 0..1, Real.exp (t * (G L x).re) := by
  have hf : Continuous (fun x : ℝ => 1 + t * (G L x).re) := by fun_prop
  have hg : Continuous (fun x : ℝ => Real.exp (t * (G L x).re)) := by fun_prop
  have hm := intervalIntegral.integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
    (fun x => by linarith [Real.add_one_le_exp (t * (G L x).re)])
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun x : ℝ => t * (G L x).re) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => t * (G L x).re)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    real_sum_integral_zero289] at hm
  simpa using hm

private theorem norm_exp_cutoff289 (t : ℝ) (ht : 0 ≤ t) (L K : ℕ)
    (hK : t * L ≤ K) :
    (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤
      2 * (∑ j ∈ range K,
        (∫ x : ℝ in 0..1, (t * ‖G L x‖) ^ (2 * j)) / (2 * j).factorial) +
          4 * (t * L) ^ (2 * K) / (2 * K).factorial := by
  have hf : Continuous (fun x : ℝ => Real.exp (t * ‖G L x‖)) := by fun_prop
  have hg : Continuous (fun x : ℝ =>
      2 * (∑ j ∈ range K, (t * ‖G L x‖) ^ (2 * j) / (2 * j).factorial) +
        4 * (t * L) ^ (2 * K) / (2 * K).factorial) := by fun_prop
  have hm := intervalIntegral.integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
    (fun x => norm_even_taylor_cutoff289 (t * ‖G L x‖) (t * L)
      (mul_nonneg ht (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_G_le L x) ht) K hK)
  have hs : IntervalIntegrable (fun x : ℝ =>
      2 * ∑ j ∈ range K, (t * ‖G L x‖) ^ (2 * j) / (2 * j).factorial) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ =>
      2 * ∑ j ∈ range K, (t * ‖G L x‖) ^ (2 * j) / (2 * j).factorial)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun _ : ℝ =>
      4 * (t * L) ^ (2 * K) / (2 * K).factorial) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hs hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum] at hm
  · simpa only [intervalIntegral.integral_div, intervalIntegral.integral_const,
      sub_zero, one_smul] using hm
  · intro j _
    exact (by fun_prop : Continuous (fun x : ℝ =>
      (t * ‖G L x‖) ^ (2 * j) / (2 * j).factorial)).intervalIntegrable _ _

private theorem factorial_tail_bounded289 :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 ≤ A →
      4 * A ^ (2 * (2 * ⌊A⌋₊ + 1)) / (2 * (2 * ⌊A⌋₊ + 1)).factorial ≤ B := by
  refine ⟨4, by norm_num, fun A hA => ?_⟩
  let K : ℕ := 2 * ⌊A⌋₊ + 1
  have hKpos : 0 < K := by dsimp [K]; omega
  have hfp : (0 : ℝ) < (2 * K).factorial := by positivity
  change 4 * A ^ (2 * K) / (2 * K).factorial ≤ 4
  rw [div_le_iff₀ hfp]
  suffices hh : A ^ (2 * K) ≤ ((2 * K).factorial : ℝ) by linarith
  by_cases hf : ⌊A⌋₊ = 0
  · have hA1 : A ≤ 1 := by
      have hx := Nat.lt_floor_add_one A
      rw [hf] at hx
      norm_num at hx
      exact hx.le
    have hK : K = 1 := by simp [K, hf]
    rw [hK]
    norm_num
    nlinarith [mul_self_le_mul_self hA hA1]
  · have hK3 : 3 ≤ K := by dsimp [K]; omega
    have hAupper : A ≤ (2 * K : ℕ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hfloor := Nat.lt_floor_add_one A
      have hcast : (3 : ℝ) ≤ K := by exact_mod_cast hK3
      have hKA : 3 * A ≤ 2 * (K : ℝ) := by
        dsimp [K] at *
        push_cast at *
        linarith
      have hmul := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hA
      push_cast
      linarith
    have hroot : 1 ≤ Real.sqrt (2 * Real.pi * (2 * K : ℕ)) := by
      apply Real.le_sqrt_of_sq_le
      have hn : (1 : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast (show 1 ≤ 2 * K by omega)
      nlinarith [Real.pi_gt_three]
    calc
      _ ≤ ((2 * K : ℕ) / Real.exp 1 : ℝ) ^ (2 * K) := pow_le_pow_left₀ hA hAupper _
      _ ≤ Real.sqrt (2 * Real.pi * (2 * K : ℕ)) *
          ((2 * K : ℕ) / Real.exp 1 : ℝ) ^ (2 * K) := by
        exact le_mul_of_one_le_left (by positivity) hroot
      _ ≤ _ := Stirling.le_factorial_stirling (2 * K)

private theorem even_moment_sqrt289 (t : ℝ) (ht : 0 ≤ t) (L j : ℕ) :
    (∫ x : ℝ in 0..1, (t * ‖G L x‖) ^ (2 * j)) ≤
      2 * Real.sqrt ((j : ℝ) + 1) *
        (∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) := by
  have hc : (0 : ℝ) < Nat.centralBinom j := by exact_mod_cast Nat.centralBinom_pos j
  have hp : 0 ≤ ∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _
    exact pow_nonneg (sq_nonneg (t * (G L x).re)) j |>.trans_eq (by rw [pow_mul])
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ ≤ (4 : ℝ) ^ j * (∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) :=
      even_middle_moment289 t ht L j
    _ ≤ (2 * Real.sqrt ((j : ℝ) + 1) * (Nat.centralBinom j : ℝ)) *
        (∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) :=
      mul_le_mul_of_nonneg_right (central_binomial_sqrt289 j) hp
    _ = _ := by ring

private theorem norm_real_moment_comparison289 (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ,
      (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤
        C * (1 + Real.sqrt (t * L)) *
          (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) := by
  obtain ⟨B, hB, htail⟩ := factorial_tail_bounded289
  refine ⟨8 + B, by positivity, fun L => ?_⟩
  let A : ℝ := t * L
  let K : ℕ := 2 * ⌊A⌋₊ + 1
  let E : ℝ := ∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)
  have hA : 0 ≤ A := mul_nonneg ht (Nat.cast_nonneg L)
  have hK : A ≤ (K : ℝ) := by
    have hf := Nat.lt_floor_add_one A
    dsimp [K]
    push_cast
    have hn : (0 : ℝ) ≤ ⌊A⌋₊ := Nat.cast_nonneg _
    linarith
  have hE : 1 ≤ E := real_exp_moment_one_le289 t L
  have hsum : (∑ j ∈ range K,
      (∫ x : ℝ in 0..1, (t * ‖G L x‖) ^ (2 * j)) / (2 * j).factorial) ≤
        2 * Real.sqrt (K : ℝ) * E := by
    calc
      _ ≤ ∑ j ∈ range K, (2 * Real.sqrt (K : ℝ)) *
          ((∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) / (2 * j).factorial) := by
        apply sum_le_sum
        intro j hj
        have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.mp hj
        have hp : 0 ≤ ∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j) := by
          apply intervalIntegral.integral_nonneg (by norm_num)
          intro x _
          exact pow_nonneg (sq_nonneg (t * (G L x).re)) j |>.trans_eq (by rw [pow_mul])
        have hm := (even_moment_sqrt289 t ht L j).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hjK) (by norm_num)) hp)
        simpa [mul_div_assoc] using div_le_div_of_nonneg_right hm
          (Nat.cast_nonneg (2 * j).factorial)
      _ = (2 * Real.sqrt (K : ℝ)) * (∑ j ∈ range K,
          (∫ x : ℝ in 0..1, (t * (G L x).re) ^ (2 * j)) / (2 * j).factorial) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_even_real_sum289 t ht L K) (by positivity)
  have hc := norm_exp_cutoff289 t ht L K hK
  have hb := htail A hA
  have hs : Real.sqrt (K : ℝ) ≤ 2 * (1 + Real.sqrt A) := cutoff_sqrt289 A hA
  have hR : 1 ≤ 1 + Real.sqrt A := by linarith [Real.sqrt_nonneg A]
  have hRE : 1 ≤ (1 + Real.sqrt A) * E := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ E by linarith)
  have hBm := mul_le_mul_of_nonneg_left hRE hB
  change (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤ (8 + B) * (1 + Real.sqrt A) * E
  change 4 * A ^ (2 * K) / (2 * K).factorial ≤ B at hb
  nlinarith

private theorem sqrt_prefactor_absorbed289 (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ,
      1 + Real.sqrt (t * L) ≤ B * Real.exp (δ * L) := by
  refine ⟨2 + t / δ, by positivity, fun L => ?_⟩
  have hx : 0 ≤ t * (L : ℝ) := mul_nonneg ht (Nat.cast_nonneg L)
  have hs : Real.sqrt (t * L) ≤ 1 + t * L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (t * (L : ℝ))]
  have he : 1 ≤ Real.exp (δ * L) := Real.one_le_exp_iff.mpr (by positivity)
  have hd : δ * (L : ℝ) ≤ Real.exp (δ * L) := by
    linarith [Real.add_one_le_exp (δ * L)]
  have hm := mul_le_mul_of_nonneg_left hd (div_nonneg ht hδ.le)
  have hc : t / δ * (δ * (L : ℝ)) = t * L := by field_simp [hδ.ne']
  rw [hc] at hm
  nlinarith

private theorem taylor_cos_identity289 (t : ℚ) (x : ℝ) :
    (∑ n ∈ range 13, (((t : ℝ) * Real.cos x) ^ n) / n.factorial) =
      ∑ j : Fin 13, (taylorCosCoeff125 12 t j : ℝ) * Real.cos ((j : ℝ) * x) := by
  have hp (y : ℝ) :
      (∑ n ∈ range 13, (t : ℝ) ^ n * y ^ n / n.factorial) =
        ∑ j : Fin 13, (taylorCosCoeff125 12 t j : ℝ) *
          (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval y := by
    have hT2 := Polynomial.Chebyshev.T_add_two ℝ (0 : ℤ)
    norm_num only [Int.reduceAdd] at hT2
    have hT3 := Polynomial.Chebyshev.T_add_two ℝ (1 : ℤ)
    norm_num only [Int.reduceAdd] at hT3
    have hT4 := Polynomial.Chebyshev.T_add_two ℝ (2 : ℤ)
    norm_num only [Int.reduceAdd] at hT4
    have hT5 := Polynomial.Chebyshev.T_add_two ℝ (3 : ℤ)
    norm_num only [Int.reduceAdd] at hT5
    have hT6 := Polynomial.Chebyshev.T_add_two ℝ (4 : ℤ)
    norm_num only [Int.reduceAdd] at hT6
    have hT7 := Polynomial.Chebyshev.T_add_two ℝ (5 : ℤ)
    norm_num only [Int.reduceAdd] at hT7
    have hT8 := Polynomial.Chebyshev.T_add_two ℝ (6 : ℤ)
    norm_num only [Int.reduceAdd] at hT8
    have hT9 := Polynomial.Chebyshev.T_add_two ℝ (7 : ℤ)
    norm_num only [Int.reduceAdd] at hT9
    have hT10 := Polynomial.Chebyshev.T_add_two ℝ (8 : ℤ)
    norm_num only [Int.reduceAdd] at hT10
    have hT11 := Polynomial.Chebyshev.T_add_two ℝ (9 : ℤ)
    norm_num only [Int.reduceAdd] at hT11
    have hT12 := Polynomial.Chebyshev.T_add_two ℝ (10 : ℤ)
    norm_num only [Int.reduceAdd] at hT12
    norm_num [Fin.sum_univ_succ, Finset.sum_range_succ, taylorCosCoeff125, Nat.choose]
    simp only [hT12, hT11, hT10, hT9, hT8, hT7, hT6, hT5, hT4, hT3, hT2,
      Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
    ring
  simpa only [mul_pow, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast] using hp (Real.cos x)

private theorem taylor_remainder289 (t : ℚ) (ht : 0 ≤ (t : ℝ)) (ht7 : (t : ℝ) ≤ 7)
    (x : ℝ) (hx : |x| ≤ (t : ℝ)) :
    Real.exp x ≤ (∑ n ∈ range 13, x ^ n / n.factorial) +
      2 * (t : ℝ) ^ 13 / (13).factorial := by
  have hratio : ‖(x : ℂ)‖ / (Nat.succ 13 : ℕ) ≤ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.succ 13 : ℕ))]
    norm_num only [Nat.succ_eq_add_one, Nat.cast_ofNat]
    linarith
  have hz := Complex.exp_bound' (x := (x : ℂ)) (n := 13) hratio
  have he : ((Real.exp x - ∑ n ∈ range 13, x ^ n / n.factorial : ℝ) : ℂ) =
      Complex.exp (x : ℂ) - ∑ n ∈ range 13, (x : ℂ) ^ n / n.factorial := by
    push_cast
    rfl
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at hz
  have hu := (abs_le.mp hz).2
  have hp := pow_le_pow_left₀ (abs_nonneg x) hx 13
  have hd : (0 : ℝ) < (13).factorial := by positivity
  have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hd.le) (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Complex.norm_real, Real.norm_eq_abs] at hu
  simp only [mul_div_assoc] at *
  linarith

private theorem taylor_exp_majorant289 (t : ℚ) (ht : 0 ≤ (t : ℝ)) (ht7 : (t : ℝ) ≤ 7)
    (b : Fin 13 → ℚ)
    (hdq : ∀ j : Fin 13, 0 ≤ b j - taylorCosCoeff125 12 t j)
    (hbudget : 2 * t ^ 13 / (13).factorial +
      (∑ j : Fin 13, if j = 0 then 0 else b j - taylorCosCoeff125 12 t j) ≤
        b 0 - taylorCosCoeff125 12 t 0) (x : ℝ) :
    Real.exp ((t : ℝ) * Real.cos x) ≤
      ∑ j : Fin 13, (b j : ℝ) * Real.cos ((j : ℝ) * x) := by
  let d (j : Fin 13) : ℝ := (b j : ℝ) - taylorCosCoeff125 12 t j
  have hd : ∀ j : Fin 13, 0 ≤ d j := by
    intro j
    dsimp [d]
    exact_mod_cast hdq j
  have hbudgetR : 2 * (t : ℝ) ^ 13 / (13).factorial +
      (∑ j : Fin 13, if j = 0 then 0 else d j) ≤ d 0 := by
    dsimp [d]
    have hb := Rat.cast_mono (K := ℝ) hbudget
    push_cast at hb
    simpa only [apply_ite, Rat.cast_zero, Rat.cast_sub] using hb
  have hsum : d 0 ≤ (∑ j : Fin 13, d j * Real.cos ((j : ℝ) * x)) +
      ∑ j : Fin 13, if j = 0 then 0 else d j := by
    calc
      d 0 = ∑ j : Fin 13, if j = 0 then d 0 else 0 := by simp
      _ ≤ ∑ j : Fin 13, (d j * Real.cos ((j : ℝ) * x) + if j = 0 then 0 else d j) := by
        apply sum_le_sum
        intro j _
        by_cases hj : j = 0
        · subst j
          simp
        · simp only [if_neg hj]
          have hh := Real.neg_one_le_cos ((j : ℝ) * x)
          have hm := mul_nonneg (hd j) (by linarith : 0 ≤ Real.cos ((j : ℝ) * x) + 1)
          nlinarith
      _ = _ := sum_add_distrib
  have habs : |(t : ℝ) * Real.cos x| ≤ (t : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) ht
  have hm := taylor_remainder289 t ht ht7 ((t : ℝ) * Real.cos x) habs
  rw [taylor_cos_identity289] at hm
  have he : (∑ j : Fin 13, (b j : ℝ) * Real.cos ((j : ℝ) * x)) =
      (∑ j : Fin 13, (taylorCosCoeff125 12 t j : ℝ) * Real.cos ((j : ℝ) * x)) +
      ∑ j : Fin 13, d j * Real.cos ((j : ℝ) * x) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [d]
    ring
  rw [he]
  linarith

private theorem integral_branches289 {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, f x) =
      1 / (n : ℝ) * ∫ β in (0 : ℝ)..1, ∑ r ∈ range n, f ((β + r) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun r : ℕ => (r : ℝ) / n) (n := n)
    (fun k hk => hf.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, div_self hn0] at hsum
  have hbranch (r : ℕ) : (∫ β in (0 : ℝ)..1, f ((β + r) / n)) =
      (n : ℝ) * ∫ x in (r : ℝ) / n..((r : ℝ) + 1) / n, f x := by
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_div_add f hn0]
    simp only [zero_div, zero_add, smul_eq_mul]
    congr 1
    congr 1 <;> ring
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [hbranch]
    rw [← Finset.mul_sum]
    rw [show (∑ r ∈ range n, ∫ x in (r : ℝ) / n..((r : ℝ) + 1) / n, f x) =
      ∫ x in (0 : ℝ)..1, f x by simpa only [Nat.cast_add, Nat.cast_one] using hsum]
    field_simp
  · intro r hr
    exact (hf.comp (by fun_prop)).intervalIntegrable _ _

private theorem transfer_iterate289 {ι : Type*} [Fintype ι] (U : ι → ι → ℝ)
    (w : ι → ℝ) (r C : ℝ) (v : ℕ → ι → ℝ)
    (hU : ∀ i j, 0 ≤ U i j) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hbase : ∀ i, v 0 i ≤ C * w i)
    (hstep : ∀ L i, v (L + 1) i = ∑ j, U i j * v L j)
    (hcert : ∀ i, (∑ j, U i j * w j) ≤ r * w i) (L : ℕ) (i : ι) :
    v L i ≤ C * r ^ L * w i := by
  induction L generalizing i with
  | zero => simpa using hbase i
  | succ L ih =>
    rw [hstep]
    calc
      _ ≤ ∑ j, U i j * (C * r ^ L * w j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hU i j)
      _ = (C * r ^ L) * ∑ j, U i j * w j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ (C * r ^ L) * (r * w i) :=
        mul_le_mul_of_nonneg_left (hcert i) (mul_nonneg hC (pow_nonneg hr L))
      _ = C * r ^ (L + 1) * w i := by rw [pow_succ]; ring

private theorem uncond_transfer289
    (t R : ℚ) (b : Fin 13 → ℚ) (U : Fin 12 → Fin 12 → ℚ)
    (m : Fin 12 → Fin 13 → Fin 12 → ℚ) (w : Fin 12 → ℚ) (δ : ℝ)
    (ht : 0 < t) (hR : 0 < R) (hδ : 0 < δ)
    (hmajor : ∀ x : ℝ, Real.exp ((t : ℝ) * Real.cos x) ≤
      ∑ n : Fin 13, (b n : ℝ) * Real.cos ((n : ℝ) * x))
    (hU : ∀ i j, 0 ≤ U i j) (hw0 : w 0 = 1) (hw : ∀ j, 0 < w j)
    (hcert : ∀ i, (∑ j, U i j * w j) ≤ R * w i)
    (hmodes : ∀ i j, U i j = ∑ k : Fin 13, b k * m i k j)
    (hmroute : ∀ i : Fin 12, ∀ k : Fin 13, ∀ j : Fin 12,
      m i k j = if Even ((i : ℕ) + (k : ℕ)) then
        ((if (j : ℕ) = ((i : ℕ) + (k : ℕ)) / 2 then 1 else 0) +
          (if (j : ℕ) = Int.natAbs ((i : ℤ) - k) / 2 then 1 else 0)) / 2 else 0)
    (hfreq : ∀ i : Fin 12, ∀ k : Fin 13,
      Even ((i : ℕ) + (k : ℕ)) →
        ((i : ℕ) + (k : ℕ)) / 2 < 12 ∧ Int.natAbs ((i : ℤ) - k) / 2 < 12 ∧
          2 * (((i : ℕ) + (k : ℕ)) / 2) = (i : ℕ) + (k : ℕ) ∧
            ((i : ℤ) - k = 2 * (Int.natAbs ((i : ℤ) - k) / 2 : ℕ) ∨
              (i : ℤ) - k = -(2 * (Int.natAbs ((i : ℤ) - k) / 2 : ℕ) : ℤ))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℕ,
      (∫ x : ℝ in 0..1, Real.exp ((t : ℝ) * ‖G L x‖)) ≤
        A * Real.exp ((Real.log (R : ℝ) + δ) * L) := by
  let P : ℝ → ℝ := fun x => ∑ n : Fin 13, (b n : ℝ) * Real.cos ((n : ℝ) * x)
  let V : ℕ → Fin 12 → ℝ := fun L i =>
    ∫ x : ℝ in 0..1, Real.cos (2 * Real.pi * (i : ℝ) * x) *
      ∏ j ∈ range L, P (2 * Real.pi * (2 : ℝ) ^ j * x)
  have hmajorP : ∀ x : ℝ, Real.exp ((t : ℝ) * Real.cos x) ≤ P x := by
    simpa only [P] using hmajor
  have hPperiod (x : ℝ) (r : ℕ) : P (x + r * (2 * Real.pi)) = P x := by
    dsimp only [P]
    apply sum_congr rfl
    intro j _
    congr 1
    convert Real.cos_add_nat_mul_two_pi ((j : ℝ) * x) ((j : ℕ) * r) using 1 <;>
      push_cast <;> ring
  have hbranch (L r : ℕ) (x : ℝ) :
      (∏ j ∈ range (L + 1), P (2 * Real.pi * (2 : ℝ) ^ j * ((x + r) / 2))) =
        P (2 * Real.pi * ((x + r) / 2)) *
          ∏ j ∈ range L, P (2 * Real.pi * (2 : ℝ) ^ j * x) := by
    rw [prod_range_succ']
    simp only [pow_zero, mul_one]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j _
    rw [show 2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((x + r) / 2) =
      2 * Real.pi * (2 : ℝ) ^ j * x + ((2 ^ j * r : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast
        rw [pow_succ]
        ring]
    exact hPperiod _ _
  have hVhalf (L : ℕ) (i : Fin 12) :
      V (L + 1) i = ∫ x : ℝ in 0..1,
        ((Real.cos (2 * Real.pi * (i : ℝ) * (x / 2)) * P (2 * Real.pi * (x / 2)) +
          Real.cos (2 * Real.pi * (i : ℝ) * ((x + 1) / 2)) *
            P (2 * Real.pi * ((x + 1) / 2))) / 2) *
          ∏ j ∈ range L, P (2 * Real.pi * (2 : ℝ) ^ j * x) := by
    dsimp only [V]
    have hf : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (i : ℝ) * x) *
        ∏ j ∈ range (L + 1), P (2 * Real.pi * (2 : ℝ) ^ j * x)) := by
      dsimp only [P]
      fun_prop
    rw [integral_branches289 hf 2 (by norm_num)]
    simp only [sum_range_succ, sum_range_zero, sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    have h0 := hbranch L 0 x
    have h1 := hbranch L 1 x
    simp only [Nat.cast_zero, Nat.cast_one, add_zero] at h0 h1
    rw [h0, h1]
    ring
  have hcos_product (n j : ℕ) (x : ℝ) :
      (Real.cos (n * x) * Real.cos (j * x) +
        Real.cos (n * (x + Real.pi)) * Real.cos (j * (x + Real.pi))) / 2 =
        (1 + (-1 : ℝ) ^ (n + j)) / 4 *
          (Real.cos ((n + j : ℕ) * x) + Real.cos (((n : ℝ) - j) * x)) := by
    have hn : Real.cos (n * (x + Real.pi)) = (-1 : ℝ) ^ n * Real.cos (n * x) := by
      rw [mul_add, Real.cos_add_nat_mul_pi]
    have hj : Real.cos (j * (x + Real.pi)) = (-1 : ℝ) ^ j * Real.cos (j * x) := by
      rw [mul_add, Real.cos_add_nat_mul_pi]
    have hp : Real.cos (n * x) * Real.cos (j * x) =
        (Real.cos ((n + j : ℕ) * x) + Real.cos (((n : ℝ) - j) * x)) / 2 := by
      rw [show ((n + j : ℕ) : ℝ) * x = n * x + j * x by push_cast; ring,
        show ((n : ℝ) - j) * x = n * x - j * x by ring]
      rw [Real.cos_add, Real.cos_sub]
      ring
    calc
      _ = (1 + (-1 : ℝ) ^ (n + j)) * (Real.cos (n * x) * Real.cos (j * x)) / 2 := by
        rw [hn, hj, pow_add]
        ring
      _ = _ := by rw [hp]; ring
  have hroute (q : ℕ) (hq : q < 12) (x : ℝ) :
      (∑ j : Fin 12, (if (j : ℕ) = q then (1 : ℝ) else 0) * Real.cos (2 * (j : ℝ) * x)) =
        Real.cos (2 * (q : ℝ) * x) := by
    rw [sum_eq_single (⟨q, hq⟩ : Fin 12)]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ q := fun h => hj (Fin.ext h)
      simp [hne]
    · simp
  have hmode_cos (i : Fin 12) (k : Fin 13) (x : ℝ) :
      (Real.cos ((i : ℝ) * x) * Real.cos ((k : ℝ) * x) +
        Real.cos ((i : ℝ) * (x + Real.pi)) * Real.cos ((k : ℝ) * (x + Real.pi))) / 2 =
          ∑ j : Fin 12, (m i k j : ℝ) * Real.cos (2 * (j : ℝ) * x) := by
    rw [hcos_product, neg_one_pow_eq_ite]
    by_cases hp : Even ((i : ℕ) + (k : ℕ))
    · rw [if_pos hp]
      obtain ⟨hq, hr, hplus, hsign⟩ := hfreq i k hp
      let q := ((i : ℕ) + (k : ℕ)) / 2
      let r := Int.natAbs ((i : ℤ) - k) / 2
      have hm (j : Fin 12) : (m i k j : ℝ) =
          ((if (j : ℕ) = q then 1 else 0) + (if (j : ℕ) = r then 1 else 0)) / 2 := by
        rw [hmroute i k j, if_pos hp]
        dsimp [q, r]
        split_ifs <;> norm_num
      have hs : (∑ j : Fin 12, (m i k j : ℝ) * Real.cos (2 * (j : ℝ) * x)) =
          (Real.cos (2 * (q : ℝ) * x) + Real.cos (2 * (r : ℝ) * x)) / 2 := by
        simp_rw [hm]
        calc
          _ = ((∑ j : Fin 12, (if (j : ℕ) = q then (1 : ℝ) else 0) *
                Real.cos (2 * (j : ℝ) * x)) +
              (∑ j : Fin 12, (if (j : ℕ) = r then (1 : ℝ) else 0) *
                Real.cos (2 * (j : ℝ) * x))) / 2 := by
            rw [← sum_add_distrib, sum_div]
            apply sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [hroute q hq x, hroute r hr x]
      have hcplus : Real.cos (2 * (q : ℝ) * x) = Real.cos (((i : ℕ) + (k : ℕ) : ℕ) * x) := by
        have he : 2 * (q : ℝ) = ((i : ℕ) + (k : ℕ) : ℕ) := by exact_mod_cast hplus
        rw [he]
      have hcminus : Real.cos (2 * (r : ℝ) * x) = Real.cos (((i : ℝ) - k) * x) := by
        rcases hsign with h | h
        · have he : (i : ℝ) - k = 2 * (r : ℝ) := by
            have hR := congrArg (fun z : ℤ => (z : ℝ)) h
            simpa only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
              Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, r] using hR
          rw [he]
        · have he : (i : ℝ) - k = -(2 * (r : ℝ)) := by
            have hR := congrArg (fun z : ℤ => (z : ℝ)) h
            simpa only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
              Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, r] using hR
          rw [he, neg_mul, Real.cos_neg]
      rw [hs, hcplus, hcminus]
      ring
    · simp [hmroute, hp]
  have htransfer_cos (i : Fin 12) (y : ℝ) :
      (Real.cos ((i : ℝ) * y) * P y +
        Real.cos ((i : ℝ) * (y + Real.pi)) * P (y + Real.pi)) / 2 =
          ∑ j : Fin 12, (U i j : ℝ) * Real.cos (2 * (j : ℝ) * y) := by
    have he :
        (Real.cos ((i : ℝ) * y) * P y +
          Real.cos ((i : ℝ) * (y + Real.pi)) * P (y + Real.pi)) / 2 =
        ∑ k : Fin 13, (b k : ℝ) *
          ((Real.cos ((i : ℝ) * y) * Real.cos ((k : ℝ) * y) +
            Real.cos ((i : ℝ) * (y + Real.pi)) *
              Real.cos ((k : ℝ) * (y + Real.pi))) / 2) := by
      simp only [P, mul_sum, ← sum_add_distrib, sum_div]
      apply sum_congr rfl
      intro k _
      ring
    rw [he]
    simp_rw [hmode_cos, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [hmodes]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  have hVrec (L : ℕ) (i : Fin 12) :
      V (L + 1) i = ∑ j : Fin 12, (U i j : ℝ) * V L j := by
    rw [hVhalf]
    have hpoint (x : ℝ) :
        (Real.cos (2 * Real.pi * (i : ℝ) * (x / 2)) * P (2 * Real.pi * (x / 2)) +
          Real.cos (2 * Real.pi * (i : ℝ) * ((x + 1) / 2)) *
            P (2 * Real.pi * ((x + 1) / 2))) / 2 =
          ∑ j : Fin 12, (U i j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * x) := by
      convert htransfer_cos i (Real.pi * x) using 1 <;> congr 1 <;> try ring
      funext j
      congr 1
      congr 1
      ring
    simp_rw [hpoint, sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro j _
      dsimp only [V]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext x
      ring
    · intro j _
      have hcont : Continuous (fun x : ℝ =>
          ((U i j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * x)) *
            ∏ k ∈ range L, P (2 * Real.pi * (2 : ℝ) ^ k * x)) := by
        dsimp only [P]
        fun_prop
      exact hcont.intervalIntegrable _ _
  have hV0 (i : Fin 12) : V 0 i = if i = 0 then 1 else 0 := by
    dsimp only [V]
    simp only [range_zero, prod_empty, mul_one]
    by_cases hi : i = 0
    · simp [hi]
    · have hn : (i : ℝ) ≠ 0 := by
        exact_mod_cast (show (i : ℕ) ≠ 0 from fun h => hi (Fin.ext h))
      rw [intervalIntegral.integral_comp_mul_left Real.cos
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn)]
      have hs : Real.sin (2 * Real.pi * (i : ℝ)) = 0 := by
        convert Real.sin_nat_mul_pi (2 * (i : ℕ)) using 1 <;> push_cast <;> ring
      simp [integral_cos, hs, hi]
  have hrealmajor (L : ℕ) :
      (∫ x : ℝ in 0..1, Real.exp ((t : ℝ) * (G L x).re)) ≤ V L 0 := by
    have he (x : ℝ) :
        Real.exp ((t : ℝ) * (G L x).re) =
          ∏ j ∈ range L,
            Real.exp ((t : ℝ) * Real.cos (2 * Real.pi * (2 : ℝ) ^ j * x)) := by
      rw [G_eq_sum_phase, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      unfold phase
      rw [Complex.exp_ofReal_mul_I_re]
      congr 3
      ring
    have hf : Continuous (fun x : ℝ => Real.exp ((t : ℝ) * (G L x).re)) := by
      fun_prop
    have hg : Continuous (fun x : ℝ =>
        ∏ j ∈ range L, P (2 * Real.pi * (2 : ℝ) ^ j * x)) := by
      dsimp only [P]
      fun_prop
    dsimp only [V]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, one_mul]
    apply intervalIntegral.integral_mono (by norm_num)
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro x
    dsimp only
    rw [he]
    exact Finset.prod_le_prod₀ (fun j _ => Real.exp_nonneg _)
      (fun j _ => hmajorP (2 * Real.pi * (2 : ℝ) ^ j * x))
  have hUr : ∀ i j, (0 : ℝ) ≤ (U i j : ℝ) := by
    intro i j
    exact_mod_cast hU i j
  have hcertR : ∀ i, (∑ j, (U i j : ℝ) * (w j : ℝ)) ≤ (R : ℝ) * (w i : ℝ) := by
    intro i
    exact_mod_cast hcert i
  have hbase : ∀ i, V 0 i ≤ (1 : ℝ) * (w i : ℝ) := by
    intro i
    rw [hV0]
    by_cases hi : i = 0
    · subst i
      simp [hw0]
    · simp only [if_neg hi, one_mul]
      exact_mod_cast (hw i).le
  have hRr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hw0R : ((w 0 : ℚ) : ℝ) = 1 := by exact_mod_cast hw0
  have hiter (L : ℕ) : V L 0 ≤ (R : ℝ) ^ L := by
    simpa only [hw0R, one_mul, mul_one] using transfer_iterate289
      (fun i j => (U i j : ℝ)) (fun i => (w i : ℝ)) (R : ℝ) 1 V
      hUr hRr.le (by norm_num) hbase hVrec hcertR L 0
  have hreal (L : ℕ) :
      (∫ x : ℝ in 0..1, Real.exp ((t : ℝ) * (G L x).re)) ≤ (R : ℝ) ^ L :=
    (hrealmajor L).trans (hiter L)
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨C, hC, hcomp⟩ := norm_real_moment_comparison289 (t : ℝ) htR.le
  obtain ⟨B, hB, habs⟩ := sqrt_prefactor_absorbed289 (t : ℝ) δ htR.le hδ
  refine ⟨C * B, mul_nonneg hC hB, fun L => ?_⟩
  calc
    _ ≤ C * (1 + Real.sqrt ((t : ℝ) * L)) *
        (∫ x : ℝ in 0..1, Real.exp ((t : ℝ) * (G L x).re)) := hcomp L
    _ ≤ C * (1 + Real.sqrt ((t : ℝ) * L)) * (R : ℝ) ^ L :=
      mul_le_mul_of_nonneg_left (hreal L) (by positivity)
    _ ≤ C * (B * Real.exp (δ * L)) * (R : ℝ) ^ L := by
      gcongr
      exact habs L
    _ = C * B * (Real.exp (δ * L) * Real.exp (Real.log (R : ℝ) * L)) := by
      have hp : (R : ℝ) ^ L = Real.exp (Real.log (R : ℝ) * L) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hRr]
      rw [hp]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

set_option maxHeartbeats 1000000 in
private theorem uncond_log_radius_upper289 :
    Real.log ((1627963047495118987 / 1000000000000000000 : ℚ) : ℝ) < 0.487329569225 := by
  have hr : ((1627963047495118987 / 1000000000000000000 : ℚ) : ℝ) ≤
      (1.62796304749512 : ℝ) := by norm_num
  have hp : (0 : ℝ) < ((1627963047495118987 / 1000000000000000000 : ℚ) : ℝ) := by norm_num
  have hm := Real.log_le_log hp hr
  have h := Real.sum_range_sub_log_div_le
    (x := (7849538093689 / 32849538093689 : ℝ)) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at h
  have hh := (abs_le.mp h).2
  linarith

private theorem uncond_pressure289 :
    Real.log ((1627963047495118987 / 1000000000000000000 : ℚ) : ℝ) +
      (109 / 154 : ℝ) * Real.log 2 + 0.0000000001 <
        ((56896313 / 50000000 : ℚ) : ℝ) * 0.8594 := by
  have h1 := log_two_upper125
  have h2 := uncond_log_radius_upper289
  norm_num at *
  linarith

/-- LEAF. P0024 page 6 Section 3 unconditional limit.
The majorant and finite matrix calculation must give the strict pressure gap. -/
theorem pt_lambda_uncond_certificate289 :
    ∃ t A b : ℝ, 0 < t ∧ 0 ≤ A ∧
      b < t * 0.8594 - (109 / 154) * Real.log 2 ∧
      ∀ L : ℕ, (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤
        A * Real.exp (b * L) := by
  let t : ℚ := 56896313 / 50000000
  let R : ℚ := 1627963047495118987 / 1000000000000000000
  let b : Fin 13 → ℚ :=
    ![(337719798412754683 / 250000000000000000),
      (1332320243198081443 / 1000000000000000000),
      (22505924729641739 / 62500000000000000),
      (66527165624609069 / 1000000000000000000),
      (9313721888690501 / 1000000000000000000),
      (262150918744057 / 250000000000000000),
      (24669977748937 / 250000000000000000),
      (7974792794561 / 1000000000000000000),
      (141160483387 / 250000000000000000),
      (17775845259 / 500000000000000000),
      (2016993991 / 1000000000000000000),
      (50672187 / 500000000000000000),
      (2402551 / 500000000000000000)]
  let bi : ℤ → ℚ := fun n =>
    if h : 0 ≤ n ∧ n < 13 then b ⟨n.toNat, by omega⟩ else 0
  let U : Fin 12 → Fin 12 → ℚ := fun i j =>
    (bi (2 * (j : ℤ) - i) + bi (2 * (j : ℤ) + i) +
      if j = 0 then 0 else bi ((i : ℤ) - 2 * j)) / 2
  let m : Fin 12 → Fin 13 → Fin 12 → ℚ := fun i k j =>
    ((if (k : ℤ) = 2 * (j : ℤ) - i then 1 else 0) +
      (if (k : ℤ) = 2 * (j : ℤ) + i then 1 else 0) +
      (if j = 0 then 0 else if (k : ℤ) = (i : ℤ) - 2 * j then 1 else 0)) / 2
  let w : Fin 12 → ℚ :=
    ![(1 / 1),
      (29916120604783103 / 40000000000000000),
      (826776642709753707 / 1000000000000000000),
      (339592407737864921 / 500000000000000000),
      (106152575965119081 / 125000000000000000),
      (81175699989577993 / 125000000000000000),
      (47062245370355707 / 62500000000000000),
      (328035519773979767 / 500000000000000000),
      (856180536564147277 / 1000000000000000000),
      (321490210166929469 / 500000000000000000),
      (719945679917973647 / 1000000000000000000),
      (605115851628230117 / 1000000000000000000)]
  have ht : 0 < t := by norm_num [t]
  have hR : 0 < R := by norm_num [R]
  obtain ⟨A, hA, hm⟩ := uncond_transfer289 t R b U m w 0.0000000001 ht hR (by norm_num)
    (by
      intro x
      exact taylor_exp_majorant289 t (by norm_num [t]) (by norm_num [t]) b
        (by set_option maxRecDepth 4000 in set_option maxHeartbeats 3000000 in decide +kernel)
        (by set_option maxRecDepth 4000 in set_option maxHeartbeats 3000000 in decide +kernel) x)
    (by set_option maxRecDepth 4000 in set_option maxHeartbeats 3000000 in decide +kernel)
    (by norm_num [w])
    (by set_option maxRecDepth 4000 in set_option maxHeartbeats 3000000 in decide +kernel)
    (by set_option maxRecDepth 4000 in set_option maxHeartbeats 3000000 in decide +kernel)
    (by set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in decide +kernel)
    (by set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in decide +kernel)
    (by set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in decide +kernel)
  refine ⟨(t : ℝ), A, Real.log (R : ℝ) + 0.0000000001, by exact_mod_cast ht, hA, ?_, hm⟩
  have hp := uncond_pressure289
  dsimp [t, R]
  linarith

/-- Assembly of P0024 page 6 Section 3, exactly the cited unconditional limit.
CONDITIONAL ON the open numerical moment certificate. -/
theorem pt_lambda_uncond_decomposed289 : LambdaOK (109 / 154) 0.8594 := by
  obtain ⟨t, A, b, ht, hA, hgap, hm⟩ := pt_lambda_uncond_certificate289
  have hgap_real : (109 / 154 : ℝ) * Real.log 2 < t * 0.8594 - b := by linarith
  have hpos : 0 ≤ t * 0.8594 - b := by
    calc
      0 ≤ (109 / 154 : ℝ) * Real.log 2 := by positivity
      _ ≤ t * 0.8594 - b := by linarith
  apply lambdaOK_of_exp_decay hA hpos hgap_real
  intro N _
  exact large_values_of_norm_moment125 ht hm N

end LeanLab.PlattTrudgian2014

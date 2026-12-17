import LeanLab.PNTPort.LargeSieve.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Montgomery pages 64 to 68. The proof uses the finite Gram matrix estimate
and the ordinate spacing bound. The large values theorem takes the smoothed
kernel estimate of display 8.18 as an explicit input.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped InnerProductSpace

/-- Montgomery 1971 pages 5 and 64, Lemmas 1.5 and 8.1. A uniform bound for the
rows of the Gram matrix in absolute value bounds the sum of squared inner products. -/
theorem montgomery_bombieri_task855 {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Finset ι) (v : ι → E) (a : E) (K : ℝ) (hK : 0 ≤ K)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖⟪v i, v j⟫_ℂ‖ ≤ K) :
    ∑ i ∈ S, ‖⟪v i, a⟫_ℂ‖ ^ 2 ≤ K * ‖a‖ ^ 2 := by
  let b i := ⟪v i, a⟫_ℂ
  let w := ∑ i ∈ S, b i • v i
  let X := ∑ i ∈ S, ‖b i‖ ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hwi : ⟪w, a⟫_ℂ = (X : ℂ) := by
    simp only [w, X, sum_inner, inner_smul_left, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    change (starRingEnd ℂ) (b i) * b i = _
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hs : X ≤ ‖w‖ * ‖a‖ := by
    simpa [hwi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX] using
      (norm_inner_le_norm (𝕜 := ℂ) w a)
  have hw : ‖w‖ ^ 2 ≤ K * X := by
    calc
      ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [norm_pow, Complex.norm_real]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖b i‖ * ‖b j‖ * ‖⟪v i, v j⟫_ℂ‖ := by
        dsimp only [w]
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
        exact sum_le_sum fun j _ => by rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
      _ ≤ ∑ i ∈ S, ‖b i‖ ^ 2 * ∑ j ∈ S, ‖⟪v i, v j⟫_ℂ‖ :=
        LeanLab.PNTPort.LargeSieve.sum_sum_mul_le S (fun i => ‖b i‖)
          (fun i j => ‖⟪v i, v j⟫_ℂ‖) (fun _ _ => norm_nonneg _)
          (fun i j => norm_inner_symm (𝕜 := ℂ) (v i) (v j))
      _ ≤ K * X := by
        change _ ≤ K * ∑ i ∈ S, ‖b i‖ ^ 2
        rw [mul_sum]
        exact sum_le_sum fun i hi => by
          rw [mul_comm K]
          exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
  rcases hX.eq_or_lt with hzero | hpos
  · exact hzero.ge.trans (by positivity)
  · apply le_of_mul_le_mul_left _ hpos
    calc X * X = X ^ 2 := (pow_two X).symm
         _ ≤ (‖w‖ * ‖a‖) ^ 2 := pow_le_pow_left₀ hX hs 2
         _ = ‖w‖ ^ 2 * ‖a‖ ^ 2 := mul_pow _ _ _
         _ ≤ (K * X) * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
         _ = X * (K * ‖a‖ ^ 2) := by ring

#print axioms montgomery_bombieri_task855

/-- The ordinate spacing used in Montgomery page 68 bounds one side of a row. -/
private theorem montgomery_spacing_half_task855 {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (∑ i ∈ S, (1 + x i)⁻¹ ^ 2) ≤ 1 + δ⁻¹ := by
  classical
  let k i := ⌊x i / δ⌋₊
  have hinj : Set.InjOn k S := by
    intro i hi j hj hij
    by_contra hne
    have hf (j : ι) (hj : j ∈ S) : (⌊x j / δ⌋₊ : ℤ) = ⌊x j / δ⌋ :=
      Int.natCast_floor_eq_floor (div_nonneg (hx j hj) hδ.le)
    have hh : ⌊x i / δ⌋ = ⌊x j / δ⌋ := by
      rw [← hf i hi, ← hf j hj]
      exact_mod_cast hij
    have hsmall := Int.abs_sub_lt_one_of_floor_eq_floor hh
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hsmall
    exact hsmall.not_ge (hsep i hi j hj hne)
  let f (n : ℕ) := (1 + (n : ℝ) * δ)⁻¹
  have hf (n : ℕ) : 0 < f n := by dsimp [f]; positivity
  have hmain : ∑ i ∈ S, (1 + x i)⁻¹ ^ 2 ≤ ∑ n ∈ S.image k, f n ^ 2 := by
    rw [sum_image hinj]
    refine sum_le_sum fun i hi => ?_
    have hxi := hx i hi
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    change (1 + x i)⁻¹ ≤ (1 + (k i : ℝ) * δ)⁻¹
    apply inv_anti₀ (by positivity)
    have hfloor : (k i : ℝ) ≤ x i / δ := Nat.floor_le (div_nonneg hxi hδ.le)
    linarith [(le_div_iff₀ hδ).mp hfloor]
  let N := (S.image k).sup id
  have hsub : S.image k ⊆ range (N + 1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  refine hmain.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg (f n))).trans ?_)
  rw [sum_range_succ']
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0]
  norm_num only [one_pow]
  rw [show (1 : ℝ) + δ⁻¹ = δ⁻¹ + 1 by ring]
  apply (add_le_add_iff_right (1 : ℝ)).2
  have hstep (n : ℕ) : f (n + 1) ^ 2 ≤ δ⁻¹ * (f n - f (n + 1)) := by
    let A := 1 + (n : ℝ) * δ
    let B := 1 + ((n + 1 : ℕ) : ℝ) * δ
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    have hBA : B - A = δ := by dsimp [A, B]; push_cast; ring
    change B⁻¹ ^ 2 ≤ δ⁻¹ * (A⁻¹ - B⁻¹)
    have he : δ⁻¹ * (A⁻¹ - B⁻¹) = A⁻¹ * B⁻¹ := by
      field_simp [hA.ne', hB.ne', hδ.ne']
      linarith
    rw [he, pow_two]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hA (by linarith)) (inv_nonneg.mpr hB.le)
  calc
    ∑ n ∈ range N, f (n + 1) ^ 2 ≤ ∑ n ∈ range N, δ⁻¹ * (f n - f (n + 1)) :=
      sum_le_sum fun n _ => hstep n
    _ = δ⁻¹ * (f 0 - f N) := by rw [← mul_sum, sum_range_sub']
    _ ≤ δ⁻¹ := by rw [hf0]; exact mul_le_of_le_one_right (by positivity) (by linarith [hf N])

/-- Montgomery page 68, the ordinate spacing estimate for a two-sided row. -/
theorem montgomery_spacing_row_task855 {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (u δ : ℝ) (hδ : 0 < δ) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |t i - t j|) :
    (∑ i ∈ S, (1 + |t i - u|)⁻¹ ^ 2) ≤ 2 * (1 + δ⁻¹) := by
  classical
  let P := S.filter fun i => u ≤ t i
  let M := S.filter fun i => ¬ u ≤ t i
  have hp := montgomery_spacing_half_task855 P (fun i => t i - u) hδ
    (fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2)
    (fun i hi j hj hij => by
      simpa only [sub_sub_sub_cancel_right] using hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
  have hm := montgomery_spacing_half_task855 M (fun i => u - t i) hδ
    (fun i hi => sub_nonneg.mpr (le_of_lt (not_le.mp (mem_filter.mp hi).2)))
    (fun i hi j hj hij => by
      have he : (u - t i) - (u - t j) = -(t i - t j) := by ring
      simpa only [he, abs_neg] using hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
  have hsplit : (∑ i ∈ S, (1 + |t i - u|)⁻¹ ^ 2) =
      (∑ i ∈ P, (1 + (t i - u))⁻¹ ^ 2) + ∑ i ∈ M, (1 + (u - t i))⁻¹ ^ 2 := by
    rw [← sum_filter_add_sum_filter_not S (fun i => u ≤ t i)]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun i hi => by rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2)]
    · exact sum_congr rfl fun i hi => by
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (not_le.mp (mem_filter.mp hi).2))), neg_sub]
  rw [hsplit]
  linarith

#print axioms montgomery_spacing_half_task855
#print axioms montgomery_spacing_row_task855

open scoped lp ENNReal ComplexConjugate

/-- Montgomery page 68, the difference of exponential weights used in display 8.18. -/
noncomputable def montgomeryWeight855 (N n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) / (2 * N)) - Real.exp (-(n : ℝ) / N)

theorem montgomery_weight_nonneg_task855 (N n : ℕ) : 0 ≤ montgomeryWeight855 N n := by
  unfold montgomeryWeight855
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast h
    have h₂ : (0 : ℝ) < 2 * N := by positivity
    have hle := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ n by positivity) hN
      (show (N : ℝ) ≤ 2 * N by linarith)
    simpa [neg_div] using neg_le_neg hle

private theorem montgomery_weight_lower_task855 {N n : ℕ} (hN : 1 ≤ N)
    (hn : n ∈ Icc N (2 * N)) : 1 / 9 ≤ montgomeryWeight855 N n := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
  have hn₁R : (N : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₂R : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn₂
  let t := (n : ℝ) / (2 * N)
  have ht₁ : 1 / 2 ≤ t := by dsimp [t]; rw [le_div_iff₀ (by positivity)]; linarith
  have ht₂ : t ≤ 1 := by dsimp [t]; exact (div_le_one (by positivity)).2 hn₂R
  have hweight : montgomeryWeight855 N n = Real.exp (-t) * (1 - Real.exp (-t)) := by
    unfold montgomeryWeight855
    rw [show -(n : ℝ) / (2 * N) = -t by simp [t, neg_div], mul_sub, mul_one, ← Real.exp_add]
    congr 2
    dsimp [t]
    ring
  have hexp₁ : 1 / 3 ≤ Real.exp (-t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos t)
      ((Real.exp_le_exp.mpr ht₂).trans (by linarith [Real.exp_one_lt_d9]))
  have hexp₂ : 1 / 3 ≤ 1 - Real.exp (-t) := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_neg]
    have hi : (Real.exp t)⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    norm_num at hi
    linarith
  rw [hweight]
  nlinarith [mul_le_mul hexp₁ hexp₂ (by norm_num : (0 : ℝ) ≤ 1 / 3) (Real.exp_pos (-t)).le]

private theorem montgomery_vector_mem_task855 (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    Memℓp (fun n : ℕ => (Real.sqrt (montgomeryWeight855 N n) : ℂ) * conj ((n : ℂ) ^ (-s))) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < (2 * (N : ℝ))⁻¹ := by positivity
  have hgeo : Summable fun n : ℕ => Real.exp (-((2 * (N : ℝ))⁻¹) * n) := by
    simpa only [← Real.exp_nat_mul, mul_comm (-(2 * (N : ℝ))⁻¹)] using
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  refine hgeo.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  have hw := montgomery_weight_nonneg_task855 N n
  have he : Real.exp (-((2 * (N : ℝ))⁻¹) * n) = Real.exp (-(n : ℝ) / (2 * N)) := by
    rw [div_eq_mul_inv]; congr 1; ring
  rw [he, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [montgomeryWeight855]
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.neg_re]
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (neg_nonpos.mpr hs)
  have hp₀ := Real.rpow_nonneg hn₀.le (-s.re)
  calc
    _ ≤ montgomeryWeight855 N n * (1 : ℝ) := by gcongr; exact pow_le_one₀ hp₀ hp
    _ ≤ _ := by dsimp [montgomeryWeight855]; linarith [Real.exp_pos (-(n : ℝ) / N)]

#print axioms montgomery_weight_nonneg_task855
#print axioms montgomery_weight_lower_task855
#print axioms montgomery_vector_mem_task855

/-- Montgomery pages 64 to 68. The weighted kernel bound of display 8.18 supplies
the finite large values bound through Lemma 8.1. -/
theorem montgomery_large_values_of_kernel_task855 (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ)
    (P : Finset ℂ) (σ₀ δ T θ M C : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hP : ∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T)
    (hsep : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → δ ≤ |s.im - t.im|)
    (hkernel : ∀ s : ℂ, 0 ≤ s.re → |s.im| ≤ 2 * T →
      ‖∑' n : ℕ, (montgomeryWeight855 N n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        C * (M * (N : ℝ) ^ θ + N * (1 + |s.im|)⁻¹ ^ 2)) :
    ∑ s ∈ P, ‖∑ n ∈ Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ 2 ≤
      (18 * C) * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
        ∑ n ∈ Icc N (2 * N), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := by
  classical
  let I := Icc N (2 * N)
  let w := montgomeryWeight855 N
  let b (n : ℕ) : ℂ := if n ∈ I then
    a n * (n : ℂ) ^ (-(σ₀ : ℂ)) / (Real.sqrt (w n) : ℂ) else 0
  have hb : Memℓp b 2 := by
    apply memℓp_gen
    exact summable_of_ne_finset_zero (s := I) (fun n hn => by simp [b, hn])
  let B : lp (fun _ : ℕ => ℂ) 2 := ⟨b, hb⟩
  let r (s : ℂ) := s - (σ₀ : ℂ)
  have hr (s : ℂ) (hs : s ∈ P) : 0 ≤ (r s).re := by simpa [r] using sub_nonneg.mpr (hP s hs).1
  let v (s : ℂ) : lp (fun _ : ℕ => ℂ) 2 :=
    if hs : s ∈ P then ⟨fun n => (Real.sqrt (w n) : ℂ) * conj ((n : ℂ) ^ (-r s)),
      montgomery_vector_mem_task855 N hN (hr s hs)⟩ else 0
  have hv (s : ℂ) (hs : s ∈ P) (n : ℕ) :
      v s n = (Real.sqrt (w n) : ℂ) * conj ((n : ℂ) ^ (-r s)) := by
    simp [v, hs]
  have ha (s : ℂ) (hs : s ∈ P) : ⟪v s, B⟫_ℂ =
      ∑ n ∈ I, a n * (n : ℂ) ^ (-s) := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := I) (fun n hn => by simp [B, b, hn])]
    apply sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀
    have hw : 0 < w n := (by norm_num : (0 : ℝ) < 1 / 9).trans_le (montgomery_weight_lower_task855 hN hn)
    have hsqrt : (Real.sqrt (w n) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hw).ne'
    rw [RCLike.inner_apply', hv s hs, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    change _ * (if n ∈ I then _ else 0) = _
    rw [ite_eq_left hn]
    calc
      _ = a n * ((n : ℂ) ^ (-(σ₀ : ℂ)) * (n : ℂ) ^ (-r s)) := by field_simp
      _ = _ := by rw [← Complex.cpow_add _ _ hnC]; congr 2; dsimp [r]; ring
  let E := ∑ n ∈ I, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀)
  have hE : 0 ≤ E := sum_nonneg fun n _ => by positivity
  have hB : ‖B‖ ^ 2 ≤ 9 * E := by
    rw [show ‖B‖ ^ (2 : ℕ) = ‖B‖ ^ (2 : ℝ≥0∞).toReal by norm_num,
      lp.norm_rpow_eq_tsum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [tsum_eq_sum (s := I) (fun n hn => by simp [B, b, hn])]
    change ∑ n ∈ I, ‖b n‖ ^ 2 ≤ 9 * E
    change _ ≤ 9 * ∑ n ∈ I, _
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (mem_Icc.mp hn).1; omega)
    have hw := montgomery_weight_lower_task855 hN hn
    dsimp only [b]
    rw [ite_eq_left hn, norm_div, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      mul_pow, Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 9).trans hw),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn₀,
      Complex.neg_re, Complex.ofReal_re]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul hn₀.le]
    rw [show -σ₀ * (2 : ℕ) = -2 * σ₀ by norm_num; ring, div_eq_mul_inv]
    have hh : (w n)⁻¹ ≤ 9 := by
      have ht := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 9) hw
      norm_num at ht
      exact ht
    have hp : 0 ≤ ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := by positivity
    exact (mul_le_mul_of_nonneg_left hh hp).trans_eq (by ring)
  have hgram (s : ℂ) (hs : s ∈ P) (t : ℂ) (ht : t ∈ P) :
      ⟪v s, v t⟫_ℂ = ∑' n : ℕ, (w n : ℂ) * (n : ℂ) ^ (-(r s + conj (r t))) := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [RCLike.inner_apply', hv s hs, hv t ht, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w, montgomeryWeight855]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    have harg : ((n : ℕ) : ℂ).arg ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn₀.le]
      exact Real.pi_pos.ne
    have hconj : conj ((n : ℂ) ^ (-r t)) = (n : ℂ) ^ (conj (-r t)) := by
      simpa using (Complex.cpow_conj (n : ℂ) (-r t) harg).symm
    rw [hconj, map_neg]
    have hw : (Real.sqrt (w n) : ℂ) ^ 2 = (w n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (montgomery_weight_nonneg_task855 N n)]
    rw [← hw, pow_two, neg_add, Complex.cpow_add _ _ hnC]
    ring
  let K := C * ((P.card : ℝ) * (M * (N : ℝ) ^ θ) + (N : ℝ) * (2 * (1 + δ⁻¹)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hrow (s : ℂ) (hs : s ∈ P) : ∑ t ∈ P, ‖⟪v s, v t⟫_ℂ‖ ≤ K := by
    have hrow' (t : ℂ) (ht : t ∈ P) :
        ‖⟪v s, v t⟫_ℂ‖ ≤ C * (M * (N : ℝ) ^ θ + N * (1 + |t.im - s.im|)⁻¹ ^ 2) := by
      rw [hgram s hs t ht]
      have him : (r s + conj (r t)).im = s.im - t.im := by simp [r, sub_eq_add_neg]
      have hheight : |(r s + conj (r t)).im| ≤ 2 * T := by
        rw [him]
        have h := abs_sub s.im t.im
        linarith [(hP s hs).2, (hP t ht).2]
      simpa only [him, abs_sub_comm s.im t.im] using
        hkernel _ (by simp; linarith [hr s hs, hr t ht]) hheight
    let W := M * (N : ℝ) ^ θ
    calc
      _ ≤ ∑ t ∈ P, C * (W + N * (1 + |t.im - s.im|)⁻¹ ^ 2) := sum_le_sum hrow'
      _ = C * ((P.card : ℝ) * W + (N : ℝ) * ∑ t ∈ P, (1 + |t.im - s.im|)⁻¹ ^ 2) := by
        rw [← mul_sum]
        congr 1
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ K := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left
            (montgomery_spacing_row_task855 P Complex.im s.im δ hδ hsep) (Nat.cast_nonneg N)) _) hC
  have hsum := montgomery_bombieri_task855 P v B K hK hrow
  have heq : ∑ s ∈ P, ‖∑ n ∈ I, a n * (n : ℂ) ^ (-s)‖ ^ 2 =
      ∑ s ∈ P, ‖⟪v s, B⟫_ℂ‖ ^ 2 :=
    sum_congr rfl fun s hs => by rw [ha s hs]
  rw [heq]
  refine hsum.trans ((mul_le_mul_of_nonneg_left hB hK).trans ?_)
  have hparam : (1 : ℝ) ≤ 1 + δ⁻¹ := by linarith [inv_pos.mpr hδ]
  have hpart : 0 ≤ (P.card : ℝ) * M * (N : ℝ) ^ θ := by positivity
  have hle : (P.card : ℝ) * M * (N : ℝ) ^ θ ≤
      2 * (1 + δ⁻¹) * ((P.card : ℝ) * M * (N : ℝ) ^ θ) :=
    le_mul_of_one_le_left hpart (by linarith)
  have hK' : K ≤ 2 * C * (1 + δ⁻¹) *
      ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) := by
    calc K ≤ C * (2 * (1 + δ⁻¹) * ((P.card : ℝ) * M * (N : ℝ) ^ θ) +
        (N : ℝ) * (2 * (1 + δ⁻¹))) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (by simpa only [mul_assoc] using hle) _) hC
    _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ 9 * E)).trans_eq (by ring)

#print axioms montgomery_large_values_of_kernel_task855

end LeanLab.LPZ2007

import LeanLab.BHP1997.SPLIT_leaf_unit_window_hybrid_count

namespace LeanLab.BHP1997.UnitWindow918

open Classical Complex Finset
open scoped ComplexConjugate

/-- Norm of a standard additive character value. -/
private theorem std_add_char_norm_dfm9x {d : ℕ} [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- LEAF. Pointwise mass bound: for every frequency, the Fourier sum has
norm at most the total l1 mass of f. This is the triangle inequality for the
finite-support series with unit-modulus characters. -/
theorem leaf_fourier_l1_bound_dfm9x {d : ℕ} [NeZero d] (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (k : ZMod d) :
    ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖ ≤
      ∑' n : ℤ, ‖f n‖ := by
  classical
  have hchar_norm : ∀ (m : ℤ), ‖ZMod.stdAddChar (k * (m : ZMod d))‖ = 1 :=
    fun m => std_add_char_norm_dfm9x (k * (m : ZMod d))
  have hsumm_norm : Summable (fun n : ℤ =>
      ‖f n * ZMod.stdAddChar (k * (n : ZMod d))‖) := by
    refine summable_of_ne_finset_zero (s := hf.toFinset) ?_
    intro n hn
    have hns : n ∉ Function.support f := by
      simpa using hn
    have hz : f n = 0 := by simpa [Function.mem_support] using hns
    simp [hz]
  calc
    ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖
        ≤ ∑' n : ℤ, ‖f n * ZMod.stdAddChar (k * (n : ZMod d))‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℤ, ‖f n‖ := by
      apply tsum_congr
      intro n
      rw [norm_mul, hchar_norm n, mul_one]

/-- A shifted multiplied sequence with finite support is summable. PROVED helper. -/
private theorem summable_f_shift_char_dfm9x {d : ℕ} [NeZero d] (k : ZMod d) (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (c : ℤ) :
    Summable (fun n : ℤ => f (n + c) * ZMod.stdAddChar (k * (n : ZMod d))) := by
  classical
  refine summable_of_ne_finset_zero (s := hf.toFinset.image (fun m : ℤ => m - c)) ?_
  intro n hn
  have hn' : n + c ∉ hf.toFinset := by
    intro hmem
    exact hn (Finset.mem_image.mpr ⟨n + c, hmem, by ring⟩)
  have hz : f (n + c) = 0 := by
    have hns : n + c ∉ Function.support f := by
      simpa using hn'
    simpa [Function.mem_support] using hns
  simp [hz]

/-- A common integer shift in the Fourier phase factors out. PROVED helper. -/
private theorem tsum_shift_char_dfm9x {d : ℕ} [NeZero d] (k : ZMod d) (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (c : ℤ) :
    (∑' n : ℤ, f (n + c) * ZMod.stdAddChar (k * (n : ZMod d))) =
      ZMod.stdAddChar (k * ((-c : ℤ) : ZMod d)) *
        ∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d)) := by
  let χ : ℤ → ℂ := fun n => ZMod.stdAddChar (k * (n : ZMod d))
  have hχadd : ∀ m n : ℤ, χ (m + n) = χ m * χ n := by
    intro m n
    dsimp only [χ]
    rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul]
  have h := (Equiv.addRight c).tsum_eq (fun m : ℤ => f m * χ (m + (-c)))
  have hL : (∑' n : ℤ, f (n + c) * χ n) =
      ∑' m : ℤ, f m * χ (m + (-c)) := by
    simpa [χ] using h
  rw [hL]
  calc
    ∑' m : ℤ, f m * χ (m + (-c))
        = ∑' m : ℤ, f m * (χ m * χ (-c)) := by
          apply tsum_congr
          intro m
          rw [hχadd]
    _ = ∑' m : ℤ, (f m * χ m) * χ (-c) := by
          apply tsum_congr
          intro m
          ring
    _ = (∑' m : ℤ, f m * χ m) * χ (-c) := tsum_mul_right
    _ = χ (-c) * ∑' m : ℤ, f m * χ m := mul_comm _ _

/-- The second difference Fourier transform factors through the square of the phase. PROVED helper. -/
private theorem second_diff_fourier_dfm9x {d : ℕ} [NeZero d] (k : ZMod d) (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) :
    (∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) * ZMod.stdAddChar (k * (n : ZMod d))) =
      (1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 *
        ∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d)) := by
  let χ : ℤ → ℂ := fun n => ZMod.stdAddChar (k * (n : ZMod d))
  have hS0 : Summable (fun n : ℤ => f n * χ n) := by
    simpa only [χ, add_zero] using summable_f_shift_char_dfm9x k f hf 0
  have hS1 : Summable (fun n : ℤ => f (n + 1) * χ n) := by
    simpa only [χ] using summable_f_shift_char_dfm9x k f hf 1
  have hS2 : Summable (fun n : ℤ => f (n + 2) * χ n) := by
    simpa only [χ] using summable_f_shift_char_dfm9x k f hf 2
  have hS1m : Summable (fun n : ℤ => (2 : ℂ) * (f (n + 1) * χ n)) := hS1.mul_left 2
  have hlin : (∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) * χ n) =
      (∑' n : ℤ, f (n + 2) * χ n) - (∑' n : ℤ, (2 : ℂ) * (f (n + 1) * χ n)) +
        ∑' n : ℤ, f n * χ n := by
    have hpt : ∀ n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) * χ n =
        f (n + 2) * χ n - (2 : ℂ) * (f (n + 1) * χ n) + f n * χ n := by
      intro n; ring
    rw [tsum_congr hpt]
    rw [(hS2.sub hS1m).tsum_add hS0]
    rw [hS2.tsum_sub hS1m]
  have hsh2 : (∑' n : ℤ, f (n + 2) * χ n) =
      ZMod.stdAddChar (k * ((-2 : ℤ) : ZMod d)) * (∑' n : ℤ, f n * χ n) := by
    simpa only [χ] using tsum_shift_char_dfm9x k f hf 2
  have hsh1 : (∑' n : ℤ, f (n + 1) * χ n) =
      ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d)) * (∑' n : ℤ, f n * χ n) := by
    simpa only [χ] using tsum_shift_char_dfm9x k f hf 1
  have hneg2 : ZMod.stdAddChar (k * ((-2 : ℤ) : ZMod d)) =
      (ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 := by
    have h : k * ((-2 : ℤ) : ZMod d) = k * ((-1 : ℤ) : ZMod d) +
        k * ((-1 : ℤ) : ZMod d) := by
      push_cast
      ring
    rw [h, AddChar.map_add_eq_mul]
    ring
  have hmul2 : (∑' n : ℤ, (2 : ℂ) * (f (n + 1) * χ n)) =
      (2 : ℂ) * (∑' n : ℤ, f (n + 1) * χ n) := tsum_mul_left
  rw [hlin, hmul2, hsh2, hsh1, hneg2]
  ring

/-- LEAF. Pointwise second-difference bound: at every nonzero frequency,
multiplication by the squared distance from the trivial character is bounded
by the total l1 mass of the second finite difference of f. This is one step of
summation by parts on the integer line. -/
theorem leaf_fourier_second_difference_dfm9x {d : ℕ} [NeZero d] (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (k : ZMod d) (hk : k ≠ 0) :
    ‖(1 : ℂ) - ZMod.stdAddChar (-k)‖ ^ 2 *
        ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖ ≤
      ∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖ := by
  classical
  let Sf : ZMod d → ℂ := fun j => ∑' n : ℤ, f n * ZMod.stdAddChar (j * (n : ZMod d))
  have hchar_norm : ∀ (j : ZMod d) (n : ℤ), ‖ZMod.stdAddChar (j * (n : ZMod d))‖ = 1 :=
    fun j n => std_add_char_norm_dfm9x (j * (n : ZMod d))
  have hm_sum : Summable (fun n : ℤ =>
      ‖(f (n + 2) - 2 * f (n + 1) + f n) *
        ZMod.stdAddChar (k * (n : ZMod d))‖) := by
    refine summable_of_ne_finset_zero
      (s := ((hf.toFinset.image (fun m : ℤ => m - 2)) ∪
        (hf.toFinset.image (fun m : ℤ => m - 1))) ∪ hf.toFinset) ?_
    intro n hn
    have hn' := hn
    simp only [Finset.mem_union] at hn'
    have hnot2 : n + 2 ∉ hf.toFinset := by
      intro hmem
      have : n ∈ hf.toFinset.image (fun m : ℤ => m - 2) :=
        Finset.mem_image.mpr ⟨n + 2, hmem, by ring⟩
      exact hn' (Or.inl (Or.inl this))
    have hnot1 : n + 1 ∉ hf.toFinset := by
      intro hmem
      have : n ∈ hf.toFinset.image (fun m : ℤ => m - 1) :=
        Finset.mem_image.mpr ⟨n + 1, hmem, by ring⟩
      exact hn' (Or.inl (Or.inr this))
    have hnot0 : n ∉ hf.toFinset := by
      intro hmem
      exact hn' (Or.inr hmem)
    have hz2 : f (n + 2) = 0 := by
      have : n + 2 ∉ Function.support f := by simpa using hnot2
      simpa [Function.mem_support] using this
    have hz1 : f (n + 1) = 0 := by
      have : n + 1 ∉ Function.support f := by simpa using hnot1
      simpa [Function.mem_support] using this
    have hz0 : f n = 0 := by
      have : n ∉ Function.support f := by simpa using hnot0
      simpa [Function.mem_support] using this
    simp [hz2, hz1, hz0]
  have hG_eq : (∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
      ZMod.stdAddChar (k * (n : ZMod d))) =
      (1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 * Sf k :=
    second_diff_fourier_dfm9x k f hf
  have hzneq : ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d)) =
      ZMod.stdAddChar (-k) := by
    congr 1
    push_cast
    ring
  have hnormG : ‖∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
      ZMod.stdAddChar (k * (n : ZMod d))‖ ≤
      ∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖ := by
    calc
      ‖∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
          ZMod.stdAddChar (k * (n : ZMod d))‖
          ≤ ∑' n : ℤ, ‖(f (n + 2) - 2 * f (n + 1) + f n) *
              ZMod.stdAddChar (k * (n : ZMod d))‖ := norm_tsum_le_tsum_norm hm_sum
      _ = ∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖ := by
        apply tsum_congr
        intro n
        rw [norm_mul, hchar_norm k n, mul_one]
  calc
    ‖(1 : ℂ) - ZMod.stdAddChar (-k)‖ ^ 2 * ‖Sf k‖
        = ‖(1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 * Sf k‖ := by
          rw [hzneq, norm_mul, norm_pow]
    _ = ‖∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
          ZMod.stdAddChar (k * (n : ZMod d))‖ := by rw [hG_eq]
    _ ≤ ∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖ := hnormG

/-- The distance from one to the negated standard additive character is bounded below by the least positive frequency. PROVED helper. -/
private theorem one_sub_stdAddChar_neg_norm_dfm9x {d : ℕ} [NeZero d] (k : ZMod d) :
    4 * |(k.valMinAbs : ℝ)| / (d : ℝ) ≤ ‖1 - ZMod.stdAddChar (-k)‖ := by
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let m : ℤ := k.valMinAbs
  have hmk : ((m : ℤ) : ZMod d) = k := by
    dsimp only [m]
    exact ZMod.coe_valMinAbs k
  have hneg : (-k) = ((-m : ℤ) : ZMod d) := by
    rw [Int.cast_neg, hmk]
  rw [hneg, ZMod.stdAddChar_coe]
  let x : ℝ := 2 * Real.pi * ((-m : ℤ) : ℝ) / (d : ℝ)
  have hxcast : (2 * (Real.pi : ℂ) * Complex.I * (↑(-m) : ℂ) / (↑d : ℂ)) =
      Complex.I * (x : ℂ) := by
    dsimp only [x]
    push_cast
    ring
  rw [hxcast]
  have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one x
  have hsub : ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ =
      ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := norm_sub_rev _ _
  rw [hsub, hnorm, Real.norm_eq_abs, abs_mul, abs_two]
  let M : ℝ := |(m : ℝ)|
  have hMdef : M = |(k.valMinAbs : ℝ)| := by rfl
  have hMle : M ≤ (d : ℝ) / 2 := by
    have h1 : (m.natAbs : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m.natAbs ≤ d / 2 from ZMod.natAbs_valMinAbs_le k)
    have h2 : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
      have hdm := Nat.div_mul_le_self d 2
      have hcast : ((d / 2 : ℕ) : ℝ) * 2 ≤ (d : ℝ) := by exact_mod_cast hdm
      linarith
    have h3 : M = (m.natAbs : ℝ) := by
      dsimp only [M]
      have hZ : |m| = ((m.natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs m
      rw [← Int.cast_abs, hZ]
      norm_num
    rw [h3]
    linarith
  have hxhalf : x / 2 = -(Real.pi * (m : ℝ) / (d : ℝ)) := by
    dsimp only [x]
    push_cast
    field_simp [hd.ne'] <;> ring
  have hy_nonneg : 0 ≤ Real.pi * M / (d : ℝ) := by positivity
  have hy_le : Real.pi * M / (d : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [Real.pi_pos, hMle]
  have hy_le_pi : Real.pi * M / (d : ℝ) ≤ Real.pi := by linarith [hy_le, Real.pi_pos]
  have hsin_y_nonneg : 0 ≤ Real.sin (Real.pi * M / (d : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy_nonneg hy_le_pi
  have htheta_abs : |Real.pi * (m : ℝ) / (d : ℝ)| = Real.pi * M / (d : ℝ) := by
    dsimp only [M]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hd]
  have hlepi : |Real.pi * (m : ℝ) / (d : ℝ)| ≤ Real.pi := by
    rw [htheta_abs]
    exact hy_le_pi
  have hsin_eq : |Real.sin (x / 2)| = |Real.sin (Real.pi * M / (d : ℝ))| := by
    calc
      |Real.sin (x / 2)| = |Real.sin (-(Real.pi * (m : ℝ) / (d : ℝ)))| := by rw [hxhalf]
      _ = |Real.sin (Real.pi * (m : ℝ) / (d : ℝ))| := by rw [Real.sin_neg, abs_neg]
      _ = Real.sin |Real.pi * (m : ℝ) / (d : ℝ)| :=
        Real.abs_sin_eq_sin_abs_of_abs_le_pi hlepi
      _ = Real.sin (Real.pi * M / (d : ℝ)) := by rw [htheta_abs]
      _ = |Real.sin (Real.pi * M / (d : ℝ))| := (abs_of_nonneg hsin_y_nonneg).symm
  have hsin_lower : 2 / Real.pi * (Real.pi * M / (d : ℝ)) ≤
      |Real.sin (Real.pi * M / (d : ℝ))| := by
    have hy_abs : |Real.pi * M / (d : ℝ)| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg hy_nonneg]
      exact hy_le
    have h := Real.mul_abs_le_abs_sin hy_abs
    rwa [abs_of_nonneg hy_nonneg] at h
  have hsin_simp : 2 / Real.pi * (Real.pi * M / (d : ℝ)) = 2 * M / (d : ℝ) := by
    field_simp [Real.pi_pos.ne', hd.ne'] <;> ring
  rw [hsin_eq]
  have hfinal : 4 * M / (d : ℝ) ≤ 2 * |Real.sin (Real.pi * M / (d : ℝ))| := by
    rw [hsin_simp] at hsin_lower
    have hcoef : (4 : ℝ) * M / (d : ℝ) = 2 * (2 * M / (d : ℝ)) := by ring
    rw [hcoef]
    linarith
  have hMcast : 4 * M / (d : ℝ) = 4 * |(k.valMinAbs : ℝ)| / (d : ℝ) := by
    rw [← hMdef]
  rw [← hMcast]
  exact hfinal

/-- The sum of the inverse squares of the first N positive integers is at most two. PROVED helper. -/
private theorem sum_range_inv_sq_le_two_dfm9x (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  have hstrong : ∀ N : ℕ, 1 ≤ N →
      (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
        norm_num
    | succ N hN ih =>
        rw [Finset.sum_range_succ]
        have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hNs : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
          field_simp [hNreal.ne', hNs.ne']
          nlinarith
        have hstep' : (1 : ℝ) / (((N : ℝ) + 1) ^ 2) ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := hstep
        calc
          (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) +
              (1 : ℝ) / ((N : ℝ) + 1) ^ 2
              ≤ (2 - 1 / (N : ℝ)) + (1 / (N : ℝ) - 1 / ((N : ℝ) + 1)) := by
            exact add_le_add ih hstep'
          _ = 2 - 1 / ((N : ℝ) + 1) := by
            field_simp [hNreal.ne', hNs.ne']
            ring
          _ = 2 - 1 / (((N + 1 : ℕ) : ℝ)) := by norm_num [Nat.cast_add]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine (hstrong N hN).trans ?_
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-- A geometric split of a decreasing min bound by inverse squares. PROVED helper. -/
private theorem sum_range_min_inv_sq_dfm9x (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    (∑ j ∈ Finset.range N, min A (B / ((j : ℝ) + 1) ^ 2)) ≤ 4 * Real.sqrt (A * B) := by
  by_cases hA0 : A = 0
  · subst A
    have hz : ∀ j ∈ Finset.range N, min (0 : ℝ) (B / ((j : ℝ) + 1) ^ 2) = 0 := by
      intro j hj
      exact min_eq_left (div_nonneg hB (sq_nonneg _))
    rw [Finset.sum_congr rfl hz]
    simp
  · by_cases hB0 : B = 0
    · subst B
      have hz : ∀ j ∈ Finset.range N, min A ((0 : ℝ) / ((j : ℝ) + 1) ^ 2) = 0 := by
        intro j hj
        simpa using min_eq_right (a := A) (b := (0 : ℝ)) hA
      rw [Finset.sum_congr rfl hz]
      simp
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hABpos : 0 < A * B := mul_pos hApos hBpos
      have hsqrt_nonneg : 0 ≤ Real.sqrt (A * B) := Real.sqrt_nonneg _
      let s : ℝ := Real.sqrt (B / A)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hBpos hApos)
      let K : ℕ := ⌊s⌋₊
      have hKle : (K : ℝ) ≤ s := Nat.floor_le hs0
      have hKs : s < (K : ℝ) + 1 := Nat.lt_floor_add_one s
      have hsA : s * A = Real.sqrt (A * B) := by
        have hsq : (s * A) ^ 2 = A * B := by
          dsimp only [s]
          rw [mul_pow, Real.sq_sqrt (div_nonneg hB hA)]
          field_simp [hApos.ne']
        have hnonneg : 0 ≤ s * A := mul_nonneg hs0 hA
        exact (sq_eq_sq₀ hnonneg hsqrt_nonneg).mp (hsq.trans (Real.sq_sqrt hABpos.le).symm)
      have hBs : B / s = Real.sqrt (A * B) := by
        have hsq : (B / s) ^ 2 = A * B := by
          dsimp only [s]
          rw [div_pow, Real.sq_sqrt (div_nonneg hB hA)]
          field_simp [hBpos.ne', hApos.ne']
        have hnonneg : 0 ≤ B / s := by positivity
        exact (sq_eq_sq₀ hnonneg hsqrt_nonneg).mp (hsq.trans (Real.sq_sqrt hABpos.le).symm)
      let f : ℕ → ℝ := fun j => min A (B / ((j : ℝ) + 1) ^ 2)
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range N)
        (p := fun j => j + 1 ≤ K) (f := f)
      rw [← hsplit]
      have hpart1 : ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j ≤ (K : ℝ) * A := by
        calc
          ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j
              ≤ ∑ _j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), A := by
                refine Finset.sum_le_sum fun j hj => ?_
                exact min_le_left _ _
          _ = (((Finset.range N).filter (fun j => j + 1 ≤ K)).card : ℝ) * A := by
                simp
          _ ≤ (K : ℝ) * A := by
                have hsub : (Finset.range N).filter (fun j => j + 1 ≤ K) ⊆ Finset.range K := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
                  omega
                have hcard : (((Finset.range N).filter (fun j => j + 1 ≤ K)).card : ℝ) ≤ (K : ℝ) := by
                  exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
                exact mul_le_mul_of_nonneg_right hcard hA
      have hpart1' : ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j ≤
          Real.sqrt (A * B) := by
        refine hpart1.trans ?_
        calc
          (K : ℝ) * A ≤ s * A := mul_le_mul_of_nonneg_right hKle hA
          _ = Real.sqrt (A * B) := hsA
      have hpart2 : ∑ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ K), f j ≤
          2 * Real.sqrt (A * B) := by
        have hpt : ∀ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ K), f j ≤
            B / ((j : ℝ) + 1) ^ 2 := by
          intro j hj; exact min_le_right _ _
        refine (Finset.sum_le_sum hpt).trans ?_
        by_cases hK0 : K = 0
        · have hfilter : (Finset.range N).filter (fun j => ¬ j + 1 ≤ K) = Finset.range N := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · intro h; exact h.1
            · intro h
              refine ⟨h, ?_⟩
              omega
          rw [hfilter]
          have hsum_le : (∑ j ∈ Finset.range N, B / ((j : ℝ) + 1) ^ 2) =
              B * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          rw [hsum_le]
          have hlt1 : s < 1 := by
            have h := hKs
            rw [hK0] at h
            simpa using h
          have hsq : (B / A) < 1 := by
            have hs2 : s ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB hA)
            nlinarith [hs0]
          have hBA : B < A := (div_lt_one hApos).mp hsq
          have hBle : B ≤ Real.sqrt (A * B) := by
            have hsqle : B ^ 2 ≤ A * B := by nlinarith
            have := (sq_le_sq₀ hB hsqrt_nonneg).mp (by rwa [Real.sq_sqrt hABpos.le])
            exact this
          calc
            B * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
                ≤ B * 2 := mul_le_mul_of_nonneg_left (sum_range_inv_sq_le_two_dfm9x N) hB
            _ = 2 * B := by ring
            _ ≤ 2 * Real.sqrt (A * B) := by linarith
        · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK0
          have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
          let P := (Finset.range N).filter (fun j => ¬ j + 1 ≤ K)
          have hsum_eq : (∑ j ∈ P, B / ((j : ℝ) + 1) ^ 2) =
              ∑ i ∈ Finset.Ioc K N, B / ((i : ℝ)) ^ 2 := by
            have himg : P.image (fun j => j + 1) = Finset.Ioc K N := by
              ext i
              simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
              constructor
              · rintro ⟨j, ⟨hjN, hjK⟩, rfl⟩; omega
              · intro hi
                refine ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
            have hinj : Set.InjOn (fun j : ℕ => j + 1) ↑P := by
              intro a ha b hb hab
              exact Nat.succ.inj hab
            rw [← himg, Finset.sum_image hinj]
            apply Finset.sum_congr rfl
            intro j hj
            push_cast
            ring
          rw [hsum_eq]
          by_cases hKN : K ≤ N
          · have hIoc : (∑ i ∈ Finset.Ioc K N, B / ((i : ℝ)) ^ 2) ≤ B * ((K : ℝ)⁻¹) := by
              have hreal : (∑ i ∈ Finset.Ioc K N, B / ((i : ℝ)) ^ 2) =
                  B * ∑ i ∈ Finset.Ioc K N, (((i : ℝ) ^ 2))⁻¹ := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [div_eq_mul_inv]
              rw [hreal]
              have hlec := sum_Ioc_inv_sq_le_sub (k := K) (n := N) (α := ℝ)
                (by omega) hKN
              have hle1 : ((K : ℝ)⁻¹ - (N : ℝ)⁻¹) ≤ (K : ℝ)⁻¹ := by
                have : 0 ≤ (N : ℝ)⁻¹ := by positivity
                linarith
              exact mul_le_mul_of_nonneg_left (hlec.trans hle1) hB
            refine hIoc.trans ?_
            have hKge : s / 2 < (K : ℝ) := by
              have h1 : s < 2 * (K : ℝ) := by
                have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
                linarith
              linarith
            have hinv : (K : ℝ)⁻¹ ≤ 2 / s := by
              rw [inv_eq_one_div]
              rw [div_le_div_iff₀ hKposR hs_pos]
              nlinarith
            calc
              B * (K : ℝ)⁻¹ ≤ B * (2 / s) := mul_le_mul_of_nonneg_left hinv hB
              _ = 2 * (B / s) := by ring
              _ = 2 * Real.sqrt (A * B) := by rw [hBs]
          · have hIoc_empty : Finset.Ioc K N = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              simp only [Finset.mem_Ioc] at hi
              omega
            rw [hIoc_empty]
            simp only [Finset.sum_empty]
            linarith [hsqrt_nonneg]
      calc
        (∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j) +
            (∑ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ K), f j)
            ≤ Real.sqrt (A * B) + 2 * Real.sqrt (A * B) := add_le_add hpart1' hpart2
        _ = 3 * Real.sqrt (A * B) := by ring
        _ ≤ 4 * Real.sqrt (A * B) := by linarith [hsqrt_nonneg]

/-- The frequency sum of a geometric min bound has a uniform linear bound. PROVED helper. -/
private theorem zmod_sum_min_inv_sq_dfm9x {d : ℕ} [NeZero d] (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod d),
      min A (B / ((k.valMinAbs.natAbs : ℝ) ^ 2))) ≤ 8 * Real.sqrt (A * B) := by
  classical
  by_cases hd1 : d = 1
  · subst d
    have hempty : (Finset.univ.erase (0 : ZMod 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact hk (Subsingleton.elim k 0)
    rw [hempty]
    simp [Real.sqrt_nonneg]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hd2 : 2 ≤ d := by omega
    let N : ℕ := d / 2
    have hNpos : 1 ≤ N := by omega
    let f : ℕ → ℝ := fun m => min A (B / ((m : ℝ) ^ 2))
    have hfnonneg : ∀ m, 0 ≤ f m := fun m => le_min hA (div_nonneg hB (sq_nonneg _))
    let enc : ZMod d → Fin N × Bool := fun k =>
      (⟨k.valMinAbs.natAbs - 1, by
          have hle : k.valMinAbs.natAbs ≤ N := ZMod.natAbs_valMinAbs_le k
          omega⟩,
       decide (0 < k.valMinAbs))
    have hval : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
        (enc k).1.val + 1 = k.valMinAbs.natAbs := by
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hne : k.valMinAbs ≠ 0 := by
        intro hz
        exact hk ((ZMod.valMinAbs_eq_zero k).mp hz)
      have hpos : 1 ≤ k.valMinAbs.natAbs := by
        have : 0 < k.valMinAbs.natAbs := Int.natAbs_pos.mpr hne
        omega
      dsimp only [enc]
      change (k.valMinAbs.natAbs - 1) + 1 = k.valMinAbs.natAbs
      omega
    have hinj : Set.InjOn enc ↑(Finset.univ.erase (0 : ZMod d)) := by
      intro k hk r hr hkr
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk hr
      have hkne : k.valMinAbs ≠ 0 := by
        intro hz
        exact hk ((ZMod.valMinAbs_eq_zero k).mp hz)
      have hrne : r.valMinAbs ≠ 0 := by
        intro hz
        exact hr ((ZMod.valMinAbs_eq_zero r).mp hz)
      have h1 : k.valMinAbs.natAbs = r.valMinAbs.natAbs := by
        have hfin := congrArg (fun p : Fin N × Bool => p.1.val) hkr
        simp only [enc, Fin.val_mk] at hfin
        have hkpos : 1 ≤ k.valMinAbs.natAbs := by
          have : 0 < k.valMinAbs.natAbs := Int.natAbs_pos.mpr hkne
          omega
        have hrpos : 1 ≤ r.valMinAbs.natAbs := by
          have : 0 < r.valMinAbs.natAbs := Int.natAbs_pos.mpr hrne
          omega
        omega
      have h2 : (0 < k.valMinAbs) ↔ (0 < r.valMinAbs) := by
        have hb := congrArg (fun p : Fin N × Bool => p.2) hkr
        simp only [enc] at hb
        exact decide_eq_decide.mp hb
      have h3 : k.valMinAbs = r.valMinAbs := by
        rcases Int.natAbs_eq_natAbs_iff.mp h1 with heq | hneg
        · exact heq
        · exfalso
          by_cases hkpos : 0 < k.valMinAbs
          · have hrpos : 0 < r.valMinAbs := h2.mp hkpos
            linarith
          · have hkneg : k.valMinAbs < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hkne
            have hrpos : 0 < r.valMinAbs := by linarith
            have hkpos' : 0 < k.valMinAbs := h2.mpr hrpos
            linarith
      exact ZMod.injective_valMinAbs h3
    let G : Fin N × Bool → ℝ := fun p => f (p.1.val + 1)
    have hsum_eq : (∑ k ∈ Finset.univ.erase (0 : ZMod d),
        min A (B / ((k.valMinAbs.natAbs : ℝ) ^ 2))) =
        ∑ p ∈ (Finset.univ.erase (0 : ZMod d)).image enc, G p := by
      rw [Finset.sum_image (s := Finset.univ.erase (0 : ZMod d)) (g := enc) (f := G) hinj]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [G, f]
      rw [hval k hk]
    rw [hsum_eq]
    have hsub_le : (∑ p ∈ (Finset.univ.erase (0 : ZMod d)).image enc, G p) ≤
        ∑ p : Fin N × Bool, G p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro p hp hnot
      exact hfnonneg _
    have huniv : (∑ p : Fin N × Bool, G p) = 2 * ∑ j : Fin N, f (j.val + 1) := by
      rw [Fintype.sum_prod_type]
      have hsum_bool : ∀ j : Fin N, (∑ b : Bool, G (j, b)) = 2 * f (j.val + 1) := by
        intro j
        rw [Fintype.sum_bool]
        dsimp only [G]
        ring
      simp_rw [hsum_bool]
      rw [← Finset.mul_sum]
    have hfin_sum : (∑ j : Fin N, f (j.val + 1)) =
        ∑ j ∈ Finset.range N, f (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j + 1)) N]
    have hreal := sum_range_min_inv_sq_dfm9x A B hA hB N
    have hreal' : (∑ j ∈ Finset.range N, f (j + 1)) ≤ 4 * Real.sqrt (A * B) := by
      simpa only [f, Nat.cast_add, Nat.cast_one] using hreal
    calc
      (∑ p ∈ (Finset.univ.erase (0 : ZMod d)).image enc, G p)
          ≤ ∑ p : Fin N × Bool, G p := hsub_le
      _ = 2 * ∑ j : Fin N, f (j.val + 1) := huniv
      _ = 2 * ∑ j ∈ Finset.range N, f (j + 1) := by rw [hfin_sum]
      _ ≤ 2 * (4 * Real.sqrt (A * B)) :=
        mul_le_mul_of_nonneg_left hreal' (by norm_num)
      _ = 8 * Real.sqrt (A * B) := by ring

/-- LEAF. Frequency summation bound: if a nonnegative frequency weight is
bounded by M at all nonzero frequencies and, after multiplying by the squared
distance from the trivial character, is bounded by B, then the sum over all
nonzero frequencies is at most a constant times d times the square root of
M times B. Split the frequencies around the threshold where the two bounds
cross and sum the inverse-square distance over the far frequencies. -/
theorem leaf_frequency_split_bound_dfm9x {d : ℕ} [NeZero d] (M B : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (a : ZMod d → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (hmass : ∀ k ∈ Finset.univ.erase (0 : ZMod d), a k ≤ M)
    (hdiff : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
      a k * ‖(1 : ℂ) - ZMod.stdAddChar (-k)‖ ^ 2 ≤ B) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod d), a k) ≤
      16 * (d : ℝ) * Real.sqrt (M * B) := by
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hB' : 0 ≤ B * (d : ℝ) ^ 2 / 16 := by positivity
  have hpt : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
      a k ≤ min M ((B * (d : ℝ) ^ 2 / 16) /
        ((k.valMinAbs.natAbs : ℝ) ^ 2)) := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    refine le_min (hmass k hk) ?_
    have hmpos : 0 < (k.valMinAbs.natAbs : ℝ) := by
      have hne : k.valMinAbs ≠ 0 := fun h => hk0 ((ZMod.valMinAbs_eq_zero k).mp h)
      have : 0 < k.valMinAbs.natAbs := Int.natAbs_pos.mpr hne
      exact_mod_cast this
    have hlow := one_sub_stdAddChar_neg_norm_dfm9x k
    have hlow_nonneg : 0 ≤ 4 * |(k.valMinAbs : ℝ)| / (d : ℝ) := by positivity
    have hlow_sq : (4 * |(k.valMinAbs : ℝ)| / (d : ℝ)) ^ 2 ≤
        ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 :=
      pow_le_pow_left₀ hlow_nonneg hlow 2
    have hmul_le : (4 * |(k.valMinAbs : ℝ)| / (d : ℝ)) ^ 2 * a k ≤ B := by
      calc
        (4 * |(k.valMinAbs : ℝ)| / (d : ℝ)) ^ 2 * a k
            ≤ ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * a k :=
              mul_le_mul_of_nonneg_right hlow_sq (ha0 k)
        _ = a k * ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 := by ring
        _ ≤ B := hdiff k hk
    have hmabs : |(k.valMinAbs : ℝ)| = (k.valMinAbs.natAbs : ℝ) := by
      have hZ : |k.valMinAbs| = ((k.valMinAbs.natAbs : ℕ) : ℤ) :=
        Int.abs_eq_natAbs k.valMinAbs
      rw [← Int.cast_abs, hZ]
      norm_num
    rw [hmabs] at hmul_le
    have hcoef_pos : (0 : ℝ) < 16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hm2 : (0 : ℝ) < (k.valMinAbs.natAbs : ℝ) ^ 2 := by positivity
      positivity
    have hbound2 : (16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2) * a k ≤ B := by
      have heq : (16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2) =
          (4 * (k.valMinAbs.natAbs : ℝ) / (d : ℝ)) ^ 2 := by ring
      rwa [heq]
    have hrw : (B * (d : ℝ) ^ 2 / 16) / ((k.valMinAbs.natAbs : ℝ) ^ 2) =
        B / (16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2) := by
      field_simp [hdpos.ne', hmpos.ne']
    rw [hrw]
    exact (le_div_iff₀ hcoef_pos).mpr (by rwa [mul_comm] at hbound2)
  have hz := zmod_sum_min_inv_sq_dfm9x (d := d) M (B * (d : ℝ) ^ 2 / 16) hM hB'
  have hsqrt : Real.sqrt (M * (B * (d : ℝ) ^ 2 / 16)) ≤ (d : ℝ) * Real.sqrt (M * B) / 4 := by
    have hprod : M * (B * (d : ℝ) ^ 2 / 16) = (M * B) * (d : ℝ) ^ 2 / 16 := by ring
    rw [hprod]
    have hMB : 0 ≤ M * B := mul_nonneg hM hB
    rw [show (M * B) * (d : ℝ) ^ 2 / 16 = (M * B) * ((d : ℝ) / 4) ^ 2 by ring]
    rw [Real.sqrt_mul hMB, Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) / 4)]
    ring_nf
    exact le_rfl
  calc
    (∑ k ∈ Finset.univ.erase (0 : ZMod d), a k)
        ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod d),
          min M ((B * (d : ℝ) ^ 2 / 16) / ((k.valMinAbs.natAbs : ℝ) ^ 2)) :=
            Finset.sum_le_sum hpt
    _ ≤ 8 * Real.sqrt (M * (B * (d : ℝ) ^ 2 / 16)) := hz
    _ ≤ 8 * ((d : ℝ) * Real.sqrt (M * B) / 4) := by
      exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ ≤ 16 * (d : ℝ) * Real.sqrt (M * B) := by
      have hnonneg : 0 ≤ (d : ℝ) * Real.sqrt (M * B) := by positivity
      nlinarith

/-- Assembly of the discrete Fourier mass estimate from the pointwise mass
bound, the pointwise second-difference bound, and the frequency summation
bound. The constant is 32, coming from the two regimes eta at most one and
eta greater than one. -/
theorem leaf_discrete_fourier_mass_split :
    ∃ J : ℝ, 0 < J ∧ ∀ (d : ℕ) [NeZero d] (f : ℤ → ℂ) (D η : ℝ),
      0 ≤ D → 0 < η → (Function.support f).Finite →
      (∑' n : ℤ, ‖f n‖) ≤ D * (1 + η) →
      (∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖) ≤ D / η →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod d)),
        ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖) ≤ J * D * (d : ℝ) := by
  refine ⟨32, by norm_num, ?_⟩
  intro d _ f D η hD hη hf hmass hdiff
  let a : ZMod d → ℝ := fun k =>
    ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖
  have ha0 : ∀ k, 0 ≤ a k := fun k => norm_nonneg _
  have hM : 0 ≤ D * (1 + η) := mul_nonneg hD (by linarith)
  have hB : 0 ≤ D / η := div_nonneg hD hη.le
  have hmass_a : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
      a k ≤ D * (1 + η) := by
    intro k hk
    exact (leaf_fourier_l1_bound_dfm9x (d := d) f hf k).trans hmass
  have hdiff_a : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
      a k * ‖(1 : ℂ) - ZMod.stdAddChar (-k)‖ ^ 2 ≤ D / η := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    calc
      a k * ‖(1 : ℂ) - ZMod.stdAddChar (-k)‖ ^ 2
          = ‖(1 : ℂ) - ZMod.stdAddChar (-k)‖ ^ 2 * a k := by ring
      _ ≤ ∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖ :=
          leaf_fourier_second_difference_dfm9x (d := d) f hf k hk0
      _ ≤ D / η := hdiff
  have hcard : (Finset.univ.erase (0 : ZMod d)).card ≤ d := by
    calc
      (Finset.univ.erase (0 : ZMod d)).card ≤ (Finset.univ : Finset (ZMod d)).card :=
        Finset.card_erase_le
      _ = d := by simp
  by_cases hη1 : η ≤ 1
  · have hsum : (∑ k ∈ Finset.univ.erase (0 : ZMod d), a k) ≤
        (d : ℝ) * (D * (1 + η)) := by
      calc
        (∑ k ∈ Finset.univ.erase (0 : ZMod d), a k)
            ≤ ∑ _k ∈ Finset.univ.erase (0 : ZMod d), (D * (1 + η)) :=
              Finset.sum_le_sum hmass_a
        _ = ((Finset.univ.erase (0 : ZMod d)).card : ℝ) * (D * (1 + η)) := by simp
        _ ≤ (d : ℝ) * (D * (1 + η)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
    have htwo : (d : ℝ) * (D * (1 + η)) ≤ 32 * D * (d : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have h1η : D * (1 + η) ≤ D * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hD
      calc
        (d : ℝ) * (D * (1 + η)) ≤ (d : ℝ) * (D * 2) :=
          mul_le_mul_of_nonneg_left h1η hd0
        _ = 2 * D * (d : ℝ) := by ring
        _ ≤ 32 * D * (d : ℝ) := by nlinarith
    exact hsum.trans htwo
  · have hsplit := leaf_frequency_split_bound_dfm9x (d := d) (D * (1 + η)) (D / η)
      hM hB a ha0 hmass_a hdiff_a
    have hsqrt : Real.sqrt ((D * (1 + η)) * (D / η)) ≤ D * Real.sqrt 2 := by
      have hprod : (D * (1 + η)) * (D / η) = D ^ 2 * ((1 + η) / η) := by
        field_simp [hη.ne']
      rw [hprod, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD]
      apply mul_le_mul_of_nonneg_left _ hD
      apply Real.sqrt_le_sqrt
      have hratio : (1 + η) / η ≤ 2 := by
        rw [div_le_iff₀ hη]
        linarith
      exact hratio
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hstep : 16 * (d : ℝ) * Real.sqrt ((D * (1 + η)) * (D / η)) ≤
        32 * D * (d : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      calc
        16 * (d : ℝ) * Real.sqrt ((D * (1 + η)) * (D / η))
            ≤ 16 * (d : ℝ) * (D * Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = (16 * Real.sqrt 2) * D * (d : ℝ) := by ring
        _ ≤ (16 * 2) * D * (d : ℝ) := by
              have h16 : 16 * Real.sqrt 2 ≤ 16 * 2 :=
                mul_le_mul_of_nonneg_left hsq2 (by norm_num)
              have h16D : (16 * Real.sqrt 2) * D ≤ (16 * 2) * D :=
                mul_le_mul_of_nonneg_right h16 hD
              exact mul_le_mul_of_nonneg_right h16D hd0
        _ = 32 * D * (d : ℝ) := by ring
    exact hsplit.trans hstep

end LeanLab.BHP1997.UnitWindow918

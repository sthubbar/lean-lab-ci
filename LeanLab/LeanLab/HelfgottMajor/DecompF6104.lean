import Mathlib
import LeanLab.HelfgottMajor.SPLIT_logDeriv_zeta_left_short_le

/-!
Split of `SqShortLeftLeaves.logDeriv_zeta_left_short_main_le` in
`LeanLab.HelfgottMajor.SPLIT_logDeriv_zeta_left_short_le`.

We reduce `|t| ≤ 2` to `0 ≤ t ≤ 2` by complex conjugation symmetry, bound the Lipschitz
constants of the von Mangoldt Dirichlet series by `5` and the elementary expression by `6`
on `[0, 2]`, and evaluate the full expression on a 275-point midpoint grid of `[0, 2]`
with half-step `1/275`, giving `1.702 + 11 * (1/275) = 1.742 ≤ 1.78 - 1/27`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp457b
namespace SqShortLeftLeaves
open Complex
open scoped Real

private lemma cpow_nat_conj_F6104 (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ z) = (n : ℂ) ^ (starRingEnd ℂ z) := by
  have hre : 0 < ((n : ℂ)).re := by
    simp [Nat.pos_of_ne_zero hn]
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    have := Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by norm_cast, this]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

private lemma lseries_vonMangoldt_conj_F6104 (z : ℂ) :
    starRingEnd ℂ (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z) =
    LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (starRingEnd ℂ z) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  congr 1
  ext n
  unfold LSeries.term
  split_ifs with hn
  · simp
  · rw [map_div₀, Complex.conj_ofReal, cpow_nat_conj_F6104 n hn z]

private lemma tan_conj_F6104 (w : ℂ) :
    starRingEnd ℂ (Complex.tan w) = Complex.tan (starRingEnd ℂ w) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, map_div₀,
    Complex.sin_conj, Complex.cos_conj]

/-- LEAF: symmetry of the main expression under `t ↦ -t`, since complex conjugation preserves
the norm and maps `3/2 - t*I` to `3/2 + t*I`. -/
theorem logDeriv_zeta_left_short_main_neg_F6104 (t : ℝ) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (-t : ℝ) * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (-t : ℝ) * I)
      + 1 / (2 * ((3 / 2 : ℂ) - (-t : ℝ) * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (-t : ℝ) * I) / 2)‖ =
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I)
      + 1 / (2 * ((3 / 2 : ℂ) - t * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ := by
  set z : ℂ := (3 / 2 : ℂ) - t * I with hz_def
  have hz_conj : starRingEnd ℂ z = (3 / 2 : ℂ) - (-t : ℝ) * I := by
    rw [hz_def, map_sub, map_div₀, map_ofNat, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  have harg_z : z.arg ≠ Real.pi := by
    have hre : 0 < z.re := by rw [hz_def]; simp
    intro h
    have hlt := Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)
    linarith
  have harg_2pi : (2 * (π : ℂ)).arg ≠ Real.pi := by
    have hre : 0 < (2 * (π : ℂ)).re := by simp [Real.pi_pos]
    intro h
    have hlt := Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)
    linarith
  have hconj_eq :
      starRingEnd ℂ
        (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z
          + Complex.log (2 * (π : ℂ)) - Complex.log z
          + 1 / (2 * z)
          + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * z / 2)) =
      LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (-t : ℝ) * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (-t : ℝ) * I)
        + 1 / (2 * ((3 / 2 : ℂ) - (-t : ℝ) * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (-t : ℝ) * I) / 2) := by
    rw [map_add, map_add, map_sub, map_add, lseries_vonMangoldt_conj_F6104,
      ← Complex.log_conj _ harg_2pi, ← Complex.log_conj _ harg_z]
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal, tan_conj_F6104,
      hz_conj]
  rw [← hconj_eq, Complex.norm_conj]

/-- LEAF: Lipschitz bound with constant `5` for the von Mangoldt Dirichlet series along the
vertical line `Re z = 3/2`, from the convergent derivative bound
`∑ Λ(n) log(n) n^(-3/2) < 4 < 5`. -/
theorem logDeriv_zeta_left_short_L_lipschitz_F6104 (t₁ t₂ : ℝ) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t₁ * I)
      - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t₂ * I)‖
      ≤ 5 * |t₁ - t₂| := by
  sorry

private lemma norm_z_ge_F6104 (t : ℝ) : (3 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) - t * I‖ := by
  have h := Complex.abs_re_le_norm ((3 / 2 : ℂ) - t * I)
  have hre : ((3 / 2 : ℂ) - t * I).re = 3 / 2 := by simp
  rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h
  exact h

private lemma norm_cos_sq_ge_half_F6104 (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ^ 2 := by
  have harg : (π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2 =
      ((3 * π / 4 : ℝ) : ℂ) + ((- (π * t / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg]
  have hre : (Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)).re =
      Real.cos (3 * π / 4) * Real.cosh (-(π * t / 2)) := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_mul, sub_self]
  have hcos : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    have h1 : (3 * π / 4 : ℝ) = π - π / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hcosh : 1 ≤ Real.cosh (-(π * t / 2)) := Real.one_le_cosh _
  have habs : Real.sqrt 2 / 2 ≤ ‖Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)‖ := by
    calc Real.sqrt 2 / 2
        = (Real.sqrt 2 / 2) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt 2 / 2) * Real.cosh (-(π * t / 2)) := by
          gcongr
      _ = |Real.cos (3 * π / 4) * Real.cosh (-(π * t / 2))| := by
          rw [hcos, abs_mul, abs_neg, abs_of_nonneg (by positivity),
            abs_of_nonneg (by linarith)]
      _ = |(Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)).re| := by
          rw [hre]
      _ ≤ ‖Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)‖ :=
          Complex.abs_re_le_norm _
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2, norm_nonneg (Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I))]

/-- LEAF: Lipschitz bound with constant `6` for the elementary part
`log(2π) - log(z) + 1/(2z) + (π/2) tan(π z / 2)` at `z = 3/2 - t*I`, from the uniform
derivative bound `2/3 + 2/9 + π^2 / 2 ≤ 6`. -/
theorem logDeriv_zeta_left_short_elem_lipschitz_F6104 (t₁ t₂ : ℝ) :
    ‖(Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t₁ * I)
        + 1 / (2 * ((3 / 2 : ℂ) - t₁ * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t₁ * I) / 2))
      - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t₂ * I)
        + 1 / (2 * ((3 / 2 : ℂ) - t₂ * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t₂ * I) / 2))‖
      ≤ 6 * |t₁ - t₂| := by
  let g : ℝ → ℂ := fun t =>
    Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I)
      + 1 / (2 * ((3 / 2 : ℂ) - t * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (I / ((3 / 2 : ℂ) - t * I)
        + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
        - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2) t := by
    intro t
    set z : ℂ := (3 / 2 : ℂ) - t * I with hz_def
    have hz_ne : z ≠ 0 := by
      intro h0
      have hge := norm_z_ge_F6104 t
      rw [← hz_def, h0, norm_zero] at hge
      norm_num at hge
    have hz_slit : z ∈ Complex.slitPlane := by
      left
      rw [hz_def]
      simp
    have hcos_ne : Complex.cos ((π : ℂ) * z / 2) ≠ 0 := by
      intro h0
      have hge := norm_cos_sq_ge_half_F6104 t
      rw [← hz_def, h0, norm_zero] at hge
      norm_num at hge
    have hz_d : HasDerivAt (fun s : ℝ => (3 / 2 : ℂ) - (s : ℂ) * I) (-I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) t := h1.mul_const I
      have h3 : HasDerivAt (fun s : ℝ => (3 / 2 : ℂ) - (s : ℂ) * I) (0 - 1 * I) t :=
        (hasDerivAt_const t (3 / 2 : ℂ)).sub h2
      convert h3 using 1
      ring
    have hlog_d : HasDerivAt (fun s : ℝ => Complex.log ((3 / 2 : ℂ) - (s : ℂ) * I))
        ((-I) / z) t := by
      have h : HasDerivAt (fun s : ℝ => Complex.log ((3 / 2 : ℂ) - (s : ℂ) * I))
          ((-I) • z⁻¹) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hz_slit).scomp t hz_d
      convert h using 1
      rw [smul_eq_mul]
      ring
    have hinv_d : HasDerivAt (fun s : ℝ => (1 : ℂ) / (2 * ((3 / 2 : ℂ) - (s : ℂ) * I)))
        (I / (2 * z ^ 2)) t := by
      have h2z : HasDerivAt (fun s : ℝ => 2 * ((3 / 2 : ℂ) - (s : ℂ) * I)) (2 * (-I)) t :=
        hz_d.const_mul 2
      have h2z_ne : 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz_ne
      have h := h2z.inv h2z_ne
      have heq : (fun s : ℝ => (1 : ℂ) / (2 * ((3 / 2 : ℂ) - (s : ℂ) * I))) =
          (fun s : ℝ => (2 * ((3 / 2 : ℂ) - (s : ℂ) * I))⁻¹) := by
        ext s; simp [one_div]
      rw [heq]
      convert h using 1
      rw [← hz_def]
      field_simp [hz_ne]
    have htan_d : HasDerivAt (fun s : ℝ => (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
        (-((π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * z / 2) ^ 2)) t := by
      have harg_d : HasDerivAt (fun s : ℝ => (π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2)
          ((π : ℂ) * (-I) / 2) t :=
        (hz_d.const_mul (π : ℂ)).div_const 2
      have hsin_d : HasDerivAt (fun s : ℝ => Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
          (((π : ℂ) * (-I) / 2) • Complex.cos ((π : ℂ) * z / 2)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((π : ℂ) * z / 2)).scomp t harg_d
      have hcos_d : HasDerivAt (fun s : ℝ => Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
          (((π : ℂ) * (-I) / 2) • -Complex.sin ((π : ℂ) * z / 2)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_cos ((π : ℂ) * z / 2)).scomp t harg_d
      have hdiv_d := hsin_d.div hcos_d hcos_ne
      have hmul_d := hdiv_d.const_mul ((π : ℂ) / 2)
      have heq : (fun s : ℝ => (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2)) =
          (fun s : ℝ => (π : ℂ) / 2 * (Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2) /
            Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))) := by
        ext s; rw [Complex.tan_eq_sin_div_cos]
      rw [heq]
      convert hmul_d using 1
      rw [← hz_def]
      simp only [smul_eq_mul]
      have hsc := Complex.cos_sq_add_sin_sq ((π : ℂ) * z / 2)
      field_simp [hcos_ne]
      linear_combination (4 : ℂ) * hsc
    have hcomb := (((hasDerivAt_const t (Complex.log (2 * (π : ℂ)))).sub hlog_d).add hinv_d).add htan_d
    convert hcomb using 1
    ring
  have hnorm_deriv : ∀ t : ℝ,
      ‖I / ((3 / 2 : ℂ) - t * I)
        + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
        - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2‖ ≤ 6 := by
    intro t
    have hz := norm_z_ge_F6104 t
    have hcos := norm_cos_sq_ge_half_F6104 t
    have h1 : ‖I / ((3 / 2 : ℂ) - t * I)‖ ≤ 2 / 3 := by
      rw [norm_div, Complex.norm_I]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h2 : ‖I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)‖ ≤ 2 / 9 := by
      rw [norm_div, Complex.norm_I, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : ‖(π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2‖ ≤ 5 := by
      rw [norm_div, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(4 : ℂ)‖ = 4 by norm_num, mul_one,
        norm_pow]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    have htri1 := norm_sub_le
      (I / ((3 / 2 : ℂ) - t * I) + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2))
      ((π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2)
    have htri2 := norm_add_le
      (I / ((3 / 2 : ℂ) - t * I))
      (I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2))
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t => I / ((3 / 2 : ℂ) - t * I)
      + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
      - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2)
    (s := Set.univ) (C := 6)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => hnorm_deriv t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [g, Real.norm_eq_abs] using hlip

/-- LEAF: finite midpoint grid evaluation on `[0, 2]`, bounding the norm of the main expression
at each of the 275 grid midpoints `(2k + 1) / 275` by `1.702`. -/
theorem logDeriv_zeta_left_short_grid_F6104 (k : Fin 275) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)
      + Complex.log (2 * (π : ℂ))
      - Complex.log ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)
      + 1 / (2 * ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) / 2)‖
      ≤ 1.702 := by
  sorry

private lemma exists_grid_point_F6104 (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ k : Fin 275, |t - (2 * (k : ℝ) + 1) / 275| ≤ 1 / 275 := by
  by_cases htop : t = 2
  · refine ⟨⟨274, by norm_num⟩, ?_⟩
    rw [htop]
    norm_num
  · have hlt : t < 2 := lt_of_le_of_ne ht2 htop
    have hnn : 0 ≤ (275 / 2 : ℝ) * t := by linarith
    have hlt275 : (275 / 2 : ℝ) * t < 275 := by linarith
    set m : ℕ := Nat.floor ((275 / 2 : ℝ) * t)
    have hm_lt : m < 275 := by
      exact (Nat.floor_lt hnn).mpr (by exact_mod_cast hlt275)
    have hm_le : (m : ℝ) ≤ (275 / 2 : ℝ) * t := Nat.floor_le hnn
    have hm_gt : (275 / 2 : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one ((275 / 2 : ℝ) * t)
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [abs_le]
    constructor <;> dsimp <;> linarith

/-- Assembly of `logDeriv_zeta_left_short_main_le` from the four leaves, with no sorry. -/
theorem logDeriv_zeta_left_short_main_le_F6104 (t : ℝ) (ht : |t| ≤ 2) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I) + 1 / (2 * ((3 / 2 : ℂ) - t * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ≤ 1.78 - 1 / 27 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)‖ ≤ 1.78 - 1 / 27 by
    by_cases ht0 : 0 ≤ t
    · exact hnonneg t ht0 (le_trans (le_abs_self t) ht)
    · have hneg0 : 0 ≤ -t := by linarith
      have hneg2 : -t ≤ 2 := le_trans (neg_le_abs t) ht
      have hsym := logDeriv_zeta_left_short_main_neg_F6104 t
      rw [← hsym]
      exact hnonneg (-t) hneg0 hneg2
  intro s hs0 hs2
  obtain ⟨k, hk⟩ := exists_grid_point_F6104 s hs0 hs2
  set tk : ℝ := (2 * (k : ℝ) + 1) / 275 with htk_def
  have hL := logDeriv_zeta_left_short_L_lipschitz_F6104 s tk
  have hE := logDeriv_zeta_left_short_elem_lipschitz_F6104 s tk
  have hG := logDeriv_zeta_left_short_grid_F6104 k
  have hsplit :
      (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)) =
      (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
        + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
      + (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I))
      + ((Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
          + 1 / (2 * ((3 / 2 : ℂ) - s * I))
          + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2))
        - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
          + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
          + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))) := by
    ring
  rw [hsplit]
  have htri1 := norm_add_le
    ((LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
        + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
      + (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)))
    ((Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2))
      - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
        + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)))
  have htri2 := norm_add_le
    (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
      + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
    (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
      - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I))
  have hG' : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
      + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)‖ ≤ 1.702 := by
    simpa [htk_def] using hG
  linarith

end SqShortLeftLeaves
end LeanLab.HelfgottMajor.Decomp457b

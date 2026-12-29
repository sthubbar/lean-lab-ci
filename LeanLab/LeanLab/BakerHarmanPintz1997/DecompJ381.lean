/-
Baker, Harman and Pintz 1997, pages 11, 23 and 24.
CODEX task223. Principal character diagnostic for the sealed large L leaf.
The old leaf is refuted with clean axioms, and U-1609 re-cut it against that refutation.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.Statements
import LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
import LeanLab.BakerHarmanPintz1997.DecompJ883
open scoped Real

namespace LeanLab.BakerHarmanPintz1997
open Finset

namespace LargeL223
attribute [local instance] Classical.propDecidable
open MeasureTheory intervalIntegral

/-- Page 24 diagnostic. A derivative bound controls the left Riemann sum error. -/
theorem sum_integral_error (f f' : ℝ → ℂ) (a b : ℕ) (hab : a ≤ b) {D : ℝ}
    (hD : 0 ≤ D)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hd : ∀ x ∈ Set.Icc (a : ℝ) b, ‖f' x‖ ≤ D) :
    ‖(∑ n ∈ Ico a b, f n) - ∫ x in (a : ℝ)..b, f x‖ ≤ (b - a : ℕ) * D := by
  have hc : ContinuousOn f (Set.Icc (a : ℝ) b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint : ∀ n ∈ Ico a b, IntervalIntegrable f volume (n : ℝ) (n + 1) := by
    intro n hn
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [Set.uIcc_of_le (by norm_num : (n : ℝ) ≤ n + 1)]
    intro x hx
    have hn' := mem_Ico.mp hn
    have hna : (a : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hnb : (n : ℝ) + 1 ≤ b := by exact_mod_cast hn'.2
    exact ⟨hna.trans hx.1, hx.2.trans hnb⟩
  have he : ∀ n ∈ Ico a b,
      ‖f n - ∫ x in (n : ℝ)..(n + 1), f x‖ ≤ D := by
    intro n hn
    have hn' := mem_Ico.mp hn
    have hna : (a : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hnb : (n : ℝ) + 1 ≤ b := by exact_mod_cast hn'.2
    have hsub : Set.Icc (n : ℝ) (n + 1) ⊆ Set.Icc (a : ℝ) b :=
      fun x hx => ⟨hna.trans hx.1, hx.2.trans hnb⟩
    have hpoint : ∀ x ∈ Set.Icc (n : ℝ) (n + 1), ‖f n - f x‖ ≤ D := by
      intro x hx
      have hb := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun y hy => (hf y (hsub hy)).hasDerivWithinAt)
        (fun y hy => hd y (hsub ⟨hy.1, hy.2.le⟩)) x hx
      rw [norm_sub_rev] at hb
      exact hb.trans (by nlinarith [hx.2])
    have hid : f n - ∫ x in (n : ℝ)..(n + 1), f x =
        ∫ x in (n : ℝ)..(n + 1), (f n - f x) := by
      rw [integral_sub intervalIntegrable_const (hint n hn), intervalIntegral.integral_const]
      simp
    rw [hid]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ)) (b := n + 1) (fun x hx => hpoint x (by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact ⟨hx.1.le, hx.2⟩))
    simpa using hh
  have hi := sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ)) hab
    (fun n hn => by simpa only [Nat.cast_add, Nat.cast_one] using hint n (Finset.mem_Ico.mpr hn))
  rw [← hi, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ico a b, ‖f n - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ico a b, D := by
      apply sum_le_sum
      intro n hn
      simpa only [Nat.cast_add, Nat.cast_one] using he n hn
    _ = _ := by simp

/-- Page 24 diagnostic. The derivative of a principal critical line term. -/
theorem principal_hasDerivAt (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-(half t)))
      ((-(half t)) * (x : ℂ) ^ (-(half t) - 1)) x := by
  apply hasDerivAt_ofReal_cpow_const hx.ne'
  intro h
  have hh := congrArg Complex.re h
  norm_num [half] at hh

/-- Page 24 diagnostic. Critical line terms have inverse square root norm. -/
theorem principal_norm (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (-(half t))‖ = x ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  congr 1
  norm_num [half]

/-- Page 24 diagnostic. A uniform derivative norm bound on a positive interval. -/
theorem principal_derivative_norm (t : ℝ) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    ‖(-(half t)) * (x : ℂ) ^ (-(half t) - 1)‖ ≤ (|t| + 1) * a ^ (-3 / 2 : ℝ) := by
  have hx := ha.trans_le hax
  have hh : ‖half t‖ ≤ |t| + 1 := by
    unfold half
    calc
      _ ≤ ‖(1 : ℂ) / 2‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by simp [Real.norm_eq_abs]; linarith
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(half t) - 1).re = (-3 / 2 : ℝ) := by simp [half]; norm_num
  rw [hre]
  exact mul_le_mul hh (Real.rpow_le_rpow_of_nonpos ha hax (by norm_num))
    (by positivity) (by positivity)

/-- Page 24 diagnostic. The principal integral retains a square root length main term. -/
theorem principal_integral_lower {a t : ℝ} (ha : 0 < a) :
    a ^ (1 / 2 : ℝ) / (|t| + 1) ≤
      ‖∫ x in a..(4 * a), (x : ℂ) ^ (-(half t))‖ := by
  have hr : -1 < (-(half t)).re := by norm_num [half]
  rw [integral_cpow (Or.inl hr), norm_div]
  have hre : (-(half t) + 1).re = (1 / 2 : ℝ) := by norm_num [half]
  have hnum : a ^ (1 / 2 : ℝ) ≤
      ‖((4 * a : ℝ) : ℂ) ^ (-(half t) + 1) - (a : ℂ) ^ (-(half t) + 1)‖ := by
    have hh := norm_sub_norm_le (((4 * a : ℝ) : ℂ) ^ (-(half t) + 1))
      ((a : ℂ) ^ (-(half t) + 1))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos ha, hre, Real.mul_rpow (by norm_num) ha.le] at hh
    have hfour : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]; norm_num
    rw [hfour] at hh
    linarith
  have hden : ‖-(half t) + 1‖ ≤ |t| + 1 := by
    have heq : -(half t) + 1 = (1 : ℂ) / 2 + (-t : ℂ) * Complex.I := by
      unfold half; ring
    rw [heq]
    calc
      _ ≤ ‖(1 : ℂ) / 2‖ + ‖(-t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by simp [Real.norm_eq_abs]; linarith
  have hd0 : 0 < ‖-(half t) + 1‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hh := congrArg Complex.re hz
    norm_num [half] at hh
  exact div_le_div₀ (by positivity) hnum hd0 hden

/-- Page 24 diagnostic. The principal unsieved interval has an explicit lower bound. -/
theorem principal_sum_lower (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (k : ℝ) ^ (1 / 2 : ℝ) / (|t| + 1) -
      (3 * |t| + 4) * (k : ℝ) ^ (-1 / 2 : ℝ) ≤
    ‖∑ n ∈ Ioo k (4 * k), (n : ℂ) ^ (-(half t))‖ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb := sum_integral_error (fun x => (x : ℂ) ^ (-(half t)))
    (fun x => (-(half t)) * (x : ℂ) ^ (-(half t) - 1)) k (4 * k) (by omega)
    (D := (|t| + 1) * (k : ℝ) ^ (-3 / 2 : ℝ)) (by positivity)
    (fun x hx => principal_hasDerivAt t (hk0.trans_le hx.1))
    (fun x hx => principal_derivative_norm t hk0 hx.1)
  have hcount : (4 * k - k : ℕ) = 3 * k := by omega
  rw [hcount] at hb
  have hpower : (k : ℝ) * (k : ℝ) ^ (-3 / 2 : ℝ) = (k : ℝ) ^ (-1 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk0]
    norm_num
  have herr : ‖(∑ n ∈ Ico k (4 * k), (n : ℂ) ^ (-(half t))) -
      ∫ x in (k : ℝ)..(4 * k), (x : ℂ) ^ (-(half t))‖ ≤
        3 * (|t| + 1) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    convert hb using 1
    · simp
    · push_cast
      rw [← hpower]
      ring
  have hsplit : (∑ n ∈ Ico k (4 * k), (n : ℂ) ^ (-(half t))) =
      (k : ℂ) ^ (-(half t)) + ∑ n ∈ Ioo k (4 * k), (n : ℂ) ^ (-(half t)) := by
    rw [← Finset.sum_insert (f := fun n : ℕ => (n : ℂ) ^ (-(half t))) (by simp)]
    congr 1
    ext n
    simp only [mem_insert, mem_Ico, mem_Ioo]
    omega
  have hl := principal_integral_lower (t := t) hk0
  have hn := norm_sub_norm_le
    (∫ x in (k : ℝ)..(4 * k), (x : ℂ) ^ (-(half t)))
    (∑ n ∈ Ico k (4 * k), (n : ℂ) ^ (-(half t)))
  rw [norm_sub_rev] at hn
  rw [hsplit] at hn
  have ht := norm_add_le ((k : ℂ) ^ (-(half t)))
    (∑ n ∈ Ioo k (4 * k), (n : ℂ) ^ (-(half t)))
  have hkterm : ‖(k : ℂ) ^ (-(half t))‖ = (k : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using principal_norm t hk0
  rw [hkterm] at ht
  rw [hsplit] at herr
  nlinarith

/-- Page 24 diagnostic. A nonempty unit spaced principal height configuration. -/
noncomputable def principalCfg (J : ℕ) : Cfg where
  q := 1
  T := 2 * J
  S := (range J).image (fun i : ℕ => (((J + i : ℕ) : ℝ), (1 : DirichletCharacter ℂ 1)))

/-- Page 24 diagnostic. The two short factors can both be the monomial one. -/
noncomputable def unitPolynomial : DP := ⟨fun _ => 1, {1}⟩

/-- Page 24 diagnostic. Every sampled height has a large principal long factor. -/
theorem principal_sample_lower (J : ℕ) (hJ : 16 ≤ J) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 2 * J) :
    (J : ℝ) ^ 3 / 4 ≤
      ‖∑ n ∈ Ioo (J ^ 8) (4 * J ^ 8), (n : ℂ) ^ (-(half t))‖ := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have hJ16 : (16 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : ((J ^ 8 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (J : ℝ) ^ 4 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hJ0.le]
    norm_num
  have hp' : ((J ^ 8 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) = ((J : ℝ) ^ 4)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity), hp]
  have hb := principal_sum_lower (J ^ 8) (by positivity) t
  rw [hp, hp', abs_of_nonneg ht0] at hb
  have hm : (J : ℝ) ^ 3 / 3 ≤ (J : ℝ) ^ 4 / (t + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < t + 1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show t + 1 ≤ 3 * (J : ℝ) by linarith)
      (show 0 ≤ (J : ℝ) ^ 3 by positivity)]
  have hp7 : 72 * (J : ℝ) + 48 ≤ (J : ℝ) ^ 7 := by
    have hh : (16 : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hJ16 2
    have hh' := mul_le_mul_of_nonneg_right hh hJ0.le
    have hh7 : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ 7 := pow_le_pow_right₀ hJ1 (by omega)
    nlinarith
  have he : (3 * t + 4) * ((J : ℝ) ^ 4)⁻¹ ≤ (J : ℝ) ^ 3 / 12 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (J : ℝ) ^ 4)]
    have hid : (J : ℝ) ^ 3 / 12 * (J : ℝ) ^ 4 = (J : ℝ) ^ 7 / 12 := by ring
    rw [hid]
    linarith
  linarith

/-- Page 11 and page 24 diagnostic. The principal sample set is well spaced. -/
theorem principalCfg_wellSpaced (J : ℕ) : (principalCfg J).WellSpaced := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  have hiJ := mem_range.mp hi
  constructor
  · simp only [principalCfg, Nat.cast_add, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (J : ℝ) + i)]
    have : (i : ℝ) < J := by exact_mod_cast hiJ
    linarith
  · intro e he hχ hne
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    have hij : i ≠ j := by intro hij; subst j; exact hne rfl
    simp only [Nat.cast_add, add_sub_add_left_eq_sub]
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      rw [abs_of_nonpos (by linarith : (i : ℝ) - j ≤ 0)]
      linarith
    · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (i : ℝ) - j)]
      linarith

/-- Page 24 diagnostic. All principal ordinates lie in the required upper half interval. -/
theorem principalCfg_heights (J : ℕ) :
    ∀ e ∈ (principalCfg J).S, e.2 = 1 →
      (principalCfg J).T / 2 ≤ |e.1| ∧ |e.1| ≤ (principalCfg J).T := by
  intro e he hχ
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  have hiJ : (i : ℝ) < J := by exact_mod_cast mem_range.mp hi
  simp only [principalCfg, Nat.cast_add, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (J : ℝ) + i)]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Page 24 diagnostic. The two short factors meet the exact sealed coefficient and length bounds. -/
theorem unitPolynomial_famOK :
    FamOK (fun _ => [unitPolynomial, unitPolynomial]) [fun _ => 2, fun _ => 2] 0 (1 / 4) 1 := by
  intro x
  refine ⟨rfl, ?_⟩
  intro i hi hi'
  have hi0 : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases hi0 with rfl | rfl <;>
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
  all_goals
    constructor
    · intro n hn
      simp only [unitPolynomial, mem_singleton] at hn
      subst n
      norm_num
    · intro n hn
      simp [unitPolynomial, Real.rpow_zero]

/-- Page 24 diagnostic. The total product norm grows at the square root x scale. -/
theorem principal_product_lower (J : ℕ) (hJ : 16 ≤ J) :
    (J : ℝ) ^ 4 / 4 ≤ norm1prod
      [unitPolynomial, unitPolynomial, (⟨fun _ => 1, Ioo (J ^ 8) (4 * J ^ 8)⟩ : DP)]
      (principalCfg J) := by
  have hinj : Function.Injective (fun i : ℕ =>
      (((J + i : ℕ) : ℝ), (1 : DirichletCharacter ℂ 1))) := by
    intro i j hij
    have hh := congrArg Prod.fst hij
    dsimp only at hh
    have hnat : J + i = J + j := by exact_mod_cast hh
    omega
  unfold norm1prod
  rw [principalCfg, sum_image (fun i _ j _ h => hinj h)]
  have hterm : ∀ i ∈ range J,
      ‖([unitPolynomial, unitPolynomial, (⟨fun _ => 1, Ioo (J ^ 8) (4 * J ^ 8)⟩ : DP)].map
        (fun P => P.eval (1 : DirichletCharacter ℂ 1) (half ((J + i : ℕ) : ℝ)))).prod‖ =
      ‖∑ n ∈ Ioo (J ^ 8) (4 * J ^ 8), (n : ℂ) ^ (-(half ((J + i : ℕ) : ℝ)))‖ := by
    intro i hi
    have hχ : ∀ z : ZMod 1, (1 : DirichletCharacter ℂ 1) z = 1 := by
      intro z
      apply MulChar.one_apply
      have hz : z = 1 := Subsingleton.elim _ _
      rw [hz]
      exact isUnit_one
    simp [DP.eval, unitPolynomial, hχ]
  rw [sum_congr rfl hterm]
  calc
    _ = ∑ i ∈ range J, (J : ℝ) ^ 3 / 4 := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply principal_sample_lower J hJ (by positivity)
      have hh : (i : ℝ) < J := by exact_mod_cast mem_range.mp hi
      push_cast
      linarith

/-- Pages 11 and 24 diagnostic. The principal sample configurations satisfy Std. -/
theorem principalCfg_std (J : ℕ) (hJ : 16 ≤ J) :
    (principalCfg J).Std (16 * (J : ℝ) ^ 8) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have hJpow : (J : ℝ) ≤ (J : ℝ) ^ 8 := by
    simpa using pow_le_pow_right₀ hJ1 (show 1 ≤ 8 by omega)
  refine ⟨principalCfg_wellSpaced J, by norm_num [principalCfg], ?_, ?_, ?_⟩
  · norm_num [principalCfg]; nlinarith
  · dsimp [principalCfg]; have : (16 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  · norm_num [principalCfg]; nlinarith

/-- Page 23 diagnostic. The sample scales meet both exponential height cutoffs. -/
theorem principalCfg_cutoffs (J : ℕ) (hJ : 16 ≤ J) (hlog : 16 ≤ Real.log J)
    {ε : ℝ} (hε : ε ≤ 1 / 16) :
    T0 (16 * (J : ℝ) ^ 8) ≤ (principalCfg J).T ∧
      (principalCfg J).T ≤ T1 ε (16 * (J : ℝ) ^ 8) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have hx1 : 1 ≤ 16 * (J : ℝ) ^ 8 := by
    have hh := one_le_pow₀ hJ1 (n := 8)
    linarith
  have hlogx : 0 ≤ Real.log (16 * (J : ℝ) ^ 8) := Real.log_nonneg hx1
  have hlogeq : Real.log (16 * (J : ℝ) ^ 8) = Real.log 16 + 8 * Real.log J := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  constructor
  · have hcube : Real.log (16 * (J : ℝ) ^ 8) ≤ (Real.log J) ^ 3 := by
      rw [hlogeq]
      have h16 : Real.log 16 ≤ 16 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)).trans (by norm_num)
      have hh := mul_nonneg (show 0 ≤ Real.log J - 16 by linarith) (sq_nonneg (Real.log J))
      nlinarith [sq_nonneg (Real.log J - 1)]
    have hroot : (Real.log (16 * (J : ℝ) ^ 8) ^ (1 / 3 : ℝ)) ^ 3 =
        Real.log (16 * (J : ℝ) ^ 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx]
      norm_num
    have hle : Real.log (16 * (J : ℝ) ^ 8) ^ (1 / 3 : ℝ) ≤ Real.log J := by
      have hh : (Real.log (16 * (J : ℝ) ^ 8) ^ (1 / 3 : ℝ)) ^ 3 ≤ (Real.log J) ^ 3 := by
        rw [hroot]; exact hcube
      exact (pow_le_pow_iff_left₀ (by positivity) (by linarith : 0 ≤ Real.log J) (by omega : 3 ≠ 0)).mp hh
    have hh := Real.exp_le_exp.mpr hle
    rw [Real.exp_log hJ0] at hh
    dsimp [T0, L, principalCfg]
    linarith
  · have hquarter : (16 * (J : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 2 * (J : ℝ) ^ 2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hJ0.le]
      norm_num
    have hpow := Real.rpow_le_rpow_of_exponent_le hx1
      (show (1 / 4 : ℝ) ≤ 0.45 - 2 * ε / 3 by linarith)
    rw [hquarter] at hpow
    dsimp [principalCfg, T1]
    nlinarith [sq_nonneg ((J : ℝ) - 1)]

/-- Pages 11 and 23 diagnostic. A concrete nonempty configuration meets the source ranges. -/
theorem principal_counterexample_nonempty :
    ∃ J : ℕ, 16 ≤ J ∧ 16 ≤ Real.log J ∧ (principalCfg J).S.Nonempty ∧
      (principalCfg J).Std (16 * (J : ℝ) ^ 8) ∧
      T0 (16 * (J : ℝ) ^ 8) ≤ (principalCfg J).T ∧
      (principalCfg J).T ≤ T1 (1 / 32) (16 * (J : ℝ) ^ 8) ∧
      (principalCfg J).T < 4 * (J : ℝ) ^ 8 := by
  let J : ℕ := ⌈Real.exp 17⌉₊
  have he : Real.exp 17 ≤ (J : ℝ) := Nat.le_ceil _
  have hexp : (18 : ℝ) ≤ Real.exp 17 := by
    convert Real.add_one_le_exp (17 : ℝ) using 1; norm_num
  have hJ : 16 ≤ J := by exact_mod_cast (show (16 : ℝ) ≤ J by linarith)
  have hJ0 : (0 : ℝ) < J := by linarith
  have hlog : 16 ≤ Real.log J := by
    have hh := Real.log_le_log (Real.exp_pos 17) he
    rw [Real.log_exp] at hh
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hp : (J : ℝ) ≤ (J : ℝ) ^ 8 := by
    simpa using pow_le_pow_right₀ hJ1 (show 1 ≤ 8 by omega)
  obtain ⟨hlo, hhi⟩ := principalCfg_cutoffs J hJ hlog (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16)
  refine ⟨J, hJ, hlog, ?_, principalCfg_std J hJ, hlo, hhi, ?_⟩
  · refine ⟨(((J : ℝ), (1 : DirichletCharacter ℂ 1))), ?_⟩
    apply mem_image.mpr
    exact ⟨0, mem_range.mpr (by omega), by rfl⟩
  · dsimp [principalCfg]
    nlinarith

/-- Page 11 diagnostic. The counterexample lengths also obey the paper standing range. -/
theorem principal_counterexample_lengths (J : ℕ) (hJ : 16 ≤ J) :
    2 ≤ 16 * (J : ℝ) ^ 8 ∧
      2 ≤ 4 * (J : ℝ) ^ 8 ∧ 4 * (J : ℝ) ^ 8 ≤ 16 * (J : ℝ) ^ 8 := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hp := one_le_pow₀ hJ1 (n := 8)
  constructor
  · linarith
  constructor <;> linarith

/-- Page 23 diagnostic. The counterexample also satisfies the paper condition 3.39. -/
theorem principal_counterexample_339 (J : ℕ) (hJ : 16 ≤ J) {ε : ℝ} (hε : 0 ≤ ε) :
    max (2 : ℝ) 2 ≤ (16 * (J : ℝ) ^ 8) ^ (0.46 + ε / 8) := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hx : 16 ≤ 16 * (J : ℝ) ^ 8 := by nlinarith [one_le_pow₀ hJ1 (n := 8)]
  have he : (1 / 4 : ℝ) ≤ 0.46 + ε / 8 := by linarith
  have hb := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 16 * (J : ℝ) ^ 8 by linarith) he
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hfour : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by norm_num
  rw [hfour] at ha
  simpa only [max_self] using ha.trans hb

/-- Page 24. Holder with exponents two, four and four for the sampled product. -/
theorem norm1prod_le_pnorm244 (M N Lp : DP) (c : Cfg) :
    norm1prod [M, N, Lp] c ≤ pnorm M c 2 * pnorm N c 4 * pnorm Lp c 4 := by
  let f := fun e : ℝ × DirichletCharacter ℂ c.q => ‖M.eval e.2 (half e.1)‖
  let g := fun e : ℝ × DirichletCharacter ℂ c.q => ‖N.eval e.2 (half e.1)‖
  let h := fun e : ℝ × DirichletCharacter ℂ c.q => ‖Lp.eval e.2 (half e.1)‖
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt c.S f (fun e => g e * h e)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt c.S (fun e => g e ^ 2) (fun e => h e ^ 2)
  have hb : (∑ e ∈ c.S, (g e * h e) ^ 2) ≤
      Real.sqrt (∑ e ∈ c.S, g e ^ 4) * Real.sqrt (∑ e ∈ c.S, h e ^ 4) := by
    simpa only [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num] using h2
  have hs (v : (ℝ × DirichletCharacter ℂ c.q) → ℝ) :
      Real.sqrt (Real.sqrt (∑ e ∈ c.S, v e ^ 4)) =
        (∑ e ∈ c.S, v e ^ 4) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  calc
    _ = ∑ e ∈ c.S, f e * (g e * h e) := by
      simp [norm1prod, f, g, h]
    _ ≤ Real.sqrt (∑ e ∈ c.S, f e ^ 2) * Real.sqrt (∑ e ∈ c.S, (g e * h e) ^ 2) := h1
    _ ≤ Real.sqrt (∑ e ∈ c.S, f e ^ 2) *
        Real.sqrt (Real.sqrt (∑ e ∈ c.S, g e ^ 4) * Real.sqrt (∑ e ∈ c.S, h e ^ 4)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), hs g, hs h]
      norm_num only [pnorm, Real.rpow_ofNat] at ⊢
      rw [Real.sqrt_eq_rpow]
      dsimp [f, g, h]
      ring

#print axioms norm1prod_le_pnorm244
#print axioms principal_counterexample_lengths
#print axioms principal_counterexample_339
#print axioms principal_counterexample_nonempty
#print axioms principalCfg_std
#print axioms principalCfg_cutoffs
#print axioms principalCfg_wellSpaced
#print axioms principalCfg_heights
#print axioms unitPolynomial_famOK
#print axioms principal_product_lower
#print axioms principalCfg
#print axioms unitPolynomial
#print axioms principal_sample_lower
#print axioms principal_integral_lower
#print axioms principal_sum_lower
#print axioms sum_integral_error
#print axioms principal_hasDerivAt
#print axioms principal_norm
#print axioms principal_derivative_norm
end LargeL223

/-- Page 23 diagnostic. The sealed large L leaf fails for constant short factors and principal samples. -/
theorem lemma10_large_L_false : ¬ (∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮) := by
  classical
  intro hleaf
  obtain ⟨ε0, hε0, hleaf⟩ := hleaf
  let ε : ℝ := min (ε0 / 2) (1 / 16)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεsmall : ε ≤ 1 / 16 := min_le_right _ _
  have hεlt : ε < ε0 := (min_le_left _ _).trans_lt (by linarith)
  let S : ℝ → Set Cfg := fun x => {c | ∃ J : ℕ,
    16 ≤ J ∧ 16 ≤ Real.log J ∧ x = 16 * (J : ℝ) ^ 8 ∧ c = LargeL223.principalCfg J}
  have hs : ∀ x, ∀ c ∈ S x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ (0 : ℝ) ∧
      T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T := by
    intro x c hc
    obtain ⟨J, hJ, hlog, rfl, rfl⟩ := hc
    obtain ⟨hlo, hhi⟩ := LargeL223.principalCfg_cutoffs J hJ hlog hεsmall
    exact ⟨LargeL223.principalCfg_std J hJ, by simp [LargeL223.principalCfg], hlo, hhi,
      LargeL223.principalCfg_heights J⟩
  have hl : ∀ x, ∀ c ∈ S x, (c.q : ℝ) * c.T < x / 4 := by
    intro x c hc
    obtain ⟨J, hJ, hlog, rfl, rfl⟩ := hc
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    have hh : (J : ℝ) ≤ (J : ℝ) ^ 8 := by
      simpa using pow_le_pow_right₀ hJ1 (show 1 ≤ 8 by omega)
    norm_num [LargeL223.principalCfg]
    nlinarith
  have hc := hleaf ε hε hεlt 0 0 (1 / 4) 1
    (fun _ => LargeL223.unitPolynomial) (fun _ => LargeL223.unitPolynomial)
    (fun _ => 2) (fun _ => 2) (fun x => x / 4) S
    (by norm_num) (by norm_num) LargeL223.unitPolynomial_famOK (by intro x; ring) hs hl
  obtain ⟨C, X0, hbound⟩ := hc 1 (by norm_num)
  obtain ⟨J, hJbig⟩ := exists_nat_gt
    (max 16 (max (|X0| + 1) (Real.exp (16 * |C| + 16))))
  have hJ16 : (16 : ℝ) < J := (le_max_left _ _).trans_lt hJbig
  have hJ : 16 ≤ J := by exact_mod_cast hJ16.le
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJX : |X0| + 1 < J :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hJbig
  have hJexp : Real.exp (16 * |C| + 16) < J :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hJbig
  have hlog : 16 * |C| + 16 < Real.log J := by
    have hh := Real.log_lt_log (Real.exp_pos (16 * |C| + 16)) hJexp
    simpa only [Real.log_exp] using hh
  have hlog16 : 16 ≤ Real.log J := by linarith [abs_nonneg C]
  have hJpow : (J : ℝ) ≤ (J : ℝ) ^ 8 := by
    simpa using pow_le_pow_right₀ hJ1 (show 1 ≤ 8 by omega)
  have hx : X0 ≤ 16 * (J : ℝ) ^ 8 := by linarith [le_abs_self X0]
  have hmem : LargeL223.principalCfg J ∈ S (16 * (J : ℝ) ^ 8) :=
    ⟨J, hJ, hlog16, rfl, rfl⟩
  have hb := hbound (16 * (J : ℝ) ^ 8) hx (LargeL223.principalCfg J) hmem
  have hsupp : Ioo ⌊(1 / 4 : ℝ) * (16 * (J : ℝ) ^ 8 / 4)⌋₊
      ⌈1 * (16 * (J : ℝ) ^ 8 / 4)⌉₊ = Ioo (J ^ 8) (4 * J ^ 8) := by
    have heq1 : (1 / 4 : ℝ) * (16 * (J : ℝ) ^ 8 / 4) = ((J ^ 8 : ℕ) : ℝ) := by push_cast; ring
    have heq2 : 1 * (16 * (J : ℝ) ^ 8 / 4) = ((4 * J ^ 8 : ℕ) : ℝ) := by push_cast; ring
    rw [heq1, heq2, Nat.floor_natCast, Nat.ceil_natCast]
  dsimp only at hb
  rw [hsupp] at hb
  have hp := LargeL223.principal_product_lower J hJ
  have hroot : (16 * (J : ℝ) ^ 8) ^ (1 / 2 : ℝ) = 4 * (J : ℝ) ^ 4 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hJ0.le]
    norm_num
  rw [hroot, Real.rpow_one] at hb
  have hlogx : 16 * |C| < L (16 * (J : ℝ) ^ 8) := by
    unfold L
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 16 by norm_num), abs_nonneg C]
  have hlogx0 : 0 < L (16 * (J : ℝ) ^ 8) := by linarith [abs_nonneg C]
  have hcontr := (le_div_iff₀ hlogx0).mp (hp.trans hb)
  have hJ4 : 0 < (J : ℝ) ^ 4 := by positivity
  have hh := mul_lt_mul_of_pos_left hlogx hJ4
  nlinarith [le_abs_self C]

#print axioms lemma10_large_L_false

/-- Page 23 diagnostic. The original encoded Lemma 10 also fails with constant short factors. -/
theorem lemma10_false : ¬ Lemma10 := by
  classical
  intro hleaf
  unfold Lemma10 at hleaf
  obtain ⟨ε0, hε0, hleaf⟩ := hleaf
  let ε : ℝ := min (ε0 / 2) (1 / 16)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεsmall : ε ≤ 1 / 16 := min_le_right _ _
  have hεlt : ε < ε0 := (min_le_left _ _).trans_lt (by linarith)
  let F : ℝ → ℝ := fun x => if 16 ≤ x then 2 else min (-1) (x ^ (0.46 + ε / 8))
  let P : ℝ → DP := fun x => if 16 ≤ x then LargeL223.unitPolynomial else ⟨fun _ => 0, ∅⟩
  let Ll : ℝ → ℝ := fun x => x / (F x * F x)
  have hFne : ∀ x, F x ≠ 0 := by
    intro x
    by_cases hx : 16 ≤ x
    · simp [F, hx]
    · have hh : F x ≤ -1 := by simpa only [F, ite_eq_right hx] using min_le_left (-1) (x ^ (0.46 + ε / 8))
      linarith
  have hprod : ∀ x, F x * F x * Ll x = x := by
    intro x
    dsimp [Ll]
    field_simp [hFne x]
  have hfam : FamOK (fun x => [P x, P x]) [F, F] 0 (1 / 4) 1 := by
    intro x
    by_cases hx : 16 ≤ x
    · refine ⟨rfl, ?_⟩
      intro i hi hi'
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl <;>
        simpa [P, F, hx] using (LargeL223.unitPolynomial_famOK x).2 0 (by simp) (by simp)
    · refine ⟨rfl, ?_⟩
      intro i hi hi'
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl <;>
        simp [P, F, hx, DP.HasLen, DP.Coef31]
  have hcase : ∀ x, max (F x) (x ^ (0.45 : ℝ)) * max (F x) (x ^ (0.225 : ℝ)) ≤
      x ^ (0.775 + ε / 8) ∨ max (F x) (F x) ≤ x ^ (0.46 + ε / 8) := by
    intro x
    apply Or.inr
    rw [max_self]
    by_cases hx : 16 ≤ x
    · simp only [F, ite_eq_left hx]
      have he : (1 / 4 : ℝ) ≤ 0.46 + ε / 8 := by linarith [hε]
      have hh := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) he
      have hh' := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
      norm_num at hh'
      exact hh'.trans hh
    · simpa only [F, ite_eq_right hx] using min_le_right (-1) (x ^ (0.46 + ε / 8))
  let S : ℝ → Set Cfg := fun x => {c | ∃ J : ℕ,
    16 ≤ J ∧ 16 ≤ Real.log J ∧ x = 16 * (J : ℝ) ^ 8 ∧ c = LargeL223.principalCfg J}
  have hs : ∀ x, ∀ c ∈ S x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ (0 : ℝ) ∧
      T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T := by
    intro x c hc
    obtain ⟨J, hJ, hlog, rfl, rfl⟩ := hc
    obtain ⟨hlo, hhi⟩ := LargeL223.principalCfg_cutoffs J hJ hlog hεsmall
    exact ⟨LargeL223.principalCfg_std J hJ, by simp [LargeL223.principalCfg], hlo, hhi,
      LargeL223.principalCfg_heights J⟩
  have hc := hleaf ε hε hεlt 0 0 (1 / 4) 1 P P F F Ll S
    (by norm_num) (by norm_num) hfam hprod hs hcase
  obtain ⟨C, X0, hbound⟩ := hc 1 (by norm_num)
  obtain ⟨J, hJbig⟩ := exists_nat_gt
    (max 16 (max (|X0| + 1) (Real.exp (16 * |C| + 16))))
  have hJ16 : (16 : ℝ) < J := (le_max_left _ _).trans_lt hJbig
  have hJ : 16 ≤ J := by exact_mod_cast hJ16.le
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJX : |X0| + 1 < J :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hJbig
  have hJexp : Real.exp (16 * |C| + 16) < J :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hJbig
  have hlog : 16 * |C| + 16 < Real.log J := by
    have hh := Real.log_lt_log (Real.exp_pos (16 * |C| + 16)) hJexp
    simpa only [Real.log_exp] using hh
  have hlog16 : 16 ≤ Real.log J := by linarith [abs_nonneg C]
  have hJpow : (J : ℝ) ≤ (J : ℝ) ^ 8 := by
    simpa using pow_le_pow_right₀ hJ1 (show 1 ≤ 8 by omega)
  have hx : X0 ≤ 16 * (J : ℝ) ^ 8 := by linarith [le_abs_self X0]
  have hmem : LargeL223.principalCfg J ∈ S (16 * (J : ℝ) ^ 8) :=
    ⟨J, hJ, hlog16, rfl, rfl⟩
  have hb := hbound (16 * (J : ℝ) ^ 8) hx (LargeL223.principalCfg J) hmem
  have hxx16 : 16 ≤ 16 * (J : ℝ) ^ 8 := by nlinarith [one_le_pow₀ hJ1 (n := 8)]
  simp only [P, Ll, F, ite_eq_left hxx16] at hb
  norm_num only [show (2 : ℝ) * 2 = 4 by norm_num] at hb
  have hsupp : Ioo ⌊(1 / 4 : ℝ) * (16 * (J : ℝ) ^ 8 / 4)⌋₊
      ⌈1 * (16 * (J : ℝ) ^ 8 / 4)⌉₊ = Ioo (J ^ 8) (4 * J ^ 8) := by
    have heq1 : (1 / 4 : ℝ) * (16 * (J : ℝ) ^ 8 / 4) = ((J ^ 8 : ℕ) : ℝ) := by push_cast; ring
    have heq2 : 1 * (16 * (J : ℝ) ^ 8 / 4) = ((4 * J ^ 8 : ℕ) : ℝ) := by push_cast; ring
    rw [heq1, heq2, Nat.floor_natCast, Nat.ceil_natCast]
  rw [hsupp] at hb
  have hp := LargeL223.principal_product_lower J hJ
  have hroot : (16 * (J : ℝ) ^ 8) ^ (1 / 2 : ℝ) = 4 * (J : ℝ) ^ 4 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hJ0.le]
    norm_num
  rw [hroot, Real.rpow_one] at hb
  have hlogx : 16 * |C| < L (16 * (J : ℝ) ^ 8) := by
    unfold L
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 16 by norm_num), abs_nonneg C]
  have hlogx0 : 0 < L (16 * (J : ℝ) ^ 8) := by linarith [abs_nonneg C]
  have hcontr := (le_div_iff₀ hlogx0).mp (hp.trans hb)
  have hJ4 : 0 < (J : ℝ) ^ 4 := by positivity
  have hh := mul_lt_mul_of_pos_left hlogx hJ4
  nlinarith [le_abs_self C]

#print axioms lemma10_false

/-- The long polynomial `L(s,χ) = Σ_{l ≍ F} χ(l) l^{-s}` of Lemma 10, p. 23. -/
noncomputable def longDP (c1 c2 F : ℝ) : DP := ⟨fun _ => 1, Finset.Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊⟩

/-- The pointwise input of the case `L > qT`, p. 24, for a family: the printed `‖L‖_∞ ≪ 𝓛^B` for
`χ ≠ χ₀`, and the same plus the polar main term `L^{1/2}/(1+|t|)` for `χ = χ₀`. The printed bound
without that term is false: `Audit1609.bare_long_sup_false`. -/
def LongSup (c1 c2 : ℝ) (Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg) : Prop :=
  ∃ B' K X0 : ℝ, ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x, ∀ e ∈ c.S,
    (e.2 ≠ 1 → ‖(longDP c1 c2 (Ll x)).eval e.2 (half e.1)‖ ≤ K * L x ^ B') ∧
    (e.2 = 1 → ‖(longDP c1 c2 (Ll x)).eval e.2 (half e.1)‖ ≤
      K * (L x ^ B' + Ll x ^ (1 / 2 : ℝ) / (1 + |e.1|)))

/-- Lemma 10, p. 23, repaired by U-1609: the printed hypotheses plus the lower bound `T₀ ≤ MN`, which
the printed statement lacks. Without it `lemma10_false` refutes the statement. -/
def Lemma10Repaired : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) ∨
      max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    (∃ X1 : ℝ, ∀ x, X1 ≤ x → T0 x ≤ Ml x * Nl x) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮

namespace Reflection425

/-- Page 24, principal dyadic blocks in the reflection step.
The discretization and integral bounds used here have clean axioms. -/
theorem principal_dyadic_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N N1 t : ℝ, 1 ≤ N → N ≤ N1 → N1 ≤ 2 * N → |t| ≤ N →
      ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, (n : ℂ) ^ (-(half t))‖ ≤
        C * N ^ (-1 / 2 : ℝ) + 5 * N ^ (1 / 2 : ℝ) / (1 + |t|) := by
  obtain ⟨C, hC, hdisc⟩ := DecompJ883.fgm_discretization_error
  refine ⟨C, hC, ?_⟩
  intro N N1 t hN hNN1 hN1 ht
  have hsplit : ∀ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊,
      (n : ℂ) ^ (-(half t)) =
        (n : ℂ) ^ (-(t : ℂ) * Complex.I) * (n : ℂ) ^ (-1 / 2 : ℂ) := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (mem_Ioc.mp hn).1
      omega
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hn0)]
    congr 1
    unfold half
    ring
  rw [sum_congr rfl hsplit]
  have hd := hdisc N N1 hN hNN1 hN1 t ht
  have hi := DecompJ883.fgm_integral_bound N N1 hN hNN1 hN1 t
  have htri := norm_add_le
    ((∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I) *
      (n : ℂ) ^ (-1 / 2 : ℂ)) -
      ∫ y in N..N1, (y : ℂ) ^ (-1 / 2 : ℂ) * (y : ℂ) ^ (-(t : ℂ) * Complex.I))
    (∫ y in N..N1, (y : ℂ) ^ (-1 / 2 : ℂ) * (y : ℂ) ^ (-(t : ℂ) * Complex.I))
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hd hi)

/-- Page 24, reflection with the polar term, for modulus one and the block F to 2F. -/
theorem principal_reflection_dyadic :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F t : ℝ, 2 ≤ F → |t| ≤ F →
      ‖(longDP 1 2 F).eval (1 : DirichletCharacter ℂ 1) (half t)‖ ≤
        K * (Real.log F + F ^ (1 / 2 : ℝ) / (1 + |t|)) := by
  obtain ⟨C, hC, hbound⟩ := principal_dyadic_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / Real.log 2 + 5, by positivity, ?_⟩
  intro F t hF ht
  let b : ℕ := ⌈2 * F⌉₊ - 1
  have hceil := Nat.le_ceil (2 * F)
  have hceilpos : 1 ≤ ⌈2 * F⌉₊ := by
    by_contra h
    have hz : ⌈2 * F⌉₊ = 0 := by omega
    rw [hz] at hceil
    norm_num at hceil
    linarith
  have hbcast : (b : ℝ) = (⌈2 * F⌉₊ : ℝ) - 1 := by
    dsimp [b]
    rw [Nat.cast_sub hceilpos, Nat.cast_one]
  have hb0 : F ≤ (b : ℝ) := by
    rw [hbcast]
    linarith
  have hb1 : (b : ℝ) ≤ 2 * F :=
    (Nat.lt_ceil.mp (show b < ⌈2 * F⌉₊ by dsimp [b]; omega)).le
  have hsupp : Ioo ⌊F⌋₊ ⌈2 * F⌉₊ = Ioc ⌊F⌋₊ b := by
    ext n
    simp only [mem_Ioo, mem_Ioc, b]
    omega
  have hχ : ∀ z : ZMod 1, (1 : DirichletCharacter ℂ 1) z = 1 := by
    intro z
    apply MulChar.one_apply
    rw [Subsingleton.elim z 1]
    exact isUnit_one
  have heval : (longDP 1 2 F).eval (1 : DirichletCharacter ℂ 1) (half t) =
      ∑ n ∈ Ioc ⌊F⌋₊ b, (n : ℂ) ^ (-(half t)) := by
    simp [longDP, DP.eval, hχ, hsupp]
  have hb := hbound F b t (by linarith) hb0 hb1 ht
  rw [Nat.floor_natCast, ← heval] at hb
  have hpow : F ^ (-1 / 2 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
      (by linarith : 1 ≤ F) (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hlog : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
  have hClog : C ≤ (C / Real.log 2) * Real.log F := by
    have hh := mul_le_mul_of_nonneg_left hlog (div_nonneg hC hl2.le)
    rw [div_mul_cancel₀ C hl2.ne'] at hh
    exact hh
  have herr := mul_le_mul_of_nonneg_left hpow hC
  have hmain : 0 ≤ F ^ (1 / 2 : ℝ) / (1 + |t|) := by positivity
  have hcross := mul_nonneg (div_nonneg hC hl2.le) hmain
  have hlog0 : 0 ≤ Real.log F := hl2.le.trans hlog
  rw [show 5 * F ^ (1 / 2 : ℝ) / (1 + |t|) =
    5 * (F ^ (1 / 2 : ℝ) / (1 + |t|)) by ring] at hb
  nlinarith

/-- Page 24, the Cauchy Schwarz step before the two sampled mean squares.
CONDITIONAL ON the displayed pointwise bound for the third polynomial. -/
theorem norm1prod_le_sup_mul_pnorm22 (M N P : DP) (c : Cfg) {H : ℝ} (hH : 0 ≤ H)
    (hP : ∀ e ∈ c.S, ‖P.eval e.2 (half e.1)‖ ≤ H) :
    norm1prod [M, N, P] c ≤ H * pnorm M c 2 * pnorm N c 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt c.S
    (fun e => ‖M.eval e.2 (half e.1)‖) (fun e => ‖N.eval e.2 (half e.1)‖)
  calc
    _ = ∑ e ∈ c.S,
        ‖M.eval e.2 (half e.1)‖ * ‖N.eval e.2 (half e.1)‖ *
          ‖P.eval e.2 (half e.1)‖ := by
      simp [norm1prod, mul_assoc]
    _ ≤ ∑ e ∈ c.S, ‖M.eval e.2 (half e.1)‖ * ‖N.eval e.2 (half e.1)‖ * H :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hP e he) (by positivity)
    _ = H * ∑ e ∈ c.S, ‖M.eval e.2 (half e.1)‖ * ‖N.eval e.2 (half e.1)‖ := by
      rw [← sum_mul]
      ring
    _ ≤ H * (Real.sqrt (∑ e ∈ c.S, ‖M.eval e.2 (half e.1)‖ ^ 2) *
        Real.sqrt (∑ e ∈ c.S, ‖N.eval e.2 (half e.1)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs hH
    _ = _ := by
      simp only [pnorm, Real.sqrt_eq_rpow]
      norm_num only [Real.rpow_ofNat]
      ring

/-- Page 24, the large L product reduced to two sampled mean squares.
CONDITIONAL ON LongSup and the stated principal height lower bound. -/
theorem longSup_product_bound (c1 c2 : ℝ) (M N : ℝ → DP) (Ll : ℝ → ℝ)
    (𝒮 : ℝ → Set Cfg) (hsup : LongSup c1 c2 Ll 𝒮)
    (hstd : ∀ x, ∀ c ∈ 𝒮 x, c.Std x)
    (hLl : ∀ x, ∀ c ∈ 𝒮 x, 0 ≤ Ll x)
    (hheight : ∀ x, ∀ c ∈ 𝒮 x, ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1|) :
    ∃ B K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      norm1prod [M x, N x, longDP c1 c2 (Ll x)] c ≤
        K * (L x ^ B + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
          pnorm (M x) c 2 * pnorm (N x) c 2 := by
  obtain ⟨B, K, X0, hsup⟩ := hsup
  refine ⟨B, |K|, max X0 1, abs_nonneg _, ?_⟩
  intro x hx c hc
  have hx0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hT : 0 < c.T := by
    have := (hstd x c hc).2.2.2.1
    linarith
  have hL : 0 ≤ L x ^ B := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hroot : 0 ≤ Ll x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hLl x c hc) _
  have hpolar : 0 ≤ 2 * Ll x ^ (1 / 2 : ℝ) / c.T := by positivity
  apply norm1prod_le_sup_mul_pnorm22 (M x) (N x) _ c (by positivity)
  intro e he
  obtain ⟨hne, heq⟩ := hsup x hx0 c hc e he
  by_cases hχ : e.2 = 1
  · have hden : Ll x ^ (1 / 2 : ℝ) / (1 + |e.1|) ≤
        2 * Ll x ^ (1 / 2 : ℝ) / c.T := by
      calc
        _ ≤ Ll x ^ (1 / 2 : ℝ) / (c.T / 2) :=
          div_le_div_of_nonneg_left hroot (by positivity)
            (by linarith [hheight x c hc e he hχ])
        _ = _ := by ring
    exact (heq hχ).trans (mul_le_mul (le_abs_self K) (add_le_add le_rfl hden)
      (by positivity) (abs_nonneg K))
  · exact (hne hχ).trans (mul_le_mul (le_abs_self K) (le_add_of_nonneg_right hpolar)
      hL (abs_nonneg K))

/-- Page 11, the integer power of a sampled norm is its defining moment. -/
theorem pnorm_nat_pow (P : DP) (c : Cfg) (n : ℕ) (hn : n ≠ 0) :
    pnorm P c (n : ℝ) ^ n = ∑ e ∈ c.S, ‖P.eval e.2 (half e.1)‖ ^ n := by
  simp only [pnorm, Real.rpow_natCast, one_div]
  exact Real.rpow_inv_natCast_pow (by positivity) hn

/-- Page 24, passing from initial polynomials in Lemma 9 to interval polynomials. -/
theorem interval_pnorm_fourth_le (a b : ℕ) (hab : a ≤ b) (c : Cfg) :
    pnorm ⟨fun _ => 1, Ioc a b⟩ c 4 ^ 4 ≤
      8 * (pnorm ⟨fun _ => 1, Icc 1 b⟩ c 4 ^ 4 +
        pnorm ⟨fun _ => 1, Icc 1 a⟩ c 4 ^ 4) := by
  have hsub : Icc 1 a ⊆ Icc 1 b := by
    intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hab⟩
  have hset : Icc 1 b \ Icc 1 a = Ioc a b := by
    ext n
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  have heval : ∀ e : ℝ × DirichletCharacter ℂ c.q,
      (⟨fun _ => 1, Ioc a b⟩ : DP).eval e.2 (half e.1) =
        (⟨fun _ => 1, Icc 1 b⟩ : DP).eval e.2 (half e.1) -
        (⟨fun _ => 1, Icc 1 a⟩ : DP).eval e.2 (half e.1) := by
    intro e
    apply (eq_sub_iff_add_eq).mpr
    simpa only [DP.eval, one_mul, hset] using
      (sum_sdiff hsub (f := fun n : ℕ =>
        e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))))
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    pnorm_nat_pow _ _ 4 (by norm_num), pnorm_nat_pow _ _ 4 (by norm_num),
    pnorm_nat_pow _ _ 4 (by norm_num), ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro e he
  rw [heval]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans
    (by
      have hp := add_pow_le
        (norm_nonneg ((⟨fun _ => 1, Icc 1 b⟩ : DP).eval e.2 (half e.1)))
        (norm_nonneg ((⟨fun _ => 1, Icc 1 a⟩ : DP).eval e.2 (half e.1))) 4
      norm_num at hp
      exact hp)

/-- Pages 22 and 24, the interval version needed in the small L cases.
CONDITIONAL ON Lemma9, not on its cited declaration. -/
theorem interval_fourth_moment_of_lemma9 (h9 : Lemma9) :
    ∃ B K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a b : ℕ, a ≤ b → (b : ℝ) ≤ x →
      ∀ c : Cfg, c.WellSpaced → 1 ≤ c.q → (c.q : ℝ) ≤ x → 2 ≤ c.T → c.T ≤ x →
        pnorm ⟨fun _ => 1, Ioc a b⟩ c 4 ^ 4 ≤
          K * (c.q * c.T * L x ^ B +
            L x ^ 4 * c.S.card * (c.q ^ 2 / c.T ^ 2 + (b : ℝ) ^ 2 / c.T ^ 4) +
            (b : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
  obtain ⟨B, K, h9⟩ := h9
  refine ⟨B, 16 * |K|, ?_⟩
  intro x hx a b hab hbx c hws hq hqx hT hTx
  have hax : (a : ℝ) ≤ x := (show (a : ℝ) ≤ b by exact_mod_cast hab).trans hbx
  have hL : 0 ≤ L x ^ B := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hδ : 0 ≤ ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := by
    apply sum_nonneg
    intro e he
    unfold delta
    split_ifs <;> positivity
  let R : ℕ → ℝ := fun n =>
    c.q * c.T * L x ^ B +
      L x ^ 4 * c.S.card * (c.q ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) +
      (n : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4
  have hR : ∀ n, 0 ≤ R n := by
    intro n
    dsimp [R]
    positivity
  have hRmono : R a ≤ R b := by
    dsimp [R]
    gcongr
  have ha0 : pnorm ⟨fun _ => 1, Icc 1 a⟩ c 4 ^ 4 ≤ K * R a :=
    h9 x hx a hax c hws hq hqx hT hTx
  have hb0 : pnorm ⟨fun _ => 1, Icc 1 b⟩ c 4 ^ 4 ≤ K * R b :=
    h9 x hx b hbx c hws hq hqx hT hTx
  have ha : pnorm ⟨fun _ => 1, Icc 1 a⟩ c 4 ^ 4 ≤ |K| * R b :=
    ha0.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (hR a)).trans
      (mul_le_mul_of_nonneg_left hRmono (abs_nonneg K)))
  have hb : pnorm ⟨fun _ => 1, Icc 1 b⟩ c 4 ^ 4 ≤ |K| * R b :=
    hb0.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hR b))
  calc
    _ ≤ 8 * (pnorm ⟨fun _ => 1, Icc 1 b⟩ c 4 ^ 4 +
        pnorm ⟨fun _ => 1, Icc 1 a⟩ c 4 ^ 4) := interval_pnorm_fourth_le a b hab c
    _ ≤ 8 * (|K| * R b + |K| * R b) :=
      mul_le_mul_of_nonneg_left (add_le_add hb ha) (by norm_num)
    _ = _ := by dsimp [R]; ring

/-- Page 24, the polar contribution in Lemma 9 under the principal height condition. -/
theorem principal_polar_fourth_sum_le (c : Cfg) (hT : 0 < c.T)
    (hheight : ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1|) :
    ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 ≤ 16 * c.S.card / c.T ^ 4 := by
  classical
  have hpoint : ∀ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 ≤ 16 / c.T ^ 4 := by
    intro e he
    by_cases hχ : e.2 = 1
    · have hδ : delta e.2 = 1 := by simp [delta, hχ]
      rw [hδ]
      calc
        _ ≤ 1 / (c.T / 2) ^ 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact pow_le_pow_left₀ (by positivity)
            (by linarith [hheight e he hχ]) 4
        _ = _ := by ring
    · simpa [delta, hχ] using (show (0 : ℝ) ≤ 16 / c.T ^ 4 by positivity)
  calc
    _ ≤ ∑ _e ∈ c.S, 16 / c.T ^ 4 := sum_le_sum hpoint
    _ = _ := by simp; ring

#print axioms principal_dyadic_bound
#print axioms principal_reflection_dyadic
#print axioms norm1prod_le_sup_mul_pnorm22
#print axioms longSup_product_bound
#print axioms pnorm_nat_pow
#print axioms interval_pnorm_fourth_le
#print axioms interval_fourth_moment_of_lemma9
#print axioms principal_polar_fourth_sum_le

end Reflection425

open Finset MeasureTheory
open scoped Real

set_option maxHeartbeats 2000000


/-! ### Private helpers: Abel summation on a block, and the dyadic prefix chain. -/

/-- Abel summation: a nonnegative decreasing weight costs only its initial value when all partial
sums of the inner sum are bounded. Verbatim from `Decomp90.abel_bound`, copied because this file
may not import that module. -/
private theorem abel_bound'_t12950 (w : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k, 0 ≤ w k) (hanti : Antitone w)
    (hsum : ∀ k, k ≤ n → ‖∑ i ∈ range k, z i‖ ≤ B) :
    ‖∑ i ∈ range n, w i • z i‖ ≤ w 0 * B := by
  cases n with
  | zero => simpa using mul_nonneg (hw 0) hB
  | succ n =>
    rw [sum_range_by_parts w z (n + 1)]
    simp only [Nat.add_sub_cancel]
    calc
      _ ≤ ‖w n • ∑ i ∈ range (n + 1), z i‖ +
          ‖∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), z j‖ := norm_sub_le _ _
      _ ≤ w n * B + ∑ i ∈ range n, ‖(w (i + 1) - w i) • ∑ j ∈ range (i + 1), z j‖ := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
          exact mul_le_mul_of_nonneg_left (hsum (n + 1) (le_refl _)) (hw n)
        · exact norm_sum_le _ _
      _ ≤ w n * B + ∑ i ∈ range n, (w i - w (i + 1)) * B := by
        apply add_le_add le_rfl
        apply sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hanti (Nat.le_succ i))), neg_sub]
        exact mul_le_mul_of_nonneg_left (hsum (i + 1) (by have := mem_range.mp hi; omega))
          (sub_nonneg.mpr (hanti (Nat.le_succ i)))
      _ = w 0 * B := by rw [← sum_mul, sum_range_sub']; ring

/-- Norm of a critical-line term with the weight built in. -/
private lemma norm_cpow_half_t12950 {t : ℝ} {x : ℝ} (hx : 0 < x) :
    ‖(((x : ℝ)) : ℂ) ^ (-(half t))‖ = x ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(half t)).re = -1 / 2 := by simp [half]; norm_num
  rw [hre]

/-- The shift identity behind summation by parts on a block of naturals. -/
private theorem sum_shift_Ioc_t12950 {a : ℕ} {M : Type*} [AddCommMonoid M] (v : ℕ → M) (k : ℕ) :
    (∑ i ∈ range k, v (a + 1 + i)) = ∑ n ∈ Ioc a (a + k), v n := by
  conv_rhs => rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  rw [show a + k + 1 - (a + 1) = k by omega]

/-- Abel summation on a block `Ioc a b` with weight `n ^ (-1/2)`, the bound on prefix sums being
taken from the start `a` of the block. -/
private theorem abel_block_t12950 {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B)
    (hsum : ∀ k, k ≤ b - a → ‖∑ n ∈ Ioc a (a + k), f n‖ ≤ B) :
    ‖∑ n ∈ Ioc a b, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n‖ ≤
      (((a + 1 : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) * B := by
  let w : ℕ → ℝ := fun i => (((a + 1 + i : ℕ)) : ℝ) ^ (-1 / 2 : ℝ)
  have hw : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hanti : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hij (a + 1)) (by norm_num)
  have hsub : ∀ k, k ≤ b - a → ‖∑ i ∈ range k, f (a + 1 + i)‖ ≤ B := by
    intro k hk
    rw [sum_shift_Ioc_t12950 f k]
    exact hsum k hk
  have h := abel_bound'_t12950 w (fun i => f (a + 1 + i)) (b - a) hB hw hanti hsub
  have heq : (∑ i ∈ range (b - a), w i • f (a + 1 + i)) =
      ∑ n ∈ Ioc a b, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n := by
    rw [sum_shift_Ioc_t12950 (fun n => ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) (b - a),
      Nat.add_sub_of_le hab]
  rw [heq] at h
  exact h

/-- The dyadic prefix chain: if the unweighted sum has bounded partial sums inside every dyadic
window `[N·2^k, N·2^(k+1)]`, then from `⌊N⌋` up to `N·2^K` it is bounded by `(K+1)` times that
bound. -/
private theorem dyadic_prefix_t12950 (a : ℕ) (N : ℝ) (hN : 0 < N) (ha : a = ⌊N⌋₊) (f : ℕ → ℂ) (Q : ℝ)
    (hQ : 0 ≤ Q)
    (hblock : ∀ k : ℕ, ∀ u : ℝ, N * (2 : ℝ) ^ k ≤ u → u ≤ 2 * (N * (2 : ℝ) ^ k) →
      ‖∑ n ∈ Ioc ⌊N * (2 : ℝ) ^ k⌋₊ ⌊u⌋₊, f n‖ ≤ Q) :
    ∀ (K : ℕ) (v : ℕ), a ≤ v → (v : ℝ) ≤ N * (2 : ℝ) ^ K →
      ‖∑ n ∈ Ioc a v, f n‖ ≤ ((K : ℝ) + 1) * Q := by
  intro K
  induction K with
  | zero =>
    intro v hv hvN
    have hvle : v ≤ a := by
      rw [ha]
      exact Nat.le_floor (by simpa using hvN)
    have hempty : Ioc a v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro n hn
      have h1 := (mem_Ioc.mp hn).1
      have h2 := (mem_Ioc.mp hn).2
      omega)
    rw [hempty, sum_empty, norm_zero]
    simpa using hQ
  | succ K ih =>
    intro v hv hvN
    by_cases hsmall : (v : ℝ) ≤ N * (2 : ℝ) ^ K
    · have := ih v hv hsmall
      refine this.trans ?_
      apply mul_le_mul_of_nonneg_right _ hQ
      push_cast
      linarith
    · simp only [not_le] at hsmall
      have hst : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ]; ring
      have hNk : N * (2 : ℝ) ^ K ≤ (v : ℝ) := le_of_lt hsmall
      have h2le : (v : ℝ) ≤ 2 * (N * (2 : ℝ) ^ K) := by
        rw [hst] at hvN
        linarith
      set m : ℕ := ⌊N * (2 : ℝ) ^ K⌋₊ with hmdef
      have hmv : m < v := by
        have h1 : (m : ℝ) ≤ N * (2 : ℝ) ^ K := Nat.floor_le (by positivity)
        have : (m : ℝ) < (v : ℝ) := lt_of_le_of_lt h1 hsmall
        exact_mod_cast this
      have ham : a ≤ m := by
        rw [ha]
        apply Nat.floor_mono
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        nlinarith
      have hunion : Ioc a v = Ioc a m ∪ Ioc m v :=
        (Ioc_union_Ioc_eq_Ioc ham hmv.le).symm
      have hdisj : Disjoint (Ioc a m) (Ioc m v) := by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        have h1 := (mem_Ioc.mp hx).2
        have h2 := (mem_Ioc.mp hx').1
        omega
      rw [hunion, sum_union hdisj]
      have h1 := ih m ham (Nat.floor_le (by positivity))
      have h2 : ‖∑ n ∈ Ioc m v, f n‖ ≤ Q := by
        have hb := hblock K (v : ℝ) hNk h2le
        simpa [hmdef, Nat.floor_natCast] using hb
      calc ‖∑ x ∈ Ioc a m, f x + ∑ x ∈ Ioc m v, f x‖
          ≤ ‖∑ x ∈ Ioc a m, f x‖ + ‖∑ x ∈ Ioc m v, f x‖ := norm_add_le _ _
        _ ≤ ((K : ℝ) + 1) * Q + Q := add_le_add h1 h2
        _ = ((↑(K + 1) : ℝ) + 1) * Q := by push_cast; ring

/-- The analytic core of the nonprincipal reflection bound: the FGM bound inside every dyadic
window, chained along the windows, then Abel summation on `(⌊c1 F⌋, ⌈c2 F⌉]` with weight
`n ^ (-1/2)`; the extra `F ^ (1/2)` of the FGM bound is cancelled by that weight. -/
private theorem reflect_nonprincipal_bound_t12950
    (c1 c2 F : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2) (hF : 2 ≤ F) (hbig : 1 ≤ c1 * F)
    {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 1 ≤ q) {T t : ℝ} (hT : 2 < T)
    (hqT : (q : ℝ) * T < F) (ht : |t| ≤ T)
    (K0 : ℕ) (hK0 : c2 / c1 + 1 / (2 * c1) < (2 : ℝ) ^ K0)
    {χ : DirichletCharacter ℂ q}
    (hfgm : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
      ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2))) :
    ‖∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + 1 / Real.log 2) * Real.log F := by
  have hF0 : (0 : ℝ) < F := by linarith
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < c1 * F := by linarith
  set A : ℕ := ⌊c1 * F⌋₊ with hA
  set B : ℕ := ⌈c2 * F⌉₊ with hB
  set f : ℕ → ℂ := fun n => χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) with hf
  set Q : ℝ := C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) *
    Real.log ((q : ℝ) * (|t| + 2)) with hQdef
  have harg : 1 < (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t, hq1]
  have hQ0 : 0 ≤ Q := by
    have hL : 0 < Real.log ((q : ℝ) * (|t| + 2)) := Real.log_pos harg
    have h2 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hqpos.le _
    have h3 : (0 : ℝ) ≤ (|t| + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC h2) h3) hL.le
  have hblock : ∀ k : ℕ, ∀ u : ℝ, (c1 * F) * (2 : ℝ) ^ k ≤ u →
      u ≤ 2 * ((c1 * F) * (2 : ℝ) ^ k) → ‖∑ n ∈ Ioc ⌊(c1 * F) * (2 : ℝ) ^ k⌋₊ ⌊u⌋₊, f n‖ ≤ Q := by
    intro k u h1 h2
    have h1N : (1 : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ k := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := hfgm ((c1 * F) * (2 : ℝ) ^ k) u h1N h1 h2
    simpa [hf] using hh
  have hpre : ∀ (v : ℕ), A ≤ v → (v : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 →
      ‖∑ n ∈ Ioc A v, f n‖ ≤ ((K0 : ℝ) + 1) * Q := by
    intro v hv hvv
    exact dyadic_prefix_t12950 A (c1 * F) hN0 (by rw [hA]) f Q hQ0 hblock K0 v hv hvv
  have hBA : A ≤ B := by
    have h2 : ⌊c1 * F⌋₊ ≤ ⌊c2 * F⌋₊ := Nat.floor_mono (by nlinarith)
    have h3 : ⌊c2 * F⌋₊ ≤ ⌈c2 * F⌉₊ := Nat.floor_le_ceil (c2 * F)
    rw [hA, hB]
    exact h2.trans h3
  have hBK : ((B : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
    have hceil : ((B : ℕ) : ℝ) < c2 * F + 1 := by
      rw [hB]
      exact Nat.ceil_lt_add_one (by positivity)
    have h1a : (c1 * F) * (c2 / c1) = c2 * F := by
      field_simp
    have h1b : (c1 * F) * (1 / (2 * c1)) = F / 2 := by
      field_simp
    have h1 : c2 * F + 1 ≤ (c1 * F) * (c2 / c1 + 1 / (2 * c1)) := by
      rw [mul_add, h1a, h1b]
      linarith
    have h2 : (c1 * F) * (c2 / c1 + 1 / (2 * c1)) < (c1 * F) * (2 : ℝ) ^ K0 :=
      mul_lt_mul_of_pos_left hK0 hN0
    linarith
  have hsum : ∀ k, k ≤ B - A → ‖∑ n ∈ Ioc A (A + k), f n‖ ≤ ((K0 : ℝ) + 1) * Q := by
    intro k _
    have hAk : A + k ≤ B := by omega
    have hAle : A ≤ A + k := Nat.le_add_right A k
    have hvv : ((A + k : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
      have h1 : ((A + k : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hAk
      linarith
    exact hpre (A + k) hAle hvv
  have habel := abel_block_t12950 hBA f (by positivity) hsum
  have hterm : ∀ n : ℕ, 0 < n →
      ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n = χ (n : ZMod q) * (n : ℂ) ^ (-(half t)) := by
    intro n hn
    have hAB : ((n : ℂ)) ^ ((-1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
        (n : ℂ) ^ (-(half t)) := by
      rw [← Complex.cpow_add]
      · congr 1
        unfold half
        push_cast
        ring
      · exact_mod_cast hn.ne'
    rw [hf]
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hcast : (((n : ℝ)) : ℂ) = (n : ℂ) := by norm_num
    rw [hcast]
    calc ((n : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)) * (χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
        = χ (n : ZMod q) * ((n : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          ring
      _ = χ (n : ZMod q) * (n : ℂ) ^ (-(half t)) := by rw [hAB]
  have hIoc : ‖∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) := by
    have hcongr : (∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) =
        ∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t)) := by
      apply sum_congr rfl
      intro n hn
      exact hterm n (lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp hn).1)
    rw [← hcongr]
    exact habel
  have hABlt : A < B := by
    have h1 : ((A : ℕ) : ℝ) ≤ c1 * F := by
      rw [hA]; exact Nat.floor_le hN0.le
    have h2 : c2 * F ≤ ((B : ℕ) : ℝ) := by
      rw [hB]; exact Nat.le_ceil _
    have h3 : c1 * F < c2 * F := by nlinarith
    have h4 : ((A : ℕ) : ℝ) < ((B : ℕ) : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
    exact_mod_cast h4
  have hIns : Ioc A B = insert B (Ioo A B) := by
    ext x
    simp only [mem_Ioc, mem_insert, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl h
    · rintro (h | ⟨h1, h2⟩)
      · subst h
        exact ⟨hABlt, le_refl B⟩
      · exact ⟨h1, h2.le⟩
  have hnotin : B ∉ Ioo A B := by
    simp only [mem_Ioo]
    exact fun h => lt_irrefl B h.2
  have hsplit : (∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) =
      (∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) +
        χ (B : ZMod q) * (B : ℂ) ^ (-(half t)) := by
    rw [hIns, sum_insert hnotin, add_comm]
  have hcFpos : (0 : ℝ) < c2 * F := by positivity
  have hBpos : 0 < B := by
    rw [hB]
    exact Nat.ceil_pos.mpr hcFpos
  have hBc : ((B : ℕ) : ℂ) = (((B : ℕ) : ℝ) : ℂ) := by norm_num
  have hBterm : ‖χ (B : ZMod q) * (B : ℂ) ^ (-(half t))‖ ≤ 1 := by
    rw [norm_mul, hBc]
    have h1 : ‖χ (B : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2 : ‖(((B : ℕ) : ℝ) : ℂ) ^ (-(half t))‖ = ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hBpos)]
      have hre : (-(half t)).re = -1 / 2 := by simp [half]; norm_num
      rw [hre]
    have h3 : ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
      have h4 : (1 : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hBpos
      have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using h5
    rw [h2]
    nlinarith [norm_nonneg (χ (B : ZMod q))]
  have hIoo_le : ‖∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + 1 := by
    have h1 : (∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) =
        (∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) -
          χ (B : ZMod q) * (B : ℂ) ^ (-(half t)) := by
      rw [hsplit]
      ring
    rw [h1]
    calc ‖(∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) -
          χ (B : ZMod q) * (B : ℂ) ^ (-(half t))‖
        ≤ ‖∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ +
          ‖χ (B : ZMod q) * (B : ℂ) ^ (-(half t))‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hIoc, hBterm]
  have hA1 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ (c1 * F) ^ (-1 / 2 : ℝ) := by
    have hcast : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
    have h3 := Nat.lt_floor_add_one (c1 * F)
    have hAcast : ((A : ℕ) : ℝ) = ⌊c1 * F⌋₊ := by rw [hA]
    have h1 : c1 * F ≤ ((A + 1 : ℕ) : ℝ) := by
      rw [hcast, hAcast]
      linarith
    exact Real.rpow_le_rpow_of_nonpos hN0 h1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hq2 : (q : ℝ) * 2 < F := by nlinarith [hqT, hqpos, hT]
  have hqr : (q : ℝ) * (|t| + 1) ≤ 2 * F := by
    have h1 : (q : ℝ) * |t| ≤ (q : ℝ) * T := mul_le_mul_of_nonneg_left ht hqpos.le
    nlinarith [hqT, hq2]
  have hstep : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) ≤
      (2 / c1) ^ (1 / 2 : ℝ) := by
    have hX : (0 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by positivity
    have hXY : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) =
        ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow (le_of_lt hqpos) (by positivity : (0 : ℝ) ≤ |t| + 1)).symm
    have hYh : (0 : ℝ) < (c1 * F) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
    refine le_of_mul_le_mul_right ?_ hYh
    have hcomb : ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) *
        (c1 * F) ^ (1 / 2 : ℝ) = ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hN0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    rw [hXY, hcomb]
    have hmul : (2 / c1) * (c1 * F) = 2 * F := by field_simp
    have h2 : (2 / c1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (1 / 2 : ℝ) = (2 * F) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c1) hN0.le, hmul]
    rw [h2]
    exact Real.rpow_le_rpow hX hqr (by norm_num)
  have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (4 * F) := by
    apply Real.log_le_log (by positivity)
    have h1 : (q : ℝ) * (|t| + 2) = (q : ℝ) * (|t| + 1) + q := by ring
    rw [h1]
    linarith
  have hL0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := (Real.log_pos harg).le
  have hQbound : (c1 * F) ^ (-1 / 2 : ℝ) * Q ≤
      C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) := by
    have hCs : 0 ≤ C * Real.log (4 * F) := by
      have hL4 : 0 ≤ Real.log (4 * F) := le_of_lt (Real.log_pos (by linarith))
      exact mul_nonneg hC hL4
    calc (c1 * F) ^ (-1 / 2 : ℝ) * Q
        = C * ((q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ)) *
            Real.log ((q : ℝ) * (|t| + 2)) := by
          rw [hQdef]; ring
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hstep hL0
          nlinarith [hC]
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) := by
          have hCB : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hlog hCB
  have hlog4 : Real.log (4 * F) ≤ 4 * Real.log F := by
    rw [Real.log_mul (by norm_num) hF0.ne']
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h2 : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
    linarith
  have hKnonneg : (0 : ℝ) ≤ ((K0 : ℝ) + 1) := by positivity
  calc ‖∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖
      ≤ ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + 1 := hIoo_le
    _ ≤ (c1 * F) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + 1 := by
        have := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ ((K0 : ℝ) + 1) * Q)
        linarith
    _ = ((K0 : ℝ) + 1) * ((c1 * F) ^ (-1 / 2 : ℝ) * Q) + 1 := by ring
    _ ≤ ((K0 : ℝ) + 1) * (C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F)) + 1 := by
        have := mul_le_mul_of_nonneg_left hQbound hKnonneg
        linarith
    _ ≤ ((K0 : ℝ) + 1) * (C * (2 / c1) ^ (1 / 2 : ℝ) * (4 * Real.log F)) + 1 := by
        have hBC : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
        have h1 : C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) ≤
            C * (2 / c1) ^ (1 / 2 : ℝ) * (4 * Real.log F) :=
          mul_le_mul_of_nonneg_left hlog4 hBC
        have h2 := mul_le_mul_of_nonneg_left h1 hKnonneg
        linarith
    _ = (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ)) * Real.log F + 1 := by ring
    _ ≤ (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + 1 / Real.log 2) * Real.log F := by
        have h1 : 1 ≤ (1 / Real.log 2) * Real.log F := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2]
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hF]
        nlinarith [h1, hlogF]

/-- LEAF: page 24, nonprincipal case of the reflection step, partial summation from the cited
FGM bound reference 6 Theorem 1, `DecompJ883.fgm_bound`, on the block c1 F to c2 F. HARD.
For qT below F the FGM error q^(1/2) T^(1/2) log(qT) times F^(-1/2) is O(log F).
Non-vacuity: any modulus q at least 2 with a nonprincipal character, T = 3 and F large. -/
theorem leaf_reflection_nonprincipal_t12950 :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F := by
  intro c1 c2 hc1 hc2
  obtain ⟨C, hC, hfgm⟩ := LeanLab.BakerHarmanPintz1997.DecompJ883.fgm_bound
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (c2 / c1 + 1 / (2 * c1))
    (by norm_num : (1 : ℝ) < 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKc1 : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  have hKc2 : (0 : ℝ) ≤ (c2 / c1 + 2) / Real.log 2 := by
    apply div_nonneg
    · positivity
    · exact hlog2.le
  refine ⟨4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2,
    by linarith, ?_⟩
  intro F c hF hq hT hqT e he hle hne
  have hF0 : (0 : ℝ) < F := by linarith
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
  rw [show (longDP c1 c2 F).eval e.2 (half e.1) =
      ∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)) by
    simp [DP.eval, longDP]]
  by_cases hcase : c1 * F < 1
  · have hA0 : ⌊c1 * F⌋₊ = 0 := by
      have h3 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) ≤ c1 * F := Nat.floor_le (le_of_lt (mul_pos hc1 hF0))
      have h4 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) < 1 := lt_of_le_of_lt h3 hcase
      have h5 : ⌊c1 * F⌋₊ < 1 := by exact_mod_cast h4
      omega
    rw [hA0]
    have hcard : (Ioo 0 ⌈c2 * F⌉₊).card ≤ ⌈c2 * F⌉₊ := by
      have hsub : Ioo 0 ⌈c2 * F⌉₊ ⊆ Finset.range ⌈c2 * F⌉₊ := by
        intro x hx
        simp only [mem_Ioo] at hx
        simp only [Finset.mem_range]
        omega
      calc (Ioo 0 ⌈c2 * F⌉₊).card ≤ (Finset.range ⌈c2 * F⌉₊).card :=
            Finset.card_le_card hsub
        _ = ⌈c2 * F⌉₊ := Finset.card_range _
    have hb1 : ∀ n ∈ Ioo 0 ⌈c2 * F⌉₊, ‖e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ ≤ 1 := by
      intro n hn
      have hn1 : 0 < n := (mem_Ioo.mp hn).1
      have hnc : ((n : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
      rw [norm_mul, hnc, norm_cpow_half_t12950 (t := e.1) (by exact_mod_cast hn1)]
      have h1 : ‖e.2 (n : ZMod c.q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have h3 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
        have h4 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h5
      have h5 : (0 : ℝ) ≤ ‖e.2 (n : ZMod c.q)‖ := norm_nonneg _
      have h6 : (0 : ℝ) ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hceil : ((⌈c2 * F⌉₊ : ℕ) : ℝ) < c2 * F + 1 := Nat.ceil_lt_add_one (by positivity)
    have hFlt : F < 1 / c1 := by
      rw [lt_div_iff₀ hc1]
      linarith
    have hcF : c2 * F < c2 / c1 := by
      have := mul_lt_mul_of_pos_left hFlt (hc1.trans hc2)
      rwa [show c2 * (1 / c1) = c2 / c1 by ring] at this
    have hBle : ((⌈c2 * F⌉₊ : ℕ) : ℝ) ≤ c2 / c1 + 1 := by linarith
    have hmain : ((⌈c2 * F⌉₊ : ℕ) : ℝ) ≤
        (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
          Real.log F := by
      have hd : 1 ≤ Real.log F / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have hp : (0 : ℝ) ≤ c2 / c1 + 2 := by positivity
      have hge : c2 / c1 + 2 ≤ ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
        calc c2 / c1 + 2 = (c2 / c1 + 2) * 1 := by ring
          _ ≤ (c2 / c1 + 2) * (Real.log F / Real.log 2) :=
              mul_le_mul_of_nonneg_left hd hp
          _ = ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
              field_simp
      have hle : (c2 / c1 + 2) / Real.log 2 ≤
          4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2 := by
        linarith
      have h1 : ((c2 / c1 + 2) / Real.log 2) * Real.log F ≤
          (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
            Real.log F := mul_le_mul_of_nonneg_right hle hlogF.le
      linarith
    have hpos : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
    have hBleK : c2 / c1 + 1 ≤
        (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
          Real.log F := by
      have hd : 1 ≤ Real.log F / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have hp : (0 : ℝ) ≤ c2 / c1 + 2 := by linarith
      have hge : c2 / c1 + 2 ≤ ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
        calc c2 / c1 + 2 = (c2 / c1 + 2) * 1 := by ring
          _ ≤ (c2 / c1 + 2) * (Real.log F / Real.log 2) :=
              mul_le_mul_of_nonneg_left hd hp
          _ = ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
              field_simp
      have h2 : ((c2 / c1 + 2) / Real.log 2) ≤
          4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2 := by
        linarith
      have h3 : ((c2 / c1 + 2) / Real.log 2) * Real.log F ≤
          (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
            Real.log F := mul_le_mul_of_nonneg_right h2 hlogF.le
      linarith
    calc ‖∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖
        ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, ‖e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, (1 : ℝ) := sum_le_sum hb1
      _ = ((Ioo 0 ⌈c2 * F⌉₊).card : ℝ) := by simp
      _ ≤ ((⌈c2 * F⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ c2 / c1 + 1 := hBle
      _ ≤ _ := hBleK
  · have hbig : 1 ≤ c1 * F := le_of_not_gt hcase
    have hfgm' : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
        ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(e.1 : ℂ) * Complex.I)‖ ≤
          C * (c.q : ℝ) ^ (1 / 2 : ℝ) * (|e.1| + 1) ^ (1 / 2 : ℝ) *
            Real.log ((c.q : ℝ) * (|e.1| + 2)) := by
      intro N u h1 h2 h3
      have hh := hfgm c.q hq e.2 e.1 N u h1 h2 h3
      simp only [if_neg hne, zero_mul, zero_div, sub_zero] at hh
      exact hh
    have hmain := reflect_nonprincipal_bound_t12950 c1 c2 F hc1 hc2 hF hbig hC.le hq hT hqT hle K0 hK0
      (χ := e.2) hfgm'
    refine hmain.trans ?_
    have h5 : 1 / Real.log 2 ≤ (c2 / c1 + 2) / Real.log 2 := by
      have hc2p : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ c2 / c1 + 2)
        (by positivity : (0 : ℝ) ≤ (Real.log 2)⁻¹)
    have h6 : 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + 1 / Real.log 2 ≤
        4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2 := by
      linarith
    exact mul_le_mul_of_nonneg_right h6 hlogF.le



/-- The critical-line term as the weight `y ^ (-1/2)` times the pure phase. -/
private lemma cpow_half_eq_t12950 (tt : ℝ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (-(half tt)) =
      Complex.ofReal (y ^ (-1 / 2 : ℝ)) * ((y : ℂ) ^ (-(tt : ℂ) * Complex.I)) := by
  rw [Complex.ofReal_cpow hy.le]
  have hcp : (y : ℂ) ^ (-(half tt)) =
      (y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * (y : ℂ) ^ (-(tt : ℂ) * Complex.I) := by
    rw [← Complex.cpow_add]
    · congr 1
      unfold half
      push_cast
      ring
    · exact_mod_cast hy.ne'
  rw [hcp]

/-- The pure phase has norm one on the positive axis. -/
private lemma norm_cpow_phase_t12950 (tt : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (-(tt : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : (-(tt : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero]

/-- The mismatch between the stepped weight `n ^ (-1/2)` and the exact weight `y ^ (-1/2)`
across `(A, B]` is at most `A ^ (-1/2)`. -/
private lemma principal_mismatch_t12950 (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (tt : ℝ) :
    ‖(∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)), ((y : ℂ) ^ (-(tt : ℂ) * Complex.I))) -
      ∫ y in ((A : ℝ))..((B : ℝ)), ((y : ℂ) ^ (-(half tt)))‖ ≤ 1 := by
  set g : ℝ → ℂ := fun y => (y : ℂ) ^ (-(tt : ℂ) * Complex.I) with hg
  set hf : ℝ → ℂ := fun y => (y : ℂ) ^ (-(half tt)) with hhf
  have hnm : ∀ n ∈ Ioc A B, (1 : ℝ) ≤ (n : ℝ) - 1 := by
    intro n hn
    have h1 := (mem_Ioc.mp hn).1
    have h2' : (A : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
    have h2 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hint_g : ∀ n ∈ Ioc A B, IntervalIntegrable g volume ((n : ℝ) - 1) ((n : ℝ)) := by
    intro n hn
    rw [hg]
    exact intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp))
  have hint_h : ∀ n ∈ Ioc A B, IntervalIntegrable hf volume ((n : ℝ) - 1) ((n : ℝ)) := by
    intro n hn
    rw [hhf]
    refine intervalIntegral.intervalIntegrable_cpow (Or.inr ?_)
    have h1 := hnm n hn
    rw [Set.uIcc_of_le (by linarith)]
    simp only [Set.mem_Icc, not_and, not_le]
    intro h2
    linarith
  have hadj : ∫ y in ((A : ℝ))..((B : ℝ)), hf y =
      ∑ n ∈ Ioc A B, ∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y := by
    have hmain := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ => ((k : ℝ) - 1)) (f := hf) (μ := volume) (m := A + 1) (n := B + 1)
      (by omega) ?_
    · rw [Ico_add_one_add_one_eq_Ioc] at hmain
      have h1 : ∀ k : ℕ, (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by
        intro k; push_cast; ring
      simp only [h1] at hmain
      exact hmain.symm
    · intro k hk
      have hkr : (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      have hkA : A < k := by
        simp only [Set.mem_Ico] at hk
        omega
      have hkB : k ≤ B := by
        simp only [Set.mem_Ico] at hk
        omega
      rw [hkr]
      exact hint_h k (mem_Ioc.mpr ⟨hkA, hkB⟩)
  have hstep : ∀ n ∈ Ioc A B,
      Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y =
        (∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y) +
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
            Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y := by
    intro n hn
    have h1 := hnm n hn
    have hup : ((n : ℝ) - 1) ≤ (n : ℝ) := by linarith
    have hEqOn : Set.EqOn
        (fun y : ℝ => Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y - hf y)
        (fun y : ℝ => Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y)
        (Set.uIcc ((n : ℝ) - 1) ((n : ℝ))) := by
      intro y hy
      have hy0 : 0 < y := by
        rw [Set.uIcc_of_le hup] at hy
        linarith [hy.1]
      show Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * ((y : ℂ) ^ (-(tt : ℂ) * Complex.I)) -
          (y : ℂ) ^ (-(half tt)) =
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) *
          ((y : ℂ) ^ (-(tt : ℂ) * Complex.I))
      rw [cpow_half_eq_t12950 tt hy0]
      push_cast
      ring
    have hsub : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        ((fun y : ℝ => Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y) - hf) y =
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
          Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y :=
      intervalIntegral.integral_congr hEqOn
    have hcg : IntervalIntegrable
        (fun y : ℝ => Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y) volume
        ((n : ℝ) - 1) ((n : ℝ)) := (hint_g n hn).const_mul _
    have h3 : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y =
        Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y :=
      intervalIntegral.integral_const_mul _ _
    have h5 : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y - hf y) =
        (∫ y in ((n : ℝ) - 1)..((n : ℝ)), Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y) -
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y :=
      intervalIntegral.integral_sub hcg (hint_h n hn)
    have h4 : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y =
        (∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y) +
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
            Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y := by
      simp only [Pi.sub_apply] at hsub
      rw [← hsub, h5]
      ring
    rw [← h3]
    exact h4
  have hsum_eq : (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
      ∫ y in ((A : ℝ))..((B : ℝ)), hf y =
      ∑ n ∈ Ioc A B, ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y := by
    rw [hadj, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have := hstep n hn
    rw [this]
    ring
  rw [hsum_eq]
  have hpiece : ∀ n ∈ Ioc A B,
      ‖∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖ ≤
        (((n : ℝ) - 1) ^ (-1 / 2 : ℝ) - (n : ℝ) ^ (-1 / 2 : ℝ)) := by
    intro n hn
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [hnm n hn]
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hpt : ∀ y ∈ Set.uIoc ((n : ℝ) - 1) ((n : ℝ)),
        ‖Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖ ≤
          (((n : ℝ) - 1) ^ (-1 / 2 : ℝ) - (n : ℝ) ^ (-1 / 2 : ℝ)) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy1 : ((n : ℝ) - 1) ≤ y := hy.1.le
      have hy2 : y ≤ (n : ℝ) := hy.2
      have hy0 : 0 < y := by linarith
      rw [hg, norm_mul, norm_cpow_phase_t12950 tt hy0, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos]
      · have h1 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ y ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy0 hy2 (by norm_num)
        have h2 : y ^ (-1 / 2 : ℝ) ≤ ((n : ℝ) - 1) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hn1 hy1 (by norm_num)
        linarith
      · have h1 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ y ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy0 hy2 (by norm_num)
        linarith
    have hlen : ((n : ℝ)) - ((n : ℝ) - 1) = 1 := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [hlen, abs_one, mul_one] at this
  have htel_eq : (∑ n ∈ Ioc A B,
      ((((n : ℝ) - 1) ^ (-1 / 2 : ℝ)) - ((n : ℝ) ^ (-1 / 2 : ℝ)))) =
      (((A : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) - (((B : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [show Ioc A B = Ioc A (A + (B - A)) by rw [Nat.add_sub_of_le hAB],
      ← sum_shift_Ioc_t12950 (fun n : ℕ =>
        ((((n : ℝ) - 1) ^ (-1 / 2 : ℝ)) - ((n : ℝ) ^ (-1 / 2 : ℝ)))) (B - A)]
    have h2 : ∀ i : ℕ, A + 1 + i = A + (i + 1) := by intro i; omega
    have h1 : ∀ i : ℕ, (((A + (i + 1) : ℕ)) : ℝ) - 1 = (((A + i : ℕ)) : ℝ) := by
      intro i; push_cast; ring
    simp only [h2, h1]
    rw [Finset.sum_range_sub' (f := fun i : ℕ => (((A + i : ℕ)) : ℝ) ^ (-1 / 2 : ℝ))
      (n := B - A)]
    rw [Nat.add_sub_of_le hAB]
    simp
  calc ‖∑ n ∈ Ioc A B, ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖
      ≤ ∑ n ∈ Ioc A B, ‖∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖ :=
          norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc A B, ((((n : ℝ) - 1) ^ (-1 / 2 : ℝ)) - ((n : ℝ) ^ (-1 / 2 : ℝ))) :=
        Finset.sum_le_sum hpiece
    _ = (((A : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) - (((B : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) := htel_eq
    _ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have h2 : (0 : ℝ) < (A : ℝ) := by linarith
        have h3 : ((A : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
          have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h1
            (by norm_num : (-1 / 2 : ℝ) ≤ 0)
          rwa [Real.one_rpow] at this
        have h4 : (0 : ℝ) ≤ ((B : ℝ)) ^ (-1 / 2 : ℝ) :=
          Real.rpow_nonneg (by positivity) _
        linarith


/-- Tiling: the integral over `(N0, v]` is the sum of its unit-interval integrals. -/
private lemma tiling_t12950 (f : ℝ → ℂ) (N0 v : ℕ) (hv : N0 ≤ v)
    (hf : ∀ n ∈ Ioc N0 v, IntervalIntegrable f volume ((n : ℝ) - 1) ((n : ℝ))) :
    (∑ n ∈ Ioc N0 v, ∫ y in ((n : ℝ) - 1)..((n : ℝ)), f y) =
      ∫ y in ((N0 : ℝ))..((v : ℝ)), f y := by
  have hmain := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => ((k : ℝ) - 1)) (f := f) (μ := volume) (m := N0 + 1) (n := v + 1)
    (by omega) ?_
  · rw [Ico_add_one_add_one_eq_Ioc] at hmain
    have h1 : ∀ k : ℕ, (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by
      intro k; push_cast; ring
    simp only [h1] at hmain
    exact hmain
  · intro k hk
    have hkr : (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have hkA : N0 < k := by
      simp only [Set.mem_Ico] at hk
      omega
    have hkB : k ≤ v := by
      simp only [Set.mem_Ico] at hk
      omega
    rw [hkr]
    exact hf k (mem_Ioc.mpr ⟨hkA, hkB⟩)

/-- The principal-character reflection bound: the FGM comparison at the trivial character
inside every dyadic window, chained, then Abel summation on `(⌊c1 F⌋, ⌈c2 F⌉]`. -/
private theorem reflect_principal_bound_t12950
    (c1 c2 F : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2) (hF : 2 ≤ F) (hbig : 1 ≤ c1 * F)
    {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 1 ≤ q) {T t : ℝ} (hT : 2 < T)
    (hqT : (q : ℝ) * T < F) (ht : |t| ≤ T)
    (K0 : ℕ) (hK0 : c2 / c1 + 1 / (2 * c1) < (2 : ℝ) ^ K0)
    (hfgm : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
      ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I) -
        ((Nat.totient q : ℂ) / (q : ℂ)) * ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t| + 2))) :
    ‖(∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        (n : ℂ) ^ (-(half t))) -
      ((Nat.totient q : ℂ) / (q : ℂ)) * ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))‖ ≤
      (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (4 + (K0 : ℝ) + 6) / Real.log 2) *
        Real.log F := by
  have hF0 : (0 : ℝ) < F := by linarith
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < c1 * F := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  set A : ℕ := ⌊c1 * F⌋₊ with hA
  set B : ℕ := ⌈c2 * F⌉₊ with hB
  set cc : ℂ := (Nat.totient q : ℂ) / (q : ℂ) with hcc
  set g : ℝ → ℂ := fun y => (y : ℂ) ^ (-(t : ℂ) * Complex.I) with hg
  set ch : ℕ → ℂ := fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q) with hch
  set z : ℕ → ℂ := fun n => ch n * g n - cc * ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y with hz
  set Q : ℝ := C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) *
    Real.log ((q : ℝ) * (|t| + 2)) with hQdef
  have harg : 1 < (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t, hq1]
  have hQ0 : 0 ≤ Q := by
    have hL : 0 < Real.log ((q : ℝ) * (|t| + 2)) := Real.log_pos harg
    have h2 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hqpos.le _
    have h3 : (0 : ℝ) ≤ (|t| + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC h2) h3) hL.le
  have hcc1 : ‖cc‖ ≤ 1 := by
    rw [hcc, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.totient_le q
  have hcc0 : (0 : ℝ) ≤ ‖cc‖ := norm_nonneg _
  have hgint : ∀ a b : ℝ, 1 ≤ a → IntervalIntegrable g volume a b := by
    intro a b _
    rw [hg]
    exact intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp))
  have hgnorm : ∀ y : ℝ, 1 ≤ y → ‖g y‖ ≤ 1 := by
    intro y hy
    rw [hg]
    rw [norm_cpow_phase_t12950 t (by linarith)]
  -- the block bound for `z`
  have hzblock : ∀ k : ℕ, ∀ u : ℝ, (c1 * F) * (2 : ℝ) ^ k ≤ u →
      u ≤ 2 * ((c1 * F) * (2 : ℝ) ^ k) →
      ‖∑ n ∈ Ioc ⌊(c1 * F) * (2 : ℝ) ^ k⌋₊ ⌊u⌋₊, z n‖ ≤ Q + 1 := by
    intro k u h1 h2
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hNk1 : (1 : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ k := by nlinarith
    set Nk : ℝ := (c1 * F) * (2 : ℝ) ^ k with hNk
    set M : ℕ := ⌊Nk⌋₊ with hM
    have hM1' : (1 : ℕ) ≤ M := by
      rw [hM]
      exact Nat.le_floor (by simpa using hNk1)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1'
    have hMle : (M : ℝ) ≤ Nk := by
      rw [hM]
      exact Nat.floor_le (by linarith)
    have hMv : M ≤ ⌊u⌋₊ := by
      rw [hM]
      exact Nat.floor_mono h1
    have hulow : (1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by
      have h3 : (M : ℝ) ≤ ((⌊u⌋₊ : ℕ) : ℝ) := by exact_mod_cast hMv
      linarith
    have htil : (∑ n ∈ Ioc M ⌊u⌋₊, ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) =
        ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y := by
      refine tiling_t12950 g M ⌊u⌋₊ hMv ?_
      intro n hn
      have h3 := (mem_Ioc.mp hn).1
      have h4 : (2 : ℕ) ≤ n := by omega
      have h5 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      exact hgint _ _ (by linarith)
    have hzsum : (∑ n ∈ Ioc M ⌊u⌋₊, z n) =
        ((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y) := by
      simp only [hz]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htil]
    have hMN : ⌊Nk⌋₊ = M := hM
    by_cases hcase : Nk ≤ (⌊u⌋₊ : ℝ)
    · rw [hzsum]
      -- FGM at the top of the window
      have hupper : (⌊u⌋₊ : ℝ) ≤ 2 * Nk := by
        have h5 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
        linarith
      have hfgmk := hfgm Nk (⌊u⌋₊ : ℝ) hNk1 hcase hupper
      rw [hMN, Nat.floor_natCast] at hfgmk
      -- split the integral at `Nk`
      have hsp : ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y =
          (∫ y in ((M : ℝ))..Nk, g y) + ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y :=
        (intervalIntegral.integral_add_adjacent_intervals (hgint _ _ hM1) (hgint _ _ hNk1)).symm
      have hid : (∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) -
          cc * ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y =
          ((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y) +
            (-(cc * ∫ y in ((M : ℝ))..Nk, g y)) := by
        rw [hsp]
        ring
      rw [hid]
      have hstrip : ‖∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 := by
        have hlen : |Nk - (M : ℝ)| ≤ 1 := by
          have h3 : Nk < (M : ℝ) + 1 := by
            rw [hM]
            exact Nat.lt_floor_add_one Nk
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hnn := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (M : ℝ)) (b := Nk) (C := 1)
          (fun y hy => hgnorm y (by
            have h4 : y ∈ Set.uIoc (M : ℝ) Nk := hy
            rw [Set.uIoc_of_le (by linarith)] at h4
            linarith [h4.1]))
        calc ‖∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 * |Nk - (M : ℝ)| := hnn
          _ ≤ 1 * 1 := by linarith
          _ = 1 := by ring
      have hstep1 : ‖((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y) +
            (-(cc * ∫ y in ((M : ℝ))..Nk, g y))‖ ≤
          ‖(∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y‖ +
            ‖cc * ∫ y in ((M : ℝ))..Nk, g y‖ := by
        simpa using norm_add_le ((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) -
          cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y) (-(cc * ∫ y in ((M : ℝ))..Nk, g y))
      have h1' : ‖(∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) -
          cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y‖ ≤ Q := by
        simpa [ch, hch, g, hg, cc, hcc, hQdef] using hfgmk
      have h2' : ‖cc * ∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖cc‖ * ‖∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 * 1 :=
              mul_le_mul hcc1 hstrip (norm_nonneg _) (by norm_num)
          _ = 1 := by ring
      linarith
    · -- the sum is empty
      push_neg at hcase
      show ‖∑ n ∈ Ioc M ⌊u⌋₊, z n‖ ≤ Q + 1
      have hempty : Ioc M ⌊u⌋₊ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have h3 := (mem_Ioc.mp hn).1
        have h4 := (mem_Ioc.mp hn).2
        have h5 : (M : ℝ) < (n : ℝ) := by exact_mod_cast h3
        have h6 : (n : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast h4
        have h7 : Nk < (M : ℝ) + 1 := by
          rw [hM]
          exact Nat.lt_floor_add_one Nk
        have h8 : ((⌊u⌋₊ : ℕ) : ℝ) < Nk := hcase
        have h9 : ((⌊u⌋₊ : ℕ) : ℝ) < (M : ℝ) + 1 := lt_trans h8 h7
        have h10 : (⌊u⌋₊ : ℕ) < M + 1 := by exact_mod_cast h9
        omega
      rw [hempty, sum_empty, norm_zero]
      linarith

  have hpre : ∀ (v : ℕ), A ≤ v → (v : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 →
      ‖∑ n ∈ Ioc A v, z n‖ ≤ ((K0 : ℝ) + 1) * (Q + 1) := by
    intro v hv hvv
    exact dyadic_prefix_t12950 A (c1 * F) hN0 (by rw [hA]) z (Q + 1) (by linarith) hzblock K0 v hv hvv
  have hBA : A ≤ B := by
    have h2 : ⌊c1 * F⌋₊ ≤ ⌊c2 * F⌋₊ := Nat.floor_mono (by nlinarith)
    have h3 : ⌊c2 * F⌋₊ ≤ ⌈c2 * F⌉₊ := Nat.floor_le_ceil (c2 * F)
    rw [hA, hB]
    exact h2.trans h3
  have hBK : ((B : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
    have hceil : ((B : ℕ) : ℝ) < c2 * F + 1 := by
      rw [hB]
      exact Nat.ceil_lt_add_one (by positivity)
    have h1a : (c1 * F) * (c2 / c1) = c2 * F := by field_simp
    have h1b : (c1 * F) * (1 / (2 * c1)) = F / 2 := by field_simp
    have h1 : c2 * F + 1 ≤ (c1 * F) * (c2 / c1 + 1 / (2 * c1)) := by
      rw [mul_add, h1a, h1b]
      linarith
    have h2 : (c1 * F) * (c2 / c1 + 1 / (2 * c1)) < (c1 * F) * (2 : ℝ) ^ K0 :=
      mul_lt_mul_of_pos_left hK0 hN0
    linarith
  have hsum : ∀ k, k ≤ B - A → ‖∑ n ∈ Ioc A (A + k), z n‖ ≤ ((K0 : ℝ) + 1) * (Q + 1) := by
    intro k _
    have hAk : A + k ≤ B := by omega
    have hAle : A ≤ A + k := Nat.le_add_right A k
    have hvv : ((A + k : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
      have h1 : ((A + k : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hAk
      linarith
    exact hpre (A + k) hAle hvv
  have habel := abel_block_t12950 hBA z (by positivity) hsum
  -- identify the Abel sum
  have habel' : ‖∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) := habel
  have hterm : ∀ n : ℕ, 0 < n →
      ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n = ch n * (n : ℂ) ^ (-(half t)) -
        cc * (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) := by
    intro n hn
    have hcast : (((n : ℕ)) : ℂ) = (((n : ℝ)) : ℂ) := by push_cast; ring
    have h1 : ((n : ℝ) ^ (-1 / 2 : ℝ)) • (ch n * g n) = ch n * (n : ℂ) ^ (-(half t)) := by
      rw [hg, Complex.real_smul, hcast, cpow_half_eq_t12950 t (y := (n : ℝ)) (by exact_mod_cast hn)]
      ring
    have h2 : ((n : ℝ) ^ (-1 / 2 : ℝ)) • (cc * ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) =
        cc * (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) := by
      rw [Complex.real_smul]
      ring
    rw [hz]
    simp only
    rw [smul_sub, h1, h2]
  have hsumz : (∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n) =
      (∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) -
        cc * (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) := by
    have hcongr : (∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n) =
        ∑ n ∈ Ioc A B, (ch n * (n : ℂ) ^ (-(half t)) -
          cc * (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n (by
        have h3 := (mem_Ioc.mp hn).1
        have h4 : (1 : ℕ) ≤ A := by
          rw [hA]
          exact Nat.le_floor (n := 1) (by simpa using hbig)
        omega)
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- the mismatch lemma
  have hmis := principal_mismatch_t12950 A B (by rw [hA]; exact_mod_cast Nat.le_floor (n := 1) (by simpa using hbig)) hBA t
  have hAm1 : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
  have hA1' : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
    have hle : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (A : ℝ) := by
        rw [hA]
        exact_mod_cast Nat.le_floor (n := 1) (by simpa using hbig)
      have hc : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
      linarith
    have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hle
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    rwa [Real.one_rpow] at this
  -- bound on `Q` scaled by the Abel weight
  have hq2 : (q : ℝ) * 2 < F := by nlinarith [hqT, hqpos, hT]
  have hqr : (q : ℝ) * (|t| + 1) ≤ 2 * F := by
    have h1 : (q : ℝ) * |t| ≤ (q : ℝ) * T := mul_le_mul_of_nonneg_left ht hqpos.le
    nlinarith [hqT, hq2]
  have hstep2 : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) ≤
      (2 / c1) ^ (1 / 2 : ℝ) := by
    have hX : (0 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by positivity
    have hXY : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) =
        ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow hqpos.le (by positivity : (0 : ℝ) ≤ |t| + 1)).symm
    have hYh : (0 : ℝ) < (c1 * F) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
    refine le_of_mul_le_mul_right ?_ hYh
    have hcomb : ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) *
        (c1 * F) ^ (1 / 2 : ℝ) = ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hN0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    rw [hXY, hcomb]
    have hmul : (2 / c1) * (c1 * F) = 2 * F := by field_simp
    have h2 : (2 / c1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (1 / 2 : ℝ) = (2 * F) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c1) hN0.le, hmul]
    rw [h2]
    exact Real.rpow_le_rpow hX hqr (by norm_num)
  have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (4 * F) := by
    apply Real.log_le_log (by positivity)
    have h1 : (q : ℝ) * (|t| + 2) = (q : ℝ) * (|t| + 1) + q := by ring
    rw [h1]
    linarith
  have hL0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := (Real.log_pos harg).le
  have hQbound : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Q ≤
      4 * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F := by
    have hAinv : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ (c1 * F) ^ (-1 / 2 : ℝ) := by
      have hcast : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
      have h3 := Nat.lt_floor_add_one (c1 * F)
      have hAcast : ((A : ℕ) : ℝ) = ⌊c1 * F⌋₊ := by rw [hA]
      have h1 : c1 * F ≤ ((A + 1 : ℕ) : ℝ) := by
        rw [hcast, hAcast]
        linarith
      exact Real.rpow_le_rpow_of_nonpos hN0 h1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hlog4 : Real.log (4 * F) ≤ 4 * Real.log F := by
      rw [Real.log_mul (by norm_num) hF0.ne']
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      have h2 : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
      linarith
    calc ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Q
        ≤ (c1 * F) ^ (-1 / 2 : ℝ) * Q :=
          mul_le_mul_of_nonneg_right hAinv hQ0
      _ = C * ((q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ)) *
            Real.log ((q : ℝ) * (|t| + 2)) := by
          rw [hQdef]; ring
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hstep2 hL0
          nlinarith [hC]
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) := by
          have hCB : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hlog hCB
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * (4 * Real.log F) := by
          have hCB : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left hlog4 hCB
          linarith
      _ = 4 * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F := by ring
  -- the integral endpoint shift
  have hA0' : (1 : ℕ) ≤ A := by
    rw [hA]
    exact Nat.le_floor (n := 1) (by simpa using hbig)
  have hA0 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA0'
  have hmem : ∀ a b : ℝ, 0 < a → a ≤ b → (0 : ℝ) ∉ Set.uIcc a b := by
    intro a b ha hab
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1]
  have hleA : ((A : ℝ)) ≤ c1 * F := by rw [hA]; exact Nat.floor_le hN0.le
  have hleAB : c1 * F ≤ c2 * F := by nlinarith
  have hleB : c2 * F ≤ ((B : ℝ)) := by rw [hB]; exact Nat.le_ceil _
  have hintA : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-(half t))) volume
      ((A : ℝ)) (c1 * F) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (hmem _ _ (by linarith : (0:ℝ) < (A:ℝ)) hleA))
  have hintAB : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-(half t))) volume
      (c1 * F) (c2 * F) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (hmem _ _ hN0 hleAB))
  have hintB : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-(half t))) volume
      (c2 * F) ((B : ℝ)) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (hmem _ _ (by nlinarith [hN0, hc1, hc2]) hleB))
  have hstripA : ‖∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))‖ ≤ 1 := by
    have hle : ((A : ℝ)) ≤ c1 * F := hleA
    have hlen : |c1 * F - (A : ℝ)| ≤ 1 := by
      have h3 := Nat.lt_floor_add_one (c1 * F)
      have hAcast : ((A : ℕ) : ℝ) = ⌊c1 * F⌋₊ := by rw [hA]
      rw [abs_of_nonneg (by linarith), hAcast]
      linarith
    have hnn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := ((A : ℝ))) (b := c1 * F) (C := 1)
      (fun y hy => by
        have hy1 : (1 : ℝ) ≤ y := by
          rw [Set.uIoc_of_le hle] at hy
          linarith [hy.1]
        rw [norm_cpow_half_t12950 (t := t) (by linarith)]
        have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hy1
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h)
    calc ‖∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))‖ ≤ 1 * |c1 * F - (A : ℝ)| := hnn
      _ ≤ 1 * 1 := by linarith
      _ = 1 := by ring
  have hstripB : ‖∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 := by
    have hle : c2 * F ≤ ((B : ℝ)) := hleB
    have hlen : |((B : ℝ)) - c2 * F| ≤ 1 := by
      have h3 : ((B : ℕ) : ℝ) < c2 * F + 1 := by
        rw [hB]
        exact Nat.ceil_lt_add_one (by positivity)
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hnn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c2 * F) (b := ((B : ℝ))) (C := 1)
      (fun y hy => by
        have hy1 : (1 : ℝ) ≤ y := by
          rw [Set.uIoc_of_le hle] at hy
          nlinarith [hc1, hc2, hF, hy.1]
        rw [norm_cpow_half_t12950 (t := t) (by linarith)]
        have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hy1
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h)
    calc ‖∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 * |((B : ℝ)) - c2 * F| := hnn
      _ ≤ 1 * 1 := by linarith
      _ = 1 := by ring
  -- the whole difference of the two integrals is the sum of the two strips
  have hdiffl : ‖(∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
      (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)))‖ ≤ 2 := by
    have h1 : ∫ y in ((A : ℝ))..(c2 * F), (y : ℂ) ^ (-(half t)) =
        (∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))) +
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)) :=
      (intervalIntegral.integral_add_adjacent_intervals hintA hintAB).symm
    have h2 : ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)) =
        (∫ y in ((A : ℝ))..(c2 * F), (y : ℂ) ^ (-(half t))) +
          ∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hintA.trans hintAB) hintB).symm
    have hid : (∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
        (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))) =
        (∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))) +
          (∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t))) := by
      rw [h2, h1]
      ring
    rw [hid]
    have h3 := norm_add_le (∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t)))
      (∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t)))
    linarith
  -- `Ioc` sum to `Ioo` sum
  have hIoo_eq : (∑ n ∈ Ioo A B, ch n * (n : ℂ) ^ (-(half t))) =
      (∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - ch B * (B : ℂ) ^ (-(half t)) := by
    have hABlt : A < B := by
      have h1 : ((A : ℕ) : ℝ) ≤ c1 * F := by rw [hA]; exact Nat.floor_le hN0.le
      have h2 : c2 * F ≤ ((B : ℕ) : ℝ) := by rw [hB]; exact Nat.le_ceil _
      have h3 : c1 * F < c2 * F := by nlinarith
      have h4 : ((A : ℕ) : ℝ) < ((B : ℕ) : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
      exact_mod_cast h4
    have hIns : Ioc A B = insert B (Ioo A B) := by
      ext x
      simp only [mem_Ioc, mem_insert, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h2 with h | h
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl h
      · rintro (h | ⟨h1, h2⟩)
        · subst h
          exact ⟨hABlt, le_refl B⟩
        · exact ⟨h1, h2.le⟩
    have hnotin : B ∉ Ioo A B := by
      simp only [mem_Ioo]
      exact fun h => lt_irrefl B h.2
    have hsum := Finset.sum_insert hnotin (f := fun n => ch n * (n : ℂ) ^ (-(half t)))
    rw [← hIns] at hsum
    rw [hsum]
    ring
  have hBterm : ‖ch B * (B : ℂ) ^ (-(half t))‖ ≤ 1 := by
    have hBpos : 0 < B := by
      rw [hB]
      exact Nat.ceil_pos.mpr (by positivity)
    have hBc : ((B : ℕ) : ℂ) = (((B : ℕ) : ℝ) : ℂ) := by norm_num
    rw [hch, hBc, norm_mul]
    have h1 : ‖(1 : DirichletCharacter ℂ q) (B : ZMod q)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have h2 : ‖(((B : ℕ) : ℝ) : ℂ) ^ (-(half t))‖ = ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) :=
      norm_cpow_half_t12950 (by exact_mod_cast hBpos)
    have h3 : ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
      have h4 : (1 : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hBpos
      have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using h5
    rw [h2]
    nlinarith [norm_nonneg ((1 : DirichletCharacter ℂ q) (B : ZMod q))]
  -- the middle bound
  have hm2 : ‖(∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
      ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 := by
    simpa [hg] using hmis
  have hmid : ‖(∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
      ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) + 1 := by
    have hab := habel'
    rw [hsumz] at hab
    have hid2 : (∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
        ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)) =
        ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y)) +
        cc * ((∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) := by
      ring
    rw [hid2]
    have h4 : ‖cc * ((∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)))‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖cc‖ * ‖(∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
              ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
            ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 * 1 :=
            mul_le_mul hcc1 hm2 (norm_nonneg _) (by norm_num)
        _ = 1 := by ring
    have h3 := norm_add_le ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y))
      (cc * ((∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))))
    linarith
  refine le_trans (b := ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) + 6) ?_ ?_
  · -- triangle inequality
    have htri : ‖(∑ n ∈ Ioo A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
        ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))‖ ≤
        ‖(∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
            ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ + 1 +
          1 * 2 := by
      have hid : (∑ n ∈ Ioo A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)) =
          ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
            ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) +
          (-(ch B * (B : ℂ) ^ (-(half t)))) +
          cc * ((∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
            (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)))) := by
        rw [hIoo_eq]
        ring
      rw [hid]
      have h1 := norm_add_le ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)))
        (-(ch B * (B : ℂ) ^ (-(half t))))
      have h2 := norm_add_le (((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) +
          (-(ch B * (B : ℂ) ^ (-(half t)))))
        (cc * ((∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
          (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)))))
      have hn1 : ‖-(ch B * (B : ℂ) ^ (-(half t)))‖ ≤ 1 := by
        rw [norm_neg]; exact hBterm
      have hn2 : ‖cc * ((∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
          (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))))‖ ≤ 1 * 2 := by
        rw [norm_mul]
        exact mul_le_mul hcc1 hdiffl (norm_nonneg _) (by norm_num)
      linarith
    linarith [htri, hmid]
  · -- the constant
    have hQb := hQbound
    have hK1 : (0 : ℝ) ≤ ((K0 : ℝ) + 1) := by positivity
    have hmidb : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) + 6 ≤
        4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F + ((K0 : ℝ) + 1) + 6 := by
      have h1 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) ≤
          ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + ((K0 : ℝ) + 1) := by
        have h2 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) =
            ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) +
              ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * ((K0 : ℝ) + 1) := by ring
        rw [h2]
        have h3 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * ((K0 : ℝ) + 1) ≤ 1 * ((K0 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hA1' hK1
        linarith
      have h4 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) ≤
          ((K0 : ℝ) + 1) * (4 * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F) := by
        have h5 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) =
            ((K0 : ℝ) + 1) * (((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Q) := by ring
        rw [h5]
        exact mul_le_mul_of_nonneg_left hQb hK1
      linarith
    have hfin : 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F +
        ((K0 : ℝ) + 1) + 6 ≤ (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
          (4 + (K0 : ℝ) + 6) / Real.log 2) * Real.log F := by
      have h2 : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
      have h5 : (0 : ℝ) < (4 + (K0 : ℝ) + 6) / Real.log 2 := by positivity
      have h6 : (4 + (K0 : ℝ) + 6) ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 * Real.log F := by
        calc (4 + (K0 : ℝ) + 6) = (4 + (K0 : ℝ) + 6) / Real.log 2 * Real.log 2 := by
              rw [div_mul_cancel₀]
              exact ne_of_gt hlog2
          _ ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 * Real.log F :=
              mul_le_mul_of_nonneg_left h2 h5.le
      linarith
    linarith [hmidb, hfin]

/-- LEAF: page 24, principal case of the reflection step: the long sum minus its polar main
term phi(q)/q times the integral of y^(-1/2-it) over c1 F to c2 F is O(log F), by partial
summation from `DecompJ883.fgm_bound` at the principal character. HARD.
Non-vacuity: q = 1, the trivial character, T = 3 and F large. -/
theorem leaf_reflection_principal_error_t12950 :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1) -
        ((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
          ∫ y in (c1 * F)..(c2 * F), ((y : ℂ) ^ (-(half e.1)))‖ ≤ K * Real.log F := by
  intro c1 c2 hc1 hc2
  obtain ⟨C, hC, hfgm⟩ := LeanLab.BakerHarmanPintz1997.DecompJ883.fgm_bound
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (c2 / c1 + 1 / (2 * c1))
    (by norm_num : (1 : ℝ) < 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  refine ⟨(4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
      (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 := by positivity
    have h3 : (0 : ℝ) ≤ (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
      apply div_nonneg _ hlog2.le
      have h4 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
      have h5 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
      linarith
    linarith
  intro F c hF hq hT hqT e he hle heq
  have hF0 : (0 : ℝ) < F := by linarith
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
  have hqpos : (0 : ℝ) < c.q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ c.q := by exact_mod_cast hq
  rw [show (longDP c1 c2 F).eval e.2 (half e.1) =
      ∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)) by
    simp [DP.eval, longDP]]
  rw [heq]
  have hcc1 : ‖((Nat.totient c.q : ℂ) / (c.q : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hqpos]
    exact_mod_cast Nat.totient_le c.q
  by_cases hcase : c1 * F < 1
  · -- degenerate range: at most `⌈c2 F⌉` terms
    have hA0 : ⌊c1 * F⌋₊ = 0 := by
      have h3 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) ≤ c1 * F :=
        Nat.floor_le (le_of_lt (mul_pos hc1 hF0))
      have h4 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) < 1 := lt_of_le_of_lt h3 hcase
      have h5 : ⌊c1 * F⌋₊ < 1 := by exact_mod_cast h4
      omega
    rw [hA0]
    have hnn : ∀ n ∈ Ioo 0 ⌈c2 * F⌉₊,
        ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ ≤ 1 := by
      intro n hn
      have hn1 : 0 < n := (mem_Ioo.mp hn).1
      rw [norm_mul]
      have h1 : ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one _ _
      have h2 : ‖(n : ℂ) ^ (-(half e.1))‖ ≤ 1 := by
        rw [show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; ring,
          norm_cpow_half_t12950 (t := e.1) (by exact_mod_cast hn1)]
        have h4 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h5
      have h6 : (0 : ℝ) ≤ ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q)‖ := norm_nonneg _
      have h7 : (0 : ℝ) ≤ ‖(n : ℂ) ^ (-(half e.1))‖ := norm_nonneg _
      nlinarith
    have hcard : (Ioo 0 ⌈c2 * F⌉₊).card ≤ ⌈c2 * F⌉₊ := by
      have hsub : Ioo 0 ⌈c2 * F⌉₊ ⊆ Finset.range ⌈c2 * F⌉₊ := by
        intro x hx
        simp only [mem_Ioo] at hx
        simp only [Finset.mem_range]
        omega
      calc (Ioo 0 ⌈c2 * F⌉₊).card ≤ (Finset.range ⌈c2 * F⌉₊).card :=
            Finset.card_le_card hsub
        _ = ⌈c2 * F⌉₊ := Finset.card_range _
    have hIle : ‖∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤ (c2 - c1) / c1 := by
      have hlen : c1 * F ≤ c2 * F := by nlinarith
      have hpos : (0 : ℝ) < c1 * F := mul_pos hc1 hF0
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := c1 * F) (b := c2 * F) (C := (c1 * F) ^ (-1 / 2 : ℝ))
        (f := fun y : ℝ => (y : ℂ) ^ (-(half e.1)))
        (fun y hy => by
          have hy1 : c1 * F ≤ y := by
            rw [Set.uIoc_of_le hlen] at hy
            exact hy.1.le
          have hy0 : 0 < y := lt_of_lt_of_le hpos hy1
          rw [show ((y : ℂ)) = (((y : ℝ)) : ℂ) by push_cast; ring,
            norm_cpow_half_t12950 (t := e.1) hy0]
          exact Real.rpow_le_rpow_of_nonpos hpos hy1 (by norm_num : (-1 / 2 : ℝ) ≤ 0))
      have hlen2 : |c2 * F - c1 * F| = (c2 - c1) * F := by
        rw [abs_of_nonneg (by nlinarith)]
        ring
      have h2 : (c1 * F) ^ (-1 / 2 : ℝ) * ((c2 - c1) * F) ≤ (c2 - c1) / c1 := by
        have h3 : (c1 * F) ^ (-1 / 2 : ℝ) = ((c1 * F) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
          exact Real.rpow_neg hpos.le (1 / 2)
        have h4 : (c1 * F) ^ (1 / 2 : ℝ) = Real.sqrt (c1 * F) := (Real.sqrt_eq_rpow _).symm
        rw [h3, h4, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hc1]
        have h7 : c1 * F ≤ Real.sqrt (c1 * F) := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [hpos, hcase.le]
        have h8 : (0 : ℝ) ≤ c2 - c1 := by linarith
        calc (c2 - c1) * F * c1 = (c2 - c1) * (c1 * F) := by ring
          _ ≤ (c2 - c1) * Real.sqrt (c1 * F) := mul_le_mul_of_nonneg_left h7 h8
      calc ‖∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖
          ≤ (c1 * F) ^ (-1 / 2 : ℝ) * |c2 * F - c1 * F| := h
        _ = (c1 * F) ^ (-1 / 2 : ℝ) * ((c2 - c1) * F) := by rw [hlen2]
        _ ≤ (c2 - c1) / c1 := h2
    have hBle : ((⌈c2 * F⌉₊ : ℕ) : ℝ) ≤ c2 / c1 + 1 := by
      have h1 : ((⌈c2 * F⌉₊ : ℕ) : ℝ) < c2 * F + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : c2 * F < c2 / c1 := by
        have h3 : F < 1 / c1 := by
          rw [lt_div_iff₀ hc1]
          linarith
        calc c2 * F < c2 * (1 / c1) := mul_lt_mul_of_pos_left h3 hc2pos
          _ = c2 / c1 := by ring
      linarith
    have hmainbound : ‖(∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
        (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))) -
        ((Nat.totient c.q : ℂ) / (c.q : ℂ)) * ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤
        (c2 / c1 + 1) + (c2 - c1) / c1 := by
      have h1 : ‖(∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
          (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)))‖ ≤
          ((⌈c2 * F⌉₊ : ℕ) : ℝ) := by
        calc ‖∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
              (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖
            ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
              ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, (1 : ℝ) := Finset.sum_le_sum hnn
          _ = ((Ioo 0 ⌈c2 * F⌉₊).card : ℝ) := by simp
          _ ≤ ((⌈c2 * F⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ‖((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤ (c2 - c1) / c1 := by
        rw [norm_mul]
        calc ‖((Nat.totient c.q : ℂ) / (c.q : ℂ))‖ *
              ‖∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤ 1 * ((c2 - c1) / c1) :=
              mul_le_mul hcc1 hIle (norm_nonneg _) (by norm_num)
          _ = (c2 - c1) / c1 := by ring
      have h3 := norm_sub_le (∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
          (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)))
        (((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1)))
      linarith
    have hfinal : (c2 / c1 + 1) + (c2 - c1) / c1 ≤
        ((4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
          (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) *
          Real.log F := by
      have hp : (0 : ℝ) ≤ c2 / c1 + 1 + (c2 - c1) / c1 := by
        have h1 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
        have h2 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
        linarith
      have hd : 1 ≤ Real.log F / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have hge : c2 / c1 + 1 + (c2 - c1) / c1 ≤
          ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) * Real.log F := by
        calc c2 / c1 + 1 + (c2 - c1) / c1 = (c2 / c1 + 1 + (c2 - c1) / c1) * 1 := by ring
          _ ≤ (c2 / c1 + 1 + (c2 - c1) / c1) * (Real.log F / Real.log 2) :=
              mul_le_mul_of_nonneg_left hd hp
          _ = ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) * Real.log F := by
              field_simp
      have hp2 : (0 : ℝ) ≤ (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
        apply div_nonneg _ hlog2.le
        have h1 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
        have h2 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
        linarith
      have hxyz : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
          (4 + (K0 : ℝ) + 6) / Real.log 2 := by
        have ha : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
        have hb : (0 : ℝ) ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 := by positivity
        linarith
      have hle : ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) ≤
          (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
            (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
        linarith
      have h1 : ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) * Real.log F ≤
          ((4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
            (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) *
            Real.log F := mul_le_mul_of_nonneg_right hle hlogF.le
      linarith
    linarith [hmainbound, hfinal]
  · -- the main range
    have hbig : 1 ≤ c1 * F := le_of_not_gt hcase
    have hfgm' : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
        ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) *
            (n : ℂ) ^ (-(e.1 : ℂ) * Complex.I) -
          ((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
            ∫ y in N..u, (y : ℂ) ^ (-(e.1 : ℂ) * Complex.I)‖ ≤
          C * (c.q : ℝ) ^ (1 / 2 : ℝ) * (|e.1| + 1) ^ (1 / 2 : ℝ) *
            Real.log ((c.q : ℝ) * (|e.1| + 2)) := by
      intro N u h1 h2 h3
      have hh := hfgm c.q hq (1 : DirichletCharacter ℂ c.q) e.1 N u h1 h2 h3
      simp only [↓reduceIte] at hh
      simpa using hh
    have hmain := reflect_principal_bound_t12950 c1 c2 F hc1 hc2 hF hbig hC.le hq hT hqT hle K0 hK0 hfgm'
    refine hmain.trans ?_
    have h5 : (4 + (K0 : ℝ) + 6) / Real.log 2 ≤
        (4 + (K0 : ℝ) + 6) / Real.log 2 + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
      have hp : (0 : ℝ) ≤ (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
        apply div_nonneg _ hlog2.le
        have h1 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
        have h2 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
        linarith
      linarith
    have h6 : 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (4 + (K0 : ℝ) + 6) / Real.log 2 ≤
        4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (4 + (K0 : ℝ) + 6) / Real.log 2 +
          (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by linarith [h5]
    exact mul_le_mul_of_nonneg_right h6 hlogF.le


/-- LEAF: page 24, the polar main term is at most K F^(1/2)/(1 + |t|). MEDIUM.
The integral equals the difference of y^(1/2-it)/(1/2-it) at the two ends, of size at most
2 (c2 F)^(1/2)/|1/2 - it|, and |1/2 - it| is at least (1 + |t|)/3; phi(q)/q is at most 1.
Non-vacuity: an explicit bound for every real t and every F at least 2. -/
theorem leaf_reflection_polar_size_t12950 :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (q : ℕ), 2 ≤ F → 1 ≤ q → ∀ t : ℝ,
    ‖((Nat.totient q : ℂ) / (q : ℂ)) *
        ∫ y in (c1 * F)..(c2 * F), ((y : ℂ) ^ (-(half t)))‖ ≤
      K * (F ^ (1 / 2 : ℝ) / (1 + |t|)) := by
  intro c1 c2 hc1 hc2
  refine ⟨3 * (c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)), ?_, ?_⟩
  · have := Real.rpow_nonneg hc1.le (1 / 2 : ℝ)
    have := Real.rpow_nonneg (hc1.trans hc2).le (1 / 2 : ℝ)
    linarith
  intro F q hF hq t
  have hF0 : 0 < F := by linarith
  have hc20 : 0 < c2 := hc1.trans hc2
  set r : ℂ := -(half t) with hr
  have hr1 : r + 1 = 1 / 2 - t * Complex.I := by rw [hr, half]; ring
  have hre : (r + 1).re = 1 / 2 := by rw [hr1]; simp
  have him : (r + 1).im = -t := by rw [hr1]; simp
  have hrre : -1 < r.re := by
    have : r.re = (r + 1).re - 1 := by simp
    rw [this, hre]; norm_num
  have hn1 : (1 / 2 : ℝ) ≤ ‖r + 1‖ := by
    have := Complex.abs_re_le_norm (r + 1); rw [hre] at this
    linarith [le_abs_self (1 / 2 : ℝ)]
  have hn2 : |t| ≤ ‖r + 1‖ := by
    have := Complex.abs_im_le_norm (r + 1); rwa [him, abs_neg] at this
  have hnpos : 0 < ‖r + 1‖ := by linarith
  have hnorm : (1 + |t|) / 3 ≤ ‖r + 1‖ := by linarith
  -- phi(q)/q has norm at most 1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hphi : ‖((Nat.totient q : ℂ) / (q : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hq0]
    exact_mod_cast Nat.totient_le q
  rw [integral_cpow (Or.inl hrre), norm_mul]
  have hb : ‖((c2 * F : ℝ) : ℂ) ^ (r + 1)‖ = c2 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      Real.mul_rpow hc20.le hF0.le]
  have ha : ‖((c1 * F : ℝ) : ℂ) ^ (r + 1)‖ = c1 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      Real.mul_rpow hc1.le hF0.le]
  have hdiff : ‖((((c2 * F : ℝ) : ℂ) ^ (r + 1) - ((c1 * F : ℝ) : ℂ) ^ (r + 1)) / (r + 1))‖ ≤
      (c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)) * F ^ (1 / 2 : ℝ) / ((1 + |t|) / 3) := by
    rw [norm_div]
    have hnum := norm_sub_le (((c2 * F : ℝ) : ℂ) ^ (r + 1)) (((c1 * F : ℝ) : ℂ) ^ (r + 1))
    rw [hb, ha] at hnum
    have h0 : 0 < (1 + |t|) / 3 := by positivity
    calc _ ≤ (c2 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ)) /
          ‖r + 1‖ := div_le_div_of_nonneg_right hnum hnpos.le
      _ ≤ (c2 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ)) /
          ((1 + |t|) / 3) := div_le_div_of_nonneg_left (by positivity) h0 hnorm
      _ = _ := by ring
  calc _ ≤ 1 * ((c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)) * F ^ (1 / 2 : ℝ) / ((1 + |t|) / 3)) :=
        mul_le_mul hphi hdiff (norm_nonneg _) zero_le_one
    _ = 3 * (c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)) * (F ^ (1 / 2 : ℝ) / (1 + |t|)) := by
        have : 0 < 1 + |t| := by positivity
        field_simp

/-- `lemma10_reflection_sup`, verbatim. CONDITIONAL ON `leaf_reflection_nonprincipal_t12950`,
`leaf_reflection_principal_error_t12950` and `leaf_reflection_polar_size_t12950`. -/
theorem lemma10_reflection_sup_split_t12950 :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      (e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F) ∧
      (e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        K * (Real.log F + F ^ (1 / 2 : ℝ) / (1 + |e.1|))) := by
  intro c1 c2 hc1 hc2
  obtain ⟨K1, hK1, h1⟩ := leaf_reflection_nonprincipal_t12950 c1 c2 hc1 hc2
  obtain ⟨K2, hK2, h2⟩ := leaf_reflection_principal_error_t12950 c1 c2 hc1 hc2
  obtain ⟨K3, hK3, h3⟩ := leaf_reflection_polar_size_t12950 c1 c2 hc1 hc2
  refine ⟨K1 + K2 + K3, by positivity, ?_⟩
  intro F c hF hq hT hqT e he het
  have hlog : 0 ≤ Real.log F := Real.log_nonneg (by linarith)
  have hP : 0 ≤ F ^ (1 / 2 : ℝ) / (1 + |e.1|) := by positivity
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have := h1 F c hF hq hT hqT e he het hne
    nlinarith
  · have hE := h2 F c hF hq hT hqT e he het heq
    have hM := h3 F c.q hF hq e.1
    set I : ℂ := ((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
      ∫ y in (c1 * F)..(c2 * F), ((y : ℂ) ^ (-(half e.1)))
    have htri : ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        ‖(longDP c1 c2 F).eval e.2 (half e.1) - I‖ + ‖I‖ := by
      have := norm_add_le ((longDP c1 c2 F).eval e.2 (half e.1) - I) I
      rwa [sub_add_cancel] at this
    nlinarith

#print axioms leaf_reflection_nonprincipal_t12950
#print axioms leaf_reflection_principal_error_t12950
#print axioms leaf_reflection_polar_size_t12950
#print axioms lemma10_reflection_sup_split_t12950

/-- LEAF, OPEN. p. 24, the reflection step, reference 24 eq. (21), with the polar term of `χ₀` the
print omits. It should follow from `DecompJ883.fgm_bound` by partial summation over dyadic blocks. -/
theorem lemma10_reflection_sup :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      (e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F) ∧
      (e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        K * (Real.log F + F ^ (1 / 2 : ℝ) / (1 + |e.1|))) :=
  lemma10_reflection_sup_split_t12950

/-- The divisor harmonic sum `Σ_{1 ≤ n ≤ M} τ(n)^r / n`. -/
noncomputable def divHarmP2_t12950 (r M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n

/-- Proved helper: `τ(n)^(r+1) ≤ Σ_{d | n} τ(d)^r τ(n/d)^r`. -/
theorem divMomentConvP2_t12950 (r n : ℕ) :
    (n.divisors.card : ℝ) ^ (r + 1) ≤
      ∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by
      simp [pow_succ, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hτ : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        calc
          _ = (d * (n / d)).divisors.card := by rw [Nat.mul_div_cancel' hdn]
          _ ≤ _ := by rw [Nat.divisors_mul]; exact Finset.card_mul_le
      have hτR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by
        exact_mod_cast hτ
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n.divisors.card) hτR r

/-- Proved helper: the moment recurrence `D(r+1, M) ≤ D(r, M)^2`. -/
theorem divHarmRecP2_t12950 (r M : ℕ) : divHarmP2_t12950 (r + 1) M ≤ divHarmP2_t12950 r M ^ 2 := by
  classical
  let s := (Finset.Icc 1 M).sigma (fun n => n.divisors)
  let t := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hmul : ∀ p ∈ s, p.2 * (p.1 / p.2) = p.1 := by
    intro p hp
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn e (s : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    have hd : p.2 = q.2 := congrArg Prod.fst he
    have hquot : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd he
    have hn : p.1 = q.1 := by
      calc
        p.1 = p.2 * (p.1 / p.2) := (hmul p hp).symm
        _ = q.2 * (q.1 / q.2) := by rw [hquot, hd]
        _ = q.1 := hmul q hq
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : Finset.image e s ⊆ t := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hd := (Finset.mem_sigma.mp hp).2
    have hqpos : 1 ≤ p.1 / p.2 := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro he
      have hh := hmul p hp
      rw [he, mul_zero] at hh
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn.2⟩,
      Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩
  have hsum : (∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1) ≤
      ∑ p ∈ t, ((p.1.divisors.card : ℝ) ^ r / p.1) * ((p.2.divisors.card : ℝ) ^ r / p.2) := by
    apply Finset.sum_le_sum_of_injOn e hinj hmap
    · intro p hp
      dsimp only [e]
      rw [div_mul_div_comm, ← Nat.cast_mul, hmul p hp]
    · intro p hp hn
      positivity
  unfold divHarmP2_t12950
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 M,
        (∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r) / n := by
      apply Finset.sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_right (divMomentConvP2_t12950 r n) (Nat.cast_nonneg _)
    _ = ∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1 := by
      simp_rw [Finset.sum_div]
      exact Finset.sum_sigma' _ _ _
    _ ≤ _ := hsum
    _ = _ := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- LEAF: page 24, the divisor sum behind G(F) << L^B'' from (3.1), in the moment form
`Σ_{n ≤ M} τ(n)^r / n ≤ (1 + log M)^(2^r)`. EASY. PROVED by induction on r. -/
theorem divHarmLogP2_t12950 (r M : ℕ) : divHarmP2_t12950 r M ≤ (1 + Real.log M) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simpa only [divHarmP2_t12950, pow_zero, pow_one, one_div,
      harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log M
  | succ r ih =>
    apply (divHarmRecP2_t12950 r M).trans
    calc
      divHarmP2_t12950 r M ^ 2 ≤ ((1 + Real.log M) ^ (2 ^ r)) ^ 2 :=
        pow_le_pow_left₀ (by unfold divHarmP2_t12950; positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]

/-- LEAF: page 24 with Lemma 1, the bound G(F) << L^B'' for a polynomial of length F <= X with
coefficients satisfying (3.1). EASY. PROVED from `divHarmLogP2_t12950`.
Non-vacuity: the unit polynomial on one integer in (c1 F, c2 F). -/
theorem dpG_le_P2_t12950 (P : DP) (B c1 c2 F X : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hlen : P.HasLen F c1 c2) (hcoef : P.Coef31 B) (hFX : F ≤ X) :
    P.G ≤ (1 + Real.log ⌊c2 * X⌋₊) ^ (2 ^ ⌈2 * max B 0⌉₊) := by
  set r := ⌈2 * max B 0⌉₊
  have hmem : ∀ n ∈ P.supp, 1 ≤ n ∧ n ≤ ⌊c2 * X⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hlen n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hF : 0 < F := by
      by_contra hF
      push_neg at hF
      have : c2 * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc2.le hF
      linarith
    have hpos : (0 : ℝ) < n := lt_of_le_of_lt (mul_pos hc1 hF).le h1
    refine ⟨?_, ?_⟩
    · have : 0 < n := by exact_mod_cast hpos
      omega
    · apply Nat.le_floor
      exact h2.le.trans (mul_le_mul_of_nonneg_left hFX hc2.le)
  have hsub : P.supp ⊆ Finset.Icc 1 ⌊c2 * X⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr (hmem n hn)
  unfold DP.G
  calc ∑ n ∈ P.supp, ‖P.coef n‖ ^ 2 / n
      ≤ ∑ n ∈ P.supp, (n.divisors.card : ℝ) ^ r / n := by
        apply Finset.sum_le_sum
        intro n hn
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hn1 := (hmem n hn).1
        have htau : tau n = (n.divisors.card : ℝ) := by
          simp [tau, ArithmeticFunction.sigma_zero_apply]
        have hτ1 : (1 : ℝ) ≤ n.divisors.card := by
          have : 1 ≤ n.divisors.card :=
            Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          exact_mod_cast this
        have hτ0 : (0 : ℝ) ≤ n.divisors.card := by linarith
        have h1 : ‖P.coef n‖ ≤ (n.divisors.card : ℝ) ^ (max B 0) := by
          have := hcoef n hn
          rw [htau] at this
          exact this.trans (Real.rpow_le_rpow_of_exponent_le hτ1 (le_max_left _ _))
        have h2 : ‖P.coef n‖ ^ 2 ≤ ((n.divisors.card : ℝ) ^ (max B 0)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : ((n.divisors.card : ℝ) ^ (max B 0)) ^ 2 =
            (n.divisors.card : ℝ) ^ (2 * max B 0) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0]
          congr 1
          push_cast
          ring
        have h4 : (n.divisors.card : ℝ) ^ (2 * max B 0) ≤ (n.divisors.card : ℝ) ^ ((r : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hτ1 (Nat.le_ceil _)
        rw [Real.rpow_natCast] at h4
        linarith
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊c2 * X⌋₊, (n.divisors.card : ℝ) ^ r / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ _ := divHarmLogP2_t12950 r _

/-- LEAF: page 24, ||P||_2 << L^E (qT + F)^(1/2) for a polynomial of length F with (3.1), by
Lemma 1, (3.3), and G(F) << L^B''. MEDIUM. PROVED, CONDITIONAL ON the cited Lemma 1 given as the
hypothesis `h1`. The length may be below 2 and up to Y x for a fixed Y >= 1.
Non-vacuity: Y = 1 and F = x^(1/2) with any well spaced configuration. -/
theorem meanSquare_of_lemma1_P2_t12950 (h1 : Lemma1) (B c1 c2 Y : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2)
    (hY : 1 ≤ Y) :
    ∃ E K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ (F : ℝ) (P : DP) (c : Cfg),
      P.HasLen F c1 c2 → P.Coef31 B → c.Std x → F ≤ Y * x →
      pnorm P c 2 ≤ K * (L x ^ E * (c.q * c.T + max F 0) ^ (1 / 2 : ℝ)) := by
  set c1' := min c1 (1 / 4) with hc1'
  have hc1'pos : 0 < c1' := lt_min hc1 (by norm_num)
  have hc2pos : 0 < c2 := by linarith
  obtain ⟨K1, hK1⟩ := h1 B c1' c2 hc1'pos (lt_of_le_of_lt (min_le_left _ _) hc2)
  set r := ⌈2 * max B 0⌉₊
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  set a := |Real.log (c2 * Y)| + Real.log Y + 1 with ha
  set K2 := max K1 0 * 4 * 2 ^ (2 ^ r) with hK2
  have hK2n : 0 ≤ K2 := by positivity
  refine ⟨((1 + 2 ^ r : ℕ) : ℝ) / 2, Real.sqrt K2, max 2 (Real.exp a), Real.sqrt_nonneg _, ?_⟩
  intro x hx F P c hlen hcoef hstd hFY
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hLa : a ≤ L x := (Real.le_log_iff_exp_le hx0).2 ((le_max_right _ _).trans hx)
  have habs := abs_nonneg (Real.log (c2 * Y))
  have hL1 : 1 ≤ L x := by linarith
  have hL0 : 0 ≤ L x := by linarith
  set F' := max F 2 with hF'
  have hlen' : P.HasLen F' c1' c2 := by
    intro n hn
    obtain ⟨h1n, h2n⟩ := hlen n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hFpos : 0 < F := by
      by_contra hF
      push_neg at hF
      have : c2 * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc2pos.le hF
      linarith
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (mul_pos hc1 hFpos).le h1n
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 < n := by exact_mod_cast hnpos
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · rcases le_total F 2 with h | h
      · rw [hF', max_eq_right h]
        have : c1' ≤ 1 / 4 := min_le_right _ _
        linarith
      · rw [hF', max_eq_left h]
        have : c1' * F ≤ c1 * F := mul_le_mul_of_nonneg_right (min_le_left _ _) hFpos.le
        linarith
    · exact lt_of_lt_of_le h2n (mul_le_mul_of_nonneg_left (le_max_left _ _) hc2pos.le)
  have hxY : x ≤ Y * x := le_mul_of_one_le_left hx0.le hY
  have hF'x' : F' ≤ Y * x := max_le hFY (hx2.trans hxY)
  have h2F' : 2 ≤ F' := le_max_right _ _
  obtain ⟨hws, hq1, hqx, hT2, hTx⟩ := hstd
  have hstd' : c.Std (Y * x) := ⟨hws, hq1, hqx.trans hxY, hT2, hTx.trans (by linarith)⟩
  obtain ⟨hms, -⟩ := hK1 (Y * x) F' h2F' hF'x' P hlen' hcoef c hstd'
  have hG := dpG_le_P2_t12950 P B c1' c2 F' (Y * x) hc1'pos hc2pos hlen' hcoef hF'x'
  have hG0 : 0 ≤ P.G := by unfold DP.G; positivity
  have hq1' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq1
  have hqT : 2 ≤ (c.q : ℝ) * c.T := by nlinarith
  -- the logarithm of the enlarged range
  have hLx' : L (Y * x) ≤ 2 * L x := by
    unfold L
    rw [Real.log_mul (by linarith) hx0.ne']
    unfold L at hLa
    linarith
  have hLx'0 : 0 ≤ L (Y * x) := Real.log_nonneg (by nlinarith)
  have hlogfl : 1 + Real.log ⌊c2 * (Y * x)⌋₊ ≤ 2 * L x := by
    have hb : Real.log ⌊c2 * (Y * x)⌋₊ ≤ |Real.log (c2 * Y)| + L x := by
      rcases Nat.eq_zero_or_pos ⌊c2 * (Y * x)⌋₊ with h0 | hpos
      · rw [h0]
        simp
        linarith
      · have hp : (0 : ℝ) < ⌊c2 * (Y * x)⌋₊ := by exact_mod_cast hpos
        have hcY : 0 < c2 * Y := by positivity
        calc Real.log ⌊c2 * (Y * x)⌋₊ ≤ Real.log (c2 * (Y * x)) :=
              Real.log_le_log hp (Nat.floor_le (by positivity))
          _ = Real.log (c2 * Y) + L x := by
              rw [← mul_assoc, Real.log_mul hcY.ne' hx0.ne']
              rfl
          _ ≤ _ := by linarith [le_abs_self (Real.log (c2 * Y))]
    linarith
  have hlogfl0 : 0 ≤ 1 + Real.log ⌊c2 * (Y * x)⌋₊ := by
    have := Real.log_natCast_nonneg ⌊c2 * (Y * x)⌋₊
    linarith
  have hGb : P.G ≤ 2 ^ (2 ^ r) * L x ^ (2 ^ r) := by
    calc P.G ≤ (1 + Real.log ⌊c2 * (Y * x)⌋₊) ^ (2 ^ r) := hG
      _ ≤ (2 * L x) ^ (2 ^ r) := pow_le_pow_left₀ hlogfl0 hlogfl _
      _ = _ := mul_pow _ _ _
  set w := (c.q : ℝ) * c.T + max F 0 with hw
  have hw0 : 0 ≤ w := by
    have := le_max_right F 0
    linarith
  have hqF : (c.q : ℝ) * c.T + F' ≤ 2 * w := by
    have : F' ≤ max F 0 + 2 := max_le (by linarith [le_max_left F 0]) (by linarith [le_max_right F 0])
    linarith
  have hqF0 : 0 ≤ (c.q : ℝ) * c.T + F' := by linarith
  have hsq : pnorm P c 2 ^ 2 ≤ K2 * (L x ^ (1 + 2 ^ r) * w) := by
    have hk : K1 * L (Y * x) * ((c.q : ℝ) * c.T + F') * P.G ≤
        max K1 0 * L (Y * x) * ((c.q : ℝ) * c.T + F') * P.G := by
      have := mul_le_mul_of_nonneg_right (le_max_left K1 0)
        (mul_nonneg (mul_nonneg hLx'0 hqF0) hG0)
      linarith [this]
    have hm0 : 0 ≤ max K1 0 := le_max_right _ _
    calc pnorm P c 2 ^ 2 ≤ K1 * L (Y * x) * ((c.q : ℝ) * c.T + F') * P.G := hms
      _ ≤ max K1 0 * L (Y * x) * ((c.q : ℝ) * c.T + F') * P.G := hk
      _ ≤ max K1 0 * (2 * L x) * (2 * w) * (2 ^ (2 ^ r) * L x ^ (2 ^ r)) := by
          apply mul_le_mul _ hGb hG0 (by positivity)
          apply mul_le_mul _ hqF hqF0 (by positivity)
          exact mul_le_mul_of_nonneg_left hLx' hm0
      _ = K2 * (L x ^ (1 + 2 ^ r) * w) := by
          rw [hK2, pow_add, pow_one]
          ring
  have hp0 : 0 ≤ pnorm P c 2 :=
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hsqrt : pnorm P c 2 ≤ Real.sqrt (K2 * (L x ^ (1 + 2 ^ r) * w)) := by
    rw [← Real.sqrt_sq hp0]
    exact Real.sqrt_le_sqrt hsq
  have hLE : Real.sqrt (L x ^ (1 + 2 ^ r)) = L x ^ (((1 + 2 ^ r : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1
    ring
  calc pnorm P c 2 ≤ Real.sqrt (K2 * (L x ^ (1 + 2 ^ r) * w)) := hsqrt
    _ = Real.sqrt K2 * (Real.sqrt (L x ^ (1 + 2 ^ r)) * Real.sqrt w) := by
        rw [Real.sqrt_mul hK2n (L x ^ (1 + 2 ^ r) * w),
          Real.sqrt_mul (pow_nonneg hL0 _) w]
    _ = _ := by rw [hLE, Real.sqrt_eq_rpow w]

#print axioms divMomentConvP2_t12950
#print axioms divHarmRecP2_t12950
#print axioms divHarmLogP2_t12950
#print axioms dpG_le_P2_t12950
#print axioms meanSquare_of_lemma1_P2_t12950

theorem split_large_eval_zero_k7q2 (P : DP) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (h : ∀ n ∈ P.supp, (n : ℝ) < 1) : P.eval χ (half t) = 0 := by
  unfold DP.eval
  apply sum_eq_zero
  intro n hn
  have hn0 : n = 0 := by
    have := h n hn
    have : n < 1 := by exact_mod_cast this
    omega
  subst hn0
  have hne : -(half t) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [half] at this
  simp [Complex.zero_cpow hne]

/-- PROVED, formerly planned as a leaf: page 24, the implicit convention M, N >> 1 of Lemma 10.
If c2 M < 1 or c2 N < 1 then by the length condition every n in the support is 0, the term
n^(-1/2-it) vanishes, so ||MNP||_1 = 0.
Non-vacuity: Ml = 1/(2 c2) with a nonempty support {0} is allowed by `FamOK`. -/
theorem leaf_large_degenerate_k7q2 :
  ∀ (B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ),
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    ∀ (x : ℝ) (c : Cfg) (P : DP), (c2 * Ml x < 1 ∨ c2 * Nl x < 1) →
      norm1prod [M x, N x, P] c = 0 := by
  intro B c1 c2 M N Ml Nl hfam x c P hdeg
  obtain ⟨-, hget⟩ := hfam x
  have hM : (M x).HasLen (Ml x) c1 c2 := (hget 0 (by simp) (by simp)).1
  have hN : (N x).HasLen (Nl x) c1 c2 := (hget 1 (by simp) (by simp)).1
  unfold norm1prod
  apply sum_eq_zero
  intro e he
  rcases hdeg with h | h
  · have h0 := split_large_eval_zero_k7q2 (M x) e.2 e.1 (fun n hn => (hM n hn).2.trans h)
    simp [h0]
  · have h0 := split_large_eval_zero_k7q2 (N x) e.2 e.1 (fun n hn => (hN n hn).2.trans h)
    simp [h0]

/-- LEAF: page 24, the two mean squares in the case L > qT: Lemma 1, (3.3), with (3.1) giving
G(F) << L^B'' for F at most a constant times x. HARD, it rests on the cited Lemma 1 and a
divisor sum bound. M <= c2 x / 2 follows from LMN = x, qT < L and c2 N >= 1.
Non-vacuity: any family with M, N of length about x^(1/3) and q = 1. -/
theorem leaf_large_mean_square_k7q2 :
  ∀ (B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x, 1 ≤ c2 * Ml x → 1 ≤ c2 * Nl x →
      pnorm (M x) c 2 * pnorm (N x) c 2 ≤
        K * (L x ^ B' * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by
  -- PROVED in burst-20261122 from `meanSquare_of_lemma1_P2_t12950`, CONDITIONAL ON the cited `lemma1`.
  intro B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hstd hlarge
  have hc2p : 0 < c2 := by linarith
  obtain ⟨E, K, X0, hK, hb⟩ :=
    meanSquare_of_lemma1_P2_t12950 lemma1 B c1 c2 (c2 + 1) hc1 hc2 (by linarith)
  refine ⟨E + E, K * K, max X0 3, mul_nonneg hK hK, ?_⟩
  intro x hx c hc hm hn
  have hX0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hLpos : 0 < L x := Real.log_pos (by linarith)
  obtain ⟨-, hget⟩ := hfam x
  have hM := hget 0 (by simp) (by simp)
  have hN := hget 1 (by simp) (by simp)
  have hst := hstd x c hc
  obtain ⟨-, hq1, -, hT2, -⟩ := hst
  have hq1' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq1
  have hqT : 2 < (c.q : ℝ) * c.T := by nlinarith
  have hLl : 2 < Ll x := lt_trans hqT (hlarge x c hc)
  have hMpos : 0 < Ml x := pos_of_mul_pos_right (by linarith : 0 < c2 * Ml x) hc2p.le
  have hNpos : 0 < Nl x := pos_of_mul_pos_right (by linarith : 0 < c2 * Nl x) hc2p.le
  have hxe : (c2 + 1) * x = c2 * x + x := by ring
  have hMl : Ml x ≤ (c2 + 1) * x := by
    have h1 : 1 ≤ (c2 * Nl x) * Ll x := one_le_mul_of_one_le_of_one_le hn (by linarith)
    have h2 : Ml x * ((c2 * Nl x) * Ll x) = c2 * x := by linear_combination c2 * hprod x
    have h3 : Ml x ≤ Ml x * ((c2 * Nl x) * Ll x) := le_mul_of_one_le_right hMpos.le h1
    linarith
  have hNl : Nl x ≤ (c2 + 1) * x := by
    have h1 : 1 ≤ (c2 * Ml x) * Ll x := one_le_mul_of_one_le_of_one_le hm (by linarith)
    have h2 : Nl x * ((c2 * Ml x) * Ll x) = c2 * x := by linear_combination c2 * hprod x
    have h3 : Nl x ≤ Nl x * ((c2 * Ml x) * Ll x) := le_mul_of_one_le_right hNpos.le h1
    linarith
  have h1 := hb x hX0 (Ml x) (M x) c hM.1 hM.2 (hstd x c hc) hMl
  have h2 := hb x hX0 (Nl x) (N x) c hN.1 hN.2 (hstd x c hc) hNl
  rw [max_eq_left hMpos.le] at h1
  rw [max_eq_left hNpos.le] at h2
  have hp0 : ∀ P : DP, 0 ≤ pnorm P c 2 := fun P =>
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  calc pnorm (M x) c 2 * pnorm (N x) c 2
      ≤ (K * (L x ^ E * (c.q * c.T + Ml x) ^ (1 / 2 : ℝ))) *
          (K * (L x ^ E * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) :=
        mul_le_mul h1 h2 (hp0 _) ((hp0 _).trans h1)
    _ = K * K * (L x ^ (E + E) * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) *
          (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by
        rw [Real.rpow_add hLpos]
        ring

/-! ### Private helpers for `leaf_large_exponent_k7q2`

The exponent count is pure real analysis: with `L = log x`, `T0 = exp(L^(1/3))`, `M N Ll = x`,
`q ≤ L^A0`, `T0 ≤ T ≤ x^(0.45 - 2ε/3)` and `qT < Ll`, every degenerate case of the product
`(L^B + 2 Ll^(1/2)/T) L^B' ((qT+M)^(1/2) (qT+N)^(1/2))` is controlled by `x^(1/2)/T0^(1/2)`,
and `T0^(1/2) = exp(L^(1/3)/2)` beats every fixed power of `L`. -/

/-- Proved helper: `(a + b)^(1/2) ≤ a^(1/2) + b^(1/2)` for nonnegative `a`, `b`. -/
private theorem rpow_half_add_le_k7q2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  have hnn : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hc : 0 ≤ Real.sqrt a * Real.sqrt b :=
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    linarith
  have h : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq hnn
  simpa only [Real.sqrt_eq_rpow] using h

/-- Proved helper: `t^(1/2) / t = 1 / t^(1/2)` for `t > 0`. -/
private theorem rpow_half_div_self_k7q2 {t : ℝ} (ht : 0 < t) :
    t ^ (1 / 2 : ℝ) / t = 1 / t ^ (1 / 2 : ℝ) := by
  have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rw [div_eq_div_iff ht.ne' (ne_of_gt (Real.rpow_pos_of_pos ht _)), one_mul]
  exact hsq

/-- Proved helper: `exp(L^(1/3)/2) = T0^(1/2)`. -/
private theorem T0_rpow_half_k7q2 (x : ℝ) :
    T0 x ^ (1 / 2 : ℝ) = Real.exp (L x ^ (1 / 3 : ℝ) / 2) := by
  rw [T0, ← Real.exp_mul]
  congr 1
  ring

/-- Proved helper: every fixed power of `L`, times any fixed constant, is dominated by
`T0^(1/2) = exp(L^(1/3)/2)` — this is where `T0` beats all powers of `L`. -/
private theorem eventually_const_mul_L_pow_le_T0_half_k7q2 (P C : ℝ) (hC : 0 < C) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C * L x ^ P ≤ T0 x ^ (1 / 2 : ℝ) := by
  set m : ℕ := ⌈3 * P⌉₊ + 1 with hm
  have hm3P1 : 3 * P + 1 ≤ (m : ℝ) := by
    have h1 : 3 * P ≤ ((⌈3 * P⌉₊ : ℕ) : ℝ) := Nat.le_ceil (3 * P)
    have h2 : ((⌈3 * P⌉₊ : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [hm]; push_cast; ring
    linarith
  have hm3P : 3 * P ≤ (m : ℝ) := by
    have h1 : 3 * P ≤ ((⌈3 * P⌉₊ : ℕ) : ℝ) := Nat.le_ceil (3 * P)
    have h2 : ((⌈3 * P⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by rw [hm]; push_cast; linarith
    linarith
  have hmfact : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  refine ⟨Real.exp ((2 * (C * 2 ^ (3 * P) * (m.factorial : ℝ) + 1)) ^ 3), ?_⟩
  intro x hx
  set R : ℝ := C * 2 ^ (3 * P) * (m.factorial : ℝ) + 1 with hR
  have hRc : 0 ≤ C * 2 ^ (3 * P) * (m.factorial : ℝ) := by positivity
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLbig : (2 * R) ^ 3 ≤ L x := by
    rw [L, ← Real.log_exp ((2 * R) ^ 3)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hLbig' : (2 * R) ^ ((3 : ℕ) : ℝ) ≤ L x := by rw [Real.rpow_natCast]; exact hLbig
  have hL0 : 0 ≤ L x := by
    have : (0 : ℝ) ≤ (2 * R) ^ 3 := by positivity
    linarith
  have h2R1 : (1 : ℝ) ≤ 2 * R := by linarith
  have h2R3 : (1 : ℝ) ≤ (2 * R) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h2R1 3
    simpa using h
  have hL1 : 1 ≤ L x := by linarith
  set u : ℝ := L x ^ (1 / 3 : ℝ) / 2 with hu
  have h2R : 0 ≤ 2 * R := by linarith
  have hroot : 2 * R ≤ L x ^ (1 / 3 : ℝ) := by
    have h2 := Real.rpow_le_rpow (show (0 : ℝ) ≤ (2 * R) ^ ((3 : ℕ) : ℝ) by positivity) hLbig'
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have heq : ((2 * R) ^ ((3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = 2 * R := by
      rw [← Real.rpow_mul h2R, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    rwa [heq] at h2
  have hu_ge : R ≤ u := by have := hroot; rw [hu]; linarith
  have hu1 : 1 ≤ u := le_trans hR1 hu_ge
  have hu0 : 0 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  have h2u : 2 * u = L x ^ (1 / 3 : ℝ) := by rw [hu]; ring
  have hLcube : L x = (2 * u) ^ (3 : ℝ) := by
    rw [h2u, ← Real.rpow_mul hL0, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  have hstep1 : C * L x ^ P = C * 2 ^ (3 * P) * u ^ (3 * P) := by
    have h1 : ((2 * u) ^ (3 : ℝ)) ^ P = (2 * u) ^ (3 * P) :=
      (Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * u) 3 P).symm
    have h2 : (2 * u) ^ (3 * P) = 2 ^ (3 * P) * u ^ (3 * P) := Real.mul_rpow (by norm_num) hu0
    rw [hLcube, h1, h2]
    ring
  have huconst : C * 2 ^ (3 * P) * (m.factorial : ℝ) ≤ u := by
    have hle : C * 2 ^ (3 * P) * (m.factorial : ℝ) ≤ R := by rw [hR]; linarith
    linarith
  have hkey : C * 2 ^ (3 * P) * u ^ (3 * P) ≤ u ^ m / (m.factorial : ℝ) := by
    have h3P : 0 ≤ u ^ (3 * P) := Real.rpow_nonneg hu0 _
    have hA : u ^ (3 * P) * (C * 2 ^ (3 * P) * (m.factorial : ℝ)) ≤ u ^ (3 * P) * u :=
      mul_le_mul_of_nonneg_left huconst h3P
    have hpu : u ^ (3 * P) * u = u ^ (3 * P + 1) := by
      calc u ^ (3 * P) * u = u ^ (3 * P) * u ^ (1 : ℝ) := by rw [Real.rpow_one u]
        _ = u ^ (3 * P + 1) := (Real.rpow_add hupos (3 * P) 1).symm
    have hB : u ^ (3 * P) * u ≤ u ^ (m : ℝ) := by
      rw [hpu]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hm3P1
    have hC1 : u ^ (3 * P) * u ≤ u ^ (m : ℝ) := hB
    have hrm : u ^ (m : ℝ) = u ^ m := Real.rpow_natCast u m
    have hfin : C * 2 ^ (3 * P) * u ^ (3 * P) = u ^ (3 * P) * (C * 2 ^ (3 * P) * (m.factorial : ℝ))
        / (m.factorial : ℝ) := by
      field_simp
    rw [hfin]
    calc u ^ (3 * P) * (C * 2 ^ (3 * P) * (m.factorial : ℝ)) / (m.factorial : ℝ)
        ≤ u ^ (3 * P) * u / (m.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right hA hmfact.le
      _ ≤ u ^ (m : ℝ) / (m.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right hC1 hmfact.le
      _ = u ^ m / (m.factorial : ℝ) := by rw [hrm]
  calc C * L x ^ P = C * 2 ^ (3 * P) * u ^ (3 * P) := hstep1
    _ ≤ u ^ m / (m.factorial : ℝ) := hkey
    _ ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu0 m
    _ = T0 x ^ (1 / 2 : ℝ) := (T0_rpow_half_k7q2 x).symm

/-- Proved helper: `T0^(1/2) = exp(L^(1/3)/2)` is eventually below `x^(ε/4)`. -/
private theorem eventually_T0_half_le_rpow_k7q2 (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → T0 x ^ (1 / 2 : ℝ) ≤ x ^ (ε / 4) := by
  refine ⟨Real.exp ((2 / ε) ^ (3 / 2 : ℝ)) + 1, ?_⟩
  intro x hx
  have hXpos : 0 < Real.exp ((2 / ε) ^ (3 / 2 : ℝ)) + 1 := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le hXpos hx
  have hpos2ε : 0 < 2 / ε := by positivity
  have h1e : Real.exp ((2 / ε) ^ (3 / 2 : ℝ)) ≤ x := by linarith
  have hLge : (2 / ε) ^ (3 / 2 : ℝ) ≤ L x := by
    rw [L, ← Real.log_exp ((2 / ε) ^ (3 / 2 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) h1e
  have hL0 : 0 ≤ L x := le_trans (Real.rpow_nonneg hpos2ε.le _) hLge
  rw [T0_rpow_half_k7q2, Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  set v : ℝ := L x ^ (1 / 3 : ℝ) with hv
  have hvpos : 0 < v := by
    have h2 : (0 : ℝ) < L x := lt_of_lt_of_le (Real.rpow_pos_of_pos hpos2ε _) hLge
    rw [hv]
    exact Real.rpow_pos_of_pos h2 _
  have hv2ε : (2 / ε) ^ (1 / 2 : ℝ) ≤ v := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos2ε.le _) hLge (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have heq : ((2 / ε) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) = (2 / ε) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hpos2ε.le, show (3 / 2 : ℝ) * (1 / 3) = 1 / 2 by norm_num]
    rw [heq] at h2
    rw [hv]
    exact h2
  have hsq : (2 / ε) ^ (1 / 2 : ℝ) * (2 / ε) ^ (1 / 2 : ℝ) = 2 / ε := by
    rw [← Real.rpow_add hpos2ε, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hkey : 2 ≤ ε * (v * v) := by
    have h := mul_le_mul hv2ε hv2ε (Real.rpow_nonneg hpos2ε.le _) (le_trans (Real.rpow_nonneg hpos2ε.le _) hv2ε)
    rw [hsq] at h
    have h2 : ε * (2 / ε) ≤ ε * (v * v) := mul_le_mul_of_nonneg_left h hε.le
    have h3 : ε * (2 / ε) = 2 := by field_simp
    linarith [h3 ▸ h2]
  have hv3 : v ^ 3 = L x := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have hgoal : v / 2 ≤ ε / 4 * v ^ 3 := by nlinarith [hkey, hvpos]
  calc v / 2 ≤ ε / 4 * v ^ 3 := hgoal
    _ = ε / 4 * L x := by rw [hv3]
    _ = Real.log x * (ε / 4) := by rw [L]; ring

/-- LEAF: page 24, the exponent count of the case L > qT. MEDIUM.
With MN = x/L, T0 <= T <= T1 = x^(0.45 - 2 eps/3), q <= L^A0, qT < L, M N >= T0 eventually and
(3.38) or (3.39): each of (qT)^2, qT M, qT N is at most L^c x^(1 - eps/2), MN < x/T0, and the
polar terms are at most x^(1/2) times L^c / T0^(1/2); T0 = exp(L^(1/3)) beats every power of L.
Non-vacuity: Ml = Nl = x^(0.4), Ll = x^(0.2), q = 1, T = x^(0.1) satisfy every hypothesis. -/
theorem leaf_large_exponent_k7q2 :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c2 : ℝ) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    (∀ x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) ∨
      max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    (∃ X1 : ℝ, ∀ x, X1 ≤ x → T0 x ≤ Ml x * Nl x) →
    ∀ B B' A : ℝ, 0 < A → ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      1 ≤ c2 * Ml x → 1 ≤ c2 * Nl x →
      (L x ^ B + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
        (L x ^ B' * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
        C * x ^ (1 / 2 : ℝ) / L x ^ A := by
  intro ε hε hε100 A0 c2 Ml Nl Ll 𝒮 hc2 hprod hstd hlarge hor hMN B B' A hA
  obtain ⟨X1, hX1⟩ := hMN
  set A1 : ℝ := max A0 0 with hA1def
  have hA1nn : 0 ≤ A1 := by rw [hA1def]; exact le_max_right _ _
  have hA0A1 : A0 ≤ A1 := by rw [hA1def]; exact le_max_left _ _
  set K : ℝ := |B| + |B'| + A1 + 1 with hKdef
  have hKnn : 0 ≤ K := by
    rw [hKdef]
    have h1 := abs_nonneg B
    have h2 := abs_nonneg B'
    linarith
  have hsumK : B + B' + A1 ≤ K := by
    have h1 : B ≤ |B| := le_abs_self B
    have h2 : B' ≤ |B'| := le_abs_self B'
    rw [hKdef]; linarith
  have hB'K : B' + A1 ≤ K := by
    have h1 : B' ≤ |B'| := le_abs_self B'
    have h2 : 0 ≤ |B| := abs_nonneg B
    rw [hKdef]; linarith
  set C1 : ℝ := 8 + 4 * Real.sqrt c2 with hC1def
  have hC1pos : 0 < C1 := by rw [hC1def]; positivity
  obtain ⟨Xg, hXg⟩ := eventually_const_mul_L_pow_le_T0_half_k7q2 (K + A) C1 hC1pos
  obtain ⟨Xe, hXe⟩ := eventually_T0_half_le_rpow_k7q2 ε hε
  refine ⟨1, max X1 (max 3 (max Xg (max Xe 1))), by norm_num, ?_⟩
  intro x hx c hc hm hn
  have hxX1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hxa : max 3 (max Xg (max Xe 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hxa
  have hxb : max Xg (max Xe 1) ≤ x := le_trans (le_max_right _ _) hxa
  have hxXg : Xg ≤ x := le_trans (le_max_left _ _) hxb
  have hxc : max Xe 1 ≤ x := le_trans (le_max_right _ _) hxb
  have hxXe : Xe ≤ x := le_trans (le_max_left _ _) hxc
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxc
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L x := by rw [L]; exact Real.log_pos (by linarith)
  have hLnn : 0 ≤ L x := hLpos.le
  have hL1 : 1 ≤ L x := by
    rw [L, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  obtain ⟨hstdx, hQle0, hTge0, hTle0⟩ := hstd x c hc
  obtain ⟨-, hq1n, -, hTn, -⟩ := hstdx
  have hq1 : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1n
  have hTpos : 0 < c.T := by linarith
  have hTle : c.T ≤ x ^ (0.45 - 2 * ε / 3) := by
    have h := hTle0
    rw [T1] at h
    exact h
  have hQpos : 0 < (c.q : ℝ) := by linarith
  have hMpos : 0 < Ml x :=
    pos_of_mul_pos_right (by linarith : (0 : ℝ) < c2 * Ml x) hc2.le
  have hNpos : 0 < Nl x :=
    pos_of_mul_pos_right (by linarith : (0 : ℝ) < c2 * Nl x) hc2.le
  have hMNpos : 0 < Ml x * Nl x := mul_pos hMpos hNpos
  obtain hxMN : Ml x * Nl x * Ll x = x := hprod x
  have hLgpos : 0 < Ll x := by
    by_contra h
    push_neg at h
    have hle : Ml x * Nl x * Ll x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMNpos.le h
    linarith
  have hT0pos : 0 < T0 x := Real.exp_pos _
  have hT0ge1 : 1 ≤ T0 x := Real.one_le_exp (Real.rpow_nonneg hLnn _)
  have hTleLg : c.T ≤ Ll x := by
    have h1 : c.T ≤ (c.q : ℝ) * c.T := by nlinarith
    linarith [hlarge x c hc]
  have hT0Lg : T0 x ≤ Ll x := le_trans hTge0 hTleLg
  have hMNle : Ml x * Nl x ≤ x / T0 x := by
    have h1 : Ml x * Nl x = x / Ll x := by
      rw [eq_div_iff (ne_of_gt hLgpos)]
      exact hxMN
    rw [h1]
    exact div_le_div_of_nonneg_left hx0.le hT0pos hT0Lg
  have hLgle : Ll x ≤ x / T0 x := by
    have h1 : Ll x = x / (Ml x * Nl x) := by
      rw [eq_div_iff (ne_of_gt hMNpos), mul_comm]
      exact hxMN
    rw [h1]
    exact div_le_div_of_nonneg_left hx0.le hT0pos (hX1 x hxX1)
  have hMle : Ml x ≤ x ^ (0.55 + ε / 8) := by
    rcases hor x with hcase | hcase
    · have h1 : Ml x * x ^ (0.225 : ℝ) ≤ x ^ (0.775 + ε / 8) := by
        have h2 : Ml x * x ^ (0.225 : ℝ) ≤
            max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
            (le_trans hMpos.le (le_max_left _ _))
        linarith
      have h3 : Ml x ≤ x ^ (0.775 + ε / 8) / x ^ (0.225 : ℝ) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr h1
      have h4 : x ^ (0.775 + ε / 8) / x ^ (0.225 : ℝ) = x ^ (0.775 + ε / 8 - 0.225) := by
        rw [← Real.rpow_sub hx0]
      have h5 : x ^ (0.775 + ε / 8 - 0.225) ≤ x ^ (0.55 + ε / 8) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    · have h1 : Ml x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_left _ _) hcase
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hNle : Nl x ≤ x ^ (0.55 + ε / 8) := by
    rcases hor x with hcase | hcase
    · have h1 : Nl x * x ^ (0.45 : ℝ) ≤ x ^ (0.775 + ε / 8) := by
        have h3 : Nl x * x ^ (0.45 : ℝ) ≤
            max (Nl x) (x ^ (0.225 : ℝ)) * max (Ml x) (x ^ (0.45 : ℝ)) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
            (le_trans hNpos.le (le_max_left _ _))
        rw [mul_comm (max (Nl x) (x ^ (0.225 : ℝ)))] at h3
        linarith
      have h3 : Nl x ≤ x ^ (0.775 + ε / 8) / x ^ (0.45 : ℝ) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr h1
      have h4 : x ^ (0.775 + ε / 8) / x ^ (0.45 : ℝ) = x ^ (0.775 + ε / 8 - 0.45) := by
        rw [← Real.rpow_sub hx0]
      have h5 : x ^ (0.775 + ε / 8 - 0.45) ≤ x ^ (0.55 + ε / 8) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    · have h1 : Nl x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_right _ _) hcase
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hQle : (c.q : ℝ) ≤ L x ^ A1 :=
    le_trans hQle0 (Real.rpow_le_rpow_of_exponent_le hL1 hA0A1)
  have hQTle : (c.q : ℝ) * c.T ≤ L x ^ A1 * x ^ (0.45 - 2 * ε / 3) := by
    have h1 : (c.q : ℝ) * c.T ≤ L x ^ A0 * x ^ (0.45 - 2 * ε / 3) :=
      mul_le_mul hQle0 hTle hTpos.le (Real.rpow_pos_of_pos hLpos A0).le
    have h2 : L x ^ A0 * x ^ (0.45 - 2 * ε / 3) ≤ L x ^ A1 * x ^ (0.45 - 2 * ε / 3) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 hA0A1)
        (Real.rpow_nonneg hx0.le _)
    linarith
  have hQTMle : (c.q : ℝ) * c.T * Ml x ≤ L x ^ A1 * x ^ (1 - ε / 2) := by
    have h1 : (c.q : ℝ) * c.T * Ml x ≤
        (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8) :=
      mul_le_mul hQTle hMle hMpos.le (by positivity)
    have h2 : (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8)
        = L x ^ A1 * x ^ (1 - 13 * ε / 24) := by
      rw [mul_assoc, ← Real.rpow_add hx0,
        show 0.45 - 2 * ε / 3 + (0.55 + ε / 8) = 1 - 13 * ε / 24 by ring]
    have h3 : L x ^ A1 * x ^ (1 - 13 * ε / 24) ≤ L x ^ A1 * x ^ (1 - ε / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.rpow_nonneg hLnn A1)
    linarith
  have hQTNle : (c.q : ℝ) * c.T * Nl x ≤ L x ^ A1 * x ^ (1 - ε / 2) := by
    have h1 : (c.q : ℝ) * c.T * Nl x ≤
        (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8) :=
      mul_le_mul hQTle hNle hNpos.le (by positivity)
    have h2 : (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8)
        = L x ^ A1 * x ^ (1 - 13 * ε / 24) := by
      rw [mul_assoc, ← Real.rpow_add hx0,
        show 0.45 - 2 * ε / 3 + (0.55 + ε / 8) = 1 - 13 * ε / 24 by ring]
    have h3 : L x ^ A1 * x ^ (1 - 13 * ε / 24) ≤ L x ^ A1 * x ^ (1 - ε / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.rpow_nonneg hLnn A1)
    linarith
  set BB : ℝ := L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) with hBB
  have hT0hpos : 0 < T0 x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0pos _
  have hBB0 : 0 ≤ BB := by rw [hBB]; positivity
  have hAAsq : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)
      = (c.q : ℝ) * c.T := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (c.q : ℝ) * c.T),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hxsplit0 : x ^ (0.45 - 2 * ε / 3) ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by
    have h3 : T0 x ^ (1 / 2 : ℝ) ≤ x ^ (ε / 4) := hXe x hxXe
    have h4 : x ^ (0.45 - 2 * ε / 3) * T0 x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h5 : x ^ (0.45 - 2 * ε / 3) * T0 x ^ (1 / 2 : ℝ) ≤
          x ^ (0.45 - 2 * ε / 3) * x ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx0.le _)
      have h6 : x ^ (0.45 - 2 * ε / 3) * x ^ (ε / 4) = x ^ (0.45 - 2 * ε / 3 + ε / 4) :=
        (Real.rpow_add hx0 _ _).symm
      have h7 : x ^ (0.45 - 2 * ε / 3 + ε / 4) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    exact (le_div_iff₀ hT0hpos).mpr h4
  have hAC : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) ≤ BB := by
    rw [hAAsq, hBB]
    calc (c.q : ℝ) * c.T ≤ L x ^ A1 * x ^ (0.45 - 2 * ε / 3) := hQTle
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hxsplit0 (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hhalf_le : x ^ (1 / 2 - ε / 4) ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by
    have h3 : T0 x ^ (1 / 2 : ℝ) ≤ x ^ (ε / 4) := hXe x hxXe
    have h4 : x ^ (1 / 2 - ε / 4) * T0 x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h5 : x ^ (1 / 2 - ε / 4) * T0 x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 - ε / 4) * x ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx0.le _)
      have h6 : x ^ (1 / 2 - ε / 4) * x ^ (ε / 4) = x ^ (1 / 2 - ε / 4 + ε / 4) :=
        (Real.rpow_add hx0 _ _).symm
      have h7 : x ^ (1 / 2 - ε / 4 + ε / 4) = x ^ (1 / 2 : ℝ) := by
        rw [show (1 : ℝ) / 2 - ε / 4 + ε / 4 = 1 / 2 by ring]
      linarith
    exact (le_div_iff₀ hT0hpos).mpr h4
  have hQTMh : ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ) ≤ BB := by
    rw [hBB]
    have h2 : ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ) ≤
        (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hQTMle (by norm_num)
    have h3 : (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ)
        = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hLnn A1) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hLnn, ← Real.rpow_mul hx0.le,
        show A1 * (1 / 2) = A1 / 2 by ring,
        show (1 - ε / 2) * (1 / 2) = 1 / 2 - ε / 4 by ring]
    calc ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ)
        ≤ (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) := h2
      _ = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := h3
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hhalf_le
            (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hQTNh : ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ) ≤ BB := by
    rw [hBB]
    have h2 : ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ) ≤
        (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hQTNle (by norm_num)
    have h3 : (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ)
        = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hLnn A1) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hLnn, ← Real.rpow_mul hx0.le,
        show A1 * (1 / 2) = A1 / 2 by ring,
        show (1 - ε / 2) * (1 / 2) = 1 / 2 - ε / 4 by ring]
    calc ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ)
        ≤ (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) := h2
      _ = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := h3
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hhalf_le
            (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hAD : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) ≤ BB := by
    have h1 : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)
        = ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hNpos.le]
    rw [h1]; exact hQTNh
  have hBC : (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) ≤ BB := by
    have h1 : (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)
        = ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ) := by
      rw [mul_comm, Real.mul_rpow (by positivity) hMpos.le]
    rw [h1]; exact hQTMh
  have hBD : (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) ≤ BB := by
    have h1 : (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)
        = (Ml x * Nl x) ^ (1 / 2 : ℝ) := (Real.mul_rpow hMpos.le hNpos.le).symm
    rw [h1, hBB]
    have h2 : (Ml x * Nl x) ^ (1 / 2 : ℝ) ≤ (x / T0 x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hMNpos.le hMNle (by norm_num)
    have h3 : (x / T0 x) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) :=
      Real.div_rpow hx0.le hT0pos.le _
    calc (Ml x * Nl x) ^ (1 / 2 : ℝ) ≤ (x / T0 x) ^ (1 / 2 : ℝ) := h2
      _ = x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := h3
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
          have h4 : 1 ≤ L x ^ A1 := Real.one_le_rpow hL1 hA1nn
          calc x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)
              = 1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hQTdivhalf : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T ≤
      L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ) := by
    have hT1 : c.T ^ (1 / 2 : ℝ) / c.T = 1 / c.T ^ (1 / 2 : ℝ) := rpow_half_div_self_k7q2 hTpos
    have h1 : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T
        = (c.q : ℝ) ^ (1 / 2 : ℝ) / c.T ^ (1 / 2 : ℝ) := by
      have hmr : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)
          = (c.q : ℝ) ^ (1 / 2 : ℝ) * c.T ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (c.q : ℝ)) hTpos.le
      rw [hmr]
      calc (c.q : ℝ) ^ (1 / 2 : ℝ) * c.T ^ (1 / 2 : ℝ) / c.T
          = (c.q : ℝ) ^ (1 / 2 : ℝ) * (c.T ^ (1 / 2 : ℝ) / c.T) := by ring
        _ = (c.q : ℝ) ^ (1 / 2 : ℝ) * (1 / c.T ^ (1 / 2 : ℝ)) := by rw [hT1]
        _ = (c.q : ℝ) ^ (1 / 2 : ℝ) / c.T ^ (1 / 2 : ℝ) := by ring
    have h2 : (c.q : ℝ) ^ (1 / 2 : ℝ) ≤ L x ^ (A1 / 2) := by
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (c.q : ℝ)) hQle (show (0:ℝ) ≤ 1/2 by norm_num)
      rwa [← Real.rpow_mul hLnn, show A1 * (1 / 2) = A1 / 2 by ring] at h
    have h3 : 1 / c.T ^ (1 / 2 : ℝ) ≤ 1 / T0 x ^ (1 / 2 : ℝ) := by
      apply one_div_le_one_div_of_le hT0hpos
      exact Real.rpow_le_rpow hT0pos.le hTge0 (by norm_num)
    rw [h1]
    calc (c.q : ℝ) ^ (1 / 2 : ℝ) / c.T ^ (1 / 2 : ℝ)
        = (c.q : ℝ) ^ (1 / 2 : ℝ) * (1 / c.T ^ (1 / 2 : ℝ)) := by ring
      _ ≤ L x ^ (A1 / 2) * (1 / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul h2 h3 (by positivity) (Real.rpow_nonneg hLnn (A1 / 2))
      _ = L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hLM : (Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ) ≤
      x ^ (1 / 2 : ℝ) / (Nl x) ^ (1 / 2 : ℝ) := by
    have h1 : (Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ) = (Ll x * Ml x) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow hLgpos.le hMpos.le).symm
    have h2 : Ll x * Ml x = x / Nl x := by
      rw [eq_div_iff (ne_of_gt hNpos)]
      linarith [hxMN]
    rw [h1, h2, Real.div_rpow hx0.le hNpos.le]
  have hLN : (Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) ≤
      x ^ (1 / 2 : ℝ) / (Ml x) ^ (1 / 2 : ℝ) := by
    have h1 : (Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) = (Ll x * Nl x) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow hLgpos.le hNpos.le).symm
    have h2 : Ll x * Nl x = x / Ml x := by
      rw [eq_div_iff (ne_of_gt hMpos)]
      linarith [hxMN]
    rw [h1, h2, Real.div_rpow hx0.le hMpos.le]
  have hNrecip : 1 / (Nl x) ^ (1 / 2 : ℝ) ≤ Real.sqrt c2 := by
    have h1 : 1 / Nl x ≤ c2 := by rw [div_le_iff₀ hNpos]; linarith
    have h2 : (1 / Nl x) ^ (1 / 2 : ℝ) ≤ c2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (1 / Nl x) ^ (1 / 2 : ℝ) = 1 / (Nl x) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (by norm_num) hNpos.le]; norm_num
    have h4 : c2 ^ (1 / 2 : ℝ) = Real.sqrt c2 := (Real.sqrt_eq_rpow c2).symm
    linarith
  have hMrecip : 1 / (Ml x) ^ (1 / 2 : ℝ) ≤ Real.sqrt c2 := by
    have h1 : 1 / Ml x ≤ c2 := by rw [div_le_iff₀ hMpos]; linarith
    have h2 : (1 / Ml x) ^ (1 / 2 : ℝ) ≤ c2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (1 / Ml x) ^ (1 / 2 : ℝ) = 1 / (Ml x) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (by norm_num) hMpos.le]; norm_num
    have h4 : c2 ^ (1 / 2 : ℝ) = Real.sqrt c2 := (Real.sqrt_eq_rpow c2).symm
    linarith
  have hIIa : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) ≤ BB := by
    have h1 : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ))
        = (c.q : ℝ) * (Ll x) ^ (1 / 2 : ℝ) := by
      rw [hAAsq]
      field_simp
    rw [h1, hBB]
    have h2 : (Ll x) ^ (1 / 2 : ℝ) ≤ (x / T0 x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hLgpos.le hLgle (by norm_num)
    have h3 : (x / T0 x) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) :=
      Real.div_rpow hx0.le hT0pos.le _
    calc (c.q : ℝ) * (Ll x) ^ (1 / 2 : ℝ)
        ≤ L x ^ A1 * (x / T0 x) ^ (1 / 2 : ℝ) :=
          mul_le_mul hQle h2 (by positivity) (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by rw [h3]
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hIIb : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) ≤ Real.sqrt c2 * BB := by
    have heq : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        ((Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ))
        = ((Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T) := by ring
    rw [heq]
    have hAB : 0 ≤ x ^ (1 / 2 : ℝ) / (Nl x) ^ (1 / 2 : ℝ) := by positivity
    calc ((Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T)
        ≤ (x ^ (1 / 2 : ℝ) / (Nl x) ^ (1 / 2 : ℝ)) *
          (L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul hLM hQTdivhalf (by positivity) hAB
      _ = (1 / (Nl x) ^ (1 / 2 : ℝ)) *
          (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt c2 * (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hNrecip (by positivity)
      _ ≤ Real.sqrt c2 * BB := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg c2)
          rw [hBB]
          have hA1h : L x ^ (A1 / 2) ≤ L x ^ A1 :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          calc x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)
              = L x ^ (A1 / 2) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hA1h (by positivity)
            _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hIIc : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((Nl x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) ≤ Real.sqrt c2 * BB := by
    have heq : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        ((Nl x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ))
        = ((Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T) := by ring
    rw [heq]
    have hAB : 0 ≤ x ^ (1 / 2 : ℝ) / (Ml x) ^ (1 / 2 : ℝ) := by positivity
    calc ((Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T)
        ≤ (x ^ (1 / 2 : ℝ) / (Ml x) ^ (1 / 2 : ℝ)) *
          (L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul hLN hQTdivhalf (by positivity) hAB
      _ = (1 / (Ml x) ^ (1 / 2 : ℝ)) *
          (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt c2 * (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hMrecip (by positivity)
      _ ≤ Real.sqrt c2 * BB := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg c2)
          rw [hBB]
          have hA1h : L x ^ (A1 / 2) ≤ L x ^ A1 :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          calc x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)
              = L x ^ (A1 / 2) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hA1h (by positivity)
            _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hT0halfle : T0 x ^ (1 / 2 : ℝ) ≤ T0 x := by
    have h := Real.rpow_le_rpow_of_exponent_le hT0ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hIId : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) ≤ BB := by
    have h1 : ((Ll x) ^ (1 / 2 : ℝ) / c.T) * ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ))
        = ((Ll x) ^ (1 / 2 : ℝ) * ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ))) / c.T := by ring
    have h2 : (Ll x) ^ (1 / 2 : ℝ) * ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ))
        = x ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hMpos.le hNpos.le,
        ← Real.mul_rpow hLgpos.le (mul_nonneg hMpos.le hNpos.le),
        show Ll x * (Ml x * Nl x) = x from by rw [mul_comm]; exact hxMN]
    rw [h1, h2]
    calc x ^ (1 / 2 : ℝ) / c.T ≤ x ^ (1 / 2 : ℝ) / T0 x :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) hT0pos hTge0
      _ ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) hT0hpos hT0halfle
      _ ≤ BB := by
          rw [hBB]
          have h4 : 1 ≤ L x ^ A1 := Real.one_le_rpow hL1 hA1nn
          calc x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)
              = 1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hPexp : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤
      ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
      ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) +
      (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
      (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) := by
    have h1 : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) ≤
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Ml x) ^ (1 / 2 : ℝ) :=
      rpow_half_add_le_k7q2 (by positivity) hMpos.le
    have h2 : (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ) :=
      rpow_half_add_le_k7q2 (by positivity) hNpos.le
    have hpos2 : 0 ≤ ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ) := by positivity
    have h3 : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤
        (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hexp : (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ)) =
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) := by ring
    rw [hexp] at h3
    exact h3
  have hP4 : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤ 4 * BB := by
    linarith [hPexp, hAC, hAD, hBC, hBD]
  have hII : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)) ≤
      (2 + 2 * Real.sqrt c2) * BB := by
    have hmul := mul_le_mul_of_nonneg_left hPexp
      (by positivity : (0 : ℝ) ≤ (Ll x) ^ (1 / 2 : ℝ) / c.T)
    have hexp2 : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) =
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) +
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) +
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((Nl x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) +
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) := by ring
    rw [hexp2] at hmul
    linarith [hmul, hIIa, hIId, hIIc, hIIb]
  have eBB1 : L x ^ (B + B') * BB = L x ^ (B + B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
    have hp : L x ^ (B + B' + A1) = L x ^ (B + B') * L x ^ A1 := by
      rw [Real.rpow_add hLpos]
    rw [hBB, hp]
    ring
  have eBB2 : L x ^ B' * BB = L x ^ (B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
    have hp : L x ^ (B' + A1) = L x ^ B' * L x ^ A1 := Real.rpow_add hLpos B' A1
    rw [hBB, hp]
    ring
  have e1 : L x ^ B * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
      4 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
    have hcomb : L x ^ B * (L x ^ B' *
        ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        = L x ^ (B + B') *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)) := by
      rw [Real.rpow_add hLpos]; ring
    rw [hcomb]
    calc L x ^ (B + B') * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))
        ≤ L x ^ (B + B') * (4 * BB) := mul_le_mul_of_nonneg_left hP4 (Real.rpow_nonneg hLnn _)
      _ = 4 * (L x ^ (B + B') * BB) := by ring
      _ = 4 * (L x ^ (B + B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by rw [eBB1]
      _ ≤ 4 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 hsumK) (by positivity)
  have e2 : 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
      (4 + 4 * Real.sqrt c2) * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
    have hcomm : 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
        ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        = 2 * L x ^ B' * (((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by ring
    rw [hcomm]
    calc 2 * L x ^ B' * (((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        ≤ 2 * L x ^ B' * ((2 + 2 * Real.sqrt c2) * BB) :=
          mul_le_mul_of_nonneg_left hII (by positivity)
      _ = (4 + 4 * Real.sqrt c2) * (L x ^ B' * BB) := by ring
      _ = (4 + 4 * Real.sqrt c2) * (L x ^ (B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
          rw [eBB2]
      _ ≤ (4 + 4 * Real.sqrt c2) * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 hB'K) (by positivity)
  have hEfin : (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
      C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
    have hsplit : (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
        ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        = L x ^ B * (L x ^ B' *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) +
          2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by ring
    rw [hsplit, hC1def]
    linarith [e1, e2]
  have hfin : C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) ≤ x ^ (1 / 2 : ℝ) / L x ^ A := by
    have hg := hXg x hxXg
    have hTA : C1 * L x ^ (K + A) = C1 * L x ^ K * L x ^ A := by
      rw [Real.rpow_add hLpos]
      ring
    have hsplit : C1 * L x ^ K = C1 * L x ^ (K + A) / L x ^ A := by
      rw [hTA]
      field_simp
    have hLA : 0 < L x ^ A := Real.rpow_pos_of_pos hLpos A
    have h1 : C1 * L x ^ (K + A) / L x ^ A ≤ T0 x ^ (1 / 2 : ℝ) / L x ^ A :=
      div_le_div_of_nonneg_right hg hLA.le
    have h2 : 0 ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by positivity
    have h3 : (C1 * L x ^ K) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) ≤
        (T0 x ^ (1 / 2 : ℝ) / L x ^ A) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right h1 h2
    have h4 : T0 x ^ (1 / 2 : ℝ) / L x ^ A * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))
        = x ^ (1 / 2 : ℝ) / L x ^ A := by
      field_simp
    calc C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)))
        = (C1 * L x ^ K) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (T0 x ^ (1 / 2 : ℝ) / L x ^ A) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := h3
      _ = x ^ (1 / 2 : ℝ) / L x ^ A := h4
  have hid : (L x ^ B + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
      = (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by ring
  rw [hid]
  calc (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
      ≤ C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := hEfin
    _ ≤ x ^ (1 / 2 : ℝ) / L x ^ A := hfin
    _ = 1 * x ^ (1 / 2 : ℝ) / L x ^ A := by ring
/-- LEAF, OPEN. p. 24, Case L > qT, re-cut by U-1609: takes the pointwise input `LongSup`, (3.38) or
(3.39), and `T₀ ≤ MN`. The old form had none of the three and is `lemma10_large_L_false`. -/
theorem lemma10_large_L :
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    (∀ x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) ∨
      max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    (∃ X1 : ℝ, ∀ x, X1 ≤ x → T0 x ≤ Ml x * Nl x) →
    LongSup c1 c2 Ll 𝒮 →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hcase hlarge hor hMN hsup A hA
  have hstd : ∀ x, ∀ c ∈ 𝒮 x, c.Std x := fun x c hc => (hcase x c hc).1
  have hLl : ∀ x, ∀ c ∈ 𝒮 x, 0 ≤ Ll x := by
    intro x c hc
    have h := hlarge x c hc
    obtain ⟨-, hq, -, hT, -⟩ := hstd x c hc
    have hq' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq
    nlinarith
  have hheight : ∀ x, ∀ c ∈ 𝒮 x, ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| :=
    fun x c hc e he h1 => ((hcase x c hc).2.2.2.2 e he h1).1
  obtain ⟨B1, K1, X1, hK1, hpb⟩ :=
    Reflection425.longSup_product_bound c1 c2 M N Ll 𝒮 hsup hstd hLl hheight
  obtain ⟨B2, K2, X2, hK2, hms⟩ :=
    leaf_large_mean_square_k7q2 B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hstd hlarge
  obtain ⟨C, X3, hC, hexp⟩ := leaf_large_exponent_k7q2 ε hε hε0 A0 c2 Ml Nl Ll 𝒮 (by linarith)
    hprod (fun x c hc => ⟨(hcase x c hc).1, (hcase x c hc).2.1, (hcase x c hc).2.2.1,
      (hcase x c hc).2.2.2.1⟩) hlarge hor hMN B1 B2 A hA
  refine ⟨K1 * K2 * C, max (max X1 X2) (max X3 1), ?_⟩
  intro x hx c hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxone : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hLx : 0 ≤ L x := Real.log_nonneg hxone
  have hrhs : 0 ≤ K1 * K2 * C * x ^ (1 / 2 : ℝ) / L x ^ A :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK1 hK2) hC)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hLx _)
  show norm1prod [M x, N x, longDP c1 c2 (Ll x)] c ≤ K1 * K2 * C * x ^ (1 / 2 : ℝ) / L x ^ A
  by_cases hdeg : c2 * Ml x < 1 ∨ c2 * Nl x < 1
  · rw [leaf_large_degenerate_k7q2 B c1 c2 M N Ml Nl hfam x c _ hdeg]
    exact hrhs
  · rw [not_or, not_lt, not_lt] at hdeg
    obtain ⟨hm, hn⟩ := hdeg
    have h1 := hpb x hx1 c hc
    have h2 := hms x hx2 c hc hm hn
    have h3 := hexp x hx3 c hc hm hn
    have hT : 0 < c.T := by
      have := (hstd x c hc).2.2.2.1
      linarith
    have hS : 0 ≤ L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T := by
      have := Real.rpow_nonneg hLx B1
      have := Real.rpow_nonneg (hLl x c hc) (1 / 2 : ℝ)
      positivity
    calc norm1prod [M x, N x, longDP c1 c2 (Ll x)] c
        ≤ K1 * (L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) * pnorm (M x) c 2 *
            pnorm (N x) c 2 := h1
      _ = K1 * ((L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
            (pnorm (M x) c 2 * pnorm (N x) c 2)) := by ring
      _ ≤ K1 * ((L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
            (K2 * (L x ^ B2 * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) *
              (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hS) hK1
      _ = K1 * K2 * ((L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
            (L x ^ B2 * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) *
              (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))) := by ring
      _ ≤ K1 * K2 * (C * x ^ (1 / 2 : ℝ) / L x ^ A) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hK1 hK2)
      _ = K1 * K2 * C * x ^ (1 / 2 : ℝ) / L x ^ A := by ring



/-- Page 24, the polynomial N^2: coefficient b(n) = sum over a(m) a(m') with m m' = n, support the
products of two support points. -/
noncomputable def DP.sqP2_t12950 (P : DP) : DP where
  coef := fun n => ∑ p ∈ (P.supp ×ˢ P.supp).filter (fun p => p.1 * p.2 = n), P.coef p.1 * P.coef p.2
  supp := (P.supp ×ˢ P.supp).image (fun p => p.1 * p.2)

/-- LEAF: page 24, N(s, chi)^2 is the polynomial N^2, the value of `DP.sqP2_t12950` is the square. EASY.
PROVED. -/
theorem sqP2_eval_t12950 (P : DP) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    P.sqP2_t12950.eval χ s = P.eval χ s ^ 2 := by
  classical
  unfold DP.eval DP.sqP2_t12950
  simp only
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
    (t := (P.supp ×ˢ P.supp).image (fun p => p.1 * p.2))
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨-, he⟩ := Finset.mem_filter.mp hp
  subst he
  push_cast
  rw [map_mul, Complex.natCast_mul_natCast_cpow]
  ring

/-- LEAF: page 24, N^2 has length N^2: support in (c1^2 N^2, c2^2 N^2). EASY. PROVED. -/
theorem sqP2_hasLen_t12950 (P : DP) (F c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hlen : P.HasLen F c1 c2) :
    P.sqP2_t12950.HasLen (F ^ 2) (c1 ^ 2) (c2 ^ 2) := by
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨a1, b1⟩ := hlen _ hp1
  obtain ⟨a2, b2⟩ := hlen _ hp2
  have h0 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have hF : 0 < F := by
    by_contra hF
    push_neg at hF
    have : c2 * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc2.le hF
    linarith
  have hcF : 0 ≤ c1 * F := (mul_pos hc1 hF).le
  push_cast
  constructor
  · have := mul_lt_mul'' a1 a2 hcF hcF
    nlinarith
  · have := mul_lt_mul'' b1 b2 h0 h0'
    nlinarith

/-- LEAF: page 24, the coefficients of N^2 satisfy (3.1) with B'' = 1 + 2 max(B, 0):
|b(n)| <= tau(n) max_{d | n} tau(d)^(2B). EASY. PROVED. -/
theorem sqP2_coef_t12950 (P : DP) (F c1 c2 B : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hlen : P.HasLen F c1 c2)
    (hcoef : P.Coef31 B) : P.sqP2_t12950.Coef31 (1 + 2 * max B 0) := by
  classical
  intro n hn
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hn
  set n := p0.1 * p0.2 with hndef
  have hpos : ∀ m ∈ P.supp, 0 < m := by
    intro m hm
    obtain ⟨a, b⟩ := hlen m hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hF : 0 < F := by
      by_contra hF
      push_neg at hF
      have : c2 * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc2.le hF
      linarith
    have : (0 : ℝ) < m := lt_of_le_of_lt (mul_pos hc1 hF).le a
    exact_mod_cast this
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hp0
  have hn0 : n ≠ 0 := Nat.mul_ne_zero (hpos _ hq1).ne' (hpos _ hq2).ne'
  have htau : tau n = (n.divisors.card : ℝ) := by
    simp [tau, ArithmeticFunction.sigma_zero_apply]
  have hτ1 : (1 : ℝ) ≤ n.divisors.card := by
    have : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
    exact_mod_cast this
  have hτ0 : (0 : ℝ) ≤ n.divisors.card := by linarith
  set β := max B 0
  -- each factor
  have hfac : ∀ m ∈ P.supp, m ∣ n → ‖P.coef m‖ ≤ (n.divisors.card : ℝ) ^ β := by
    intro m hm hdvd
    have hm0 := hpos m hm
    have htm : tau m = (m.divisors.card : ℝ) := by
      simp [tau, ArithmeticFunction.sigma_zero_apply]
    have hm1 : (1 : ℝ) ≤ m.divisors.card := by
      have : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0.ne'⟩
      exact_mod_cast this
    have hle : (m.divisors.card : ℝ) ≤ n.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hdvd)
    calc ‖P.coef m‖ ≤ tau m ^ B := hcoef m hm
      _ = (m.divisors.card : ℝ) ^ B := by rw [htm]
      _ ≤ (m.divisors.card : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hm1 (le_max_left _ _)
      _ ≤ (n.divisors.card : ℝ) ^ β :=
          Real.rpow_le_rpow (by linarith) hle (le_max_right _ _)
  set s := (P.supp ×ˢ P.supp).filter (fun p => p.1 * p.2 = n) with hs
  have hcard : (s.card : ℝ) ≤ n.divisors.card := by
    have : s.card ≤ n.divisors.card := by
      apply Finset.card_le_card_of_injOn (fun p => p.1)
      · intro p hp
        obtain ⟨-, he⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, hn0⟩
      · intro p hp p' hp' h
        obtain ⟨hpp, he⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpp', he'⟩ := Finset.mem_filter.mp hp'
        have h1 : p.1 = p'.1 := h
        have hp10 : 0 < p.1 := hpos _ (Finset.mem_product.mp hpp).1
        have h2 : p.2 = p'.2 := by
          have : p.1 * p.2 = p.1 * p'.2 := by rw [he, h1, he']
          exact Nat.eq_of_mul_eq_mul_left hp10 this
        exact Prod.ext h1 h2
    exact_mod_cast this
  have hβ0 : 0 ≤ (n.divisors.card : ℝ) ^ β := Real.rpow_nonneg hτ0 _
  show ‖∑ p ∈ s, P.coef p.1 * P.coef p.2‖ ≤ tau n ^ (1 + 2 * β)
  calc ‖∑ p ∈ s, P.coef p.1 * P.coef p.2‖ ≤ ∑ p ∈ s, ‖P.coef p.1 * P.coef p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ s, (n.divisors.card : ℝ) ^ β * (n.divisors.card : ℝ) ^ β := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpp, he⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpp
        rw [norm_mul]
        exact mul_le_mul (hfac _ h1 ⟨p.2, he.symm⟩) (hfac _ h2 ⟨p.1, by rw [← he]; ring⟩)
          (norm_nonneg _) hβ0
    _ = s.card * ((n.divisors.card : ℝ) ^ β * (n.divisors.card : ℝ) ^ β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ β * (n.divisors.card : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hβ0 hβ0)
    _ = tau n ^ (1 + 2 * β) := by
        rw [htau, Real.rpow_add (by linarith), Real.rpow_one, two_mul,
          Real.rpow_add (by linarith)]

/-- LEAF: page 24, ||N||_4 = ||N^2||_2^(1/2). EASY. PROVED. -/
theorem pnorm4_eq_sqP2_t12950 (P : DP) (c : Cfg) :
    pnorm P c 4 = pnorm P.sqP2_t12950 c 2 ^ (1 / 2 : ℝ) := by
  unfold pnorm
  have hS : ∀ e ∈ c.S, ‖P.sqP2_t12950.eval e.2 (half e.1)‖ ^ (2 : ℝ) =
      ‖P.eval e.2 (half e.1)‖ ^ (4 : ℝ) := by
    intro e he
    rw [sqP2_eval_t12950, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [Finset.sum_congr rfl hS, ← Real.rpow_mul
    (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num

#print axioms sqP2_eval_t12950
#print axioms sqP2_hasLen_t12950
#print axioms sqP2_coef_t12950
#print axioms pnorm4_eq_sqP2_t12950

/-- A sampled norm is nonnegative. Proved, used by the assembly below. -/
theorem split338_pnorm_nonneg_t12950 (P : DP) (c : Cfg) (p : ℝ) : 0 ≤ pnorm P c p :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- PROVED, formerly planned as a leaf: page 24, the Hoelder step
||MNL||_1 <= ||M||_2 ||N||_4 ||L||_4 on the finite set S, exponents 1/2 + 1/4 + 1/4 = 1,
by Cauchy Schwarz twice.
Non-vacuity: holds for every triple of Dirichlet polynomials and every configuration. -/
theorem leaf_338_holder_t12950 :
  ∀ (M N P : DP) (c : Cfg), norm1prod [M, N, P] c ≤ pnorm M c 2 * pnorm N c 4 * pnorm P c 4 := by
  intro M N P c
  set a : ℝ × DirichletCharacter ℂ c.q → ℝ := fun e => ‖M.eval e.2 (half e.1)‖ with ha
  set b : ℝ × DirichletCharacter ℂ c.q → ℝ := fun e => ‖N.eval e.2 (half e.1)‖ with hb
  set d : ℝ × DirichletCharacter ℂ c.q → ℝ := fun e => ‖P.eval e.2 (half e.1)‖ with hd
  have hnorm : norm1prod [M, N, P] c = ∑ e ∈ c.S, a e * (b e * d e) := by
    simp [norm1prod, ha, hb, hd]
  have hq4 : ∀ X : ℝ, 0 ≤ X → X ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt X) := by
    intro X hX
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hX]
    norm_num
  have hpM : pnorm M c 2 = Real.sqrt (∑ e ∈ c.S, a e ^ 2) := by
    simp only [pnorm, Real.sqrt_eq_rpow, ha]
    norm_num only [Real.rpow_ofNat]
  have hpN : pnorm N c 4 = Real.sqrt (Real.sqrt (∑ e ∈ c.S, b e ^ 4)) := by
    rw [← hq4 _ (sum_nonneg fun _ _ => by positivity)]
    simp only [pnorm, hb]
    norm_num only [Real.rpow_ofNat]
  have hpP : pnorm P c 4 = Real.sqrt (Real.sqrt (∑ e ∈ c.S, d e ^ 4)) := by
    rw [← hq4 _ (sum_nonneg fun _ _ => by positivity)]
    simp only [pnorm, hd]
    norm_num only [Real.rpow_ofNat]
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt c.S a (fun e => b e * d e)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt c.S (fun e => b e ^ 2) (fun e => d e ^ 2)
  have h2' : ∑ e ∈ c.S, (b e * d e) ^ 2 ≤
      Real.sqrt (∑ e ∈ c.S, b e ^ 4) * Real.sqrt (∑ e ∈ c.S, d e ^ 4) := by
    have hh : ∀ e, (b e * d e) ^ 2 = b e ^ 2 * d e ^ 2 := fun e => by ring
    have hh2 : ∀ e, (b e ^ 2) ^ 2 = b e ^ 4 := fun e => by ring
    have hh3 : ∀ e, (d e ^ 2) ^ 2 = d e ^ 4 := fun e => by ring
    simp only [hh, hh2, hh3] at h2 ⊢
    exact h2
  have h3 : Real.sqrt (∑ e ∈ c.S, (b e * d e) ^ 2) ≤
      Real.sqrt (Real.sqrt (∑ e ∈ c.S, b e ^ 4)) * Real.sqrt (Real.sqrt (∑ e ∈ c.S, d e ^ 4)) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt h2'
  rw [hnorm, hpM, hpN, hpP, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))

/-- LEAF: page 24, ||M||_2 << L^B' (qT + M)^(1/2), by Lemma 1, (3.3), with (3.1) giving
G(M) << L^B''. HARD, it rests on the cited Lemma 1 and a divisor sum bound. Under (3.38)
M <= x^(0.55 + eps/8), so log M << L. If M <= 0 the support is empty and the norm is 0.
Non-vacuity: M of length x^(0.5), N of length x^(0.2), q = 1, T = x^(0.1). -/
theorem leaf_338_mean_M_t12950 :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (M x) c 2 ≤ K * (L x ^ B' * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) := by
  -- PROVED in burst-20261122 from `meanSquare_of_lemma1_P2_t12950`, CONDITIONAL ON the cited `lemma1`.
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase h338
  obtain ⟨E, K, X0, hK, hb⟩ := meanSquare_of_lemma1_P2_t12950 lemma1 B c1 c2 1 hc1 hc2 le_rfl
  refine ⟨E, K, max X0 1, hK, ?_⟩
  intro x hx c hc
  have hX0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨-, hget⟩ := hfam x
  have hM := hget 0 (by simp) (by simp)
  have hMx : Ml x ≤ 1 * x := by
    have h := h338 x c hc
    have ha : Ml x ≤ max (Ml x) (x ^ (0.45 : ℝ)) := le_max_left _ _
    have hb1 : 1 ≤ max (Nl x) (x ^ (0.225 : ℝ)) :=
      (Real.one_le_rpow hx1 (by norm_num)).trans (le_max_right _ _)
    have hpos : 0 ≤ max (Ml x) (x ^ (0.45 : ℝ)) :=
      (Real.rpow_nonneg (by linarith) _).trans (le_max_right _ _)
    have hprod : max (Ml x) (x ^ (0.45 : ℝ)) ≤
        max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) :=
      le_mul_of_one_le_right hpos hb1
    have he : (0.775 : ℝ) + ε / 8 ≤ 1 := by
      have : (0.775 : ℝ) = 775 / 1000 := by norm_num
      rw [this]
      linarith
    have hx775 : x ^ (0.775 + ε / 8) ≤ x := by
      calc x ^ (0.775 + ε / 8) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 he
        _ = x := Real.rpow_one x
    rw [one_mul]
    linarith
  exact hb x hX0 (Ml x) (M x) c hM.1 hM.2 (hcase x c hc).1 hMx

/-- LEAF: page 24, ||N||_4 = ||N^2||_2^(1/2) << L^B' (qT + N^2)^(1/4), by Lemma 1, (3.3), for the
polynomial N^2 of length N^2, whose coefficients satisfy (3.1) with a larger B. HARD. Under (3.38)
N <= x^(0.325 + eps/8). If N <= 0 the support is empty and the norm is 0.
Non-vacuity: as for `leaf_338_mean_M_t12950`. -/
theorem leaf_338_fourth_N_t12950 :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (N x) c 4 ≤ K * (L x ^ B' * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) := by
  -- PROVED in burst-20261122 from `meanSquare_of_lemma1_P2_t12950` applied to `DP.sqP2_t12950`,
  -- CONDITIONAL ON the cited `lemma1`.
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase h338
  have hc2p : 0 < c2 := by linarith
  have hc12 : c1 ^ 2 < c2 ^ 2 := by nlinarith
  obtain ⟨E, K, X0, hK, hb⟩ :=
    meanSquare_of_lemma1_P2_t12950 lemma1 (1 + 2 * max B 0) (c1 ^ 2) (c2 ^ 2) 1 (by positivity) hc12 le_rfl
  refine ⟨E * (1 / 2), K ^ (1 / 2 : ℝ), max X0 1, Real.rpow_nonneg hK _, ?_⟩
  intro x hx c hc
  have hX0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ L x := Real.log_nonneg hx1
  obtain ⟨-, hget⟩ := hfam x
  have hN := hget 1 (by simp) (by simp)
  have hstd := (hcase x c hc).1
  obtain ⟨-, hq1, -, hT2, -⟩ := hstd
  have hq1' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq1
  have hqT : 0 ≤ (c.q : ℝ) * c.T := by nlinarith
  rcases le_or_gt (Nl x) 0 with hneg | hNpos
  · have hempty : (N x).supp = ∅ := by
      ext n
      simp only [Finset.notMem_empty, iff_false]
      intro hn
      have h2 : (n : ℝ) < c2 * Nl x := (hN.1 n hn).2
      have : c2 * Nl x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc2p.le hneg
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h0 : pnorm (N x) c 4 = 0 := by
      unfold pnorm DP.eval
      simp [hempty]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg hK _) (mul_nonneg (Real.rpow_nonneg hL0 _)
      (Real.rpow_nonneg (by positivity) _))
  · have hN2x : Nl x ^ 2 ≤ 1 * x := by
      have h := h338 x c hc
      have hp45 : 0 < x ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hA : x ^ (0.45 : ℝ) * Nl x ≤ x ^ (0.775 + ε / 8) :=
        le_trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) hNpos.le
          (hp45.le.trans (le_max_right _ _))) h
      have hB : (x ^ (0.45 : ℝ) * Nl x) ^ 2 ≤ (x ^ (0.775 + ε / 8)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hp45.le hNpos.le) hA 2
      have hC : (x ^ (0.775 + ε / 8)) ^ 2 ≤ x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * x := by
        have he : x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * x = x ^ ((0.45 : ℝ) + 0.45 + 1) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
        rw [he, sq, ← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num <;> linarith)
      have hD : x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * Nl x ^ 2 ≤ x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * x := by
        have : (x ^ (0.45 : ℝ) * Nl x) ^ 2 = x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * Nl x ^ 2 := by ring
        linarith
      rw [one_mul]
      exact le_of_mul_le_mul_left hD (mul_pos hp45 hp45)
    have hsq := hb x hX0 (Nl x ^ 2) (N x).sqP2_t12950 c (sqP2_hasLen_t12950 _ _ _ _ hc1 hc2p hN.1)
      (sqP2_coef_t12950 _ _ _ _ _ hc1 hc2p hN.1 hN.2) (hcase x c hc).1 hN2x
    rw [max_eq_left (sq_nonneg _)] at hsq
    rw [pnorm4_eq_sqP2_t12950, max_eq_left hNpos.le]
    have hw : 0 ≤ (c.q : ℝ) * c.T + Nl x ^ 2 := by positivity
    have hp0 : 0 ≤ pnorm (N x).sqP2_t12950 c 2 :=
      Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
    calc pnorm (N x).sqP2_t12950 c 2 ^ (1 / 2 : ℝ)
        ≤ (K * (L x ^ E * ((c.q : ℝ) * c.T + Nl x ^ 2) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hp0 hsq (by norm_num)
      _ = K ^ (1 / 2 : ℝ) * (L x ^ (E * (1 / 2)) *
            ((c.q : ℝ) * c.T + Nl x ^ 2) ^ (1 / 4 : ℝ)) := by
          rw [Real.mul_rpow hK (mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hw _)),
            Real.mul_rpow (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hw _),
            ← Real.rpow_mul hL0, ← Real.rpow_mul hw]
          norm_num

/-- Port of `LeanLab.BakerHarmanPintz1997.WellSpaced.wellSpaced_card_le`, which is not in this
file's imports. Pack each character's ordinates into distinct unit intervals. -/
private theorem lfm_wsCardLe_t12950 (c : Cfg) (hT : 0 ≤ c.T) (hq : 0 < c.q) (h : c.WellSpaced) :
    c.S.card ≤ Nat.totient c.q * (⌊2 * c.T⌋₊ + 1) := by
  classical
  letI : NeZero c.q := ⟨by omega⟩
  let encode : (ℝ × DirichletCharacter ℂ c.q) → (DirichletCharacter ℂ c.q × ℕ) :=
    fun e => (e.2, ⌊e.1 + c.T⌋₊)
  have hinj : Set.InjOn encode c.S := by
    intro e he f hf heq
    have hχ : e.2 = f.2 := congrArg Prod.fst heq
    have hfloor : ⌊e.1 + c.T⌋₊ = ⌊f.1 + c.T⌋₊ := congrArg Prod.snd heq
    have heT := (abs_le.mp (h e he).1)
    have hfT := (abs_le.mp (h f hf).1)
    have helo : (⌊e.1 + c.T⌋₊ : ℝ) ≤ e.1 + c.T := Nat.floor_le (by linarith)
    have hflo : (⌊f.1 + c.T⌋₊ : ℝ) ≤ f.1 + c.T := Nat.floor_le (by linarith)
    have hehi := Nat.lt_floor_add_one (e.1 + c.T)
    have hfhi := Nat.lt_floor_add_one (f.1 + c.T)
    by_contra hne
    have hsep := (h e he).2 f hf hχ hne
    rw [hfloor] at helo hehi
    have hclose : |e.1 - f.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : c.S.image encode ⊆
      (univ : Finset (DirichletCharacter ℂ c.q)) ×ˢ range (⌊2 * c.T⌋₊ + 1) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    simp only [mem_product, mem_univ, true_and, mem_range]
    have hbound : ⌊f.1 + c.T⌋₊ ≤ ⌊2 * c.T⌋₊ :=
      Nat.floor_mono (by have := (abs_le.mp (h f hf).1).2; linarith)
    exact Nat.lt_succ_of_le hbound
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, card_univ, card_range] at hcard
  have hchars : Fintype.card (DirichletCharacter ℂ c.q) = Nat.totient c.q := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c.q
  rwa [hchars] at hcard

/-- Port of `WellSpaced.wellSpaced_card_le_real`. -/
private theorem lfm_wsCardLeReal_t12950 (c : Cfg) (hT : 0 ≤ c.T) (hq : 0 < c.q) (h : c.WellSpaced) :
    (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) := by
  have hcard : (c.S.card : ℝ) ≤ (Nat.totient c.q : ℝ) * (⌊2 * c.T⌋₊ + 1) := by
    exact_mod_cast lfm_wsCardLe_t12950 c hT hq h
  have hphi : (Nat.totient c.q : ℝ) ≤ c.q := by exact_mod_cast Nat.totient_le c.q
  have hfloor : (⌊2 * c.T⌋₊ : ℝ) ≤ 2 * c.T := Nat.floor_le (by positivity)
  refine hcard.trans ?_
  exact mul_le_mul hphi (by linarith) (by positivity) (by positivity)

/-- The window of a `longDP` is the interval that `Ioc` describes. -/
private theorem lfm_ioo_eq_t12950 (a b : ℕ) (hb : 1 ≤ b) : Ioo a b = Ioc a (b - 1) := by
  ext n
  simp only [mem_Ioo, mem_Ioc]
  omega

/-- `R` of Lemma 9 is monotone in the length. -/
private theorem lfm_R_mono_t12950 {x : ℝ} {c : Cfg} (B : ℝ) (hL0 : 0 ≤ L x) (hT0 : 0 < c.T)
    {m n : ℕ} (hmn : m ≤ n) :
    c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (m : ℝ) ^ 2 / c.T ^ 4) + (m : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (n : ℝ) ^ 2 / c.T ^ 4) + (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
  have hδ0 : 0 ≤ (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
    apply sum_nonneg
    intro e he
    unfold delta
    split_ifs <;> positivity
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmnR 2
  have hstep : (m : ℝ) ^ 2 / c.T ^ 4 ≤ (n : ℝ) ^ 2 / c.T ^ 4 :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have h1 : (c.q : ℝ) ^ 2 / c.T ^ 2 + (m : ℝ) ^ 2 / c.T ^ 4 ≤
      (c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4 := by linarith
  have h2 : L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 + (m : ℝ) ^ 2 / c.T ^ 4) ≤
      L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (m : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
    mul_le_mul_of_nonneg_right hsq hδ0
  linarith

/-- The three terms of the cited Lemma 9 are dominated by `L^Bg` times `qT`, with
`Bg = max B 0 + 2 max A0 0 + 8`. -/
private theorem lfm_R_le_t12950 (A0 c1 c2 B : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2)
    {x F : ℝ} {c : Cfg}
    (hx2 : 2 ≤ x) (hL1 : 1 ≤ L x) (hq1 : 1 ≤ c.q) (hws : c.WellSpaced) (hT2 : 2 ≤ c.T)
    (hqA : (c.q : ℝ) ≤ L x ^ A0) (hF0 : 0 < F) (hF : F ≤ (c.q : ℝ) * c.T)
    (hheight : ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1|) :
    c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * ((c.q : ℝ) * c.T) *
        L x ^ (max B 0 + 2 * max A0 0 + 8) := by
  classical
  have hq0 : (0 : ℝ) ≤ (c.q : ℝ) := Nat.cast_nonneg _
  have hq0' : 0 < c.q := by omega
  have hT0 : 0 < c.T := by linarith
  have hL0 : 0 < L x := by linarith
  have hT1 : (1 : ℝ) ≤ c.T := by linarith
  have hT2sq : (1 : ℝ) ≤ c.T ^ 2 := by nlinarith
  have hT4 : (1 : ℝ) ≤ c.T ^ 4 := by nlinarith
  have hQ0 : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq0 hT0.le
  have hq1R : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1
  have hQ1 : 1 ≤ (c.q : ℝ) * c.T := one_le_mul_of_one_le_of_one_le hq1R hT1
  have hc2pos : 0 < c2 := lt_trans hc1 hc2
  have hc2n : (0 : ℝ) ≤ c2 + 1 := by linarith
  have hcard : (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) :=
    lfm_wsCardLeReal_t12950 c hT0.le hq0' hws
  have hcard3 : (c.S.card : ℝ) ≤ 3 * ((c.q : ℝ) * c.T) := by
    refine hcard.trans ?_
    have h2 : (c.q : ℝ) * (2 * c.T + 1) ≤ (c.q : ℝ) * (3 * c.T) := by
      apply mul_le_mul_of_nonneg_left _ hq0
      linarith
    calc (c.q : ℝ) * (2 * c.T + 1) ≤ (c.q : ℝ) * (3 * c.T) := h2
      _ = 3 * ((c.q : ℝ) * c.T) := by ring
  have hdelta : (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      16 * (c.S.card : ℝ) / c.T ^ 4 :=
    Reflection425.principal_polar_fourth_sum_le c hT0 hheight
  have hdelta0 : 0 ≤ (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
    apply sum_nonneg
    intro e he
    unfold delta
    split_ifs <;> positivity
  have hqmax : (c.q : ℝ) ≤ L x ^ max A0 0 :=
    le_trans hqA (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hqsq : (c.q : ℝ) ^ 2 ≤ L x ^ (2 * max A0 0) := by
    have h1 : (c.q : ℝ) ^ 2 ≤ (L x ^ max A0 0) ^ 2 := pow_le_pow_left₀ hq0 hqmax 2
    have h2 : (L x ^ max A0 0) ^ 2 = L x ^ (2 * max A0 0) := by
      rw [← Real.rpow_natCast (L x ^ max A0 0) 2, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    rwa [h2] at h1
  -- the window length
  have hF2 : 0 < c2 * F := mul_pos hc2pos hF0
  have hbpos : 0 < ⌈c2 * F⌉₊ := Nat.ceil_pos.mpr hF2
  have hb0 : (0 : ℝ) ≤ (⌈c2 * F⌉₊ : ℝ) := Nat.cast_nonneg _
  have hbQ : (⌈c2 * F⌉₊ : ℝ) ≤ (c2 + 1) * ((c.q : ℝ) * c.T) := by
    have h1 : (⌈c2 * F⌉₊ : ℝ) ≤ c2 * F + 1 := (Nat.ceil_lt_add_one hF2.le).le
    have h2 : c2 * F ≤ c2 * ((c.q : ℝ) * c.T) := mul_le_mul_of_nonneg_left hF hc2pos.le
    have h3 : c2 * ((c.q : ℝ) * c.T) + 1 ≤ (c2 + 1) * ((c.q : ℝ) * c.T) := by
      nlinarith [hQ1]
    linarith
  have hb2 : (⌈c2 * F⌉₊ : ℝ) ^ 2 ≤ ((c2 + 1) * ((c.q : ℝ) * c.T)) ^ 2 * c.T ^ 2 := by
    have h1 : (⌈c2 * F⌉₊ : ℝ) ^ 2 ≤ ((c2 + 1) * ((c.q : ℝ) * c.T)) ^ 2 :=
      pow_le_pow_left₀ hb0 hbQ 2
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) hT2sq)
  have hb4 : (⌈c2 * F⌉₊ : ℝ) ^ 2 ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 := by
    refine hb2.trans (le_of_eq ?_)
    ring
  have hbQ0 : (0 : ℝ) ≤ (c.q : ℝ) * c.T := hQ0
  have hbr1 : (c.q : ℝ) ^ 2 / c.T ^ 2 ≤ (c.q : ℝ) ^ 2 := div_le_self (sq_nonneg _) hT2sq
  have hbr2 : (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4 ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c.T ^ 4)]
    exact hb4
  have hbracket : ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) ≤
      (1 + (c2 + 1) ^ 2) * (c.q : ℝ) ^ 2 := by
    have := add_le_add hbr1 hbr2
    nlinarith [this]
  -- term bounds
  have hBle : B ≤ max B 0 + 2 * max A0 0 + 8 := by
    have := le_max_left B 0
    have := le_max_right A0 0
    linarith
  have hA0le : 4 + 2 * max A0 0 ≤ max B 0 + 2 * max A0 0 + 8 := by
    have h1 := le_max_right B 0
    linarith
  have hterm1 : c.q * c.T * L x ^ B ≤
      1 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
    have h1 : L x ^ B ≤ L x ^ (max B 0 + 2 * max A0 0 + 8) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hBle
    have := mul_le_mul_of_nonneg_left h1 hQ0
    calc c.q * c.T * L x ^ B = ((c.q : ℝ) * c.T) * L x ^ B := rfl
      _ ≤ ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8) := this
      _ = 1 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by ring
  have hterm2 : L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
      (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) ≤
      3 * (1 + (c2 + 1) ^ 2) * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
    have hbr0 : 0 ≤ (c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4 := by positivity
    have h1 : L x ^ 4 * (c.S.card : ℝ) ≤ L x ^ 4 * (3 * ((c.q : ℝ) * c.T)) :=
      mul_le_mul_of_nonneg_left hcard3 (by positivity)
    have h2 : L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) ≤
        L x ^ 4 * (3 * ((c.q : ℝ) * c.T)) * ((1 + (c2 + 1) ^ 2) * (c.q : ℝ) ^ 2) := by
      exact (mul_le_mul_of_nonneg_right h1 hbr0).trans
        (mul_le_mul_of_nonneg_left hbracket (by positivity))
    refine h2.trans ?_
    have hLq : L x ^ 4 * (c.q : ℝ) ^ 2 ≤ L x ^ (max B 0 + 2 * max A0 0 + 8) := by
      have h1 : L x ^ 4 * (c.q : ℝ) ^ 2 ≤ L x ^ 4 * L x ^ (2 * max A0 0) :=
        mul_le_mul_of_nonneg_left hqsq (by positivity)
      have h2 : L x ^ 4 * L x ^ (2 * max A0 0) = L x ^ (4 + 2 * max A0 0) := by
        rw [← Real.rpow_natCast (L x) 4, ← Real.rpow_add hL0]
        norm_num
      rw [h2] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1 hA0le)
    have heq : L x ^ 4 * (3 * ((c.q : ℝ) * c.T)) * ((1 + (c2 + 1) ^ 2) * (c.q : ℝ) ^ 2) =
        3 * (1 + (c2 + 1) ^ 2) * (((c.q : ℝ) * c.T) * (L x ^ 4 * (c.q : ℝ) ^ 2)) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hLq hQ0
  have hterm3 : (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
    have h1 : (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
        (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (16 * (c.S.card : ℝ) / c.T ^ 4) :=
      mul_le_mul hb4 hdelta hdelta0 (by positivity)
    have h2 : 16 * (c.S.card : ℝ) / c.T ^ 4 ≤ 48 * ((c.q : ℝ) * c.T) / c.T ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hcard3]
    have h3 : (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (16 * (c.S.card : ℝ) / c.T ^ 4) ≤
        (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (48 * ((c.q : ℝ) * c.T) / c.T ^ 4) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (48 * ((c.q : ℝ) * c.T) / c.T ^ 4) =
        48 * (c2 + 1) ^ 2 * ((c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T)) := by
      field_simp
    have hc2nn : (0 : ℝ) ≤ 48 * (c2 + 1) ^ 2 := by positivity
    have hqQ : (c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T) ≤ L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T) :=
      mul_le_mul_of_nonneg_right hqsq hQ0
    have h5 : 48 * (c2 + 1) ^ 2 * ((c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T)) ≤
        48 * (c2 + 1) ^ 2 * (L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T)) :=
      mul_le_mul_of_nonneg_left hqQ hc2nn
    have h6 : 48 * (c2 + 1) ^ 2 * (L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T)) ≤
        48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
      have h7 : L x ^ (2 * max A0 0) ≤ L x ^ (max B 0 + 2 * max A0 0 + 8) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by
          have := le_max_left B 0
          linarith)
      have h8 : L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T) ≤
          ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8) := by
        calc L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T) ≤
              L x ^ (max B 0 + 2 * max A0 0 + 8) * ((c.q : ℝ) * c.T) :=
              mul_le_mul_of_nonneg_right h7 hQ0
          _ = ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8) := by ring
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    calc (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)
        ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (16 * (c.S.card : ℝ) / c.T ^ 4) := h1
      _ ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (48 * ((c.q : ℝ) * c.T) / c.T ^ 4) := h3
      _ = 48 * (c2 + 1) ^ 2 * ((c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T)) := h4
      _ ≤ 48 * (c2 + 1) ^ 2 * (L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T)) := h5
      _ ≤ 48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := h6
  have hsum := add_le_add (add_le_add hterm1 hterm2) hterm3
  calc c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)
      ≤ 1 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) +
        3 * (1 + (c2 + 1) ^ 2) * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) +
        48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := hsum
    _ = (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * ((c.q : ℝ) * c.T) *
        L x ^ (max B 0 + 2 * max A0 0 + 8) := by ring

/-- LEAF: page 24, ||L||_4^4 << L^B' qT when L <= qT, the paper's ||L||_4^4 << L^(3A) qT, from
Lemma 9 for the interval L, the principal height condition |t| >= T/2 and |S| << qT. MEDIUM,
CONDITIONAL ON the cited Lemma 9, through `Reflection425.interval_fourth_moment_of_lemma9` and
`Reflection425.principal_polar_fourth_sum_le`. The bound c2 qT <= x needed by Lemma 9 holds
eventually from q <= L^A0 and T <= T1.
Non-vacuity: q = 1, T = x^(0.1), L = x^(0.05) and S the principal points t = T/2 + k. -/
theorem leaf_long_fourth_moment_t12950 :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c1 c2 : ℝ) (Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (longDP c1 c2 (Ll x)) c 4 ≤ K * (L x ^ B' * (c.q * c.T) ^ (1 / 4 : ℝ)) := by
  intro ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  obtain ⟨B, K, h9⟩ := Reflection425.interval_fourth_moment_of_lemma9 lemma9
  -- eventual facts
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ max A0 0 ≤ x ^ (1 / 100 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (max A0 0) (by norm_num : (0:ℝ) < 1/100)).bound
      (c := 1) one_pos
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _), one_mul] at hx
    exact hx
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, c2 * x ^ (0.46 : ℝ) + 1 ≤ x := by
    refine Filter.eventually_atTop.2 ⟨max 2 ((2 * c2 + 2) ^ (1 / 0.54 : ℝ)), ?_⟩
    intro x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := by linarith
    have hbase : (0 : ℝ) ≤ 2 * c2 + 2 := by linarith
    have h1 : (2 * c2 + 2) ^ (1 / 0.54 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have h2 : 2 * c2 + 2 ≤ x ^ (0.54 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h1 (by norm_num : (0:ℝ) ≤ 0.54)
      rwa [← Real.rpow_mul hbase, show (1 / 0.54 : ℝ) * 0.54 = 1 by norm_num,
        Real.rpow_one] at h
    have hxsplit : x ^ (0.46 : ℝ) * x ^ (0.54 : ℝ) = x := by
      rw [← Real.rpow_add hxpos, show (0.46 : ℝ) + 0.54 = 1 by norm_num, Real.rpow_one]
    have hp46 : 0 < x ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hp54 : 0 < x ^ (0.54 : ℝ) := Real.rpow_pos_of_pos hxpos _
    nlinarith [h2, hxsplit, hp46, hp54, hx2]
  have hev3 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ L x := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have h := (Real.le_log_iff_exp_le hxpos).2 hx
    simpa [L] using h
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev1
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 hev2
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.1 hev3
  refine ⟨(max B 0 + 2 * max A0 0 + 8) / 4,
    (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ),
    max (max X1 X2) (max 2 X3), Real.rpow_nonneg (by positivity) _, ?_⟩
  intro x hx c hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : X3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ L x := hX3 x hx4
  have hL0 : 0 < L x := by linarith
  have hlogpow : L x ^ max A0 0 ≤ x ^ (1 / 100 : ℝ) := by
    have := hX1 x hx1
    simpa [L] using this
  have hbx2 : c2 * x ^ (0.46 : ℝ) + 1 ≤ x := hX2 x hx2
  -- the standing ranges
  have hstd : c.Std x := (hcase x c hc).1
  have hqA : (c.q : ℝ) ≤ L x ^ A0 := (hcase x c hc).2.1
  have hT1le : c.T ≤ T1 ε x := (hcase x c hc).2.2.2.1
  have hheight : ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| :=
    fun e he h1 => ((hcase x c hc).2.2.2.2 e he h1).1
  have hws : c.WellSpaced := hstd.1
  have hq1N : 1 ≤ c.q := hstd.2.1
  have hq1 : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1N
  have hq0 : (0 : ℝ) ≤ (c.q : ℝ) := by linarith
  have hqx : (c.q : ℝ) ≤ x := hstd.2.2.1
  have hT2 : 2 ≤ c.T := by linarith [hstd.2.2.2.1]
  have hT0 : 0 < c.T := by linarith
  have hTx : c.T ≤ x := by linarith [hstd.2.2.2.2]
  have hQ0 : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq0 hT0.le
  -- `q T <= x^{0.46}`
  have hq100 : (c.q : ℝ) ≤ x ^ (1 / 100 : ℝ) :=
    le_trans hqA (le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hlogpow)
  have hTx45 : c.T ≤ x ^ (0.45 : ℝ) := by
    refine le_trans hT1le ?_
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
      (by linarith : (0.45 - 2 * ε / 3 : ℝ) ≤ 0.45)
    simpa [T1] using h
  have hQ46 : (c.q : ℝ) * c.T ≤ x ^ (0.46 : ℝ) := by
    have h := mul_le_mul hq100 hTx45 hT0.le (Real.rpow_nonneg hxpos.le _)
    rwa [← Real.rpow_add hxpos, show (1 / 100 : ℝ) + 0.45 = 0.46 by norm_num] at h
  have hzero : Ll x ≤ 0 → pnorm (longDP c1 c2 (Ll x)) c 4 ≤
      (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
        (L x ^ ((max B 0 + 2 * max A0 0 + 8) / 4) * ((c.q : ℝ) * c.T) ^ (1 / 4 : ℝ)) := by
    intro hFneg
    have hsupp : (longDP c1 c2 (Ll x)).supp = ∅ := by
      simp only [longDP]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      simp only [Finset.mem_Ioo] at hn
      have h1 : c1 * Ll x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc1.le hFneg
      have h2 : c2 * Ll x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hFneg
      have h3 : ⌊c1 * Ll x⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]
        linarith
      have h4 : ⌈c2 * Ll x⌉₊ = 0 := by
        rw [Nat.ceil_eq_zero]
        exact h2
      rw [h3, h4] at hn
      omega
    have h0 : pnorm (longDP c1 c2 (Ll x)) c 4 = 0 := by
      unfold pnorm DP.eval
      simp [hsupp]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hQ0 _))
  rcases lt_or_ge (Ll x) 0 with hneg | hge
  · exact hzero hneg.le
  · rcases eq_or_lt_of_le hge with hEq | hFpos
    · exact hzero (le_of_eq hEq.symm)
    · have hF : Ll x ≤ (c.q : ℝ) * c.T := hsmall x c hc
      have hF2 : 0 < c2 * Ll x := mul_pos (by linarith) hFpos
      have hb1 : 1 ≤ ⌈c2 * Ll x⌉₊ := Nat.ceil_pos.mpr hF2
      have hbx : (⌈c2 * Ll x⌉₊ : ℝ) ≤ x := by
        have h1 : (⌈c2 * Ll x⌉₊ : ℝ) ≤ c2 * Ll x + 1 := (Nat.ceil_lt_add_one hF2.le).le
        have h2 : c2 * Ll x ≤ c2 * ((c.q : ℝ) * c.T) := mul_le_mul_of_nonneg_left hF (by linarith)
        have h3 : c2 * ((c.q : ℝ) * c.T) ≤ c2 * x ^ (0.46 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ46 (by linarith)
        linarith
      have hax : (⌊c1 * Ll x⌋₊ : ℝ) ≤ x := by
        have h1 : (⌊c1 * Ll x⌋₊ : ℝ) ≤ c1 * Ll x := Nat.floor_le (by positivity)
        have h2 : c1 * Ll x ≤ c2 * Ll x := by nlinarith [hc1, hc2, hFpos]
        have h3 : c2 * Ll x ≤ c2 * ((c.q : ℝ) * c.T) := mul_le_mul_of_nonneg_left hF (by linarith)
        have h4 : c2 * ((c.q : ℝ) * c.T) ≤ c2 * x ^ (0.46 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ46 (by linarith)
        linarith
      have hlt : ⌊c1 * Ll x⌋₊ < ⌈c2 * Ll x⌉₊ := by
        have h1 : (⌊c1 * Ll x⌋₊ : ℝ) ≤ c1 * Ll x := Nat.floor_le (by positivity)
        have h2 : c1 * Ll x < c2 * Ll x := by nlinarith [hc1, hc2, hFpos]
        have h3 : c2 * Ll x ≤ (⌈c2 * Ll x⌉₊ : ℝ) := Nat.le_ceil _
        have h4 : (⌊c1 * Ll x⌋₊ : ℝ) < (⌈c2 * Ll x⌉₊ : ℝ) := by linarith
        exact_mod_cast h4
      have hb1le : ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
        have h1 : ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ≤ (⌈c2 * Ll x⌉₊ : ℝ) := by
          exact_mod_cast Nat.sub_le (⌈c2 * Ll x⌉₊) 1
        linarith
      -- `R`, the right hand side of Lemma 9
      have hR0 : ∀ n : ℕ, 0 ≤ c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) +
          (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
        intro n
        have h1 : 0 ≤ L x ^ B := Real.rpow_nonneg hL0.le _
        have h2 : 0 ≤ (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
          apply sum_nonneg
          intro e he
          unfold delta
          split_ifs <;> positivity
        have h3 : 0 ≤ (c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4 := by positivity
        have h4 : 0 ≤ (c.S.card : ℝ) := Nat.cast_nonneg _
        have h5 : 0 ≤ (c.q : ℝ) * c.T * L x ^ B := by positivity
        have h6 : 0 ≤ L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) := by positivity
        have h7 : 0 ≤ (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by positivity
        linarith
      have hIcc : ∀ n : ℕ, (n : ℝ) ≤ x → pnorm ⟨fun _ => 1, Finset.Icc 1 n⟩ c 4 ^ 4 ≤
          |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) +
            (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) := by
        intro n hn
        have h := h9 x hx3 0 n (Nat.zero_le n) hn c hws hq1N hqx hT2 hTx
        have hIoc0 : (⟨fun _ => 1, Finset.Ioc 0 n⟩ : DP) = ⟨fun _ => 1, Finset.Icc 1 n⟩ := by
          congr 1
        rw [hIoc0] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hR0 n))
      -- monotonicity in the length
      have hmono_a : c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌊c1 * Ll x⌋₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌊c1 * Ll x⌋₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
          c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
        lfm_R_mono_t12950 B hL0.le hT0 hlt.le
      have hmono_b : c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ^ 2 / c.T ^ 4) +
          ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
          c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
        lfm_R_mono_t12950 B hL0.le hT0 (Nat.sub_le _ _)
      -- the bound on `R` at the top index
      have hRb : c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
          (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * ((c.q : ℝ) * c.T) *
            L x ^ (max B 0 + 2 * max A0 0 + 8) :=
        lfm_R_le_t12950 A0 c1 c2 B hc1 hc2 hx3 hL1 hq1N hws hT2 hqA hFpos hF hheight
      have hIoT : (longDP c1 c2 (Ll x)) = (⟨fun _ => 1,
          Finset.Ioc ⌊c1 * Ll x⌋₊ (⌈c2 * Ll x⌉₊ - 1)⟩ : DP) := by
        simp only [longDP]
        rw [lfm_ioo_eq_t12950 _ _ hb1]
      have hp4 : pnorm (longDP c1 c2 (Ll x)) c 4 ^ 4 ≤
          16 * |K| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
            ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
        have hmain := Reflection425.interval_pnorm_fourth_le ⌊c1 * Ll x⌋₊
          (⌈c2 * Ll x⌉₊ - 1) (Nat.le_sub_one_of_lt hlt) c
        rw [hIoT]
        refine hmain.trans ?_
        have h2 : pnorm (⟨fun _ => 1, Finset.Icc 1 (⌈c2 * Ll x⌉₊ - 1)⟩ : DP) c 4 ^ 4 +
            pnorm (⟨fun _ => 1, Finset.Icc 1 ⌊c1 * Ll x⌋₊⟩ : DP) c 4 ^ 4 ≤
            |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
              ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
              (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) +
            |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
              ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
              (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) := by
          refine add_le_add ?_ ?_
          · exact (hIcc _ hb1le).trans (mul_le_mul_of_nonneg_left hmono_b (abs_nonneg K))
          · exact (hIcc _ hax).trans (mul_le_mul_of_nonneg_left hmono_a (abs_nonneg K))
        refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
        calc 8 * (|K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
                ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
                (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) +
               |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
                ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
                (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)))
            = 16 * |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
                ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
                (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) := by ring
          _ ≤ 16 * |K| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
                ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) :=
              mul_le_mul_of_nonneg_left hRb (by positivity)
      -- the fourth root
      have hp0 : 0 ≤ pnorm (longDP c1 c2 (Ll x)) c 4 :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
      have hfin : pnorm (longDP c1 c2 (Ll x)) c 4 ≤
          (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
            (L x ^ ((max B 0 + 2 * max A0 0 + 8) / 4) * ((c.q : ℝ) * c.T) ^ (1 / 4 : ℝ)) := by
        calc pnorm (longDP c1 c2 (Ll x)) c 4
            = (pnorm (longDP c1 c2 (Ll x)) c 4 ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
              norm_num
          _ ≤ (16 * |K| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
                ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8))) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hp4 (by norm_num)
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
                (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8))) ^ (1 / 4 : ℝ) := by
              ring_nf
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
                ((((c.q : ℝ) * c.T)) ^ (1 / 4 : ℝ) *
                  (L x ^ (max B 0 + 2 * max A0 0 + 8)) ^ (1 / 4 : ℝ)) := by
              rw [Real.mul_rpow (by positivity) (mul_nonneg hQ0 (Real.rpow_nonneg hL0.le _)),
                Real.mul_rpow hQ0 (Real.rpow_nonneg hL0.le _)]
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
                ((((c.q : ℝ) * c.T)) ^ (1 / 4 : ℝ) *
                  L x ^ ((max B 0 + 2 * max A0 0 + 8) * (1 / 4 : ℝ))) := by
              rw [← Real.rpow_mul hL0.le]
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
                (L x ^ ((max B 0 + 2 * max A0 0 + 8) / 4) * ((c.q : ℝ) * c.T) ^ (1 / 4 : ℝ)) := by
              rw [show (max B 0 + 2 * max A0 0 + 8) * (1 / 4 : ℝ) =
                (max B 0 + 2 * max A0 0 + 8) / 4 by ring]
              ring
      exact hfin

private lemma expo_A1_t12950 : (2:ℝ)^(1/2:ℝ) * 2^(1/4:ℝ) ≤ 2 := by
  have h1 : (2:ℝ)^(1/2:ℝ) * 2^(1/4:ℝ) = 2^(3/4:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [h1]
  calc (2:ℝ)^(3/4:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

private lemma expo_prod_bound_t12950 {ε A0 : ℝ} (hε : 0 < ε)
    {QQ MM NN SM SN Lx x : ℝ}
    (hx1 : 1 ≤ x) (hx0 : 0 < x) (hL0 : 0 < Lx)
    (hQ0 : 0 ≤ QQ) (hSM0 : 0 ≤ SM) (hSN0 : 0 ≤ SN)
    (hQQ : QQ ≤ Lx ^ max A0 0 * x ^ (0.45 - 2 * ε / 3))
    (hMM0 : 0 ≤ MM) (hNN0 : 0 ≤ NN)
    (hMM45 : x ^ (0.45 : ℝ) ≤ MM)
    (hNN45 : x ^ (0.45 : ℝ) ≤ NN ^ 2)
    (hMN : MM * NN ≤ x ^ (0.775 + ε / 8))
    (hSM : QQ + SM ≤ 2 * Lx ^ max A0 0 * MM)
    (hSN : QQ + SN ≤ 2 * Lx ^ max A0 0 * NN ^ 2) :
    (QQ + SM) ^ (1 / 2 : ℝ) * (QQ + SN) ^ (1 / 4 : ℝ) * QQ ^ (1 / 4 : ℝ) ≤
      2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := by
  have hLp : 0 ≤ Lx ^ max A0 0 := Real.rpow_nonneg hL0.le _
  have hSM0' : 0 ≤ QQ + SM := by linarith
  have hSN0' : 0 ≤ QQ + SN := by linarith
  have f1 : (QQ + SM) ^ (1/2:ℝ) ≤ 2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ) := by
    have h := Real.rpow_le_rpow hSM0' hSM (by norm_num : (0:ℝ) ≤ 1/2)
    refine h.trans (le_of_eq ?_)
    rw [show 2 * Lx ^ max A0 0 * MM = 2 * (Lx ^ max A0 0 * MM) by ring]
    rw [Real.mul_rpow (by norm_num) (mul_nonneg hLp hMM0),
        Real.mul_rpow hLp hMM0, ← Real.rpow_mul hL0.le]
    ring
  have f2 : (QQ + SN) ^ (1/4:ℝ) ≤ 2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ) := by
    have h := Real.rpow_le_rpow hSN0' hSN (by norm_num : (0:ℝ) ≤ 1/4)
    refine h.trans (le_of_eq ?_)
    rw [show 2 * Lx ^ max A0 0 * NN ^ 2 = 2 * (Lx ^ max A0 0 * NN ^ 2) by ring]
    rw [Real.mul_rpow (by norm_num) (mul_nonneg hLp (sq_nonneg NN)),
        Real.mul_rpow hLp (sq_nonneg NN), ← Real.rpow_mul hL0.le,
        ← Real.rpow_natCast NN 2, ← Real.rpow_mul hNN0]
    ring
  have f3 : QQ ^ (1/4:ℝ) ≤ Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4)) := by
    have h := Real.rpow_le_rpow hQ0 hQQ (by norm_num : (0:ℝ) ≤ 1/4)
    refine h.trans (le_of_eq ?_)
    rw [Real.mul_rpow hLp (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hL0.le,
      ← Real.rpow_mul hx0.le]
  have ha1 : 0 ≤ 2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL0.le _))
      (Real.rpow_nonneg hMM0 _)
  have ha2 : 0 ≤ 2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL0.le _))
      (Real.rpow_nonneg hNN0 _)
  have ha3 : 0 ≤ Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4)) :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hx0.le _)
  have step1 : (QQ + SM) ^ (1 / 2 : ℝ) * (QQ + SN) ^ (1 / 4 : ℝ) * QQ ^ (1 / 4 : ℝ) ≤
      (2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ)) *
      (2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ)) *
      (Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4))) :=
    mul_le_mul (mul_le_mul f1 f2 (Real.rpow_nonneg hSN0' _) ha1) f3
      (Real.rpow_nonneg hQ0 _) (mul_nonneg ha1 ha2)
  have eA : (2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ)) *
      (2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ)) *
      (Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4))) =
      (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ (max A0 0 * (1/2)) * Lx ^ (max A0 0 * (1/4)) *
        Lx ^ (max A0 0 * (1/4))) * (MM ^ (1/2:ℝ) * NN ^ (1/2:ℝ)) *
        x ^ ((0.45 - 2*ε/3) * (1/4)) := by ring
  have e2 : Lx ^ (max A0 0 * (1/2)) * Lx ^ (max A0 0 * (1/4)) * Lx ^ (max A0 0 * (1/4))
      = Lx ^ (max A0 0) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  have e3 : MM ^ (1/2:ℝ) * NN ^ (1/2:ℝ) = (MM * NN) ^ (1/2:ℝ) :=
    (Real.mul_rpow hMM0 hNN0).symm
  have e4 : (MM * NN) ^ (1/2:ℝ) ≤ x ^ ((0.775 + ε / 8) * (1/2)) := by
    have h := Real.rpow_le_rpow (mul_nonneg hMM0 hNN0) hMN (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [← Real.rpow_mul hx0.le] at h
  have e5 : x ^ ((0.775 + ε / 8) * (1/2)) * x ^ ((0.45 - 2*ε/3) * (1/4))
      = x ^ (1 / 2 - 5 * ε / 48) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hC0 : 0 ≤ (MM * NN) ^ (1/2:ℝ) := Real.rpow_nonneg (mul_nonneg hMM0 hNN0) _
  have hC'0 : 0 ≤ x ^ ((0.775 + ε / 8) * (1/2)) := Real.rpow_nonneg hx0.le _
  have hX0 : 0 ≤ x ^ ((0.45 - 2*ε/3) * (1/4)) := Real.rpow_nonneg hx0.le _
  have key : (2^(1/2:ℝ) * 2^(1/4:ℝ)) * Lx ^ max A0 0 * (MM * NN) ^ (1/2:ℝ) *
      x ^ ((0.45 - 2*ε/3) * (1/4)) ≤ 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := by
    have hK0 : 0 ≤ Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4))) :=
      mul_nonneg hLp (mul_nonneg hC0 hX0)
    have s1 : (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) *
        x ^ ((0.45 - 2*ε/3) * (1/4)))) ≤
        2 * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4)))) :=
      mul_le_mul_of_nonneg_right expo_A1_t12950 hK0
    have s2 : (MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4)) ≤
        x ^ ((0.775 + ε / 8) * (1/2)) * x ^ ((0.45 - 2*ε/3) * (1/4)) :=
      mul_le_mul_of_nonneg_right e4 hX0
    have s3 : Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4))) ≤
        Lx ^ max A0 0 * (x ^ ((0.775 + ε / 8) * (1/2)) * x ^ ((0.45 - 2*ε/3) * (1/4))) :=
      mul_le_mul_of_nonneg_left s2 hLp
    have s4 := mul_le_mul_of_nonneg_left s3 (by norm_num : (0:ℝ) ≤ 2)
    have hfin : 2 * (Lx ^ max A0 0 * (x ^ ((0.775 + ε / 8) * (1/2)) *
        x ^ ((0.45 - 2*ε/3) * (1/4)))) = 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := by
      rw [e5]; ring
    calc (2^(1/2:ℝ) * 2^(1/4:ℝ)) * Lx ^ max A0 0 * (MM * NN) ^ (1/2:ℝ) *
          x ^ ((0.45 - 2*ε/3) * (1/4))
        = (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) *
            x ^ ((0.45 - 2*ε/3) * (1/4)))) := by ring
      _ ≤ 2 * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4)))) := s1
      _ ≤ 2 * (Lx ^ max A0 0 * (x ^ ((0.775 + ε / 8) * (1/2)) *
            x ^ ((0.45 - 2*ε/3) * (1/4)))) := s4
      _ = 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := hfin
  calc (QQ + SM) ^ (1 / 2 : ℝ) * (QQ + SN) ^ (1 / 4 : ℝ) * QQ ^ (1 / 4 : ℝ)
      ≤ (2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ)) *
        (2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ)) *
        (Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4))) := step1
    _ = (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ (max A0 0 * (1/2)) * Lx ^ (max A0 0 * (1/4)) *
        Lx ^ (max A0 0 * (1/4))) * (MM ^ (1/2:ℝ) * NN ^ (1/2:ℝ)) *
        x ^ ((0.45 - 2*ε/3) * (1/4)) := eA
    _ = (2^(1/2:ℝ) * 2^(1/4:ℝ)) * Lx ^ max A0 0 * (MM * NN) ^ (1/2:ℝ) *
        x ^ ((0.45 - 2*ε/3) * (1/4)) := by rw [e2, e3]
    _ ≤ 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := key

private lemma expo_final_t12950 {B1 B2 B3 A0 A s Lx x : ℝ} (hx0 : 0 < x) (hx1 : 1 ≤ x)
    (hL0 : 0 < Lx) (hL1 : 1 ≤ Lx)
    (hlog : Lx ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ s) :
    Lx ^ (B1 + B2 + B3) * (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) ≤
      2 * x ^ (1 / 2 : ℝ) / Lx ^ A := by
  set P : ℝ := B1 + B2 + B3 + max A0 0 + A with hP
  have hPle : Lx ^ P ≤ x ^ s :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left P 0)) hlog
  have h1 : Lx ^ (B1 + B2 + B3) * Lx ^ max A0 0 = Lx ^ (B1 + B2 + B3 + max A0 0) :=
    (Real.rpow_add hL0 _ _).symm
  have hPeq : Lx ^ (B1 + B2 + B3 + max A0 0) = Lx ^ P * Lx ^ (-A) := by
    rw [← Real.rpow_add hL0, show P + -A = B1 + B2 + B3 + max A0 0 by rw [hP]; ring]
  have h4 : Lx ^ (B1 + B2 + B3 + max A0 0) ≤ x ^ s * Lx ^ (-A) := by
    rw [hPeq]
    exact mul_le_mul_of_nonneg_right hPle (Real.rpow_pos_of_pos hL0 _).le
  have hxhalf : x ^ s * x ^ (1 / 2 - s) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0, show s + (1 / 2 - s) = 1 / 2 by ring]
  have h5 : Lx ^ (B1 + B2 + B3 + max A0 0) * x ^ (1 / 2 - s) ≤ Lx ^ (-A) * x ^ (1 / 2 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx0.le _)) (le_of_eq ?_)
    calc (x ^ s * Lx ^ (-A)) * x ^ (1 / 2 - s)
        = Lx ^ (-A) * (x ^ s * x ^ (1 / 2 - s)) := by ring
      _ = Lx ^ (-A) * x ^ (1 / 2 : ℝ) := by rw [hxhalf]
  have hneg : Lx ^ (-A) = (Lx ^ A)⁻¹ := Real.rpow_neg hL0.le A
  calc Lx ^ (B1 + B2 + B3) * (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s))
      = 2 * (Lx ^ (B1 + B2 + B3) * Lx ^ max A0 0) * x ^ (1 / 2 - s) := by ring
    _ = 2 * Lx ^ (B1 + B2 + B3 + max A0 0) * x ^ (1 / 2 - s) := by rw [h1]
    _ = 2 * (Lx ^ (B1 + B2 + B3 + max A0 0) * x ^ (1 / 2 - s)) := by ring
    _ ≤ 2 * (Lx ^ (-A) * x ^ (1 / 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ = 2 * x ^ (1 / 2 : ℝ) / Lx ^ A := by
        rw [hneg, div_eq_mul_inv]
        ring

private lemma expo_scale_t12950 {B1 B2 B3 A0 A s Lx x f1 f2 f3 : ℝ}
    (hx0 : 0 < x) (hx1 : 1 ≤ x) (hL0 : 0 < Lx) (hL1 : 1 ≤ Lx)
    (hlog : Lx ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ s)
    (hb : f1 * f2 * f3 ≤ 2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) :
    (Lx ^ B1 * f1) * (Lx ^ B2 * f2) * (Lx ^ B3 * f3) ≤ 2 * x ^ (1 / 2 : ℝ) / Lx ^ A := by
  have hsum : Lx ^ B1 * Lx ^ B2 * Lx ^ B3 = Lx ^ (B1 + B2 + B3) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
  calc (Lx ^ B1 * f1) * (Lx ^ B2 * f2) * (Lx ^ B3 * f3)
      = f1 * f2 * f3 * (Lx ^ B1 * Lx ^ B2 * Lx ^ B3) := by ring
    _ = f1 * f2 * f3 * Lx ^ (B1 + B2 + B3) := by rw [hsum]
    _ ≤ (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) * Lx ^ (B1 + B2 + B3) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL0.le _)
    _ = Lx ^ (B1 + B2 + B3) * (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) := by ring
    _ ≤ 2 * x ^ (1 / 2 : ℝ) / Lx ^ A := expo_final_t12950 hx0 hx1 hL0 hL1 hlog

/-- LEAF: page 24, the exponent count under (3.38). MEDIUM.
(qT + M)^(1/2) (qT + N^2)^(1/4) << L^c max(M, x^0.45)^(1/2) max(N, x^0.225)^(1/2)
<= L^c x^(0.3875 + eps/16) by (3.38), and (qT)^(1/4) <= L^c x^(0.1125 - eps/6) by T <= T1, so
the product is at most L^c x^(1/2 - 5 eps/48), which beats x^(1/2) / L^A.
Non-vacuity: Ml = x^(0.5), Nl = x^(0.2), q = 1, T = x^(0.1) satisfy (3.38) and T <= T1. -/
theorem leaf_338_exponent_t12950 :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 : ℝ) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg),
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ c.T ≤ T1 ε x) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    ∀ B1 B2 B3 A : ℝ, 0 < A → ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      (L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) *
        (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) *
        (L x ^ B3 * (c.q * c.T) ^ (1 / 4 : ℝ)) ≤ C * x ^ (1 / 2 : ℝ) / L x ^ A := by
  intro ε hε hε0 A0 Ml Nl 𝒮 hcase h338 B1 B2 B3 A hA
  have hs : 0 < 5 * ε / 48 := by linarith
  have hlo : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ => Real.log x ^ max (B1 + B2 + B3 + max A0 0 + A) 0)
      (fun x : ℝ => x ^ (5 * ε / 48)) :=
    isLittleO_log_rpow_rpow_atTop _ hs
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ (5 * ε / 48) := by
    have h := hlo.bound (c := 1) one_pos
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _), one_mul] at hx
    exact hx
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2, max Xlog (max 1 (Real.exp 1)), by norm_num, ?_⟩
  intro x hx c hc
  have hX0 : Xlog ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x :=
    le_trans (le_trans (le_max_left 1 (Real.exp 1)) (le_max_right Xlog (max 1 (Real.exp 1)))) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right 1 (Real.exp 1)) (le_max_right Xlog (max 1 (Real.exp 1)))) hx
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ (5 * ε / 48) :=
    hXlog x hX0
  have hL1 : 1 ≤ L x := by
    have h := (Real.le_log_iff_exp_le hx0).2 hxe
    simpa [L] using h
  have hL0 : 0 < L x := by linarith
  have hLnn : 0 ≤ L x := hL0.le
  -- standing ranges
  have hstd := (hcase x c hc).1
  have hqA : (c.q : ℝ) ≤ L x ^ A0 := (hcase x c hc).2.1
  have hTa : c.T ≤ x ^ (0.45 - 2 * ε / 3) := by
    have h := (hcase x c hc).2.2
    simpa [T1] using h
  have hq1 : (1 : ℝ) ≤ (c.q : ℝ) := by
    have h := hstd.2.1
    exact_mod_cast h
  have hq0 : (0 : ℝ) ≤ (c.q : ℝ) := Nat.cast_nonneg _
  have hT2 : 2 < c.T := hstd.2.2.2.1
  have hT0 : 0 < c.T := by linarith
  have hTnn : 0 ≤ c.T := hT0.le
  have hQ0 : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq0 hTnn
  -- bound on qT
  have hQA : (c.q : ℝ) * c.T ≤ L x ^ A0 * x ^ (0.45 - 2 * ε / 3) :=
    mul_le_mul hqA hTa hTnn (Real.rpow_nonneg hLnn A0)
  have hQQ : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * x ^ (0.45 - 2 * ε / 3) := by
    have h1 : L x ^ A0 ≤ L x ^ max A0 0 :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le (0.45 - 2 * ε / 3))
    linarith
  -- the two lengths
  have hp45 : 0 < x ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp225 : 0 < x ^ (0.225 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hMM0 : 0 ≤ max (Ml x) (x ^ (0.45 : ℝ)) := le_trans hp45.le (le_max_right _ _)
  have hNN0 : 0 ≤ max (Nl x) (x ^ (0.225 : ℝ)) := le_trans hp225.le (le_max_right _ _)
  have hMM45 : x ^ (0.45 : ℝ) ≤ max (Ml x) (x ^ (0.45 : ℝ)) := le_max_right _ _
  have hsq45 : (x ^ (0.225 : ℝ)) ^ 2 = x ^ (0.45 : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (0.225 : ℝ)) 2, ← Real.rpow_mul hx0.le]
    norm_num
  have hNN45 : x ^ (0.45 : ℝ) ≤ (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
    rw [← hsq45]
    exact pow_le_pow_left₀ hp225.le (le_max_right _ _) 2
  have hMN : max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) :=
    h338 x c hc
  -- the (3.38) consequence for the two maxima
  have hxshift : x ^ (0.45 - 2 * ε / 3) ≤ max (Ml x) (x ^ (0.45 : ℝ)) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hMM45
  have hQQM : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) :=
    le_trans hQQ (mul_le_mul_of_nonneg_left hxshift (Real.rpow_nonneg hLnn _))
  have hSM : (c.q : ℝ) * c.T + max (Ml x) 0 ≤
      2 * L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) := by
    have hmaxM : max (Ml x) 0 ≤ max (Ml x) (x ^ (0.45 : ℝ)) :=
      max_le (le_max_left _ _) hMM0
    have hLm1 : 1 ≤ L x ^ max A0 0 := Real.one_le_rpow hL1 (le_max_right _ _)
    calc (c.q : ℝ) * c.T + max (Ml x) 0
        ≤ L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) + max (Ml x) (x ^ (0.45 : ℝ)) := by
          linarith
      _ = (L x ^ max A0 0 + 1) * max (Ml x) (x ^ (0.45 : ℝ)) := by ring
      _ ≤ (2 * L x ^ max A0 0) * max (Ml x) (x ^ (0.45 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hMM0
          linarith
      _ = 2 * L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) := by ring
  have hQQN : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
    have h1 : x ^ (0.45 - 2 * ε / 3) ≤ x ^ (0.45 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : x ^ (0.45 : ℝ) ≤ (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := hNN45
    exact le_trans hQQ (mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hLnn _))
  have hSN : (c.q : ℝ) * c.T + max (Nl x) 0 ^ 2 ≤
      2 * L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
    have hmaxN : max (Nl x) 0 ^ 2 ≤ (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (le_max_left _ _) hNN0) 2
    have hLm1 : 1 ≤ L x ^ max A0 0 := Real.one_le_rpow hL1 (le_max_right _ _)
    calc (c.q : ℝ) * c.T + max (Nl x) 0 ^ 2
        ≤ L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 +
            (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by linarith
      _ = (L x ^ max A0 0 + 1) * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by ring
      _ ≤ (2 * L x ^ max A0 0) * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith
      _ = 2 * L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by ring
  -- the product bound
  have hprov := expo_prod_bound_t12950 (ε := ε) (A0 := A0) (QQ := (c.q : ℝ) * c.T)
    (MM := max (Ml x) (x ^ (0.45 : ℝ))) (NN := max (Nl x) (x ^ (0.225 : ℝ)))
    (SM := max (Ml x) 0) (SN := max (Nl x) 0 ^ 2) (Lx := L x) (x := x)
    hε hx1 hx0 hL0 hQ0 (le_max_right _ _) (sq_nonneg _) hQQ hMM0 hNN0 hMM45 hNN45 hMN hSM hSN
  exact expo_scale_t12950 hx0 hx1 hL0 hL1 hlogx hprov

/-- `lemma10_small_L_338`, verbatim. CONDITIONAL ON `leaf_338_mean_M_t12950`, `leaf_338_fourth_N_t12950`,
`leaf_long_fourth_moment_t12950` and `leaf_338_exponent_t12950`; `leaf_338_holder_t12950` is proved. -/
theorem lemma10_small_L_338_split_t12950 :
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hcase h338 hsmall A hA
  have hcase2 : ∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 :=
    fun x c hc => ⟨(hcase x c hc).1, (hcase x c hc).2.1⟩
  obtain ⟨B1, K1, X1, hK1, hM⟩ :=
    leaf_338_mean_M_t12950 ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase2 h338
  obtain ⟨B2, K2, X2, hK2, hN⟩ :=
    leaf_338_fourth_N_t12950 ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase2 h338
  obtain ⟨B3, K3, X3, hK3, hP⟩ :=
    leaf_long_fourth_moment_t12950 ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  obtain ⟨C, X4, hC, hexp⟩ := leaf_338_exponent_t12950 ε hε hε0 A0 Ml Nl 𝒮
    (fun x c hc => ⟨(hcase x c hc).1, (hcase x c hc).2.1, (hcase x c hc).2.2.2.1⟩) h338
    B1 B2 B3 A hA
  refine ⟨K1 * K2 * K3 * C, max (max X1 X2) (max X3 X4), ?_⟩
  intro x hx c hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : X4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h1 := hM x hx1 c hc
  have h2 := hN x hx2 c hc
  have h3 := hP x hx3 c hc
  have h4 := hexp x hx4 c hc
  have hpM := split338_pnorm_nonneg_t12950 (M x) c 2
  have hpN := split338_pnorm_nonneg_t12950 (N x) c 4
  have hpP := split338_pnorm_nonneg_t12950 (longDP c1 c2 (Ll x)) c 4
  have hb1 : 0 ≤ K1 * (L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) := hpM.trans h1
  have hb2 : 0 ≤ K2 * (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) := hpN.trans h2
  show norm1prod [M x, N x, longDP c1 c2 (Ll x)] c ≤ K1 * K2 * K3 * C * x ^ (1 / 2 : ℝ) / L x ^ A
  calc norm1prod [M x, N x, longDP c1 c2 (Ll x)] c
      ≤ pnorm (M x) c 2 * pnorm (N x) c 4 * pnorm (longDP c1 c2 (Ll x)) c 4 :=
        leaf_338_holder_t12950 _ _ _ c
    _ ≤ K1 * (L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) *
          (K2 * (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ))) *
          (K3 * (L x ^ B3 * (c.q * c.T) ^ (1 / 4 : ℝ))) :=
        mul_le_mul (mul_le_mul h1 h2 hpN hb1) h3 hpP (mul_nonneg hb1 hb2)
    _ = K1 * K2 * K3 * ((L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) *
          (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) *
          (L x ^ B3 * (c.q * c.T) ^ (1 / 4 : ℝ))) := by ring
    _ ≤ K1 * K2 * K3 * (C * x ^ (1 / 2 : ℝ) / L x ^ A) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg hK1 hK2) hK3)
    _ = K1 * K2 * K3 * C * x ^ (1 / 2 : ℝ) / L x ^ A := by ring

#print axioms split338_pnorm_nonneg_t12950
#print axioms leaf_338_holder_t12950
#print axioms leaf_338_mean_M_t12950
#print axioms leaf_338_fourth_N_t12950
#print axioms lemma10_small_L_338_split_t12950

/-- LEAF. p. 24, Case L ≤ qT and (3.38). -/
theorem lemma10_small_L_338 :
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 :=
  lemma10_small_L_338_split_t12950

/-- LEAF. p. 24, Case L ≤ qT and (3.39). -/
theorem lemma10_small_L_339 :
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by sorry

/-- `LongSup` on the large part of a family, from `lemma10_reflection_sup` and `T₀ ≤ MN`. -/
theorem longSup_of_reflection {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) {Ml Nl Ll : ℝ → ℝ}
    {𝒮 : ℝ → Set Cfg} (hprod : ∀ x, Ml x * Nl x * Ll x = x)
    (hstd : ∀ x, ∀ c ∈ 𝒮 x, c.Std x) (hlarge : ∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x)
    (hMN : ∃ X1 : ℝ, ∀ x, X1 ≤ x → T0 x ≤ Ml x * Nl x) : LongSup c1 c2 Ll 𝒮 := by
  obtain ⟨K, hK, hrefl⟩ := lemma10_reflection_sup c1 c2 hc1 hc2
  obtain ⟨X1, hX1⟩ := hMN
  refine ⟨1, K, max X1 1, ?_⟩
  intro x hx c hc e he
  have hx1 : X1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 1 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hws, hq, -, hT, -⟩ := hstd x c hc
  have hq' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq
  have hlt := hlarge x c hc
  have hF : 2 ≤ Ll x := by nlinarith
  have hT0 : 1 ≤ T0 x := Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx2) _)
  have hprodge : 1 ≤ Ml x * Nl x := hT0.trans (hX1 x hx1)
  have hLx : Ll x ≤ x := by
    have h := hprod x
    nlinarith
  have hlog : Real.log (Ll x) ≤ L x := Real.log_le_log (by linarith) hLx
  obtain ⟨hne, heq⟩ := hrefl (Ll x) c hF hq hT hlt e he (hws e he).1
  rw [Real.rpow_one]
  refine ⟨fun h => (hne h).trans (mul_le_mul_of_nonneg_left hlog hK), fun h => (heq h).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hK

/-- Lemma 10 as repaired by U-1609. CONDITIONAL ON its four OPEN leaves in this file. -/
theorem lemma10_decomposed : Lemma10Repaired := by
  rcases lemma10_large_L with ⟨ε0_1, h_ε0_1, h_large⟩
  rcases lemma10_small_L_338 with ⟨ε0_2, h_ε0_2, h_small_338⟩
  rcases lemma10_small_L_339 with ⟨ε0_3, h_ε0_3, h_small_339⟩
  use min ε0_1 (min ε0_2 ε0_3)
  refine ⟨by positivity, fun ε hε1 hε2 => ?_⟩
  intro A0 B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 h_fam_ok h_prod h_c h_or h_MN A hA

  have h_large_spec := h_large ε hε1 (lt_of_lt_of_le hε2 (min_le_left _ _)) A0 B c1 c2 M N Ml Nl Ll (fun x => {c ∈ 𝒮 x | (c.q : ℝ) * c.T < Ll x}) hc1 hc2 h_fam_ok h_prod (fun x c hc => h_c x c hc.1) (fun x c hc => hc.2) h_or h_MN
    (longSup_of_reflection hc1 hc2 h_prod (fun x c hc => (h_c x c hc.1).1) (fun x c hc => hc.2) h_MN) A hA
  have h_small_338_spec := h_small_338 ε hε1 (lt_of_lt_of_le hε2 (le_trans (min_le_right _ _) (min_le_left _ _))) A0 B c1 c2 M N Ml Nl Ll (fun x => {c ∈ 𝒮 x | Ll x ≤ (c.q : ℝ) * c.T ∧ max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)}) hc1 hc2 h_fam_ok h_prod (fun x c hc => h_c x c hc.1) (fun x c hc => hc.2.2) (fun x c hc => hc.2.1) A hA
  have h_small_339_spec := h_small_339 ε hε1 (lt_of_lt_of_le hε2 (le_trans (min_le_right _ _) (min_le_right _ _))) A0 B c1 c2 M N Ml Nl Ll (fun x => {c ∈ 𝒮 x | Ll x ≤ (c.q : ℝ) * c.T ∧ max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)}) hc1 hc2 h_fam_ok h_prod (fun x c hc => h_c x c hc.1) (fun x c hc => hc.2.2) (fun x c hc => hc.2.1) A hA

  rcases h_large_spec with ⟨C1, X01, h1⟩
  rcases h_small_338_spec with ⟨C2, X02, h2⟩
  rcases h_small_339_spec with ⟨C3, X03, h3⟩

  use max C1 (max C2 C3), max 1 (max X01 (max X02 X03))
  intro x hx c hc
  have hx_ge_1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_ge_0 : 0 ≤ x := le_trans (by norm_num) hx_ge_1

  have hx1 : X01 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx2 : X02 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hx3 : X03 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))

  have hL_ge_0 : 0 ≤ L x := Real.log_nonneg hx_ge_1
  have H_pos : 0 ≤ x ^ (1 / 2 : ℝ) / L x ^ A := by positivity

  have h_eq_C1 : C1 * (x ^ (1 / 2 : ℝ) / L x ^ A) = C1 * x ^ (1 / 2 : ℝ) / L x ^ A := by ring
  have h_eq_C2 : C2 * (x ^ (1 / 2 : ℝ) / L x ^ A) = C2 * x ^ (1 / 2 : ℝ) / L x ^ A := by ring
  have h_eq_C3 : C3 * (x ^ (1 / 2 : ℝ) / L x ^ A) = C3 * x ^ (1 / 2 : ℝ) / L x ^ A := by ring
  have h_eq_C_max : max C1 (max C2 C3) * (x ^ (1 / 2 : ℝ) / L x ^ A) = max C1 (max C2 C3) * x ^ (1 / 2 : ℝ) / L x ^ A := by ring

  by_cases hL : (c.q : ℝ) * c.T < Ll x
  · have hc_large : c ∈ {c ∈ 𝒮 x | (c.q : ℝ) * c.T < Ll x} := ⟨hc, hL⟩
    have h_ineq := h1 x hx1 c hc_large
    have h_max : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
    have h_mul := mul_le_mul_of_nonneg_right h_max H_pos
    rw [h_eq_C1, h_eq_C_max] at h_mul
    exact le_trans h_ineq h_mul
  · have hL_le : Ll x ≤ (c.q : ℝ) * c.T := not_lt.mp hL
    cases h_or x with
    | inl h_338 =>
      have hc_small : c ∈ {c ∈ 𝒮 x | Ll x ≤ (c.q : ℝ) * c.T ∧ max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)} := ⟨hc, hL_le, h_338⟩
      have h_ineq := h2 x hx2 c hc_small
      have h_max : C2 ≤ max C1 (max C2 C3) := le_trans (le_max_left _ _) (le_max_right _ _)
      have h_mul := mul_le_mul_of_nonneg_right h_max H_pos
      rw [h_eq_C2, h_eq_C_max] at h_mul
      exact le_trans h_ineq h_mul
    | inr h_339 =>
      have hc_small : c ∈ {c ∈ 𝒮 x | Ll x ≤ (c.q : ℝ) * c.T ∧ max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)} := ⟨hc, hL_le, h_339⟩
      have h_ineq := h3 x hx3 c hc_small
      have h_max : C3 ≤ max C1 (max C2 C3) := le_trans (le_max_right _ _) (le_max_right _ _)
      have h_mul := mul_le_mul_of_nonneg_right h_max H_pos
      rw [h_eq_C3, h_eq_C_max] at h_mul
      exact le_trans h_ineq h_mul

end LeanLab.BakerHarmanPintz1997

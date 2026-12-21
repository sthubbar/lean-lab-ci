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

/-! The reflection step, moved here from `SPLIT_lemma10_reflection_sup` so the sealed leaf
below closes. CONDITIONAL ON the cited `DecompJ883.fgm_bound`. -/
namespace Refl11338

set_option maxHeartbeats 2000000


/-! ### Private helpers: Abel summation on a block, and the dyadic prefix chain. -/

/-- Abel summation: a nonnegative decreasing weight costs only its initial value when all partial
sums of the inner sum are bounded. Verbatim from `Decomp90.abel_bound`, copied because this file
may not import that module. -/
private theorem abel_bound' (w : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) {B : ℝ}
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
private lemma norm_cpow_half {t : ℝ} {x : ℝ} (hx : 0 < x) :
    ‖(((x : ℝ)) : ℂ) ^ (-(half t))‖ = x ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(half t)).re = -1 / 2 := by simp [half]; norm_num
  rw [hre]

/-- The shift identity behind summation by parts on a block of naturals. -/
private theorem sum_shift_Ioc {a : ℕ} {M : Type*} [AddCommMonoid M] (v : ℕ → M) (k : ℕ) :
    (∑ i ∈ range k, v (a + 1 + i)) = ∑ n ∈ Ioc a (a + k), v n := by
  conv_rhs => rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  rw [show a + k + 1 - (a + 1) = k by omega]

/-- Abel summation on a block `Ioc a b` with weight `n ^ (-1/2)`, the bound on prefix sums being
taken from the start `a` of the block. -/
private theorem abel_block {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℂ) {B : ℝ}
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
    rw [sum_shift_Ioc f k]
    exact hsum k hk
  have h := abel_bound' w (fun i => f (a + 1 + i)) (b - a) hB hw hanti hsub
  have heq : (∑ i ∈ range (b - a), w i • f (a + 1 + i)) =
      ∑ n ∈ Ioc a b, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n := by
    rw [sum_shift_Ioc (fun n => ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) (b - a),
      Nat.add_sub_of_le hab]
  rw [heq] at h
  exact h

/-- The dyadic prefix chain: if the unweighted sum has bounded partial sums inside every dyadic
window `[N·2^k, N·2^(k+1)]`, then from `⌊N⌋` up to `N·2^K` it is bounded by `(K+1)` times that
bound. -/
private theorem dyadic_prefix (a : ℕ) (N : ℝ) (hN : 0 < N) (ha : a = ⌊N⌋₊) (f : ℕ → ℂ) (Q : ℝ)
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
private theorem reflect_nonprincipal_bound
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
    exact dyadic_prefix A (c1 * F) hN0 (by rw [hA]) f Q hQ0 hblock K0 v hv hvv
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
  have habel := abel_block hBA f (by positivity) hsum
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
theorem leaf_reflection_nonprincipal :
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
      rw [norm_mul, hnc, norm_cpow_half (t := e.1) (by exact_mod_cast hn1)]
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
    have hmain := reflect_nonprincipal_bound c1 c2 F hc1 hc2 hF hbig hC.le hq hT hqT hle K0 hK0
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
private lemma cpow_half_eq (tt : ℝ) {y : ℝ} (hy : 0 < y) :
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
private lemma norm_cpow_phase (tt : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (-(tt : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : (-(tt : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero]

/-- The mismatch between the stepped weight `n ^ (-1/2)` and the exact weight `y ^ (-1/2)`
across `(A, B]` is at most `A ^ (-1/2)`. -/
private lemma principal_mismatch (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (tt : ℝ) :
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
      rw [cpow_half_eq tt hy0]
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
      rw [hg, norm_mul, norm_cpow_phase tt hy0, mul_one, Complex.norm_real, Real.norm_eq_abs,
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
      ← sum_shift_Ioc (fun n : ℕ =>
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
private lemma tiling (f : ℝ → ℂ) (N0 v : ℕ) (hv : N0 ≤ v)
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
private theorem reflect_principal_bound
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
    rw [norm_cpow_phase t (by linarith)]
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
      refine tiling g M ⌊u⌋₊ hMv ?_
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
    exact dyadic_prefix A (c1 * F) hN0 (by rw [hA]) z (Q + 1) (by linarith) hzblock K0 v hv hvv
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
  have habel := abel_block hBA z (by positivity) hsum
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
      rw [hg, Complex.real_smul, hcast, cpow_half_eq t (y := (n : ℝ)) (by exact_mod_cast hn)]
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
  have hmis := principal_mismatch A B (by rw [hA]; exact_mod_cast Nat.le_floor (n := 1) (by simpa using hbig)) hBA t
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
        rw [norm_cpow_half (t := t) (by linarith)]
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
        rw [norm_cpow_half (t := t) (by linarith)]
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
      norm_cpow_half (by exact_mod_cast hBpos)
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
theorem leaf_reflection_principal_error :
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
          norm_cpow_half (t := e.1) (by exact_mod_cast hn1)]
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
            norm_cpow_half (t := e.1) hy0]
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
    have hmain := reflect_principal_bound c1 c2 F hc1 hc2 hF hbig hC.le hq hT hqT hle K0 hK0 hfgm'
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
theorem leaf_reflection_polar_size :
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

/-- `lemma10_reflection_sup`, verbatim. CONDITIONAL ON `leaf_reflection_nonprincipal`,
`leaf_reflection_principal_error` and `leaf_reflection_polar_size`. -/
theorem lemma10_reflection_sup_split :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      (e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F) ∧
      (e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        K * (Real.log F + F ^ (1 / 2 : ℝ) / (1 + |e.1|))) := by
  intro c1 c2 hc1 hc2
  obtain ⟨K1, hK1, h1⟩ := leaf_reflection_nonprincipal c1 c2 hc1 hc2
  obtain ⟨K2, hK2, h2⟩ := leaf_reflection_principal_error c1 c2 hc1 hc2
  obtain ⟨K3, hK3, h3⟩ := leaf_reflection_polar_size c1 c2 hc1 hc2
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

end Refl11338

/-- LEAF, OPEN. p. 24, the reflection step, reference 24 eq. (21), with the polar term of `χ₀` the
print omits. It should follow from `DecompJ883.fgm_bound` by partial summation over dyadic blocks. -/
theorem lemma10_reflection_sup :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      (e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F) ∧
      (e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        K * (Real.log F + F ^ (1 / 2 : ℝ) / (1 + |e.1|))) := by
  exact Refl11338.lemma10_reflection_sup_split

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
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by sorry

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
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by sorry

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

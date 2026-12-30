import LeanLab.LPZ2007.Density637837GrahamSquarefree
import Mathlib.NumberTheory.AbelSummation

/-!
Graham 1978, pages 91 and 92, displays 21 and 22. Abel summation
converts the squarefree count into the logarithmically weighted inner sum.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory ArithmeticFunction

/-- Abel summation transfers a uniform counting error to a nonnegative increasing weight. -/
private theorem graham_abel_weighted_count_error {a b D E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (c : ℕ → ℝ) (f f' : ℝ → ℝ)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hf0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf'0 : ∀ x ∈ Set.Icc a b, 0 ≤ f' x)
    (hE : ∀ x ∈ Set.Icc a b, |(∑ k ∈ Icc 0 ⌊x⌋₊, c k) - D * x| ≤ E) :
    |(∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - D * ∫ x in a..b, f x| ≤ 2 * E * f b := by
  let S (x : ℝ) := ∑ k ∈ Icc 0 ⌊x⌋₊, c k
  let R (x : ℝ) := S x - D * x
  have hfi : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hfi' : IntervalIntegrable f volume a b :=
    hfi.intervalIntegrable_of_Icc hab
  have hf'i : IntervalIntegrable f' volume a b :=
    hf'.intervalIntegrable_of_Icc hab
  have hd' : IntegrableOn (deriv f) (Set.Icc a b) :=
    hf'.integrableOn_Icc.congr_fun (fun x hx => (hd x hx).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c ha hab
    (fun x hx => (hd x hx).differentiableAt) hd'
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) =
    f b * S b - f a * S a - ∫ x in Set.Ioc a b, deriv f x * S x at habel
  rw [← intervalIntegral.integral_of_le hab] at habel
  have hds :
      (∫ x in a..b, deriv f x * S x) = ∫ x in a..b, f' x * S x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    change deriv f x * S x = f' x * S x
    rw [(hd x hx').deriv]
  rw [hds] at habel
  have hS : IntervalIntegrable (fun x => f' x * S x) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha hf'.integrableOn_Icc
  have hxf' : IntervalIntegrable (fun x => x * f' x) volume a b :=
    (continuous_id.continuousOn.mul hf').intervalIntegrable_of_Icc hab
  have hprod (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun t => t * f t) (f x + x * f' x) x := by
    have hx' : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    convert (hasDerivAt_id x).mul (hd x hx') using 1 <;> first | rfl | simp
  have hparts := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hfi'.add hxf')
  rw [intervalIntegral.integral_add hfi' hxf'] at hparts
  have hRi : IntervalIntegrable (fun x => f' x * R x) volume a b := by
    have h := hS.sub (hxf'.const_mul D)
    convert h using 1
    ext x
    dsimp [R]
    ring
  have hRsplit :
      (∫ x in a..b, f' x * R x) =
        (∫ x in a..b, f' x * S x) - D * (∫ x in a..b, x * f' x) := by
    rw [show (fun x => f' x * R x) = fun x => f' x * S x - D * (x * f' x) by
      funext x
      dsimp [R]
      ring,
      intervalIntegral.integral_sub hS (hxf'.const_mul D), intervalIntegral.integral_const_mul]
  have hfint :
      (∫ x in a..b, f' x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by simpa [Set.uIcc_of_le hab] using hx)) hf'i
  have hRiBound :
      |∫ x in a..b, f' x * R x| ≤ (f b - f a) * E := by
    rw [← hfint, ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    apply intervalIntegral.integral_mono_on hab hRi.norm (hf'i.mul_const E)
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf'0 x hx)]
    exact mul_le_mul_of_nonneg_left (hE x hx) (hf'0 x hx)
  have hrewrite :
      (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - D * (∫ x in a..b, f x) =
        f b * R b - f a * R a - ∫ x in a..b, f' x * R x := by
    rw [habel, hRsplit]
    dsimp [R]
    linear_combination (-D) * hparts
  rw [hrewrite]
  have hfa := hf0 a ⟨le_rfl, hab⟩
  have hfb := hf0 b ⟨hab, le_rfl⟩
  calc
    _ ≤ |f b * R b - f a * R a| + |∫ x in a..b, f' x * R x| := abs_sub _ _
    _ ≤ (f b * E + f a * E) + (f b - f a) * E := by
      apply add_le_add _ hRiBound
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hfa, abs_of_nonneg hfb]
      exact add_le_add (mul_le_mul_of_nonneg_left (hE b ⟨hab, le_rfl⟩) hfb)
        (mul_le_mul_of_nonneg_left (hE a ⟨le_rfl, hab⟩) hfa)
    _ = _ := by ring

/-- The logarithmic squarefree inner sum in Graham's display 22 has its integral main term. -/
theorem graham_squarefree_double_log_error (r : ℕ) (hr : 0 < r) {a b M : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : max a b ≤ M) :
    let D : ℝ := (6 / Real.pi ^ 2) * (∏ p ∈ r.primeFactors, ((p : ℝ) / (p + 1)))
    let G (x : ℝ) := x * ((Real.log (x / a) - 1) * (Real.log (x / b) - 1) + 1)
    |(∑ n ∈ (Ioc ⌊max a b⌋₊ ⌊M⌋₊).filter (fun n => n.Coprime r),
        (moebius n : ℝ) ^ 2 * Real.log ((n : ℝ) / a) * Real.log ((n : ℝ) / b)) -
      D * (G M - G (max a b))| ≤
      2 * (3 * (∑ e ∈ r.divisors, (Real.sqrt (e : ℝ))⁻¹) + |D|) * Real.sqrt M *
        (Real.log (M / a) * Real.log (M / b)) := by
  intro D G
  let L := max a b
  let c (n : ℕ) := if n.Coprime r then (moebius n : ℝ) ^ 2 else 0
  let f (x : ℝ) := Real.log (x / a) * Real.log (x / b)
  let f' (x : ℝ) := x⁻¹ * (Real.log (x / a) + Real.log (x / b))
  let W := ∑ e ∈ r.divisors, (Real.sqrt (e : ℝ))⁻¹
  have hL : 1 ≤ L := ha.trans (le_max_left _ _)
  have hM1 : 1 ≤ M := hL.trans hM
  have hW : 0 ≤ W := sum_nonneg fun _ _ => by positivity
  have hdlog {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => Real.log (t / w)) x⁻¹ x := by
    have h := (Real.hasDerivAt_log (div_ne_zero hx.ne' hw.ne')).comp x
      ((hasDerivAt_id x).div_const w)
    convert h using 1
    · rfl
    · field_simp [hx.ne', hw.ne']
  have hpos (x : ℝ) (hx : x ∈ Set.Icc L M) : 0 < x :=
    zero_lt_one.trans_le (hL.trans hx.1)
  have hlog₁ (x : ℝ) (hx : x ∈ Set.Icc L M) : 0 ≤ Real.log (x / a) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr ((le_max_left a b).trans hx.1))
  have hlog₂ (x : ℝ) (hx : x ∈ Set.Icc L M) : 0 ≤ Real.log (x / b) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr ((le_max_right a b).trans hx.1))
  have hf (x : ℝ) (hx : x ∈ Set.Icc L M) : HasDerivAt f (f' x) x := by
    convert (hdlog (by linarith : 0 < a) (hpos x hx)).mul
      (hdlog (by linarith : 0 < b) (hpos x hx)) using 1
    dsimp [f']
    ring
  have hf'c : ContinuousOn f' (Set.Icc L M) := by
    intro x hx
    have hc := ((hdlog (by linarith : 0 < a) (hpos x hx)).continuousAt.add
      (hdlog (by linarith : 0 < b) (hpos x hx)).continuousAt)
    exact (((continuousAt_id.inv₀ (hpos x hx).ne').mul hc)).continuousWithinAt
  have hcount (x : ℝ) (hx : x ∈ Set.Icc L M) :
      |(∑ k ∈ Icc 0 ⌊x⌋₊, c k) - D * x| ≤ (3 * W + |D|) * Real.sqrt M := by
    have h : |(∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => n.Coprime r), (moebius n : ℝ) ^ 2) -
      (⌊x⌋₊ : ℝ) * D| ≤ 3 * Real.sqrt (⌊x⌋₊ : ℝ) * W := by
      simpa only [D, W, mul_assoc] using graham_coprime_squarefree_count ⌊x⌋₊ r hr
    have hx0 := (hpos x hx).le
    have hfloor : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx0))]
      linarith [Nat.lt_floor_add_one x]
    have hroot : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt ((Nat.floor_le hx0).trans hx.2)
    have hroot1 : 1 ≤ Real.sqrt M := by
      exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)).mpr (by simpa using hM1)
    have hc0 : c 0 = 0 := by simp [c]
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊), hc0, zero_add]
    change |(∑ k ∈ Ioc 0 ⌊x⌋₊, if k.Coprime r then (moebius k : ℝ) ^ 2 else 0) - D * x| ≤ _
    rw [← sum_filter]
    calc
      _ ≤ |(∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => n.Coprime r), (moebius k : ℝ) ^ 2) -
              (⌊x⌋₊ : ℝ) * D| + |D * ((⌊x⌋₊ : ℝ) - x)| := by
        convert abs_sub_le
          (∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => n.Coprime r), (moebius k : ℝ) ^ 2)
          ((⌊x⌋₊ : ℝ) * D) (D * x) using 2
        ring_nf
      _ ≤ (3 * W + |D|) * Real.sqrt M := by
        rw [abs_mul]
        have hfloor' := mul_le_mul_of_nonneg_left hfloor (abs_nonneg D)
        nlinarith [mul_le_mul_of_nonneg_right hroot hW,
          mul_le_mul_of_nonneg_left hroot1 (abs_nonneg D)]
  have h :=
    graham_abel_weighted_count_error (a := L) (b := M) (D := D)
      (E := (3 * W + |D|) * Real.sqrt M) (by linarith) hM c f f' hf hf'c
      (fun x hx => mul_nonneg (hlog₁ x hx) (hlog₂ x hx))
      (fun x hx => mul_nonneg (inv_nonneg.mpr (hpos x hx).le) (add_nonneg (hlog₁ x hx) (hlog₂ x hx)))
      hcount
  have hG (x : ℝ) (hx : x ∈ Set.uIcc L M) : HasDerivAt G (f x) x := by
    have hx' : x ∈ Set.Icc L M := by simpa only [Set.uIcc_of_le (show L ≤ M from hM)] using hx
    have h₁ := (hdlog (by linarith : 0 < a) (hpos x hx')).sub_const 1
    have h₂ := (hdlog (by linarith : 0 < b) (hpos x hx')).sub_const 1
    convert (hasDerivAt_id x).mul ((h₁.mul h₂).add_const 1) using 1
    · rfl
    · simp only [f, Pi.mul_apply, id_eq, one_mul]
      field_simp [(hpos x hx').ne']
      ring
  have hfc : ContinuousOn f (Set.Icc L M) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (hfc.intervalIntegrable_of_Icc hM)
  rw [hint] at h
  dsimp only [L, W, f, c] at h
  simp_rw [mul_ite, mul_zero, ← sum_filter] at h
  convert h using 1
  · congr 2
    exact sum_congr rfl fun _ _ => by ring
  · ring

end LeanLab.LPZ2007.SplitDensity837

/-
P0088 page 22, the definition of f1 before display 80 and its use in display 81.
The full real interval kernel has an interior singularity. With the cutoff
set by two prime squares of size at least four, the kernel is integrable.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LeanLab.KumchevLiu2007.Task791

open Filter MeasureTheory Set
open scoped Topology Interval

/-- P0088 page 22 before display 80. The literal reciprocal-log kernel
fails interval integrability on the full unit interval for any m above two.
On the right of 1/m it dominates a positive multiple of 1 divided by
u minus 1/m. -/
theorem printed_two_square_kernel_not_intervalIntegrable {m : ℝ} (hm : 2 < m) :
    ¬ IntervalIntegrable
      (fun u : ℝ => 1 / (Real.sqrt (u * (1 - u)) * Real.log (m * u) *
        Real.log (m * (1 - u)))) volume 0 1 := by
  let a := 1 / m
  let f := fun u : ℝ => 1 / (Real.sqrt (u * (1 - u)) * Real.log (m * u) *
    Real.log (m * (1 - u)))
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by positivity
  have ha : a < 1 / 2 := (div_lt_iff₀ hm0).mpr (by linarith)
  intro hf
  have fint : IntegrableOn f (Ioc a (1 / 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hf).mono_set
      (Ioc_subset_Ioc ha0.le (by norm_num))
  have hscaled : IntegrableOn (fun u => (m * Real.log m) * f u) (Ioc a (1 / 2)) :=
    fint.const_mul _
  have hdom : ∀ u ∈ Ioc a (1 / 2), ‖(u - a)⁻¹‖ ≤ (m * Real.log m) * f u := by
    intro u hu
    have hu0 : 0 < u := ha0.trans hu.1
    have hu1 : u < 1 := by linarith [hu.2]
    have hmu : 1 < m * u := by
      have hh := (div_lt_iff₀ hm0).mp hu.1
      linarith
    have hmv : 1 < m * (1 - u) := by
      have h := mul_le_mul_of_nonneg_left hu.2 hm0.le
      linarith
    have hlogu := Real.log_pos hmu
    have hlogv := Real.log_pos hmv
    have hlogu' := Real.log_le_sub_one_of_pos (by linarith : 0 < m * u)
    have hlogv' : Real.log (m * (1 - u)) ≤ Real.log m :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hroot : Real.sqrt (u * (1 - u)) ≤ 1 := by
      calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u - 1/2)])
        _ = 1 := Real.sqrt_one
    let D := Real.sqrt (u * (1 - u)) * Real.log (m * u) * Real.log (m * (1 - u))
    have hD : 0 < D := by
      dsimp [D]
      positivity [sub_pos.mpr hu1]
    have hupper : D ≤ (m * Real.log m) * (u - a) := by
      calc
        _ ≤ 1 * (m * u - 1) * Real.log m :=
          mul_le_mul (mul_le_mul hroot hlogu' hlogu.le zero_le_one) hlogv' hlogv.le (by positivity)
        _ = _ := by
          dsimp [a]
          field_simp
    have hud : 0 < u - a := sub_pos.mpr hu.1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hud.le)]
    change (u - a)⁻¹ ≤ (m * Real.log m) * (1 / D)
    calc
      _ = 1 / (u - a) := (one_div _).symm
      _ ≤ (m * Real.log m) / D := by
        apply (div_le_div_iff₀ hud hD).mpr
        simpa only [one_mul] using hupper
      _ = _ := by rw [mul_one_div]
  have hinv : IntegrableOn (fun u => (u - a)⁻¹) (Ioc a (1 / 2)) :=
    hscaled.mono' ((measurable_id.sub measurable_const).inv.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hdom))
  have hloc := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hinv
  have ha_mem : a ∈ uIcc a (1 / 2) := by
    rw [uIcc_of_le ha.le]
    exact ⟨le_rfl, ha.le⟩
  exact ((intervalIntegrable_sub_inv_iff.mp hloc).resolve_left ha.ne) ha_mem

/-- P0088 page 22 before display 80. The two-square kernel is interval
integrable on the range where the two component squares are each at
least four. If their sum is m, the corresponding limits for u are
four over m and one minus four over m. -/
theorem two_square_kernel_intervalIntegrable_of_prime_cutoff {m : ℝ} (hm : 8 < m) :
    IntervalIntegrable
      (fun u : ℝ => 1 / (Real.sqrt (u * (1 - u)) * Real.log (m * u) *
        Real.log (m * (1 - u)))) volume (4 / m) (1 - 4 / m) := by
  let a := 4 / m
  let J := uIcc a (1 - a)
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by positivity
  have ha : a < 1 / 2 := (div_lt_iff₀ hm0).mpr (by linarith)
  have hmem (u : ℝ) (hu : u ∈ J) : a ≤ u ∧ a ≤ 1 - u := by
    change u ∈ uIcc a (1 - a) at hu
    rw [uIcc_of_le (by linarith)] at hu
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hmu u (hu : u ∈ J) : 1 < m * u := by
    have h := (div_le_iff₀ hm0).mp (hmem u hu).1
    linarith
  have hmv u (hu : u ∈ J) : 1 < m * (1 - u) := by
    have h := (div_le_iff₀ hm0).mp (hmem u hu).2
    linarith
  have h₁ : ContinuousOn (fun u : ℝ => Real.log (m * u)) J :=
    (continuous_const.mul continuous_id).continuousOn.log
      (fun u hu => show m * u ≠ 0 from by linarith [hmu u hu])
  have h₂ : ContinuousOn (fun u : ℝ => Real.log (m * (1 - u))) J :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.log
      (fun u hu => show m * (1 - u) ≠ 0 from by linarith [hmv u hu])
  have hroot : ContinuousOn (fun u : ℝ => Real.sqrt (u * (1 - u))) J :=
    (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
  have hD : ∀ u : ℝ, u ∈ J → 0 < Real.sqrt (u * (1 - u)) * Real.log (m * u) *
      Real.log (m * (1 - u)) := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := hmem u hu
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (ha0.trans_le hlo) (ha0.trans_le hhi)))
      (Real.log_pos (hmu u hu))) (Real.log_pos (hmv u hu))
  exact (continuousOn_const.div ((hroot.mul h₁).mul h₂)
    (fun u hu => (hD u hu).ne')).intervalIntegrable

/-- P0088 page 22 after display 81. The full period integral of the
two fitted sums selects exactly the terms m1 plus m2 squared equal to n.
The statement takes the two finite weight functions as arguments. -/
theorem display81_fourier_identity (W V : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2),
      (∑ m ∈ W, f m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))) *
      (∑ k ∈ V, g k * fourier ((k ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))) *
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ))) =
      ∑ m ∈ W, ∑ k ∈ V, if m + k ^ 2 = n then f m * g k else 0 := by
  let F : ℕ → ℕ → ℝ → ℂ := fun m k β => f m * g k *
    fourier ((m : ℤ) + ((k ^ 2 : ℕ) : ℤ) - (n : ℤ)) (β : AddCircle (1 : ℝ))
  have hexpand (β : ℝ) :
      (∑ m ∈ W, f m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))) *
      (∑ k ∈ V, g k * fourier ((k ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))) *
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) =
        ∑ m ∈ W, ∑ k ∈ V, F m k β := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [F]
    rw [sub_eq_add_neg, fourier_add, fourier_add]
    ring
  have hcont (m k : ℕ) : Continuous (F m k) :=
    continuous_const.mul ((fourier _).continuous.comp (AddCircle.continuous_mk' 1))
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum V (fun k _ => hcont m k)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hcont m k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [F]
  rw [intervalIntegral.integral_const_mul, BlockSplit628.fourier_interval_integral]
  have hfreq : (m : ℤ) + ((k ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 ↔ m + k ^ 2 = n := by omega
  by_cases hm : m + k ^ 2 = n
  · rw [ite_eq_left (hfreq.mpr hm), ite_eq_left hm, mul_one]
  · rw [ite_eq_right (fun h => hm (hfreq.mp h)), ite_eq_right hm, mul_zero]

/-- P0088 page 22 before display 80 and after display 82.
The two-square kernel with the prime cutoff has the needed lower
bound of order inverse log squared. The middle half of the interval
already gives this bound. -/
theorem two_square_kernel_lower_of_prime_cutoff {m : ℝ} (hm : 16 ≤ m) :
    1 / (2 * Real.log m ^ 2) ≤
      ∫ u in (4 / m)..(1 - 4 / m),
        1 / (Real.sqrt (u * (1 - u)) * Real.log (m * u) *
          Real.log (m * (1 - u))) := by
  let a := 4 / m
  let f := fun u : ℝ => 1 / (Real.sqrt (u * (1 - u)) * Real.log (m * u) *
    Real.log (m * (1 - u)))
  change 1 / (2 * Real.log m ^ 2) ≤ ∫ u in a..(1 - a), f u
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by positivity
  have ha : a ≤ 1 / 4 := (div_le_iff₀ hm0).mpr (by linarith)
  have hlog : 0 < Real.log m := Real.log_pos (by linarith)
  have hf : IntervalIntegrable f volume a (1-a) :=
    two_square_kernel_intervalIntegrable_of_prime_cutoff (by linarith)
  have hfmid : IntervalIntegrable f volume (1/4) (3/4) := by
    apply hf.mono_set
    rw [uIcc_of_le (by linarith : a ≤ 1 - a), uIcc_of_le (by norm_num : (1/4 : ℝ) ≤ 3/4)]
    exact Icc_subset_Icc ha (by linarith)
  have hdata (u : ℝ) (hu : u ∈ Icc a (1-a)) :
      0 < u ∧ 0 < 1 - u ∧ 1 < m * u ∧ 1 < m * (1 - u) := by
    have huv : a ≤ 1 - u := by linarith [hu.2]
    have hmu := (div_le_iff₀ hm0).mp hu.1
    have hmv := (div_le_iff₀ hm0).mp huv
    exact ⟨ha0.trans_le hu.1, ha0.trans_le huv, by linarith, by linarith⟩
  have hnonneg (u : ℝ) (hu : u ∈ Icc a (1-a)) : 0 ≤ f u := by
    obtain ⟨hu0, hv0, hmu, hmv⟩ := hdata u hu
    dsimp [f]
    positivity [Real.log_pos hmu, Real.log_pos hmv]
  have hmid (u : ℝ) (hu : u ∈ Icc (1/4 : ℝ) (3/4)) : 1 / Real.log m ^ 2 ≤ f u := by
    have h : u ∈ Icc a (1-a) := Icc_subset_Icc ha (by linarith) hu
    obtain ⟨hu0, hv0, hmu, hmv⟩ := hdata u h
    have hlogu := Real.log_pos hmu
    have hlogv := Real.log_pos hmv
    have hlogu' : Real.log (m * u) ≤ Real.log m :=
      Real.log_le_log (by linarith) (by nlinarith [hu.2])
    have hlogv' : Real.log (m * (1-u)) ≤ Real.log m :=
      Real.log_le_log (by linarith) (by nlinarith [hu.1])
    have hroot : Real.sqrt (u * (1-u)) ≤ 1 := by
      calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u - 1/2)])
        _ = _ := Real.sqrt_one
    rw [show f u = 1 / (Real.sqrt (u * (1-u)) * Real.log (m * u) *
      Real.log (m * (1-u))) by rfl]
    apply one_div_le_one_div_of_le (by positivity [hlogu, hlogv])
    rw [pow_two]
    have hprod := mul_le_mul hroot hlogu' hlogu.le (by norm_num : (0 : ℝ) ≤ 1)
    exact (mul_le_mul hprod hlogv' hlogv.le (by positivity)).trans_eq (by ring)
  have hle := intervalIntegral.integral_mono_on (by norm_num : (1/4 : ℝ) ≤ 3/4)
    (intervalIntegrable_const (c := 1 / Real.log m ^ 2)) hfmid hmid
  have hext := intervalIntegral.integral_mono_interval ha (by norm_num : (1/4 : ℝ) ≤ 3/4)
    (by linarith : (3/4 : ℝ) ≤ 1 - a)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu =>
      hnonneg u (Ioc_subset_Icc_self hu))) hf
  refine (le_of_eq ?_).trans (hle.trans hext)
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- P0088 page 22 before display 80 and after display 82.
With the prime cutoff the two-square kernel integral is bounded by
a constant times inverse log squared. A short edge contributes a
power saving and both logarithms are large in the middle. -/
theorem two_square_kernel_upper_of_prime_cutoff :
    ∀ᶠ m : ℝ in atTop,
      (∫ u in (4 / m)..(1 - 4 / m),
        1 / (Real.sqrt (u * (1 - u)) * Real.log (m * u) *
          Real.log (m * (1 - u)))) ≤
        (32 + 16 / Real.log 4) / Real.log m ^ 2 := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (16 : ℝ)] with m hsmall hm
  let S := Real.sqrt m
  let a := 4 / m
  let b := 1 / S
  let L := Real.log m
  let f := fun u : ℝ => 1 / (Real.sqrt (u * (1-u)) * Real.log (m * u) *
    Real.log (m * (1-u)))
  change (∫ u in a..(1-a), f u) ≤ (32 + 16 / Real.log 4) / L ^ 2
  have hm0 : 0 < m := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hS4 : 4 ≤ S := (Real.le_sqrt (by norm_num) hm0.le).mpr (by linarith)
  have hS0 : 0 < S := by linarith
  have hS2 : S ^ 2 = m := Real.sq_sqrt hm0.le
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    apply (div_le_div_iff₀ hm0 hS0).mpr
    rw [← hS2]
    nlinarith [mul_nonneg hS0.le (show 0 ≤ S - 4 by linarith)]
  have hb : b ≤ 1 / 2 := (div_le_iff₀ hS0).mpr (by linarith)
  have ha : a ≤ 1 / 2 := hab.trans hb
  have ha' : a ≤ 1-a := by linarith
  have hhalf : (1/2 : ℝ) ≤ 1-a := by linarith
  have hf : IntervalIntegrable f volume a (1-a) :=
    two_square_kernel_intervalIntegrable_of_prime_cutoff (by linarith)
  have hfleft : IntervalIntegrable f volume a (1/2) := by
    apply hf.mono_set
    rw [uIcc_of_le ha, uIcc_of_le ha']
    exact Icc_subset_Icc le_rfl hhalf
  have hfright : IntervalIntegrable f volume (1/2) (1-a) := by
    apply hf.mono_set
    rw [uIcc_of_le hhalf, uIcc_of_le ha']
    exact Icc_subset_Icc ha le_rfl
  have hfa : IntervalIntegrable f volume a b := by
    apply hfleft.mono_set
    rw [uIcc_of_le hab, uIcc_of_le ha]
    exact Icc_subset_Icc le_rfl hb
  have hfb : IntervalIntegrable f volume b (1/2) := by
    apply hfleft.mono_set
    rw [uIcc_of_le hb, uIcc_of_le ha]
    exact Icc_subset_Icc hab le_rfl
  have hsymmetric (u : ℝ) : f u = f (1-u) := by
    unfold f
    rw [sub_sub_cancel, mul_comm u (1-u)]
    ring
  have hsym : (∫ u in (1/2 : ℝ)..(1-a), f u) = ∫ u in a..(1/2 : ℝ), f u := by
    calc
      _ = ∫ u in (1/2 : ℝ)..(1-a), f (1-u) :=
        intervalIntegral.integral_congr (fun u _ => hsymmetric u)
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left f 1, sub_sub_cancel]
        norm_num
  have hparts : (∫ u in a..(1-a), f u) =
      2 * ((∫ u in a..b, f u) + ∫ u in b..(1/2 : ℝ), f u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hfleft hfright, hsym,
      ← intervalIntegral.integral_add_adjacent_intervals hfa hfb]
    ring
  have hlogS : Real.log S = L / 2 := by
    dsimp [S, L]
    rw [Real.sqrt_eq_rpow, Real.log_rpow hm0]
    ring
  have hdata (u : ℝ) (hu : u ∈ Icc a (1/2)) :
      Real.sqrt u / 2 ≤ Real.sqrt (u * (1-u)) ∧
      Real.log 4 ≤ Real.log (m * u) ∧ L / 2 ≤ Real.log (m * (1-u)) := by
    have hu0 := ha0.trans_le hu.1
    have hs : 1/2 ≤ Real.sqrt (1-u) := (Real.le_sqrt (by norm_num)
      (by linarith [hu.2])).mpr (by linarith [hu.2])
    have hmu := (div_le_iff₀ hm0).mp hu.1
    have hmv : S ≤ m * (1-u) := by
      have hmv : m / 2 ≤ m * (1-u) :=
        (mul_le_mul_of_nonneg_left (by linarith [hu.2] : (1/2 : ℝ) ≤ 1-u) hm0.le) |>.trans_eq'
          (by ring)
      have hh : S ≤ m / 2 := by
        rw [← hS2]
        nlinarith [mul_nonneg hS0.le (show 0 ≤ S - 2 by linarith)]
      exact hh.trans hmv
    refine ⟨?_, Real.log_le_log (by norm_num) (by linarith), ?_⟩
    · rw [Real.sqrt_mul hu0.le, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg u)
    · rw [← hlogS]
      exact Real.log_le_log hS0 hmv
  have hpt (u : ℝ) (hu : u ∈ Icc a (1/2)) (d : ℝ) (hd : 0 < d)
      (hdu : d ≤ Real.log (m*u)) : f u ≤ (4 / (d * L)) * u ^ (-(1/2 : ℝ)) := by
    have hu0 := ha0.trans_le hu.1
    have hroot0 := Real.sqrt_pos.mpr hu0
    obtain ⟨hroot, _, hv⟩ := hdata u hu
    let D := Real.sqrt (u*(1-u)) * Real.log (m*u) * Real.log (m*(1-u))
    have hD : Real.sqrt u / 2 * d * (L/2) ≤ D :=
      mul_le_mul (mul_le_mul hroot hdu hd.le (Real.sqrt_nonneg _))
        hv (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (hd.trans_le hdu).le)
    calc
      _ ≤ 1 / (Real.sqrt u / 2 * d * (L/2)) :=
        one_div_le_one_div_of_le (by positivity) hD
      _ = _ := by
        rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
        field_simp [hroot0.ne', hd.ne', hL.ne']
        ring
  have hptmid (u : ℝ) (hu : u ∈ Icc b (1/2)) :
      f u ≤ (8 / L ^ 2) * u ^ (-(1/2 : ℝ)) := by
    have hSle : S ≤ m * u := by
      have hh := mul_le_mul_of_nonneg_left hu.1 hm0.le
      change m * (1 / S) ≤ m * u at hh
      have hre : S ^ 2 * (1/S) = S := by field_simp [hS0.ne']
      rw [← hS2, hre] at hh
      simpa only [hS2] using hh
    have hlog : L / 2 ≤ Real.log (m * u) := by
      rw [← hlogS]
      exact Real.log_le_log hS0 hSle
    apply (hpt u (Icc_subset_Icc hab le_rfl hu) (L/2) (by positivity) hlog).trans_eq
    field_simp [hL.ne']
    ring
  have hpow (c : ℝ) (hc : 0 ≤ c) :
      (∫ u in (0 : ℝ)..c, u ^ (-(1/2 : ℝ))) = 2 * Real.sqrt c := by
    rw [integral_rpow (Or.inl (by norm_num)), show -(1/2 : ℝ) + 1 = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_zero, sub_zero]
    ring
  have hcompare {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (K : ℝ) (hK : 0 ≤ K)
      (hf' : IntervalIntegrable f volume u v)
      (hpt' : ∀ x ∈ Icc u v, f x ≤ K * x ^ (-(1/2 : ℝ))) :
      (∫ x in u..v, f x) ≤ K * (2 * Real.sqrt v) := by
    have hInt {a b : ℝ} : IntervalIntegrable
        (fun x => K * x ^ (-(1/2 : ℝ))) volume a b :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2 : ℝ))).const_mul _
    calc
      _ ≤ ∫ x in u..v, K * x ^ (-(1/2 : ℝ)) :=
        intervalIntegral.integral_mono_on huv hf' hInt hpt'
      _ ≤ ∫ x in (0 : ℝ)..v, K * x ^ (-(1/2 : ℝ)) :=
        intervalIntegral.integral_mono_interval hu huv le_rfl
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx =>
            mul_nonneg hK (Real.rpow_nonneg hx.1.le _))) hInt
      _ = _ := by rw [intervalIntegral.integral_const_mul, hpow v (hu.trans huv)]
  have hsmall' : L ≤ m ^ (1/4 : ℝ) := by
    rw [Real.rpow_one, Real.norm_of_nonneg hL.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _), one_mul] at hsmall
    exact hsmall
  have hsqrtb : Real.sqrt b = (m ^ (1/4 : ℝ))⁻¹ := by
    dsimp [b, S]
    rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le]
    norm_num
  have hLa : (∫ u in a..b, f u) ≤ 8 / (Real.log 4 * L ^ 2) := by
    have hpt' u (hu : u ∈ Icc a b) :
        f u ≤ (4 / (Real.log 4 * L)) * u ^ (-(1/2 : ℝ)) := by
      have hu' := Icc_subset_Icc le_rfl hb hu
      exact hpt u hu' _ h4 (hdata u hu').2.1
    refine (hcompare ha0.le hab _ (by positivity) hfa hpt').trans ?_
    have hSml := inv_anti₀ hL hsmall'
    rw [hsqrtb]
    calc
      _ ≤ (4 / (Real.log 4 * L)) * (2 * L⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSml (by norm_num)) (by positivity)
      _ = _ := by field_simp [h4.ne', hL.ne']; ring
  have hLb : (∫ u in b..(1/2 : ℝ), f u) ≤ 16 / L ^ 2 := by
    refine (hcompare hb0.le hb _ (by positivity) hfb hptmid).trans ?_
    have hs := Real.sqrt_le_sqrt (show (1/2 : ℝ) ≤ 1 by norm_num)
    rw [Real.sqrt_one] at hs
    calc
      _ ≤ (8 / L ^ 2) * (2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
      _ = _ := by ring
  rw [hparts]
  calc
    _ ≤ 2 * (8 / (Real.log 4 * L ^ 2) + 16 / L ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hLa hLb) (by norm_num)
    _ = _ := by field_simp [h4.ne', hL.ne']; ring

end LeanLab.KumchevLiu2007.Task791

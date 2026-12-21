import LeanLab.ChenDoubleSieve.Task587SharpTail
import LeanLab.BHP1997.BuchstabIntegral517

/-!
P0069 page 53. The rough contribution to the upper Buchstab density grows near the
left endpoint of the dyadic interval. The bounds use the delay equation and
rational logarithm and integral enclosures.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open LeanLab.ChenDoubleSieve
open Wu04Functional
open scoped Topology

/-- The quotient rule applied to the Buchstab delay equation. -/
private theorem upper_buchstab_delay_slope {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {u : ℝ} (hu : 2 < u) : HasDerivAt ω ((ω (u - 1) - ω u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hquot := (hω.2.2 u hu).fun_div (hasDerivAt_id u) hu0
  have heq : ω =ᶠ[𝓝 u] (fun t => t * ω t / t) := by
    filter_upwards [eventually_ne_nhds hu0] with t ht
    field_simp
  convert hquot.congr_of_eventuallyEq heq using 1
  dsimp
  field_simp

/-- Page 53, the Buchstab function in the density display. The values at the delayed
argument and at the original argument are separated on this rational interval. -/
theorem upper_buchstab_strip_bounds {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {u : ℝ} (hu : u ∈ Set.Icc (94 / 25 : ℝ) (377 / 100)) :
    (56714 / 100000 : ℝ) ≤ ω (u - 1) ∧ ω u ≤ (5612 / 10000 : ℝ) := by
  constructor
  · have hlogLeft : (565313 / 1000000 : ℝ) ≤ Real.log (44 / 25) := by
      refine le_trans ?_ (Wu04Integral.log_bounds 8 (y := 44 / 25) (by norm_num)).1
      norm_num [Wu04Integral.logLower, Finset.sum_range_succ]
    have hlogRight : (570979 / 1000000 : ℝ) ≤ Real.log (177 / 100) := by
      refine le_trans ?_ (Wu04Integral.log_bounds 8 (y := 177 / 100) (by norm_num)).1
      norm_num [Wu04Integral.logLower, Finset.sum_range_succ]
    have hLeft : 0 ≤ 377 - 100 * u := by linarith [hu.2]
    have hRight : 0 ≤ 100 * u - 376 := by linarith [hu.1]
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (x := (44 / 25 : ℝ)) (y := (177 / 100 : ℝ)) (by norm_num) (by norm_num)
      hLeft hRight (by ring : (377 - 100 * u) + (100 * u - 376) = 1)
    simp only [smul_eq_mul] at hlog
    rw [show (377 - 100 * u) * (44 / 25) + (100 * u - 376) * (177 / 100) = u - 2 by
      ring] at hlog
    have hl := mul_le_mul_of_nonneg_left hlogLeft hLeft
    have hr := mul_le_mul_of_nonneg_left hlogRight hRight
    rw [Wu04Buchstab.formula_two_three hω ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      le_div_iff₀ (by linarith [hu.1])]
    rw [show u - 1 - 1 = u - 2 by ring]
    linarith only [hl, hr, hlog, hu.1, hu.2]
  · have hcert : Burst9Psi2.jUpperSum (69 / 25) 16 ≤ (94787 / 1000000 : ℚ) := by
      decide +kernel
    have hJ := Burst9Psi2.J_upper_of_cert (by norm_num) (by norm_num) hcert
    norm_num at hJ
    have hlog : Real.log (69 / 25 : ℝ) ≤ 1015231 / 1000000 := by
      refine (Wu04Integral.log_bounds 12 (y := 69 / 25) (by norm_num)).2.trans ?_
      norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
    have hformula := Task587.buchstab_three_four_formula hω
      (u := 94 / 25) (by norm_num)
    rw [show (94 / 25 : ℝ) - 1 = 69 / 25 by norm_num] at hformula
    have hbase : ω (94 / 25) ≤ (561176 / 1000000 : ℝ) := by
      linarith only [hformula, hJ, hlog]
    have hdelay := Task587.delay_affine_upper hω (by norm_num) hu.1 hbase
      (fun t ht => Wu04Buchstab.buchstab_le_5671433 hω (by linarith [ht.1]))
    have hline : (94 / 25 : ℝ) * (561176 / 1000000) +
        (u - 94 / 25) * (5671433 / 10000000) ≤ u * (5612 / 10000) := by
      linarith only [hu.2]
    exact le_of_mul_le_mul_left (hdelay.trans hline) (by linarith [hu.1])

/-- Page 53, the rough term in the upper density display. For every permitted value
of the sieve exponent, increasing the total exponent from one increases the rough
term by at least 0.022 times the increment. -/
theorem upper_buchstab_scaled_growth {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {c s : ℝ} (hcl : (26562249 / 10 ^ 8 : ℝ) ≤ c)
    (hcu : c ≤ 106249 / 400000) (hs : s ∈ Set.Icc (1 : ℝ) (1001 / 1000)) :
    (22 / 1000 : ℝ) * (s - 1) ≤ ω (s / c) / c - ω (1 / c) / c := by
  have hInc : ∀ a ∈ Set.Icc (94 / 25 : ℝ) (377 / 100),
      ∀ b ∈ Set.Icc (94 / 25 : ℝ) (377 / 100),
        a ≤ b → (39 / 25000 : ℝ) * (b - a) ≤ ω b - ω a := by
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ?_ ?_ ?_
    · exact hω.1.mono fun u hu => by change 1 ≤ u; linarith [hu.1]
    · intro u hu
      have hu' := interior_subset hu
      exact (upper_buchstab_delay_slope hω (u := u) (by linarith [hu'.1])).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      obtain ⟨hlo, hhi⟩ := upper_buchstab_strip_bounds hω hu'
      rw [(upper_buchstab_delay_slope hω (u := u) (by linarith [hu'.1])).deriv, le_div_iff₀ (by linarith [hu'.1])]
      linarith only [hlo, hhi, hu'.2]
  have hc : 0 < c := by linarith
  have hOne : 1 / c ∈ Set.Icc (94 / 25 : ℝ) (377 / 100) :=
    ⟨(le_div_iff₀ hc).mpr (by linarith), (div_le_iff₀ hc).mpr (by linarith)⟩
  have hS : s / c ∈ Set.Icc (94 / 25 : ℝ) (377 / 100) :=
    ⟨(le_div_iff₀ hc).mpr (by linarith [hs.1]), (div_le_iff₀ hc).mpr (by linarith [hs.2])⟩
  have hStep := hInc (1 / c) hOne (s / c) hS
    (div_le_div_of_nonneg_right hs.1 hc.le)
  have hcap : c ≤ (266 / 1000 : ℝ) := by linarith
  have hsq : c ^ 2 ≤ (266 / 1000 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ (266 / 1000 : ℝ) + c by positivity)]
  have hrate : (22 / 1000 : ℝ) ≤ (39 / 25000 : ℝ) / c ^ 2 :=
    (le_div_iff₀ (pow_pos hc 2)).mpr (by linarith only [hsq])
  calc
    _ ≤ ((39 / 25000 : ℝ) / c ^ 2) * (s - 1) :=
      mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hs.1)
    _ = ((39 / 25000 : ℝ) * (s / c - 1 / c)) / c := by field_simp <;> ring
    _ ≤ (ω (s / c) - ω (1 / c)) / c := div_le_div_of_nonneg_right hStep hc.le
    _ = _ := sub_div _ _ _

/-- Page 53, a signed increment bound for cells whose Buchstab arguments lie
in the second delay interval. The bound retains the sign of the delayed
reciprocal contribution. -/
theorem upper_buchstab_increment_two_three {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {l r u v : ℝ} (hl : 2 ≤ l) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hr : r ≤ 3) :
    let d := 1 / (r - 1) - (567144 / 1000000 : ℝ)
    min (d / l) (d / r) * (v - u) ≤ ω v - ω u := by
  dsimp only
  let d := 1 / (r - 1) - (567144 / 1000000 : ℝ)
  have hu : 2 ≤ u := hl.trans hlu
  have hD : ContinuousOn ω (Set.Icc u v) :=
    hω.1.mono fun _ ht => Set.mem_Ici.mpr ((show (1 : ℝ) ≤ 2 by norm_num).trans (hu.trans ht.1))
  have hDiff : DifferentiableOn ℝ ω (interior (Set.Icc u v)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (upper_buchstab_delay_slope hω (hu.trans_lt ht.1)).differentiableAt.differentiableWithinAt
  have hDeriv : ∀ t ∈ interior (Set.Icc u v), min (d / l) (d / r) ≤ deriv ω t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht2 : 2 < t := hu.trans_lt ht.1
    have ht3 : t ≤ 3 := ht.2.le.trans (hvr.trans hr)
    have hωprev : ω (t - 1) = 1 / (t - 1) :=
      hω.2.1 _ (by linarith) (by linarith)
    have hωnow := Wu04Buchstab.buchstab_le_567144 hω ht2.le
    have hrecip : 1 / (r - 1) ≤ 1 / (t - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [ht.2])
    have hdle : d ≤ ω (t - 1) - ω t := by
      rw [hωprev]
      exact sub_le_sub hrecip hωnow
    rw [(upper_buchstab_delay_slope hω ht2).deriv]
    refine le_trans ?_ (div_le_div_of_nonneg_right hdle (by linarith))
    by_cases hd : 0 ≤ d
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hd (by linarith) (ht.2.le.trans hvr))
    · refine (min_le_left _ _).trans ?_
      have h := div_le_div_of_nonneg_left (a := -d) (by linarith) (by linarith : 0 < l)
        (hlu.trans ht.1.le)
      simpa only [neg_div', neg_neg] using neg_le_neg h
  exact (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv hD hDiff hDeriv
    u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv

/-- Page 53, a uniform lower increment bound for the deleted integrand
when the Buchstab arguments are at least two. -/
theorem upper_buchstab_increment_above_two {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {l u v : ℝ} (hl : 2 ≤ l) (hlu : l ≤ u) (huv : u ≤ v) :
    -(67144 / 1000000 : ℝ) / l * (v - u) ≤ ω v - ω u := by
  have hu : 2 ≤ u := hl.trans hlu
  have hD : ContinuousOn ω (Set.Icc u v) :=
    hω.1.mono fun _ ht => Set.mem_Ici.mpr ((show (1 : ℝ) ≤ 2 by norm_num).trans (hu.trans ht.1))
  have hDiff : DifferentiableOn ℝ ω (interior (Set.Icc u v)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (upper_buchstab_delay_slope hω (hu.trans_lt ht.1)).differentiableAt.differentiableWithinAt
  have hDeriv : ∀ t ∈ interior (Set.Icc u v), -(67144 / 1000000 : ℝ) / l ≤ deriv ω t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht2 : 2 < t := hu.trans_lt ht.1
    have hlo := LowerShortC165.buchstab_half_le hω (show 1 ≤ t - 1 by linarith)
    have hhi := Wu04Buchstab.buchstab_le_567144 hω ht2.le
    rw [(upper_buchstab_delay_slope hω ht2).deriv]
    calc
      _ ≤ -(67144 / 1000000 : ℝ) / t := by
        have h := div_le_div_of_nonneg_left (a := (67144 / 1000000 : ℝ)) (by norm_num)
          (by linarith : 0 < l) (hlu.trans ht.1.le)
        simpa only [neg_div] using neg_le_neg h
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv hD hDiff hDeriv
    u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv

/-- Page 53, a lower increment bound from the reciprocal part of the deleted
profile. It also holds if the later argument crosses two. -/
theorem upper_buchstab_increment_from_reciprocal {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {u v : ℝ} (hu : 1 ≤ u) (hu2 : u ≤ 2) (huv : u ≤ v) :
    -(v - u) / u ^ 2 ≤ ω v - ω u := by
  have hu0 : 0 < u := by linarith
  have hrecip (w : ℝ) (huw : u ≤ w) (hw : w ≤ 2) :
      -(w - u) / u ^ 2 ≤ ω w - ω u := by
    have hw0 : 0 < w := hu0.trans_le huw
    rw [hω.2.1 w (hu.trans huw) hw, hω.2.1 u hu hu2]
    calc
      _ ≤ -(w - u) / (u * w) := by
        have h := div_le_div_of_nonneg_left (a := w - u) (sub_nonneg.mpr huw)
          (pow_pos hu0 2) (show u ^ 2 ≤ u * w by
            rw [pow_two]; exact mul_le_mul_of_nonneg_left huw hu0.le)
        simpa only [neg_div] using neg_le_neg h
      _ = _ := by field_simp <;> ring
  rcases le_total v 2 with hv | hv
  · exact hrecip v huv hv
  · have hh := hrecip 2 hu2 le_rfl
    have hhigh := upper_buchstab_increment_above_two hω
      (l := 2) (u := 2) (v := v) le_rfl le_rfl hv
    have hu_sq : u ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu2 2
    have hconst : -(1 : ℝ) / u ^ 2 ≤ -(67144 / 1000000 : ℝ) / 2 := by
      calc
        _ ≤ -(1 : ℝ) / (2 : ℝ) ^ 2 := by
          have h := div_le_div_of_nonneg_left (a := (1 : ℝ)) (by norm_num) (pow_pos hu0 2) hu_sq
          simpa only [neg_div] using neg_le_neg h
        _ ≤ _ := by norm_num
    have h := mul_le_mul_of_nonneg_right hconst (sub_nonneg.mpr hv)
    have hjoin : -(v - u) / u ^ 2 =
        -(2 - u) / u ^ 2 + (-(1 : ℝ) / u ^ 2) * (v - 2) := by ring
    linarith only [hh, hhigh, h, hjoin]

end LeanLab.BHP1997.DecompC165d

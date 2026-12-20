import LeanLab.AlmostPrimeSums.Decomp1527a
import LeanLab.AlmostPrimeSums.RosserComparison759

/-!
AI wrote this Lean code. Goldbach is open.
The higher even Rosser comparison with the second stopping term removed.
-/

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Finset Real BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a
open LeanLab.AlmostPrimeSums.RosserDelay759

/-- The second continuous stopping coefficient on the range two through
four. Nathanson p. 246, the displayed evaluation following equation 9.20.
No approximation outside that parameter range is asserted. -/
noncomputable def rosserSecondModel326 (u : ℝ) : ℝ :=
  (u - 3 * log (u - 1) + 3 * log 3 - 4) / u

/-- The explicit second continuous coefficient is nonnegative on the
paper range. Nathanson p. 246, positivity following equation 9.17.
The proof uses the standard logarithm tangent inequality. -/
theorem rosserSecondModel_nonneg326 {u : ℝ} (hu : 2 ≤ u) (_hu4 : u ≤ 4) :
    0 ≤ rosserSecondModel326 u := by
  have hu1 : 0 < u - 1 := by linarith
  have hh := log_le_sub_one_of_pos (div_pos hu1 (by norm_num : (0 : ℝ) < 3))
  rw [log_div hu1.ne' (by norm_num)] at hh
  apply div_nonneg _ (by linarith : 0 ≤ u)
  nlinarith

/-- The explicit lower coefficient formula also holds at the endpoint two.
Derived endpoint check for Nathanson p. 266 Theorem 9.8. -/
theorem fsieve_eq_log_of_two_le326 {u : ℝ} (hu : 2 ≤ u) :
    fsieve u = 2 * exp eulerMascheroniConstant * log (u - 1) / u := by
  rcases eq_or_lt_of_le hu with he | he
  · subst u
    norm_num [fsieve]
  · exact ite_eq_right (not_le_of_gt he)

/-- The remaining lower continuous coefficient after the second term
is strictly positive on the full range two through four. This confirms
the sign of the higher even series in Nathanson p. 251 equation 9.28.
It uses the explicit formulas on pp. 246 and 266. -/
theorem lower_higher_coefficient_pos326 {u : ℝ} (hu : 2 ≤ u) (hu4 : u ≤ 4) :
    0 < 1 - fsieve u - rosserSecondModel326 u := by
  have hu0 : 0 < u := by linarith
  have hlog : log (u - 1) ≤ log 3 := log_le_log (by linarith) (by linarith)
  have hgamma := sieve_exp_gamma_bounds.1
  have hcoeff : 0 ≤ 2 * exp eulerMascheroniConstant - 3 := by linarith
  have hh := mul_le_mul_of_nonneg_left hlog hcoeff
  have hf := fsieve_four_lt_one
  rw [fsieve_four] at hf
  have hid : 1 - fsieve u - rosserSecondModel326 u =
      (4 - 3 * log 3 - (2 * exp eulerMascheroniConstant - 3) * log (u - 1)) / u := by
    rw [fsieve_eq_log_of_two_le326 hu]
    unfold rosserSecondModel326
    field_simp [hu0.ne']
    ring
  rw [hid]
  exact div_pos (by nlinarith) hu0

/-- The upper stopping profile after removal of the first boundary.
Below ratio three, the profile is transported from the cube endpoint.
Nathanson pp. 244 to 246 equations 9.14 to 9.20. -/
private noncomputable def higherOddProfile875 (E t : ℝ) : ℝ :=
  (jr1965F (max 3 (t - 1)) - 1) * (max 3 (t - 1) / (t - 1)) +
    E * (logScaleFactor759 t * upperLogWeight759 (t - 1))

/-- The profile for the higher odd child sum is continuous,
nonnegative and decreasing in the parent ratio. Derived from Nathanson
pp. 244 to 246 equations 9.14 to 9.20. -/
private theorem higherOddProfile_controls875 {E : ℝ} (hE : 0 ≤ E) :
    ContinuousOn (higherOddProfile875 E) (Set.Ici 2) ∧
    AntitoneOn (higherOddProfile875 E) (Set.Ici 2) ∧
    ∀ t ≥ 2, 0 ≤ higherOddProfile875 E t := by
  let r : ℝ → ℝ := fun t => t - 1
  let m : ℝ → ℝ := fun t => max 3 (r t)
  have hr : ∀ t ∈ Set.Ici (2 : ℝ), 0 < r t := by
    intro t ht
    dsimp [r]
    linarith [ht.out]
  have hmp : ∀ t : ℝ, 3 ≤ m t := fun _ => le_max_left _ _
  have hmone : Set.MapsTo m (Set.Ici 2) (Set.Ioi 0) := fun t _ => by
    exact Set.mem_Ioi.mpr (by linarith [hmp t])
  have hrr : Set.MapsTo r (Set.Ici 2) (Set.Ioi 0) := fun t ht => hr t ht
  have hdom : Set.Ici (2 : ℝ) ⊆ Set.Ioi 1 := fun t ht =>
    Set.mem_Ioi.mpr (by linarith [ht.out])
  have hrc : ContinuousOn r (Set.Ici 2) := by fun_prop
  have hmc : ContinuousOn m (Set.Ici 2) :=
    (show Continuous m by unfold m r; fun_prop).continuousOn
  have ha (t : ℝ) : 0 ≤ jr1965F (m t) - 1 := sub_nonneg.mpr (by
    simpa only [jr1965CommonLimit_eq_one759] using
      commonLimit_le_jr1965F (show 1 ≤ m t by linarith [hmp t]))
  have hb (t : ℝ) (ht : t ∈ Set.Ici 2) : 0 ≤ m t / r t :=
    div_nonneg (by linarith [hmp t]) (hr t ht).le
  have hmon (x y : ℝ) (hx : x ∈ Set.Ici 2) (hy : y ∈ Set.Ici 2) (hxy : x ≤ y) :
      m y / r y ≤ m x / r x := by
    dsimp only [m]
    rw [← max_div_div_right (hr y hy).le, ← max_div_div_right (hr x hx).le,
      div_self (hr y hy).ne', div_self (hr x hx).ne']
    exact max_le_max (div_le_div_of_nonneg_left (by norm_num)
      (hr x hx) (sub_le_sub_right hxy 1)) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (((continuousOn_jr1965F.comp hmc hmone).sub continuousOn_const).mul
      (hmc.div hrc fun t ht => (hr t ht).ne')).add ?_
    exact (((logScaleFactor759_controls.1.mono hdom).mul
      (upperLogWeight759_controls.1.comp hrc hrr)).const_mul E)
  · intro x hx y hy hxy
    apply add_le_add
    · exact mul_le_mul
        (sub_le_sub_right (antitoneOn_jr1965F (hmone hx) (hmone hy)
          (max_le_max le_rfl (sub_le_sub_right hxy 1))) 1)
        (hmon x y hx hy hxy) (hb y hy) (ha x)
    · apply mul_le_mul_of_nonneg_left _ hE
      exact mul_le_mul (logScaleFactor759_controls.2 (hdom hx) (hdom hy) hxy)
        (upperLogWeight759_controls.2 (hrr hx) (hrr hy) (sub_le_sub_right hxy 1))
        (upperLogWeight759_nonneg (hr y hy)) (logScaleFactor759_nonneg hx.out)
  · intro t ht
    exact add_nonneg (mul_nonneg (ha t) (hb t ht))
      (mul_nonneg hE (mul_nonneg (logScaleFactor759_nonneg ht)
        (upperLogWeight759_nonneg (hr t ht))))

/-- The second boundary has the explicit integral of its child profile
over the interval from the parent ratio to four. This is Nathanson
p. 246 equation 9.20 in the logarithmic ratio variable. -/
private theorem second_model_shift_integral875 {u : ℝ} (hu : 2 ≤ u) (hu4 : u ≤ 4) :
    (∫ t in u..(4 : ℝ), 3 / (t - 1) - 1) = u * rosserSecondModel326 u := by
  have hu1 : 0 < u - 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => 3 / (t - 1)) (Set.uIcc u 4) := by
    apply continuousOn_const.div (by fun_prop)
    rw [Set.uIcc_of_le hu4]
    intro t ht
    exact (show 0 < t - 1 by linarith [ht.1]).ne'
  have hdiv : (∫ t in u..(4 : ℝ), 3 / (t - 1)) = 3 * log (3 / (u - 1)) := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
    rw [show (∫ t in u..(4 : ℝ), (t - 1)⁻¹) = ∫ t in (u - 1)..((4 : ℝ) - 1), t⁻¹ from
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) 1]
    rw [integral_inv_of_pos hu1 (by norm_num)]
    norm_num [div_eq_mul_inv]
  rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const, hdiv,
    intervalIntegral.integral_const, smul_eq_mul, log_div (by norm_num) hu1.ne']
  unfold rosserSecondModel326
  field_simp [show u ≠ 0 by linarith]
  ring

/-- Integrating the higher child profile removes exactly the second
boundary coefficient from the lower Jurkat Richert model.
Nathanson pp. 245 to 246 equations 9.17 to 9.20. -/
private theorem higherOddProfile_integral875 {u v E : ℝ}
    (hu : 2 ≤ u) (hu4 : u ≤ 4) (hv : 4 ≤ v) (hE : 0 ≤ E) :
    (∫ t in u..v, higherOddProfile875 E t) ≤
      u * (1 - jr1965f u - rosserSecondModel326 u) +
        E * ((9999 / 10000 : ℝ) * u * lowerLogWeight759 u) := by
  let M := jrChild759 false E
  let H := higherOddProfile875 E
  let B : ℝ → ℝ := fun t => 3 / (t - 1) - 1
  have hM {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable M MeasureTheory.volume a b :=
    ((jrChild759_controls false hE).1.mono (by
      rw [Set.uIcc_of_le hab]
      exact fun t ht => ha.trans ht.1)).intervalIntegrable
  have hH {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable H MeasureTheory.volume a b :=
    ((higherOddProfile_controls875 hE).1.mono (by
      rw [Set.uIcc_of_le hab]
      exact fun t ht => ha.trans ht.1)).intervalIntegrable
  have hB : IntervalIntegrable B MeasureTheory.volume u 4 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.sub _ continuousOn_const
    apply continuousOn_const.div (by fun_prop)
    rw [Set.uIcc_of_le hu4]
    intro t ht
    exact (show 0 < t - 1 by linarith [ht.1]).ne'
  have hlo : (∫ t in u..(4 : ℝ), M t) =
      (∫ t in u..(4 : ℝ), H t) + (∫ t in u..(4 : ℝ), B t) := by
    rw [← intervalIntegral.integral_add (hH hu hu4) hB]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu4]
    intro t ht
    have ht4 : t - 1 ≤ 3 := by linarith [ht.2]
    have ht0 : t - 1 ≠ 0 := by linarith [hu, ht.1]
    dsimp [M, H, B, jrChild759, higherOddProfile875, jrResidual759, jrWeight759]
    rw [max_eq_left ht4, jr1965F_eq_of_le_three ht4,
      jr1965F_eq_of_le_three (le_refl (3 : ℝ))]
    field_simp [ht0]
    ring
  have hhi : (∫ t in (4 : ℝ)..v, M t) = ∫ t in (4 : ℝ)..v, H t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hv]
    intro t ht
    dsimp [M, H, jrChild759, higherOddProfile875, jrResidual759, jrWeight759]
    rw [max_eq_right (show 3 ≤ t - 1 by linarith [ht.1]),
      div_self (show t - 1 ≠ 0 by linarith [ht.1]), mul_one]
  have hsumM := intervalIntegral.integral_add_adjacent_intervals (hM hu hu4) (hM (by norm_num) hv)
  have hsumH := intervalIntegral.integral_add_adjacent_intervals (hH hu hu4) (hH (by norm_num) hv)
  have hmodel := jr1965_lower_child_integral_le759 u v E hu (hu4.trans hv) hE
  change (∫ t in u..v, M t) ≤ _ at hmodel
  have hsecond := second_model_shift_integral875 hu hu4
  change (∫ t in u..(4 : ℝ), B t) = _ at hsecond
  change (∫ t in u..v, H t) ≤ _
  linarith only [hlo, hhi, hsumM, hsumH, hmodel, hsecond]

/-- A child with its first term removed uses the ordinary upper estimate
at or above the cube threshold and the transported estimate below it.
The extra density factor is absorbed at the parent level.
Nathanson pp. 244 to 246 equations 9.14 to 9.20. -/
private theorem higherOddProfile_child875 (s : BoundingSieve) {K C D p : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 1 < D) (hL : 64 ≤ log D)
    (hp : 2 ≤ p) (ht : 2 ≤ log D / log p) (hd : LinearDensity s K)
    (hc : ∀ (D' z' : ℝ), 2 ≤ z' → 1 < D' → 1 ≤ log D' / log z' →
      RosserRecursion759.allStopping535 s true D' z' ≤ RosserRecursion759.prefixVolume535 s z' *
        (jrResidual759 true (log D' / log z') +
          C * log D' ^ (-(1 / 3 : ℝ)) * jrWeight759 true (log D' / log z'))) :
    RosserRecursion759.higherOdd535 s (D / p) p ≤ RosserRecursion759.prefixVolume535 s p *
      higherOddProfile875 ((1 + 6 * K) * (C + 6 * K * exp 3 * (jr1965F 3 - 1)) *
        log D ^ (-(1 / 3 : ℝ))) (log D / log p) := by
  let L := log D
  let t := L / log p
  let r := t - 1
  let G := logScaleFactor759 t
  let E := L ^ (-(1 / 3 : ℝ))
  let A := jr1965F 3 - 1
  let C' := (1 + 6 * K) * (C + 6 * K * exp 3 * A)
  let D' := D / p
  have hLp : 0 < L := log_pos hD
  have hp0 : 0 < p := by linarith
  have hlp : 0 < log p := log_pos (by linarith)
  have hlink := (le_div_iff₀ hlp).mp ht
  have hpD : p < D :=
    (log_lt_log_iff hp0 (by linarith : 0 < D)).mp (by linarith)
  have hD' : 1 < D' := (lt_div_iff₀ hp0).mpr (by simpa using hpD)
  have hl' : log D' = L - log p :=
    log_div (by linarith : D ≠ 0) hp0.ne'
  have hL' : L / 2 ≤ log D' := by rw [hl']; linarith
  have hr : 1 ≤ r := by dsimp [r, t, L]; linarith
  have hR : log D' / log p = r := by
    rw [hl', sub_div, div_self hlp.ne']
  have hE : 0 ≤ E := rpow_nonneg hLp.le _
  have hE1 : E ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by dsimp [L]; linarith) (by norm_num)
  have hG : 0 ≤ G := logScaleFactor759_nonneg ht
  have hG1 : 1 ≤ G := by
    unfold G logScaleFactor759
    exact Real.one_le_rpow ((le_div_iff₀ (by linarith : 0 < t - 1)).mpr (by linarith)) (by norm_num)
  have hA : 0 ≤ A := by
    apply sub_nonneg.mpr
    simpa only [jr1965CommonLimit_eq_one759] using
      commonLimit_le_jr1965F (by norm_num : (1 : ℝ) ≤ 3)
  have hbase : C + 6 * K * exp 3 * A ≤ C' := by
    dsimp [C']
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hC' : C ≤ C' := (le_add_of_nonneg_right (by positivity)).trans hbase
  have hv (z : ℝ) : 0 ≤ RosserRecursion759.prefixVolume535 s z :=
    Finset.prod_nonneg fun q hq =>
      (sub_pos.mpr (s.nu_lt_one_of_prime q
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))).le
  have hle (z : ℝ) : RosserRecursion759.higherOdd535 s D' z ≤ RosserRecursion759.allStopping535 s true D' z := by
    rw [RosserRecursion759.allStopping535_upper_eq_first_add]
    exact le_add_of_nonneg_left (RosserRecursion759.stopping535_nonneg s 0 D' z)
  have hscale : log D' ^ (-(1 / 3 : ℝ)) = E * G :=
    logScaleFactor759_mul_error (by linarith) hpD
  by_cases hhigh : 3 ≤ r
  · have hh := hc D' p hp hD' (by rw [hR]; exact hr)
    rw [hR, hscale] at hh
    refine (hle p).trans (hh.trans (mul_le_mul_of_nonneg_left ?_ (hv p)))
    change (jr1965F r - 1) + C * (E * G) * upperLogWeight759 r ≤
      (jr1965F (max 3 r) - 1) * (max 3 r / r) + (C' * E) * (G * upperLogWeight759 r)
    rw [max_eq_right hhigh, div_self (by linarith : r ≠ 0), mul_one]
    have hw := upperLogWeight759_nonneg (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right hC' (mul_nonneg hE (mul_nonneg hG hw))]
  · have hlow : r ≤ 3 := le_of_not_ge hhigh
    let w := exp (log D' / 3)
    have hwp : w ≤ p := by
      apply (log_le_log_iff (exp_pos _) hp0).mp
      rw [log_exp]
      have hh := (div_le_iff₀ hlp).mp (hR.symm ▸ hlow)
      linarith
    have hw2 : 2 ≤ w := by
      apply (log_le_log_iff (by norm_num : (0 : ℝ) < 2) (exp_pos _)).mp
      rw [log_exp]
      have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith [hL', hL]
    have hwD : w ^ 3 = D' := RosserRecursion759.rosser_first_threshold_cube D' (by linarith)
    have hwr : log D' / log w = 3 := by
      dsimp [w]
      rw [log_exp]
      field_simp [(log_pos hD').ne']
    have htransport := RosserRecursion759.higherOdd535_eq_cube_cutoff s D' p (by linarith) hp0.le
      (hwD ▸ pow_le_pow_left₀ (exp_pos _).le hwp 3)
    let δ := 3 * K / log D'
    let m := 3 / r
    have hm : 0 ≤ m := div_nonneg (by norm_num) (by linarith)
    have hδ : 0 ≤ δ := div_nonneg (by positivity) (log_pos hD').le
    have hinv : 1 / L ≤ E := by
      simpa only [rpow_neg_one, one_div, E] using
        (rpow_le_rpow_of_exponent_le (show 1 ≤ L by dsimp [L]; linarith)
          (show (-1 : ℝ) ≤ -(1 / 3 : ℝ) by norm_num))
    have hδE : δ ≤ 6 * K * E := calc
      δ ≤ (6 * K) / L := by
        dsimp [δ]
        rw [div_le_div_iff₀ (log_pos hD') hLp]
        nlinarith only [mul_nonneg hK (show 0 ≤ 2 * log D' - L by linarith)]
      _ ≤ _ := by simpa only [mul_one_div] using
        (mul_le_mul_of_nonneg_left hinv (show 0 ≤ 6 * K by positivity))
    have hδK : δ ≤ 6 * K := hδE.trans (mul_le_of_le_one_right (by positivity) hE1)
    have hprefix : RosserRecursion759.prefixVolume535 s w ≤ RosserRecursion759.prefixVolume535 s p * (m * (1 + δ)) := by
      have hratio : log p / log w = m := by
        dsimp only [w, m]
        rw [log_exp, ← hR]
        field_simp [hlp.ne', (log_pos hD').ne']
      have herror : K / log w = δ := by simp only [w, log_exp, δ]; ring
      rcases hwp.eq_or_lt with he | he
      · have hm1 : m = 1 := by rw [← hratio, he, div_self hlp.ne']
        rw [he, hm1, one_mul]
        exact le_mul_of_one_le_right (hv p) (by linarith)
      · have hb := RosserRecursion759.rosserIntervalBoundary_le_density326 s K w p hd hw2 he
        rw [RosserRecursion759.rosserIntervalBoundary_eq_sub326 s w p hwp, hratio, herror] at hb
        change RosserRecursion759.prefixVolume535 s w - RosserRecursion759.prefixVolume535 s p ≤ RosserRecursion759.prefixVolume535 s p * (_ - 1) at hb
        linarith only [hb]
    have hh := hc D' w hw2 hD' (by rw [hwr]; norm_num)
    rw [hwr, hscale] at hh
    have hW : jrWeight759 true 3 = exp (-3) := by
      norm_num [jrWeight759, upperLogWeight759]
    have hW' : upperLogWeight759 r = m * exp (-3) := by
      unfold upperLogWeight759 m
      rw [max_eq_right hlow]
      ring
    rw [hW] at hh
    change RosserRecursion759.allStopping535 s true D' w ≤ RosserRecursion759.prefixVolume535 s w * (A + C * (E * G) * exp (-3)) at hh
    rw [htransport]
    refine (hle w).trans (hh.trans ((mul_le_mul_of_nonneg_right hprefix
      (add_nonneg hA (by positivity))).trans ?_))
    change RosserRecursion759.prefixVolume535 s p * (m * (1 + δ)) * _ ≤
      RosserRecursion759.prefixVolume535 s p *
        ((jr1965F (max 3 r) - 1) * (max 3 r / r) + C' * E * (G * upperLogWeight759 r))
    rw [max_eq_left hlow, hW']
    rw [mul_assoc (RosserRecursion759.prefixVolume535 s p)]
    apply mul_le_mul_of_nonneg_left _ (hv p)
    let Q := G * (m * exp (-3))
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hGe : exp 3 * exp (-3) = 1 := by rw [← exp_add]; norm_num
    have hmq : A * m ≤ (exp 3 * A) * Q := calc
      _ ≤ G * (A * m) := le_mul_of_one_le_left (mul_nonneg hA hm) hG1
      _ = _ := by dsimp [Q]; linear_combination -(G * A * m) * hGe
    have hδ1 := (mul_le_mul_of_nonneg_right hδE (mul_nonneg hA hm)).trans
      (mul_le_mul_of_nonneg_left hmq (by positivity : 0 ≤ 6 * K * E))
    have hδ2 := mul_le_mul_of_nonneg_right hδK (mul_nonneg (mul_nonneg hC hE) hQ)
    have hbudget : C + 6 * K * C + 6 * K * exp 3 * A ≤ C' := by
      dsimp only [C']
      nlinarith only [mul_nonneg (show 0 ≤ 6 * K by positivity)
        (show 0 ≤ 6 * K * exp 3 * A by positivity)]
    have hcoeff := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hE hQ)
    change m * (1 + δ) * (A + C * (E * G) * exp (-3)) ≤ A * m + C' * E * Q
    dsimp [Q] at hδ1 hδ2 hcoeff ⊢
    nlinarith only [hδ1, hδ2, hcoeff]

set_option maxHeartbeats 1100000 in
/-- The higher even terms satisfy the lower profile with the second
boundary removed. Apply the linear sieve comparison at each child
cube cutoff and then sum against the dimension one density bound.
Nathanson pp. 244 to 246 equations 9.14 to 9.20, with the logarithmic
error from Iwaniec pp. 197 to 201. -/
theorem lower_higher_sum875 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ),
      2 < z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      (∑ p ∈ s.prodPrimes.primeFactors,
          s.nu p * RosserRecursion759.higherOdd535 s (D / p) p) /
          (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) ≤
        1 - fsieve (log D / log z) - rosserSecondModel326 (log D / log z) +
          C * log D ^ (-(1 / 3 : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hglobal⟩ := allStopping535_global_comparison759 K hK
  obtain ⟨L₁, _, hsmall⟩ := allStopping535_small_prime_relative759 K 1 hK one_pos
  let L₀ := max 4096 L₁
  let B := exp (2 * (log (L₀ / log 2) + K / log 2))
  let E₀ := L₀ ^ (-(1 / 3 : ℝ))
  let C' := (1 + 6 * K) * (C₀ + 6 * K * exp 3 * (jr1965F 3 - 1))
  let M := higherOddProfile875 C' 2
  let C := 1 + C' + 2 * K * (M + 1 + C') + B / E₀
  have hL₀ : 4096 ≤ L₀ := le_max_left _ _
  have hE₀ : 0 < E₀ := rpow_pos_of_pos (by linarith) _
  have hA : 0 ≤ jr1965F 3 - 1 := sub_nonneg.mpr (by
    simpa only [jr1965CommonLimit_eq_one759] using
      commonLimit_le_jr1965F (by norm_num : (1 : ℝ) ≤ 3))
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hM : 0 ≤ M := (higherOddProfile_controls875 hC').2.2 2 le_rfl
  have hB : 0 ≤ B := exp_nonneg _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro s z D hz hzD hDz hP hd
  let L := log D
  let u := L / log z
  let E := L ^ (-(1 / 3 : ℝ))
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  let f (p : ℕ) := s.nu p * RosserRecursion759.higherOdd535 s (D / p) p
  let T := 1 - fsieve u - rosserSecondModel326 u
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by nlinarith only [hz, hzD, sq_nonneg (z - 2)]
  have hD0 : 0 < D := by linarith
  have hL : 0 < L := log_pos hD
  have hlz : 0 < log z := log_pos (by linarith)
  have hzd : z ≤ D := (show z ≤ z ^ 2 by nlinarith).trans hzD
  have hu : 2 ≤ u := by
    apply (le_div_iff₀ hlz).mpr
    have hh := log_le_log (pow_pos hz0 2) hzD
    rw [log_pow] at hh
    exact_mod_cast hh
  have hu4 : u ≤ 4 := by
    apply (div_le_iff₀ hlz).mpr
    have hh := log_le_log hD0 hDz
    rw [log_pow] at hh
    exact_mod_cast hh
  have hT0 : 0 ≤ T := (lower_higher_coefficient_pos326 hu hu4).le
  have hT1 : T ≤ 1 := by
    dsimp [T]
    have hf : 0 ≤ fsieve u := by
      rw [fsieve_eq_log_of_two_le326 hu]
      exact div_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith))) (by linarith)
    linarith [rosserSecondModel_nonneg326 hu hu4]
  have hV : 0 < V := Finset.prod_pos fun p hp => sub_pos.mpr
    (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hfilter : s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z) =
      s.prodPrimes.primeFactors := Finset.filter_eq_self.mpr hP
  have hvol : RosserRecursion759.prefixVolume535 s z = V := by unfold RosserRecursion759.prefixVolume535; rw [hfilter]
  have hnu (p : ℕ) (hp : p ∈ s.prodPrimes.primeFactors) : 0 ≤ s.nu p :=
    (s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
  have hle (p : ℕ) : RosserRecursion759.higherOdd535 s (D / p) p ≤ RosserRecursion759.allStopping535 s true (D / p) p := by
    rw [RosserRecursion759.allStopping535_upper_eq_first_add]
    exact le_add_of_nonneg_left (RosserRecursion759.stopping535_nonneg s 0 (D / p) p)
  change (∑ p ∈ s.prodPrimes.primeFactors, f p) / V ≤ T + C * E
  apply (div_le_iff₀ hV).mpr
  by_cases hbounded : L ≤ L₀
  · have hsum : (∑ p ∈ s.prodPrimes.primeFactors, f p) ≤ RosserRecursion759.allStopping535 s false D z := by
      rw [RosserRecursion759.allStopping535_first_prime]
      simp only [Bool.false_eq_true, false_and, ite_false, zero_add, Bool.not_false, hfilter]
      exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hle p) (hnu p hp))
    have hbound := allStopping535_bounded_level759 K L₀ hK s z D false hz hzd hbounded hd
    rw [hvol] at hbound
    have hEE : E₀ ≤ E := rpow_le_rpow_of_nonpos hL hbounded (by norm_num)
    have hBC : B ≤ C * E := calc
      B = (B / E₀) * E₀ := by field_simp [hE₀.ne']
      _ ≤ C * E := mul_le_mul (le_add_of_nonneg_left (by positivity :
        0 ≤ 1 + C' + 2 * K * (M + 1 + C'))) hEE hE₀.le hC.le
    exact (hsum.trans hbound).trans (by
      change V * B ≤ (T + C * E) * V
      calc
        _ ≤ V * (T + C * E) :=
          mul_le_mul_of_nonneg_left (hBC.trans (le_add_of_nonneg_left hT0)) hV.le
        _ = _ := mul_comm ..)
  have hLg : L₀ ≤ L := le_of_not_ge hbounded
  let r := L ^ (1 / 6 : ℝ)
  let a := exp (L / (2 * r))
  let v := L / log a
  let δ := K / log a
  let H := higherOddProfile875 (C' * E)
  have hr : 4 ≤ r := by
    have h4 : (4096 : ℝ) ^ (1 / 6 : ℝ) = 4 := by
      rw [show (4096 : ℝ) = 4 ^ (6 : ℕ) by norm_num,
        ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [← h4]
    exact rpow_le_rpow (by norm_num) (hL₀.trans hLg) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hlogA : log a = L / (2 * r) := log_exp _
  have ha : 2 ≤ a := by
    have hrpow : r ^ (6 : ℕ) = L := by dsimp [r]; rw [← rpow_mul_natCast hL.le]; norm_num
    apply (log_le_log_iff (by norm_num : (0 : ℝ) < 2) (exp_pos _)).mp
    rw [hlogA, ← hrpow]
    have hfac : r ^ (6 : ℕ) / (2 * r) = r ^ (5 : ℕ) / 2 := by field_simp [hr0.ne']
    rw [hfac]
    have hl2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hr5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hr 5
    norm_num at hr5
    linarith
  have haz : a ≤ z := by
    apply (log_le_log_iff (exp_pos _) hz0).mp
    rw [hlogA, div_le_iff₀ (by positivity : 0 < 2 * r)]
    have hl := (div_le_iff₀ hlz).mp hu4
    nlinarith only [hl, mul_nonneg (show 0 ≤ 2 * r - 4 by linarith) hlz.le]
  have hv : v = 2 * r := by
    dsimp [v]
    rw [hlogA]
    field_simp [hL.ne', hr0.ne']
  have hv4 : 4 ≤ v := by rw [hv]; linarith
  have hlA : 0 < log a := log_pos (by linarith)
  have hδ : 0 ≤ δ := div_nonneg hK hlA.le
  have hE : 0 ≤ E := rpow_nonneg hL.le _
  have hL1 : 1 ≤ L := by linarith
  have hE1 : E ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hδE : δ ≤ 2 * K * E := by
    have hrE : r ≤ L * E := by
      have hadd := rpow_add hL (1 : ℝ) (-(1 / 3 : ℝ))
      rw [rpow_one] at hadd
      calc
        r ≤ L ^ (1 + -(1 / 3 : ℝ)) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L * E := hadd
    have hh := mul_le_mul_of_nonneg_left hrE (show 0 ≤ 2 * K by positivity)
    have he : δ = (2 * K * r) / L := by dsimp [δ]; rw [hlogA]; field_simp [hL.ne', hr0.ne']
    rw [he, div_le_iff₀ hL]
    nlinarith only [hh]
  have hHu : H u ≤ M := by
    have hc := higherOddProfile_controls875 hC'
    refine le_trans ?_ (hc.2.1 (by norm_num : (2 : ℝ) ∈ Set.Ici 2) hu hu)
    unfold H higherOddProfile875
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC' hE1)
      (mul_nonneg (logScaleFactor759_nonneg hu) (upperLogWeight759_nonneg (by linarith)))
  have hW : lowerLogWeight759 u ≤ 1 := by
    refine (lowerLogWeight759_controls.2 (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (show 0 < u by linarith) hu).trans ?_
    simp only [lowerLogWeight759, show (2 : ℝ) ≤ 3 by norm_num, ite_true]
    exact exp_le_one_iff.mpr (by norm_num)
  have hJR := jr1965f_eq_fsieve759 hu hu4
  have hInt := higherOddProfile_integral875 hu hu4 hv4 (mul_nonneg hC' hE)
  rw [hJR] at hInt
  have hInt' : (∫ t in u..v, H t) ≤ u * (T + C' * E) := by
    have hw := mul_le_mul_of_nonneg_right hW (show 0 ≤ (9999 / 10000 : ℝ) * u by positivity)
    have hwu : (9999 / 10000 : ℝ) * u * lowerLogWeight759 u ≤ u := by linarith
    exact hInt.trans (by linarith only [mul_le_mul_of_nonneg_left hwu (mul_nonneg hC' hE)])
  let P := s.prodPrimes.primeFactors
  have hsplit :
      (∑ p ∈ P, f p) = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a), f p) +
        ∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < z), f p := by
    have hA : P.filter (fun p : ℕ => (p : ℝ) < a) =
        P.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hpa⟩ => ⟨hp, hP p hp, hpa⟩, fun ⟨hp, _, hpa⟩ => ⟨hp, hpa⟩⟩
    have hZ : P.filter (fun p : ℕ => ¬ (p : ℝ) < a) =
        P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
      ext p
      simp only [Finset.mem_filter, not_lt]
      exact ⟨fun ⟨hp, hpa⟩ => ⟨hp, hpa, hP p hp⟩, fun ⟨hp, hpa, _⟩ => ⟨hp, hpa⟩⟩
    rw [← hA, ← hZ, Finset.sum_filter_add_sum_filter_not]
  have hSm : (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a), f p) ≤ V * E := by
    refine (Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hle p)
      (hnu p (Finset.mem_filter.mp hp).1))).trans ?_
    have hs := hsmall s true D a z hD0 ((le_max_right _ _).trans hLg)
      ha haz hz hzd (hu4.trans hr) hlogA.le hd
    rw [hvol, one_mul] at hs
    refine hs.trans (mul_le_of_le_one_right (mul_nonneg hV.le hE) ?_)
    exact (div_le_self (exp_nonneg _) (show 1 ≤ u by linarith)).trans
      (exp_le_one_iff.mpr (by linarith))
  have hBig : (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < z), f p) ≤
      V * (δ * H u + ((1 + δ) / u) * ∫ t in u..v, H t) := by
    have hdomain : Set.Icc u v ⊆ Set.Ici (2 : ℝ) := fun t ht => hu.trans ht.1
    obtain ⟨hcont, hmono, hnonneg⟩ := higherOddProfile_controls875 (mul_nonneg hC' hE)
    have hs := rosser_weighted_stopping_log_le759 s K a z L hK hd ha haz hL H
      (hcont.mono hdomain) (fun t ht => hnonneg t (hdomain ht)) (hmono.mono hdomain)
    change _ ≤ RosserRecursion759.prefixVolume535 s z * (δ * H u + ((1 + δ) * log z / L) * ∫ t in u..v, H t) at hs
    have hcoef : (1 + δ) * log z / L = (1 + δ) / u := by dsimp [u]; field_simp
    rw [hvol, hcoef] at hs
    refine (Finset.sum_le_sum (fun p hp => ?_)).trans hs
    obtain ⟨hpP, hpa, hpz⟩ := Finset.mem_filter.mp hp
    have hp2 : (2 : ℝ) ≤ p := ha.trans hpa
    have hlp : 0 < log (p : ℝ) := log_pos (by linarith)
    have hratio : 2 ≤ L / log (p : ℝ) := hu.trans
      (div_le_div_of_nonneg_left hL.le hlp (log_le_log (by linarith) hpz.le))
    have hchild := higherOddProfile_child875 s hK hC₀.le hD
      (by dsimp [L] at hLg; linarith) hp2 hratio hd
      (fun D' z' hz' hD' hr' => hglobal s true D' z' hz' hD' (fun _ => hr') (by simp) hd)
    refine (mul_le_mul_of_nonneg_left hchild (hnu p hpP)).trans_eq ?_
    rw [← mul_assoc]
    congr 2
    unfold RosserRecursion759.prefixVolume535
    congr 1
    ext q
    simp only [Finset.mem_filter, Nat.cast_lt]
  have hlargeInt : ((1 + δ) / u) * (∫ t in u..v, H t) ≤ (1 + δ) * (T + C' * E) := by
    refine (mul_le_mul_of_nonneg_left hInt' (div_nonneg (by positivity) (by linarith))).trans_eq ?_
    field_simp [show u ≠ 0 by linarith]
  have hsumE : δ * H u + (1 + δ) * (T + C' * E) + E ≤ T + C * E := by
    have hT' : T + C' * E ≤ 1 + C' := by
      linarith only [hT1, mul_le_of_le_one_right hC' hE1]
    have hd1 := mul_le_mul hδE hT' (add_nonneg hT0 (mul_nonneg hC' hE)) (by positivity : 0 ≤ 2 * K * E)
    have hd2 := (mul_le_mul_of_nonneg_left hHu hδ).trans (mul_le_mul_of_nonneg_right hδE hM)
    have hcE : (1 + C' + 2 * K * (M + 1 + C')) * E ≤ C * E :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hB hE₀.le)) hE
    nlinarith only [hd1, hd2, hcE]
  rw [hsplit]
  refine (add_le_add hSm (hBig.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hlargeInt _) hV.le))).trans ?_
  calc
    _ = (δ * H u + (1 + δ) * (T + C' * E) + E) * V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsumE hV.le

end LeanLab.AlmostPrimeSums.Decomp1527b

import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.KumchevLiu2007.P09NonprincipalOneWidthLeaves_t369

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Single-window reduction for the nonprincipal distinct semiprime term.
The logarithmic window and tail estimates also serve the principal case.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. A lab reduction for hypothesis A2.2 on page 5.
On the original integration interval, the change of variable
u equal to half the logarithm of t costs at least Y over two in the Jacobian.
Use the almost everywhere equality of the strict and closed windows from
Gallagher634. -/
theorem leaf_P09_log_window_interior {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ)
    (c : ℕ → ℂ) :
    (∫ u in (Real.log (Y / 4) / 2)..(Real.log Y / 2),
      ‖frequencyWindow (squareWindow Y) c (fun m => Real.log m)
        (Real.log (1 + δ) / 2) u‖ ^ 2) ≤ (2 / Y) * relativeSquareEnergy Y δ c := by
  let S := squareWindow Y
  let k := Real.log (1 + δ) / 2
  let a := Real.log (Y / 4) / 2
  let b := Real.log Y / 2
  let G (t : ℝ) := ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2
  let V (u : ℝ) := ‖frequencyWindow S c (fun m => Real.log m) k u‖ ^ 2
  have hk : 0 < k := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (by positivity) (by linarith)
  let f (u : ℝ) := Real.exp (2 * u)
  have hfa : f a = Y / 4 := by
    dsimp [f, a]
    rw [show 2 * (Real.log (Y / 4) / 2) = Real.log (Y / 4) by ring,
      Real.exp_log (by positivity)]
  have hfb : f b = Y := by
    dsimp [f, b]
    rw [show 2 * (Real.log Y / 2) = Real.log Y by ring, Real.exp_log hY]
  have hfmono : StrictMono f := fun x y hxy => Real.exp_lt_exp.mpr (by linarith)
  have himage : f '' Icc a b = Icc (Y / 4) Y := by
    rw [← hfa, ← hfb]
    exact (show Continuous f by dsimp [f]; fun_prop).continuousOn.image_Icc_of_monotoneOn
      hab (hfmono.monotone.monotoneOn _)
  have hderiv (u : ℝ) : HasDerivAt f (2 * f u) u := by
    have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    simpa only [f, mul_comm] using hd.exp
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Icc (fun u _ => (hderiv u).hasDerivWithinAt)
    (hfmono.monotone.monotoneOn (Icc a b)) G
  rw [himage] at hchange
  have hwin : (fun u => G (f u)) =ᵐ[volume] V := by
    filter_upwards [Task634.frequencyWindow_ae_strict S c (fun m => Real.log m) k] with u hu
    dsimp only [G, V]
    rw [hu]
    congr 2
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter]
    refine and_congr_right fun hm => ?_
    have hm0 : 0 < (m : ℝ) :=
      (half_pos (Real.sqrt_pos.mpr hY)).trans_le (Finset.mem_filter.mp hm).2.1
    have hs : (m : ℝ) ^ 2 = Real.exp (2 * Real.log m) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hm0]
    have hw : f u + δ * f u = Real.exp (2 * (u + k)) := by
      rw [show 2 * (u + k) = 2 * u + Real.log (1 + δ) by dsimp [k]; ring,
        Real.exp_add, Real.exp_log (by linarith)]
      dsimp [f]
      ring
    rw [hw, hs]
    dsimp only [f]
    rw [Real.exp_lt_exp, Real.exp_le_exp]
    constructor <;> rintro ⟨hl, hh⟩ <;> exact ⟨by linarith, by linarith⟩
  have hV : Integrable V :=
    integrable_frequencyWindow_energy S c (fun m => Real.log m) k
  have hVweighted : IntegrableOn (fun u => (2 * f u) * V u) (Icc a b) := by
    apply (hV.const_mul (2 * Y)).integrableOn.mono'
    · have hfcont : Continuous f := by dsimp [f]; fun_prop
      have hVi : IntegrableOn V (Icc a b) := hV.integrableOn
      exact (hfcont.const_mul (2 : ℝ)).aestronglyMeasurable.mul hVi.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
      have hfpos : 0 < f u := Real.exp_pos _
      have hfu : f u ≤ Y := hfb ▸ hfmono.monotone hu.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * f u * V u)]
      gcongr
  have hE : relativeSquareEnergy Y δ c = ∫ u in Icc a b, (2 * f u) * V u := by
    calc
      relativeSquareEnergy Y δ c = ∫ t in Icc (Y / 4) Y, G t := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        rfl
      _ = ∫ u in Icc a b, (2 * f u) * V u := by
        rw [hchange]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hwin] with u hu
        simp [smul_eq_mul, hu]
  have hlow : (∫ u in Icc a b, (2 * (Y / 4)) * V u) ≤ relativeSquareEnergy Y δ c := by
    rw [hE]
    refine setIntegral_mono_on (hV.const_mul (2 * (Y / 4))).integrableOn hVweighted
      measurableSet_Icc (fun u hu => ?_)
    have hfge : Y / 4 ≤ f u := hfa ▸ hfmono.monotone hu.1
    have hVnn : 0 ≤ V u := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) hVnn
  have hIcc : (∫ u in Icc a b, V u) = ∫ u in a..b, V u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hmain : (Y / 2) * (∫ u in a..b, V u) ≤ relativeSquareEnergy Y δ c := by
    have h1 : (∫ u in Icc a b, (2 * (Y / 4)) * V u) =
        (Y / 2) * (∫ u in Icc a b, V u) := by
      rw [integral_const_mul]
      congr 1
      ring
    rw [h1, hIcc] at hlow
    exact hlow
  change (∫ u in a..b, V u) ≤ (2 / Y) * relativeSquareEnergy Y δ c
  calc
    (∫ u in a..b, V u) = (2 / Y) * ((Y / 2) * (∫ u in a..b, V u)) := by
      field_simp [hY.ne']
    _ ≤ (2 / Y) * relativeSquareEnergy Y δ c :=
      mul_le_mul_of_nonneg_left hmain (by positivity)

private lemma card_Icc_floor_ceil_le_z4n8p {x y : ℝ} (hy0 : 0 ≤ y) (hxy : x ≤ y) :
    ((Finset.Icc ⌈x⌉₊ ⌊y⌋₊).card : ℝ) ≤ y - x + 1 := by
  by_cases h : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1
  · rw [Nat.card_Icc]
    have hsub : ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) =
        ((⌊y⌋₊ : ℕ) : ℝ) + 1 - ((⌈x⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub h]
      push_cast
      ring
    rw [hsub]
    have hfy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0
    have hcx : x ≤ ((⌈x⌉₊ : ℕ) : ℝ) := Nat.le_ceil x
    linarith
  · have hempty : Finset.Icc ⌈x⌉₊ ⌊y⌋₊ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      rw [Finset.mem_Icc] at hm
      omega
    rw [hempty]
    simp
    linarith

/-- LEAF. Class MEDIUM. A lab reduction for hypothesis A2.2 on page 5.
The initial interval in the logarithmic coordinate has length h. Every root
in any of its windows lies between half the square root of Y and that
endpoint times exp h. The number of roots is at most h times the square
root of Y plus one. -/
theorem leaf_P09_log_window_edge {Y h : ℝ} (hY : 1 ≤ Y) (hh : 0 < h) (hh1 : h ≤ 1)
    (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4) :
    (∫ u in (Real.log (Y / 4) / 2 - h)..(Real.log (Y / 4) / 2),
      ‖frequencyWindow (squareWindow Y) c (fun m => Real.log m) h u‖ ^ 2) ≤
      16 * h * (h * Real.sqrt Y + 1) ^ 2 := by
  let S := squareWindow Y
  let a := Real.log (Y / 4) / 2
  have hY0 : 0 < Y := by linarith
  have hSpos : ∀ m ∈ S, 0 < (m : ℝ) := by
    intro m hm
    have hm' : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
    have hhalf : 0 < Real.sqrt Y / 2 := by positivity
    linarith
  have hpoint : ∀ u ∈ Set.Icc (a - h) a,
      ‖frequencyWindow S c (fun m => Real.log m) h u‖ ^ 2 ≤
        16 * (h * Real.sqrt Y + 1) ^ 2 := by
    intro u hu
    have hu_le_a : u ≤ a := hu.2
    have hu_exp : Real.exp u ≤ Real.sqrt Y / 2 := by
      have hu_sqrt : Real.exp u ≤ Real.sqrt (Y / 4) := by
        apply Real.le_sqrt_of_sq_le
        have hsq : Real.exp u ^ 2 ≤ Real.exp (2 * a) := by
          have h := pow_le_pow_left₀ (Real.exp_pos u).le
            (Real.exp_le_exp.mpr hu_le_a) 2
          rw [show Real.exp a ^ 2 = Real.exp (2 * a) by
            rw [sq, ← Real.exp_add]; congr 1; ring] at h
          exact h
        have h2a : 2 * a = Real.log (Y / 4) := by dsimp [a]; ring
        rw [h2a, Real.exp_log (by positivity)] at hsq
        exact hsq
      have hsqrt : Real.sqrt (Y / 4) = Real.sqrt Y / 2 := by
        rw [Real.sqrt_div hY0.le 4]
        norm_num
      rwa [hsqrt] at hu_sqrt
    let T := S.filter (fun m : ℕ => u ∈ Set.Icc (Real.log m - h) (Real.log m))
    have hcard : (T.card : ℝ) ≤ h * Real.sqrt Y + 1 := by
      have hsub : T ⊆ Finset.Icc ⌈Real.exp u⌉₊ ⌊Real.exp (u + h)⌋₊ := by
        intro m hm
        obtain ⟨hmS, hmu⟩ := Finset.mem_filter.mp hm
        have hmpos := hSpos m hmS
        have hmem : Real.log m - h ≤ u ∧ u ≤ Real.log m := hmu
        have hxle : Real.exp u ≤ (m : ℝ) :=
          (Real.le_log_iff_exp_le hmpos).mp hmem.2
        have hmley : (m : ℝ) ≤ Real.exp (u + h) :=
          (Real.log_le_iff_le_exp hmpos).mp (by linarith [hmem.1])
        rw [Finset.mem_Icc]
        exact ⟨Nat.ceil_le.mpr hxle, Nat.le_floor hmley⟩
      have hc1 : T.card ≤ (Finset.Icc ⌈Real.exp u⌉₊ ⌊Real.exp (u + h)⌋₊).card :=
        Finset.card_le_card hsub
      have hc2 : ((Finset.Icc ⌈Real.exp u⌉₊ ⌊Real.exp (u + h)⌋₊).card : ℝ) ≤
          Real.exp (u + h) - Real.exp u + 1 :=
        card_Icc_floor_ceil_le_z4n8p (by positivity)
          (Real.exp_le_exp.mpr (by linarith))
      have hc3 : Real.exp (u + h) - Real.exp u = Real.exp u * (Real.exp h - 1) := by
        rw [Real.exp_add]; ring
      have hexp_h : Real.exp h - 1 ≤ 2 * h := by
        have habs : |h| ≤ 1 := by rw [abs_of_pos hh]; exact hh1
        have h1 := Real.abs_exp_sub_one_le habs
        rw [abs_of_pos hh] at h1
        exact (le_abs_self _).trans h1
      have hexp_h_nn : 0 ≤ Real.exp h - 1 :=
        sub_nonneg.mpr (Real.one_le_exp hh.le)
      have hexp_bound : Real.exp u * (Real.exp h - 1) ≤ (Real.sqrt Y / 2) * (2 * h) :=
        mul_le_mul hu_exp hexp_h hexp_h_nn (by positivity)
      have hhalf : (Real.sqrt Y / 2) * (2 * h) = h * Real.sqrt Y := by ring
      calc (T.card : ℝ) ≤ ((Finset.Icc ⌈Real.exp u⌉₊ ⌊Real.exp (u + h)⌋₊).card : ℝ) :=
            Nat.cast_le.mpr hc1
        _ ≤ Real.exp (u + h) - Real.exp u + 1 := hc2
        _ = Real.exp u * (Real.exp h - 1) + 1 := by rw [hc3]
        _ ≤ h * Real.sqrt Y + 1 := by linarith [hexp_bound, hhalf]
    have hnorm : ‖frequencyWindow S c (fun m => Real.log m) h u‖ ≤ 4 * (T.card : ℝ) := by
      unfold frequencyWindow
      calc ‖∑ m ∈ S, (Set.Icc (Real.log m - h) (Real.log m)).indicator
            (fun _ => c m) u‖
          ≤ ∑ m ∈ S, ‖(Set.Icc (Real.log m - h) (Real.log m)).indicator
              (fun _ => c m) u‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ S,
              (if u ∈ Set.Icc (Real.log m - h) (Real.log m) then (4 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro m hm
            by_cases hmem : u ∈ Set.Icc (Real.log m - h) (Real.log m)
            · rw [Set.indicator_of_mem hmem]
              simp only [hmem, ite_true]
              exact hc m hm
            · rw [Set.indicator_of_notMem hmem]
              rw [if_neg hmem]
              simp
        _ = ∑ m ∈ T, (4 : ℝ) := by
            dsimp [T]
            rw [Finset.sum_filter]
        _ = 4 * (T.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    have hnorm4 : ‖frequencyWindow S c (fun m => Real.log m) h u‖ ≤
        4 * (h * Real.sqrt Y + 1) := by
      calc _ ≤ 4 * (T.card : ℝ) := hnorm
        _ ≤ 4 * (h * Real.sqrt Y + 1) :=
            mul_le_mul_of_nonneg_left hcard (by norm_num)
    calc ‖frequencyWindow S c (fun m => Real.log m) h u‖ ^ 2
        ≤ (4 * (h * Real.sqrt Y + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm4 2
      _ = 16 * (h * Real.sqrt Y + 1) ^ 2 := by ring
  have hVint : IntervalIntegrable
      (fun u => ‖frequencyWindow S c (fun m => Real.log m) h u‖ ^ 2) volume (a - h) a :=
    (integrable_frequencyWindow_energy S c (fun m => Real.log m) h).intervalIntegrable
  have hconstint : IntervalIntegrable
      (fun _ : ℝ => 16 * (h * Real.sqrt Y + 1) ^ 2) volume (a - h) a :=
    intervalIntegrable_const
  have hab : a - h ≤ a := by linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab hVint hconstint hpoint
  have hconstval : (∫ u in (a - h)..a, (16 * (h * Real.sqrt Y + 1) ^ 2 : ℝ)) =
      h * (16 * (h * Real.sqrt Y + 1) ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  change (∫ u in (a - h)..a, ‖frequencyWindow S c (fun m => Real.log m) h u‖ ^ 2) ≤
    16 * h * (h * Real.sqrt Y + 1) ^ 2
  calc _ ≤ ∫ u in (a - h)..a, (16 * (h * Real.sqrt Y + 1) ^ 2 : ℝ) := hmono
    _ = h * (16 * (h * Real.sqrt Y + 1) ^ 2) := hconstval
    _ = 16 * h * (h * Real.sqrt Y + 1) ^ 2 := by ring

/-- LEAF. Class EASY. A lab comparison for the parameters of display 14.
The logarithmic power fits below the high frequency cutoff, and the
cutoff fits below the root of Y. -/
theorem leaf_P09_high_cutoff_range {Y P : ℝ} (hY : 1 ≤ Y) (hP : 1 ≤ P)
    (hlog : P ^ 4 ≤ Y ^ (1 / 20 : ℝ)) :
    P ^ 4 ≤ highCutoff Y P ∧ highCutoff Y P ≤ Real.sqrt Y := by
  have hY0 : 0 < Y := by linarith
  have hP0 : 0 < P := by linarith
  have hsqrt : Real.sqrt Y = Y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Y
  have hcut : highCutoff Y P = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
    unfold highCutoff
    rw [show Real.sqrt Y * P ^ 2 / Y ^ (1 / 8 : ℝ) =
        (Y ^ (1 / 2 : ℝ) / Y ^ (1 / 8 : ℝ)) * P ^ 2 by rw [hsqrt]; ring]
    rw [← Real.rpow_sub hY0 (1 / 2 : ℝ) (1 / 8 : ℝ)]
    norm_num
  have hP2 : P ^ 2 ≤ Y ^ (1 / 40 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ P ^ 4) hlog
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hl : (P ^ 4) ^ (1 / 2 : ℝ) = P ^ 2 := by
      rw [show P ^ 4 = P ^ (4 : ℝ) from (Real.rpow_natCast P 4).symm]
      rw [← Real.rpow_mul hP0.le (4 : ℝ) (1 / 2 : ℝ)]
      norm_num
    have hr : (Y ^ (1 / 20 : ℝ)) ^ (1 / 2 : ℝ) = Y ^ (1 / 40 : ℝ) := by
      rw [← Real.rpow_mul hY0.le (1 / 20 : ℝ) (1 / 2 : ℝ)]
      congr 1
      norm_num
    rwa [hl, hr] at hpow
  have hle38 : Y ^ (1 / 40 : ℝ) ≤ Y ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hle18 : Y ^ (1 / 40 : ℝ) ≤ Y ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  constructor
  · rw [hcut]
    calc P ^ 4 = P ^ 2 * P ^ 2 := by ring
      _ ≤ Y ^ (3 / 8 : ℝ) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (hP2.trans hle38) (sq_nonneg P)
  · rw [hcut, hsqrt]
    calc Y ^ (3 / 8 : ℝ) * P ^ 2 ≤ Y ^ (3 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (hP2.trans hle18) (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hY0 (3 / 8 : ℝ) (1 / 8 : ℝ)]
          norm_num

/-- P0088 pages 4 and 5. Assemble the scalar conditions used by the window
transfer. CONDITIONAL ON the cutoff range leaf. -/
theorem p09_scalar_conditions (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      1 ≤ Y ∧ 0 < P ∧ 1 ≤ T ∧ P ^ 4 ≤ T ∧ T ≤ Real.sqrt Y ∧
        ∀ W : ℝ, Y ^ (5 / 8 : ℝ) ≤ W →
          Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
  have hP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [leaf_tail_budget B ε hB hε, blockSquareWidth_eventually B ε hB hε, hP]
    with X hbudget hlog hP
  obtain ⟨hY, hPpos, hT, hbudget⟩ := hbudget
  obtain ⟨hlo, hhi⟩ := leaf_P09_high_cutoff_range hY hP hlog.2.1
  exact ⟨hY, hPpos, hT, hlo, hhi, hbudget⟩

/-- P0088 page 5 hypothesis A2.2 and Gallagher 1970 page 330.
A bound at one relative width controls the finite central frequency band.
CONDITIONAL ON the supplied one-width input and both logarithmic window leaves. -/
theorem p09_band_from_one_width {Y P T K : ℝ} (hY : 1 ≤ Y) (hP : 0 < P) (hT : 1 ≤ T)
    (hPT : P ^ 4 ≤ T) (hTN : T ≤ Real.sqrt Y) (c : ℕ → ℂ)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4)
    (hfixed : relativeSquareEnergy Y (Real.exp (1 / T) - 1) c ≤ K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) :
    (∫ v in Icc (-T) T, ‖logPolynomial (squareWindow Y) c v‖ ^ 2) ≤
      (2 * Real.pi ^ 2 * K + 32 * Real.pi ^ 2) * Y * P ^ (-4 : ℤ) := by
  let S := squareWindow Y
  let N := Real.sqrt Y
  let a := Real.log (Y / 4) / 2
  let b := Real.log Y / 2
  let h := 1 / (2 * T)
  let d := Real.exp (1 / T) - 1
  let V (u : ℝ) := ‖frequencyWindow S c (fun m => Real.log m) h u‖ ^ 2
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hN : 0 < N := Real.sqrt_pos.mpr hY0
  have hN2 : N ^ 2 = Y := Real.sq_sqrt hY0.le
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 := (div_le_one (by positivity : 0 < 2 * T)).mpr (by linarith)
  have hd : 0 < d := by
    dsimp [d]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hdh : Real.log (1 + d) / 2 = h := by
    rw [show 1 + d = Real.exp (1 / T) by dsimp [d]; ring, Real.log_exp]
    dsimp [h]
    ring
  have halog : a = Real.log (N / 2) := by
    have heq : (N / 2) ^ 2 = Y / 4 := by rw [div_pow, hN2]; norm_num
    dsimp [a]
    rw [← heq, Real.log_pow]
    push_cast
    ring
  have hblog : b = Real.log N := by
    dsimp [b]
    rw [← hN2, Real.log_pow]
    push_cast
    ring
  have hab : a ≤ b := by
    rw [halog, hblog]
    exact Real.log_le_log (by positivity) (by linarith)
  have hfreq (m : ℕ) (hm : m ∈ S) : a ≤ Real.log m ∧ Real.log m ≤ b := by
    obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp hm
    have hlo : 0 < N / 2 := by positivity
    rw [halog, hblog]
    exact ⟨Real.log_le_log hlo hmlo, Real.log_le_log (hlo.trans_le hmlo) hmhi.le⟩
  have hvZero (u : ℝ) (hu : u ∉ Icc (a - h) b) : V u = 0 := by
    have hz : frequencyWindow S c (fun m => Real.log m) h u = 0 := by
      unfold frequencyWindow
      apply Finset.sum_eq_zero
      intro m hm
      apply Set.indicator_of_notMem
      intro hum
      obtain ⟨hmlo, hmhi⟩ := hfreq m hm
      exact hu ⟨by linarith [hum.1], hum.2.trans hmhi⟩
    simp [V, hz]
  have hV : Integrable V := integrable_frequencyWindow_energy S c (fun m => Real.log m) h
  have hi := leaf_P09_log_window_interior hY0 hd c
  rw [hdh] at hi
  have hedge := leaf_P09_log_window_edge hY hh hh1 c hc
  have he : (∫ u : ℝ, V u) ≤
      (2 / Y) * (K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) + 16 * h * (h * N + 1) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (a - h) b) hvZero,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a - h ≤ b),
      ← intervalIntegral.integral_add_adjacent_intervals (a := a - h) (b := a) (c := b)
        hV.intervalIntegrable hV.intervalIntegrable]
    exact (add_le_add hedge (hi.trans (mul_le_mul_of_nonneg_left hfixed (by positivity)))).trans_eq
      (add_comm _ _)
  have hhT : h * T = 1 / 2 := by dsimp [h]; field_simp
  have hg := gallagher_window_smoothing S c (fun m => Real.log m) hh hT0.le hhT.le
  have hfactor : Real.pi ^ 2 / (4 * h ^ 2) = Real.pi ^ 2 * T ^ 2 := by
    dsimp [h]
    field_simp
    <;> ring
  have hsq (u : ℝ) : (u + 1) ^ 2 ≤ 2 * (u ^ 2 + 1) := by
    nlinarith only [sq_nonneg (u - 1)]
  have hx : Y / T ≤ Y * P ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hY0.le (pow_pos hP 4) hPT
  have hNt : N ≤ Y / T := (le_div_iff₀ hT0).mpr (by
    rw [← hN2, pow_two]
    exact mul_le_mul_of_nonneg_left hTN hN.le)
  have hxt : T ≤ Y * P ^ (-4 : ℤ) := hTN.trans (hNt.trans hx)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  change (∫ v in (-T)..T, ‖logPolynomial S c v‖ ^ 2) ≤ _
  calc
    _ ≤ (Real.pi ^ 2 * T ^ 2) * ∫ u : ℝ, V u := by
      rw [← hfactor]
      exact hg
    _ ≤ (Real.pi ^ 2 * T ^ 2) *
        ((2 / Y) * (K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) + 16 * h * (h * N + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (Real.pi ^ 2 * T ^ 2) *
        ((2 / Y) * (K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) + 16 * h * (2 * ((h * N) ^ 2 + 1))) := by
      have hterm := mul_le_mul_of_nonneg_left (hsq (h * N)) (show 0 ≤ 16 * h by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by positivity)
    _ = 2 * Real.pi ^ 2 * K * Y * P ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * (Y / T) +
        16 * Real.pi ^ 2 * T := by
      dsimp [h]
      field_simp
      ring_nf
      rw [hN2]
      ring
    _ ≤ (2 * Real.pi ^ 2 * K + 32 * Real.pi ^ 2) * Y * P ^ (-4 : ℤ) := by
      calc
        _ ≤ 2 * Real.pi ^ 2 * K * Y * P ^ (-4 : ℤ) +
            4 * Real.pi ^ 2 * (Y * P ^ (-4 : ℤ)) +
            16 * Real.pi ^ 2 * (Y * P ^ (-4 : ℤ)) := by gcongr
        _ ≤ _ := by
          have hterm : 0 ≤ Real.pi ^ 2 * Y * P ^ (-4 : ℤ) := by positivity
          linarith only [hterm]

/-- P0088 page 5 hypothesis A2.2. Combine the one-width central band with the
proved Mellin tail to bound every admitted window. CONDITIONAL ON the
one-width estimate and the logarithmic window leaves. -/
theorem p09_energy_from_one_width (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y P T W δ : ℝ},
      1 ≤ Y → 0 < P → 1 ≤ T → P ^ 4 ≤ T → T ≤ Real.sqrt Y →
      0 < δ → δ ≤ W / Y →
      Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) →
      ∀ c : ℕ → ℂ, (∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4) →
      relativeSquareEnergy Y (Real.exp (1 / T) - 1) c ≤ K * (Y / T) ^ 2 * P ^ (-4 : ℤ) →
      relativeSquareEnergy Y δ c ≤ C * W ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  let A := 2 * Real.pi ^ 2 * K + 32 * Real.pi ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨4 * (A + 2 * D), by positivity, ?_⟩
  intro Y P T W δ hY hP hT hPT hTN hδ hδW hbudget c hc hfixed
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hband := p09_band_from_one_width hY hP hT hPT hTN c hc hfixed
  have hwidth := (le_div_iff₀ hY0).mp hδW
  have hmain : Y * (δ ^ 2 * (∫ v in Icc (-T) T, ‖logPolynomial (squareWindow Y) c v‖ ^ 2)) ≤
      A * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ Y * (δ ^ 2 * (A * Y * P ^ (-4 : ℤ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hband (sq_nonneg _)) hY0.le
    _ = A * (δ * Y) ^ 2 * P ^ (-4 : ℤ) := by ring
    _ ≤ _ := by gcongr
  have htail' : Y * (∫ v in {v : ℝ | T < |v|}, ‖logPolynomial (squareWindow Y) c v‖ ^ 2 / v ^ 2) ≤
      2 * D * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ Y * (D * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) :=
      mul_le_mul_of_nonneg_left (htail Y T hY hT c hc) hY0.le
    _ = D * (Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) := by ring
    _ ≤ D * (2 * W ^ 2 * P ^ (-4 : ℤ)) := mul_le_mul_of_nonneg_left hbudget hD.le
    _ = _ := by ring
  exact (leaf_mellin_window hY0 hT0 hδ c).trans (by linarith only [hmain, htail'])

/-- LEAF. CITED. P0088 page 5 hypothesis A2.2 and page 15.
Use one relative width equal to exp of one over the cutoff minus one.
For large X its length times Y is comparable to Y to the five eighths
divided by P squared. It thus has a fixed exponent margin above seven
twelfths. Subtract the prime contribution to A2.2. At the cutoff and on
the equal-factor diagonal the number of terms in this window is bounded.
https://arxiv.org/abs/0801.0130
CONDITIONAL ON leaf_P09_nonprincipal_low_band_t369,
leaf_P09_nonprincipal_factor_fourth_moment_t369 and
leaf_P09_nonprincipal_middle_from_fourth_t369. -/
theorem leaf_P09_nonprincipal_one_width (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      relativeSquareEnergy Y (Real.exp (1 / T) - 1)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) ≤
        K * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  have hPge1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    ((leaf_tail_budget B ε hB hε).and
      ((blockSquareWidth_eventually B ε hB hε).and
        (hPge1.and
          ((leaf_P09_nonprincipal_low_band_t369 B ε hB hε hε').and
            ((leaf_P09_nonprincipal_factor_fourth_moment_t369 B ε hB hε hε').and
              (leaf_P09_nonprincipal_middle_from_fourth_t369 B ε hB hε hε'))))))
  refine ⟨32 + 8 * D, X0, by positivity, ?_⟩
  intro X hX q hq hqP χ hχ
  obtain ⟨⟨hY, hPpos, hT1, _⟩, ⟨_, hP4Y, _⟩, hP1, hlow, hfourth, hmid⟩ := hX0 X hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let T' := T * P ^ 2
  let δ := Real.exp (1 / T) - 1
  let c : ℕ → ℂ := fun m =>
    (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m
  let F : ℝ → ℝ := fun t => ‖logPolynomial (squareWindow Y) c t‖ ^ 2
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hT'1 : 1 ≤ T' := by
    have hP2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
    dsimp [T']
    nlinarith
  have hT'0 : 0 < T' := zero_lt_one.trans_le hT'1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hδle : δ ≤ 2 / T := by
    have h1T : 0 < 1 / T := by positivity
    have h1Tle : 1 / T ≤ 1 := (div_le_one hT0).mpr hT1
    have habs : |1 / T| ≤ 1 := by rwa [abs_of_pos h1T]
    have h := Real.abs_exp_sub_one_le habs
    rw [abs_of_pos h1T] at h
    calc δ ≤ |δ| := le_abs_self _
      _ ≤ 2 * (1 / T) := h
      _ = 2 / T := by ring
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4 := by
    intro m _
    have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    dsimp [c]
    rw [norm_mul]
    calc ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ * ‖χ m‖
        ≤ 1 * 1 := mul_le_mul hw (DirichletCharacter.norm_le_one χ _)
          (norm_nonneg _) zero_le_one
      _ ≤ 4 := by norm_num
  let s := Icc (-T') T'
  let low := Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hlow' : (∫ t in low, F t) ≤ Y * P ^ (-4 : ℤ) := hlow q hq hqP χ hχ
  have hmid' : (∫ t in s \ low, F t) ≤ Y * P ^ (-4 : ℤ) :=
    hmid q hq hqP χ hχ (hfourth q hq hqP χ hχ)
  have hcont : Continuous F := by
    unfold F logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hIs : IntegrableOn F s := hcont.integrableOn_Icc
  have hIlow : IntegrableOn F low := hcont.integrableOn_Icc
  have hmeas : MeasurableSet (s ∩ low) := measurableSet_Icc.inter measurableSet_Icc
  have hpart := setIntegral_sdiff hmeas hIs (inter_subset_left : s ∩ low ⊆ s)
  have hset : s \ (s ∩ low) = s \ low := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hset] at hpart
  have hinter : (∫ t in s ∩ low, F t) ≤ ∫ t in low, F t :=
    setIntegral_mono_set hIlow (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)
  have hband : (∫ t in s, F t) ≤ 2 * Y * P ^ (-4 : ℤ) := by linarith
  have hcentral : 4 * Y * (δ ^ 2 * ∫ t in s, F t) ≤
      32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    have hδsq : δ ^ 2 ≤ (2 / T) ^ 2 := pow_le_pow_left₀ hδ.le hδle 2
    have hint_nn : 0 ≤ ∫ t in s, F t := setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
    calc 4 * Y * (δ ^ 2 * ∫ t in s, F t)
        ≤ 4 * Y * ((2 / T) ^ 2 * (2 * Y * P ^ (-4 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hδsq hband hint_nn (by positivity)
      _ = 32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring
  have hratio : Real.sqrt Y / T' = Y ^ (1 / 8 : ℝ) / P ^ 4 := by
    have hM0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
    have hH0 : 0 < Y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hY0 _
    dsimp [T', T, highCutoff]
    field_simp [hM0.ne', hH0.ne', hPpos.ne']
    <;> ring
  have hratio_ge1 : 1 ≤ Real.sqrt Y / T' := by
    rw [hratio, one_le_div (pow_pos hPpos 4)]
    exact hP4Y.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))
  have hratio_sq : Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2 ≤
      2 * (Real.sqrt Y / T') ^ 2 := by
    have h1 : Real.sqrt Y / T' ≤ (Real.sqrt Y / T') ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hratio_ge1 (show (1 : ℕ) ≤ 2 by norm_num)
    linarith
  have htail_scale : Y * (Real.sqrt Y / T') ^ 2 = (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    dsimp [T']
    rw [zpow_neg, zpow_ofNat, div_pow, mul_pow, Real.sq_sqrt hY0.le]
    field_simp [hT0.ne', hPpos.ne']
    <;> ring
  have htail_bound : 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) ≤
      8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    have hlast := htail Y T' hY hT'1 c hc
    calc 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2)
        ≤ 4 * Y * (D * (Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2)) :=
          mul_le_mul_of_nonneg_left hlast (by positivity)
      _ ≤ 4 * Y * (D * (2 * (Real.sqrt Y / T') ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_sq hD.le) (by positivity)
      _ = 8 * D * (Y * (Real.sqrt Y / T') ^ 2) := by ring
      _ = 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by rw [htail_scale]; ring
  change relativeSquareEnergy Y δ c ≤ (32 + 8 * D) * (Y / T) ^ 2 * P ^ (-4 : ℤ)
  calc relativeSquareEnergy Y δ c
      ≤ 4 * Y * (δ ^ 2 * (∫ t in s, F t) + ∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) :=
        leaf_mellin_window hY0 hT'0 hδ c
    _ = 4 * Y * (δ ^ 2 * (∫ t in s, F t)) +
        4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) := by ring
    _ ≤ 32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) + 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) :=
        add_le_add hcentral htail_bound
    _ = (32 + 8 * D) * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring

/-- P0088 page 5 hypothesis A2.2 and page 15. The sealed estimate follows
from the nonprincipal one-width input and the logarithmic window leaves.
CONDITIONAL ON those inputs. -/
theorem p09_nonprincipal_energy_of_one_width (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨K, XK, hK, hfixed⟩ := leaf_P09_nonprincipal_one_width B ε hB hε hε'
  obtain ⟨C, hC, henergy⟩ := p09_energy_from_one_width K hK
  obtain ⟨XS, hscalar⟩ := Filter.eventually_atTop.mp (p09_scalar_conditions B ε hB hε)
  refine ⟨C, max XK XS, hC, ?_⟩
  intro X hX W hW _ q hq hqP χ hχ δ hδ _ hδhi
  obtain ⟨hY, hP, hT, hPT, hTN, hbudget⟩ := hscalar X ((le_max_right _ _).trans hX)
  let c : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m
  have hc (m : ℕ) (_hm : m ∈ squareWindow (windowY X ε)) : ‖c m‖ ≤ 4 := by
    have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    dsimp [c]
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul hw (DirichletCharacter.norm_le_one χ _)
        (norm_nonneg _) (by norm_num)
      _ ≤ 4 := by norm_num
  exact henergy hY hP hT hPT hTN hδ hδhi (hbudget W hW) c hc
    (hfixed X ((le_max_left _ _).trans hX) q hq hqP χ hχ)

end LeanLab.KumchevLiu2007.BlockSplit628

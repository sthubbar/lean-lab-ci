import LeanLab.KumchevLiu2007.InitialRange634
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

/-!
P0088 page 8 after display 31. A tail estimate controls the omitted
initial range through an average near the left edge.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task634

open MeasureTheory Set Task556a Task556d

/-- The initial prefix is the total minus the translated tail.
The error from recovering the total by a local average is explicit. -/
theorem initial_prefix_energy_le_tail {a b H δ E M : ℝ} {p g : ℝ → ℂ} (F : ℂ)
    (hH : 0 ≤ H) (hδ : 0 < δ) (hδb : a + δ ≤ b)
    (hpI : IntervalIntegrable (fun t => ‖p t‖ ^ 2) volume (a - H) a)
    (hgI : ∀ c d : ℝ, IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume c d)
    (hparts : ∀ᵐ t ∂volume.restrict (Icc (a - H) a), p t = F - g (t + H))
    (hclose : ∀ s ∈ Icc a (a + δ), ‖F - g s‖ ≤ M)
    (hzero : ∀ s ≥ b, g s = 0) (hE : (∫ s in a..b, ‖g s‖ ^ 2) ≤ E) :
    (∫ t in (a - H)..a, ‖p t‖ ^ 2) ≤ (4 * H / δ + 2) * E + 4 * H * M ^ 2 := by
  have htri (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hshort : (∫ s in a..a + δ, ‖g s‖ ^ 2) ≤ E :=
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) hδb
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hgI a b)).trans hE
  have hpoint (s : ℝ) (hs : s ∈ Icc a (a + δ)) :
      ‖F‖ ^ 2 ≤ 2 * ‖g s‖ ^ 2 + 2 * M ^ 2 := by
    have h := htri (g s) (F - g s)
    rw [show g s + (F - g s) = F by ring] at h
    exact h.trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hclose s hs) 2])
  have hmean := intervalIntegral.integral_mono_on (by linarith : a ≤ a + δ)
    (intervalIntegrable_const (c := ‖F‖ ^ (2 : ℕ)))
    (((hgI a (a + δ)).const_mul 2).add (intervalIntegrable_const (c := 2 * M ^ 2))) hpoint
  rw [intervalIntegral.integral_add ((hgI a (a + δ)).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul] at hmean
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmean
  have hF : ‖F‖ ^ 2 ≤ 2 * E / δ + 2 * M ^ 2 := by
    have h : ‖F‖ ^ 2 ≤ (2 * E + δ * (2 * M ^ 2)) / δ := by
      apply (le_div_iff₀ hδ).mpr
      linarith
    exact h.trans_eq (by field_simp)
  have htail : (∫ t in a..a + H, ‖g t‖ ^ 2) ≤ E := by
    by_cases h : a + H ≤ b
    · exact (intervalIntegral.integral_mono_interval le_rfl (by linarith) h
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hgI a b)).trans hE
    · have hgb : (∫ t in b..a + H, ‖g t‖ ^ 2) = 0 := by
        rw [← intervalIntegral.integral_zero (a := b) (b := a + H) (μ := volume)]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (le_of_not_ge h)] at ht
        simp [hzero t ht.1]
      rwa [← intervalIntegral.integral_add_adjacent_intervals (hgI a b) (hgI b (a + H)),
        hgb, add_zero]
  have hshift : (∫ t in (a - H)..a, ‖g (t + H)‖ ^ 2) ≤ E := by
    rwa [intervalIntegral.integral_comp_add_right (fun t => ‖g t‖ ^ (2 : ℕ)) H, sub_add_cancel]
  have hgShift : IntervalIntegrable (fun t => ‖g (t + H)‖ ^ 2) volume (a - H) a := by
    simpa only [add_sub_cancel_right] using (hgI a (a + H)).comp_add_right H
  have hpointInit : (fun t => ‖p t‖ ^ 2) ≤ᵐ[volume.restrict (Icc (a - H) a)]
      fun t => 2 * ‖F‖ ^ 2 + 2 * ‖g (t + H)‖ ^ 2 := by
    filter_upwards [hparts] with t ht
    rw [ht, sub_eq_add_neg]
    simpa only [norm_neg] using htri F (-g (t + H))
  have hin := intervalIntegral.integral_mono_ae_restrict (by linarith : a - H ≤ a)
    hpI ((intervalIntegrable_const (c := 2 * ‖F‖ ^ (2 : ℕ))).add (hgShift.const_mul 2)) hpointInit
  rw [intervalIntegral.integral_add intervalIntegrable_const (hgShift.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    sub_sub_cancel] at hin
  calc
    _ ≤ H * (2 * ‖F‖ ^ 2) + 2 * (∫ t in (a - H)..a, ‖g (t + H)‖ ^ 2) := hin
    _ ≤ H * (2 * (2 * E / δ + 2 * M ^ 2)) + 2 * E :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hH) (by linarith)
    _ = _ := by ring

/-- P0088 page 8 after display 31. A rough short sum over a width at
least the window width is a tail of the full quadratic sum. -/
theorem rough_initial_energy_le_long_tail (Y P H W α δ E : ℝ)
    (hY : 1 ≤ Y) (hH : 0 ≤ H) (hW : Y ≤ W) (hδ : 0 < δ) (hδY : δ ≤ Y / 2)
    (hE : (∫ s in Y / 4..Y, ‖roughShortSum Y P W α s‖ ^ 2) ≤ E) :
    (∫ t in (Y / 4 - H)..(Y / 4), ‖roughShortSum Y P H α t‖ ^ 2) ≤
      (4 * H / δ + 2) * E + 4 * H * (2 * δ / Real.sqrt Y + 1) ^ 2 := by
  classical
  let a := Y / 4
  let S := squareWindow Y
  let c (n : ℕ) := roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) n *
    fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hmem {n : ℕ} (hn : n ∈ S) : a ≤ (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ Y := by
    have hn' := (Finset.mem_filter.mp hn).2
    have hlo := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt Y / 2) hn'.1 2
    have hhi := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hn'.2.le 2
    rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ Y)] at hlo
    rw [Real.sq_sqrt (by linarith : 0 ≤ Y)] at hhi
    exact ⟨by dsimp only [a]; linarith, hhi⟩
  have hsplit (t s : ℝ) (ht : t < a) (hs : a ≤ s) :
      roughShortSum Y P (s - t) α t + roughShortSum Y P W α s = roughSum Y P α := by
    unfold roughShortSum roughSum
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hlo, hhi⟩ := hmem hn
    have ht' := ht.trans_le hlo
    have hhi' : (n : ℝ) ^ 2 ≤ s + W := by dsimp only [a] at hs; linarith
    rw [show t + (s - t) = s by ring]
    by_cases h : (n : ℝ) ^ 2 ≤ s
    · simp [ht', h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h, hhi']
  have hg0 (s : ℝ) (hs : Y ≤ s) : roughShortSum Y P W α s = 0 := by
    unfold roughShortSum
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hnS, hnlo, _⟩ := Finset.mem_filter.mp hn
    exact False.elim ((not_lt_of_ge ((hmem hnS).2.trans hs)) hnlo)
  have hInt (D u v : ℝ) : IntervalIntegrable
      (fun t => ‖roughShortSum Y P D α t‖ ^ 2) volume u v :=
    Eq33RouteD.short_sum_sq_intervalIntegrable S c D u v
  apply initial_prefix_energy_le_tail (a := a) (b := Y) (g := roughShortSum Y P W α)
    (roughSum Y P α) hH hδ (by dsimp only [a]; linarith)
    (hInt H _ _) (hInt W) _ _ hg0 hE
  · have hneq : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff]
    have hneq' : ∀ᵐ t : ℝ ∂volume.restrict (Icc (a - H) a), t ≠ a :=
      (ae_mono Measure.restrict_le_self) hneq
    filter_upwards [ae_restrict_mem measurableSet_Icc, hneq'] with t ht hne
    have h := hsplit t (t + H) (lt_of_le_of_ne ht.2 hne) (by linarith [ht.1])
    simpa only [add_sub_cancel_left] using eq_sub_of_add_eq h
  · intro s hs
    have h := hsplit (a - δ) s (by linarith) hs.1
    rw [← eq_sub_of_add_eq h]
    have hlen : 0 ≤ s - (a - δ) := by linarith [hs.1]
    have hB := roughShortSum_initial_norm_le Y P _ α (a - δ) (by linarith) hlen
      (by dsimp only [a]; linarith)
    have hle : (s - (a - δ)) / Real.sqrt Y ≤ (2 * δ) / Real.sqrt Y :=
      div_le_div_of_nonneg_right (by linarith [hs.2]) (Real.sqrt_nonneg _)
    exact hB.trans (by linarith)

/-- Three times the requested log saving at width max H Y is enough for
the initial range. The two outer ranges also have their direct bounds. -/
theorem rough_initial_energy_of_threefold_saving (Y P H α L A K : ℝ)
    (hY : 1 ≤ Y) (hH : Real.sqrt Y ≤ H) (hL : 0 < L) (hK : 0 ≤ K)
    (hpow : 2 ≤ L ^ A) (hroot : L ^ A ≤ Real.sqrt Y)
    (hE : (∫ s in Y / 4..Y, ‖roughShortSum Y P (max H Y) α s‖ ^ 2) ≤
      K * (max H Y) ^ 2 / L ^ (3 * A)) :
    (∫ t in (Y / 4 - H)..(Y / 4), ‖roughShortSum Y P H α t‖ ^ 2) ≤
      max 4 (6 * K + 36) * H ^ 2 / L ^ A := by
  let Q := L ^ A
  let W := max H Y
  have hQ : 0 < Q := Real.rpow_pos_of_pos hL _
  have hY0 : 0 < Y := by linarith
  have hHr : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hH0 : 0 ≤ H := hHr.le.trans hH
  by_cases hsmall : H * Q ≤ Y
  · exact (initial_energy_small Y P H α L A hY0 hL hH hsmall).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg H)) hQ.le)
  by_cases hlarge : Y * Q ≤ H
  · exact (initial_energy_large Y P H α L A hY hL hlarge).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg H)) hQ.le)
  let δ := Y / Q
  have hδ : 0 < δ := div_pos hY0 hQ
  have hδY : δ ≤ Y / 2 := div_le_div_of_nonneg_left hY0.le (by norm_num) hpow
  have hlo : Y ≤ H * Q := (lt_of_not_ge hsmall).le
  have hhi : H ≤ Y * Q := (lt_of_not_ge hlarge).le
  have hδH : δ ≤ H := (div_le_iff₀ hQ).mpr hlo
  have hr : 1 ≤ H / δ := (le_div_iff₀ hδ).mpr (by simpa using hδH)
  have hw : W ^ 2 ≤ H * Y * Q := by
    rcases le_total H Y with h | h
    · dsimp only [W]
      rw [max_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_left hlo hY0.le]
    · dsimp only [W]
      rw [max_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left hhi hH0]
  have hQA : L ^ (3 * A) = Q ^ (3 : ℕ) := by
    dsimp only [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
    rw [mul_comm]
  have hlong := rough_initial_energy_le_long_tail Y P H W α δ
    (K * W ^ 2 / Q ^ 3) hY hH0 (le_max_right _ _) hδ hδY
    (hQA ▸ hE)
  have hTailBound : (4 * H / δ + 2) * (K * W ^ 2 / Q ^ 3) ≤ 6 * K * H ^ 2 / Q := calc
    _ ≤ (6 * H / δ) * (K * W ^ 2 / Q ^ 3) :=
      mul_le_mul_of_nonneg_right (by rw [mul_div_assoc, mul_div_assoc]; linarith) (by positivity)
    _ = (6 * H * K / (Y * Q ^ 2)) * W ^ 2 := by
      dsimp only [δ]
      field_simp
    _ ≤ (6 * H * K / (Y * Q ^ 2)) * (H * Y * Q) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp
  have hδr : δ / Real.sqrt Y = Real.sqrt Y / Q := calc
    _ = Y / (Q * Real.sqrt Y) := by rw [div_div]
    _ = (Real.sqrt Y) ^ 2 / (Q * Real.sqrt Y) := by rw [Real.sq_sqrt hY0.le]
    _ = _ := by field_simp
  have hrootQ : 1 ≤ Real.sqrt Y / Q := (le_div_iff₀ hQ).mpr (by simpa using hroot)
  have hPrefixScale : 2 * δ / Real.sqrt Y + 1 ≤ 3 * (Real.sqrt Y / Q) := by
    rw [mul_div_assoc, hδr]
    linarith
  have hPrefixBound : 4 * H * (2 * δ / Real.sqrt Y + 1) ^ 2 ≤ 36 * H ^ 2 / Q := calc
    _ ≤ 4 * H * (3 * (Real.sqrt Y / Q)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPrefixScale 2) (by positivity)
    _ = (36 * H / Q ^ 2) * Y := by rw [mul_pow, div_pow, Real.sq_sqrt hY0.le]; ring
    _ ≤ (36 * H / Q ^ 2) * (H * Q) := mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = _ := by field_simp
  refine hlong.trans ((add_le_add hTailBound hPrefixBound).trans ?_)
  calc
    _ = (6 * K + 36) * H ^ 2 / Q := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg H)) hQ.le

/-- P0088 page 8 after display 31. An interior estimate at three times
the target logarithm exponent supplies the initial-range estimate. -/
theorem A23_initial_range_of_threefold_saving (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hinput : ∃ K R : ℝ, 0 < K ∧ 2 ≤ R ∧ ∀ X H : ℝ,
      R ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in windowY X ε / 4..windowY X ε,
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          K * H ^ 2 / Real.log X ^ (3 * (A + 2))) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2) := by
  let A' := A + 2
  have hA' : 0 < A' := by positivity
  by_cases hε' : ε ≤ 5 / 18
  · obtain ⟨K, R, hK, hR, hbound⟩ := hinput
    let τ : ℝ := (7 / 12 + ε / 2) * (1 / 2)
    have hτ : 0 < τ := by positivity
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop hA').comp Real.tendsto_log_atTop).eventually_ge_atTop 2 |>.and
        (psc_eventually_logpow_le τ A' 1 hτ))
    refine ⟨max 4 (6 * K + 36), max R S, by positivity, hR.trans (le_max_left _ _), ?_⟩
    intro X H hX hlo hhi α hα
    obtain ⟨hXR, hXS⟩ := max_le_iff.mp hX
    obtain ⟨hpow, hsmallpow⟩ := hS X hXS
    have hx : 1 ≤ X := by linarith [hR.trans hXR]
    have hx0 : 0 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos (by linarith [hR.trans hXR])
    let Y := windowY X ε
    let P := Real.log X ^ B
    have hP : 0 < P := by positivity
    have hY : 1 ≤ Y := Real.one_le_rpow hx (by positivity)
    have hYX : Y ≤ X ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hroot : Real.sqrt Y = X ^ τ := by
      rw [Real.sqrt_eq_rpow, show Y = X ^ (7 / 12 + ε / 2) by rfl, ← Real.rpow_mul hx0.le]
    have hHroot : Real.sqrt Y ≤ H := by
      rw [hroot]
      exact (Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [τ]; linarith)).trans hlo
    have hH : 0 < H := (Real.sqrt_pos.mpr (by linarith : 0 < Y)).trans_le hHroot
    have hα' : α ∉ majorArcs (max H Y) P := by
      rintro ⟨q, hq, hqP, a, ha, hd⟩
      apply hα
      refine ⟨q, hq, hqP, a, ha, hd.trans ?_⟩
      exact (inv_le_inv₀ (div_pos (hH.trans_le (le_max_left _ _)) hP) (div_pos hH hP)).mpr
        (div_le_div_of_nonneg_right (le_max_left _ _) hP.le)
    have hE := hbound X (max H Y) hXR (hlo.trans (le_max_left _ _)) (max_le hhi hYX) α hα'
    have hQ : Real.log X ^ A' ≤ Real.sqrt Y := by simpa only [one_mul, hroot] using hsmallpow
    exact rough_initial_energy_of_threefold_saving Y P H α (Real.log X) A' K
      hY hHroot hL hK.le hpow hQ hE
  · let τ : ℝ := (7 / 12 + ε / 2) - (1 - ε)
    have hτ : 0 < τ := by dsimp only [τ]; linarith
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (psc_eventually_logpow_le τ A' 1 hτ)
    refine ⟨4, max 2 S, by norm_num, le_max_left _ _, ?_⟩
    intro X H hX hlo hhi α _
    obtain ⟨hX2, hXS⟩ := max_le_iff.mp hX
    have hx0 : 0 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have hpow : Real.log X ^ A' ≤ X ^ τ := by simpa only [one_mul] using hS X hXS
    have hsmall : H * Real.log X ^ A' ≤ windowY X ε := calc
      _ ≤ X ^ (1 - ε) * X ^ τ := mul_le_mul hhi hpow (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0, windowY]; congr 1; dsimp only [τ]; ring
    exact A23_initial_range_small A B ε X H α hX2 hε hlo hsmall

end LeanLab.KumchevLiu2007.Task634

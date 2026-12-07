import LeanLab.Perelli1996.Decomp289a
import LeanLab.Perelli1996.CharacterDerivative784

/-!
Perelli 1996 page 485 equation 25 and Perelli and Pintz 1993 page 48 equations 22 to 25.
The discrete zero variance on a complete dyadic interior block.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterDyadic784

open Finset Real MeasureTheory
open LeanLab.Perelli1996.Decomp289a
open LeanLab.Perelli1996.CharacterDerivative784

/-- Perelli and Pintz 1993 page 48 equations 22 to 25, used by Perelli on
page 485. Apply the fixed window result at every integer center of an
interior dyadic block. CONDITIONAL ON the restricted density and zero gap. -/
theorem sampled_zero_variance_all_bands (A d η K : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 5 / 6) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ+) (h T : ℝ),
      1 ≤ h → 6 * h ≤ N → (q : ℝ) ≤ (N / (3 * h)) ^ 3 →
      (q : ℝ) * (6 * N / h) ≤ N ^ (5 / 6 - η) → 6 * N / h ≤ T → T ≤ N →
      (q : ℝ) * T ≤ N ^ 2 → ∀ (a b : ℕ), N ≤ (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * N →
      ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T ∧ ρ.re < 1 ∧
          (1 / 2 ≤ ρ.re → ρ.re ≤ 1 - 5 * (A + d + 3) / (12 * η) *
            (Real.log (Real.log N) / Real.log N))) →
        (∀ χ ρ, ρ ∈ Z χ → ρ.re < 1 / 2 → 1 - ρ ∈ Z χ⁻¹) →
        (∀ V : ℝ, N / (3 * h) ≤ V → V ≤ T → (q : ℝ) ≤ V ^ 3 → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * V) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * V) ^ d) →
        (∑ n ∈ Ico a b, ∑ χ : DirichletCharacter ℂ (q : ℕ), ‖∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
          C * h ^ 2 * N * Real.log N ^ (-A) := by
  classical
  obtain ⟨C₁, hC₁, hfixed⟩ := fixed_zero_window_mean_all_bands A d η K hA hd hη hη' hK
  obtain ⟨C₂, hC₂, hsum⟩ := zero_sum_all_bands (A + 2) d η K (by linarith) hd hη hη' hK
  obtain ⟨M, hM, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  let D := (M + 1) * (2 + Real.log 3)
  let E := 2 + Real.log 4
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨2 * C₁ + 57600 * D * E * C₂, by positivity, ?_⟩
  intro N hN q h T hh hhN hqU hcrit hUT hTN hqT a b ha hab hb Z hZ href hc
  let L := Real.log N
  let U := N / (3 * h)
  have hN0 := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hN
  have hL0 : 0 < L := by linarith
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN
  have hh0 : 0 < h := by linarith
  have hU : 2 ≤ U := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hUV : U ≤ 6 * N / h := by
    dsimp only [U]
    rw [div_le_div_iff₀ (by positivity) hh0]
    nlinarith [mul_nonneg hN0.le hh0.le]
  have hT : 2 ≤ T := hU.trans (hUV.trans hUT)
  have hcrit' : (q : ℝ) * U ≤ N ^ (5 / 6 - η) :=
    (mul_le_mul_of_nonneg_left hUV (by positivity)).trans hcrit
  have ha0 : 0 < a := by exact_mod_cast hN0.trans_le ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  let μχ (χ : DirichletCharacter ℂ (q : ℕ)) (ρ : ℂ) := analyticOrderNatAt χ.LFunction ρ
  have hunit (χ : DirichletCharacter ℂ (q : ℕ)) (τ : ℝ) :
      (∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (μχ χ ρ : ℝ)) ≤ D * L := by
    let S := (Z χ).filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
    change ∑ ρ ∈ S, _ ≤ _
    rcases S.eq_empty_or_nonempty with hs | ⟨ρ, hρ⟩
    · rw [hs, Finset.sum_empty]
      positivity
    obtain ⟨hρZ, hρτ⟩ := Finset.mem_filter.mp hρ
    have hτ : |τ| ≤ T + 1 / 2 := by
      have htri := abs_add_le (τ - ρ.im) ρ.im
      rw [sub_add_cancel, abs_sub_comm τ ρ.im] at htri
      linarith [(hZ χ ρ hρZ).2.2.1]
    have hJ := hcount (q : ℕ) χ τ S (by
      intro z hz
      obtain ⟨hzZ, ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz0, hb0, _, hb1, _⟩ := hZ χ z hzZ
      exact ⟨hz0, hb0, hb1, by linarith⟩)
    change ∑ ρ ∈ S, (μχ χ ρ : ℝ) ≤ _ at hJ
    have harg : (q : ℝ) * (|τ| + 2) ≤ 3 * N ^ 2 := by
      calc _ ≤ (q : ℝ) * (3 * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * ((q : ℝ) * T) := by ring
        _ ≤ _ := by gcongr
    have hlg := Real.log_le_log (show 0 < (q : ℝ) * (|τ| + 2) by positivity) harg
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hN0.ne'), Real.log_pow] at hlg
    have hlg' : Real.log ((q : ℝ) * (|τ| + 2)) ≤ (2 + Real.log 3) * L := by
      dsimp only [L] at *
      push_cast at hlg
      nlinarith only [hlg, le_mul_of_one_le_right hlog3 hL1]
    exact hJ.trans ((mul_le_mul_of_nonneg_left hlg' hM).trans (by
      dsimp only [D]
      nlinarith only [mul_nonneg (show 0 ≤ 2 + Real.log 3 by linarith) hL0.le]))
  have hceil : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ E * L := by
    have harg : (⌈2 * T⌉₊ + 1 : ℝ) ≤ 4 * N := by
      have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * T)
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < (⌈2 * T⌉₊ + 1 : ℝ)) harg
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hN0.ne'] at hlog
    dsimp only [E, L] at *
    nlinarith only [hlog, le_mul_of_one_le_right hlog4 hL1, hL1]
  let W (χ : DirichletCharacter ℂ (q : ℕ)) (V : ℝ) := ∑ ρ ∈ Z χ,
    (μχ χ ρ : ℝ) * min 1 (V / ‖ρ‖) ^ 2 * N ^ (2 * ρ.re - 1)
  let R (χ : DirichletCharacter ℂ (q : ℕ)) := (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re)
  have hr := hsum N hN (q : ℕ) U T hU (hUV.trans hUT) hqU hcrit' hqT R (by
    intro χ ρ hρ
    obtain ⟨hz, hb⟩ := Finset.mem_filter.mp hρ
    obtain ⟨_, _, ht, _, hg⟩ := hZ χ ρ hz
    exact ⟨hb, ht, by simpa only [show A + 2 + d + 1 = A + d + 3 by ring] using hg hb⟩) (by
    intro V hv ht hqV σ hσ hσ'
    refine le_trans (Finset.sum_le_sum (fun χ _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun ρ _ _ => Nat.cast_nonneg _))) ?_
    exact hc V hv ht hqV σ hσ hσ')
  have hs := weighted_zero_sum_le_right_half hN1 hU Z
    (fun χ ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.2.1⟩) href
  have hWU : (∑ χ, W χ U) ≤ 5 * (C₂ * N * L ^ (-(A + 2))) :=
    hs.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hwindow (ρ : ℂ) : min 1 ((N / h) / ‖ρ‖) ≤ 3 * min 1 (U / ‖ρ‖) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    apply min_le_min (by norm_num)
    have heq : 3 * U = N / h := by
      dsimp only [U]
      field_simp
    rw [← mul_div_assoc, heq]
  have hW : (∑ χ, W χ (N / h)) ≤ 9 * (∑ χ, W χ U) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ _
    dsimp only [W]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    have hw := pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (hwindow ρ) 2
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (Nat.cast_nonneg (μχ χ ρ) (α := ℝ))) (Real.rpow_nonneg hN0.le (2 * ρ.re - 1))
    convert h using 1
    ring
  let F (χ : DirichletCharacter ℂ (q : ℕ)) (x : ℝ) := ‖∑ ρ ∈ Z χ,
    (μχ χ ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2
  have hcont (χ : DirichletCharacter ℂ (q : ℕ)) : ContinuousOn (F χ) (Set.Icc N (2 * N)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    apply (continuousOn_const.mul _).div_const
    intro x hx
    have hx0 := hN0.trans_le hx.1
    have hx' : 0 < x + h := add_pos hx0 hh0
    apply ContinuousWithinAt.sub
    · have hp : ContinuousAt (fun t : ℝ => (t : ℂ) ^ ρ) (x + h) :=
        (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx')).comp
          Complex.continuous_ofReal.continuousAt
      have hs : ContinuousAt (fun t : ℝ => t + h) x :=
        (continuous_id.add continuous_const).continuousAt
      exact (hp.comp' (f := fun t : ℝ => t + h) (x := x) hs).continuousWithinAt
    · exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx0)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hN2 : N ≤ 2 * N := by linarith
  have hint (χ : DirichletCharacter ℂ (q : ℕ)) : IntervalIntegrable (F χ) volume N (2 * N) :=
    (hcont χ).intervalIntegrable_of_Icc hN2
  have hI : (∑ χ, ∫ x in (a : ℝ)..(b : ℝ), F χ x) ≤ C₁ * h ^ 2 * N * L ^ (-A) := by
    calc _ ≤ ∑ χ, ∫ x in N..2 * N, F χ x := Finset.sum_le_sum fun χ _ =>
          intervalIntegral.integral_mono_interval ha habR hb (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hint χ)
      _ = ∫ x in N..2 * N, ∑ χ, F χ x :=
          (intervalIntegral.integral_finsetSum (fun χ _ => hint χ)).symm
      _ ≤ _ := hfixed N hN q h T hh0 hhN hqU hcrit hUT hqT Z hZ href hc
  have hlogprod : L ^ 2 * L ^ (-(A + 2)) = L ^ (-A) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
    norm_num
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ χ, (2 * (∫ x in (a : ℝ)..(b : ℝ), F χ x) +
        1280 * (D * L) * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) * h ^ 2 * W χ (N / h)) :=
          Finset.sum_le_sum fun χ _ => sampled_zero_increment_le_weighted_sum (Z χ) (μχ χ)
            a b ha0 hab h hh hN1 (le_of_lt (mul_pos hD hL0)) hTN (by linarith) (by linarith)
            (fun ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.2.1.le, (hZ χ ρ hρ).2.2.1⟩) (hunit χ)
    _ = 2 * (∑ χ, ∫ x in (a : ℝ)..(b : ℝ), F χ x) +
        1280 * (D * L) * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) * h ^ 2 * (∑ χ, W χ (N / h)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (C₁ * h ^ 2 * N * L ^ (-A)) +
        1280 * (D * L) * (E * L) * h ^ 2 * (9 * (5 * (C₂ * N * L ^ (-(A + 2))))) := by
          have hw := hW.trans (mul_le_mul_of_nonneg_left hWU (by norm_num : (0 : ℝ) ≤ 9))
          have hL' : 0 ≤ 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) := by
            have hn : 0 ≤ (⌈2 * T⌉₊ : ℝ) := Nat.cast_nonneg _
            linarith [Real.log_nonneg (show 1 ≤ (⌈2 * T⌉₊ + 1 : ℝ) by linarith)]
          have hw0 : 0 ≤ ∑ χ, W χ (N / h) := by dsimp only [W, μχ]; positivity
          gcongr
    _ = _ := by
      rw [← hlogprod]
      ring

example := (Classical.choose_spec (sampled_zero_variance_all_bands 1 0 (1 / 12) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).2
  ((2 : ℝ) ^ 12) (by linarith [Real.exp_one_lt_three]) (1 : ℕ+) 64 512
  (by norm_num) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (↑(12 : ℕ) * (5 / 6 - 1 / 12) : ℝ) = ↑(9 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num)
  (by norm_num) (by norm_num) (by norm_num) 4096 4097 (by norm_num) (by decide) (by norm_num)
  (fun _ => ∅) (by simp) (by simp) (by simp)

end LeanLab.Perelli1996.CharacterDyadic784

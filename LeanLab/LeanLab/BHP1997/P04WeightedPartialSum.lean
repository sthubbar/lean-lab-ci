/-
P0069 pages 22, 43 and 45. Weighted nonprincipal estimate for a partial sum.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04Lemma9Continuous
import LeanLab.BHP1997.P04WeightedMeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset MeasureTheory

/-- Auxiliary to P0069 page 45. A nonprincipal partial sum with length at
most the square of the weight scale has weighted second moment bounded by
the modulus divided by the scale and a fixed logarithmic power.
CONDITIONAL on Lemma 9. -/
theorem p04_weighted_partial_sum (h9 : MeanValue132.Lemma9) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {q : ℕ} [NeZero q] {N x Y T : ℝ},
      1 ≤ Real.log x → 2 ≤ x → 2 ≤ T → T ≤ Y → Y + 1 ≤ x →
      2 ≤ N → N ≤ x → N ≤ T ^ 2 → (q : ℝ) ≤ T →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-Y)..Y, ‖MeanValue132.partialSum N χ t‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
        C * ((q : ℝ) / T) * Real.log x ^ B := by
  obtain ⟨B, C, hB, hC, hbound⟩ := p04_lemma9_nonprincipal_integral h9
  refine ⟨B, 4 * C * (Real.pi / 2 + 1), hB, by positivity, ?_⟩
  intro q _ N x Y T hlog hx hT hTY hYx hN hNx hNT hqT
  let X := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let L := Real.log x
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) := ‖MeanValue132.partialSum N χ t‖ ^ 2
  let F (t : ℝ) := ∑ χ ∈ X, f χ t
  let K := C * (q : ℝ) * L ^ B
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hlog
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf (χ : DirichletCharacter ℂ q) : Continuous (f χ) := by
    dsimp [f, MeanValue132.partialSum]
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1)
    have he : Continuous Thm4.half := by unfold Thm4.half; fun_prop
    exact continuous_const.div (he.const_cpow (Or.inl hn0)) fun t => Complex.cpow_ne_zero_iff.mpr
      (Or.inl hn0)
  have hF : Continuous F := continuous_finsetSum _ fun χ _ => hf χ
  have hF0 (t : ℝ) : 0 ≤ F t := Finset.sum_nonneg fun χ hχ => sq_nonneg _
  have hcum (u : ℝ) (hu : u ∈ Set.Icc 0 Y) :
      (∫ t in (-u)..u, F t) ≤ (4 * K) * u + (4 * K) * T := by
    let M := ⌈max u T⌉₊
    have hceil : max u T ≤ (M : ℝ) := Nat.le_ceil _
    have huM := (le_max_left u T).trans hceil
    have hTM := (le_max_right u T).trans hceil
    have hM2 := hT.trans hTM
    have hMup : (M : ℝ) ≤ max u T + 1 :=
      (Nat.ceil_lt_add_one (hT0.le.trans (le_max_right u T))).le
    have hMx : (M : ℝ) ≤ x :=
      hMup.trans (le_trans (by gcongr; exact max_le hu.2 hTY) hYx)
    have hqM : q ≤ M := Nat.cast_le.mp (hqT.trans hTM)
    have hNM : N ≤ (M : ℝ) ^ 2 := hNT.trans (pow_le_pow_left₀ hT0.le hTM 2)
    have hshift (χ : DirichletCharacter ℂ q) :
        (∫ t in (0 : ℝ)..(M : ℝ), f χ (-t)) = ∫ t in (-(M : ℝ))..0, f χ t := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg
        (a := (0 : ℝ)) (b := (M : ℝ)) (f χ)
    have hpos := hbound (q := q) (T := M) (N := N) (x := x) (σ := 1)
      hlog hx hM2 hMx hN hNx hNM hqM (by norm_num)
    have hneg := hbound (q := q) (T := M) (N := N) (x := x) (σ := -1)
      hlog hx hM2 hMx hN hNx hNM hqM (by norm_num)
    simp only [one_mul] at hpos
    simp only [neg_one_mul] at hneg
    change (∑ χ ∈ X, ∫ t in (0 : ℝ)..(M : ℝ), f χ t) ≤ _ at hpos
    change (∑ χ ∈ X, ∫ t in (0 : ℝ)..(M : ℝ), f χ (-t)) ≤ _ at hneg
    simp_rw [hshift] at hneg
    have hcent :
        (∫ t in (-(M : ℝ))..(M : ℝ), F t) ≤ 2 * K * M := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (-(M : ℝ)) 0) (hF.intervalIntegrable 0 (M : ℝ))]
      unfold F
      rw [intervalIntegral.integral_finsetSum fun χ _ => (hf χ).intervalIntegrable _ _,
        intervalIntegral.integral_finsetSum fun χ _ => (hf χ).intervalIntegrable _ _]
      have hsum := add_le_add hneg hpos
      change _ ≤ 2 * (C * (q : ℝ) * L ^ B) * M
      linarith only [hsum, show C * ((q : ℝ) * M) * Real.log x ^ B =
        C * (q : ℝ) * L ^ B * M by dsimp [L]; ring]
    have hM : (M : ℝ) ≤ 2 * (u + T) := by
      have hmax : max u T ≤ u + T := max_le (by linarith) (by linarith [hu.1])
      linarith
    calc
      _ ≤ ∫ t in (-(M : ℝ))..(M : ℝ), F t :=
        intervalIntegral.integral_mono_interval (neg_le_neg huM) (by linarith [hu.1]) huM
          (Filter.Eventually.of_forall hF0) (hF.intervalIntegrable _ _)
      _ ≤ 2 * K * M := hcent
      _ ≤ 2 * K * (2 * (u + T)) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  have hw := p04_weighted_integral_of_symmetric_cumulative F hF (by linarith : 0 ≤ Y)
    hT0 (a := 4 * K) (b := 4 * K * T) (by positivity) hcum
  have hd (t : ℝ) : T ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hw' : (∫ t in (-Y)..Y, F t / (T ^ 2 + t ^ 2)) =
      ∑ χ ∈ X, ∫ t in (-Y)..Y, f χ t / (T ^ 2 + t ^ 2) := by
    simp_rw [F, Finset.sum_div]
    exact intervalIntegral.integral_finsetSum fun χ _ =>
      ((hf χ).div (by fun_prop) hd).intervalIntegrable _ _
  rw [hw'] at hw
  refine hw.trans_eq ?_
  change 4 * K * (Real.pi / (2 * T)) + 4 * K * T / T ^ 2 =
    4 * C * (Real.pi / 2 + 1) * ((q : ℝ) / T) * L ^ B
  dsimp [K]
  field_simp

end LeanLab.BHP1997.DecompC165d

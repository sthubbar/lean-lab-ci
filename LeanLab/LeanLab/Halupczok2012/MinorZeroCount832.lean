import LeanLab.Halupczok2012.MinorZeroMean832
import LeanLab.BhowmikGrimmelt2026.RouteWindow508

/-!
The zero sum estimate before display 25 in Perelli Pintz 1993 page 48.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory Set
open LeanLab.PerelliPintz1992.Section6

set_option maxHeartbeats 500000 in
/-- There are finitely many strip zeros at each finite height. The count
on a unit height interval and positive order at each zero give finiteness. -/
theorem zero_set_finite_of_height {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) :
    (zeroSet χ σ T).Finite := by
  classical
  obtain ⟨A, hA, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  let S (i : ℤ) : Set ℂ := {ρ ∈ zeroSet χ σ T | |ρ.im - (i : ℝ)| ≤ 1}
  have hS (i : ℤ) : (S i).Finite := by
    by_contra hf
    let n := ⌊A * Real.log ((q : ℝ) * (|(i : ℝ)| + 2))⌋₊ + 1
    obtain ⟨Z, hZ, hcard⟩ := Set.Infinite.exists_subset_card_eq hf n
    have hcount' := hcount q χ (i : ℝ) Z (fun ρ hρ => by
      have hz := hZ hρ
      exact ⟨hz.1.1, hz.1.2.2.1, hz.1.2.2.2.1, hz.2⟩)
    have hcard' : (n : ℝ) ≤
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) := calc
      (n : ℝ) = ∑ _ρ ∈ Z, (1 : ℝ) := by simp [hcard]
      _ ≤ _ := sum_le_sum fun ρ hρ => by
        have hz := (hZ hρ).1
        have hne : ρ ≠ 1 := by
          intro h
          simpa [h] using hz.2.2.2.1
        exact_mod_cast zero_order_pos χ hz.1 hne
    have hgt : A * Real.log ((q : ℝ) * (|(i : ℝ)| + 2)) < (n : ℝ) := by
      simpa [n] using Nat.lt_floor_add_one (A * Real.log ((q : ℝ) * (|(i : ℝ)| + 2)))
    exact hgt.not_ge (hcard'.trans hcount')
  refine (Set.Finite.biUnion (s := (Set.Icc (⌊-T⌋) ⌊T⌋ : Set ℤ)) (Set.finite_Icc _ _)
    (fun i _ => hS i)).subset ?_
  intro ρ hρ
  have hr := abs_le.mp hρ.2.2.2.2
  refine Set.mem_iUnion₂.mpr ⟨⌊ρ.im⌋, ⟨Int.floor_mono hr.1, Int.floor_mono hr.2⟩, hρ, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one ρ.im]

set_option maxHeartbeats 750000 in
/-- Perelli Pintz 1993 page 48 before display 25. The relative zero
increment has a mean square bound using the right half weight and the
length of the increment. Local zero multiplicities cost logarithms. -/
theorem character_relative_zero_mean_square :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {M Θ Y : ℝ},
      1 ≤ M → 0 < Θ → Θ ≤ 1 → 4 ≤ Y → (q : ℝ) ≤ Y →
      (∫ x in Icc M (3 * M), ‖∑ᶠ ρ ∈ zeroSet χ 0 Y,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            ((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ) * (x : ℂ) ^ ρ‖ ^ 2) ≤
        C * M * Real.log Y ^ 3 * (zeroWeight χ M Θ Y + M * Θ) := by
  classical
  obtain ⟨A, hA, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  let C := 43200 * (1 + A) * (1 + 24 * A)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro q _ χ M Θ Y hM hΘ hΘ₁ hY hqY
  let L := Real.log Y
  let B := 3 * A * L
  let Z := (zero_set_finite_of_height χ 0 Y).toFinset
  let m (ρ : ℂ) := analyticOrderNatAt χ.LFunction ρ
  have hL : 0 < L := Real.log_pos (by linarith)
  have hL₁ : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hZm (ρ : ℂ) (hρ : ρ ∈ Z) : ρ ∈ zeroSet χ 0 Y := (Set.Finite.mem_toFinset _).mp hρ
  have hunit (τ : ℝ) :
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ B := by
    by_cases he : (Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)).Nonempty
    · obtain ⟨ρ, hρ⟩ := he
      have hh := (mem_filter.mp hρ).2
      have hτ : |τ| ≤ Y + 1 / 2 := by
        have hr := (hZm ρ (mem_filter.mp hρ).1).2.2.2.2
        calc
          |τ| = |ρ.im - (ρ.im - τ)| := by congr 1; ring
          _ ≤ |ρ.im| + |ρ.im - τ| := abs_sub _ _
          _ ≤ _ := by linarith
      have hlog : Real.log ((q : ℝ) * (|τ| + 2)) ≤ 3 * L := by
        have hYsq : Y + 5 / 2 ≤ Y ^ 2 := by nlinarith [sq_nonneg (Y - 4)]
        have hbound := mul_le_mul hqY (show |τ| + 2 ≤ Y ^ 2 by linarith)
          (by positivity : 0 ≤ |τ| + 2) (by linarith : 0 ≤ Y)
        have ht := Real.log_le_log (by positivity : 0 < (q : ℝ) * (|τ| + 2)) hbound
        rw [show Y * Y ^ 2 = Y ^ 3 by ring, Real.log_pow] at ht
        exact ht
      refine (hcount q χ τ _ (fun z hz => ?_)).trans (mul_le_mul_of_nonneg_left hlog hA |>.trans_eq (by dsimp [B]; ring))
      have hz' := hZm z (mem_filter.mp hz).1
      exact ⟨hz'.1, hz'.2.2.1, hz'.2.2.2.1, (mem_filter.mp hz).2.trans (by norm_num)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty]
      exact hB
  have hmain := finite_relative_zero_mean_square Z m hM hΘ hΘ₁ (by linarith : 0 ≤ Y) hB
    (fun ρ hρ => ⟨(hZm ρ hρ).2.2.1, (hZm ρ hρ).2.2.2.1.le, (hZm ρ hρ).2.2.2.2⟩) hunit
  have hfilter : Z.filter (fun ρ => 1 / 2 ≤ ρ.re) =
      (zero_set_finite_of_height χ (1 / 2) Y).toFinset := by
    ext ρ
    rw [mem_filter]
    simp only [Z, Set.Finite.mem_toFinset, zeroSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hz, _, h0, h1, ht⟩, hhalf⟩ => ⟨hz, hhalf, h0, h1, ht⟩,
      fun ⟨hz, hhalf, h0, h1, ht⟩ => ⟨⟨hz, h0.le, h0, h1, ht⟩, hhalf⟩⟩
  rw [hfilter, ← finsum_mem_eq_finite_toFinset_sum] at hmain
  have hw : 0 ≤ zeroWeight χ M Θ Y := by
    unfold zeroWeight
    rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ (1 / 2) Y)]
    exact sum_nonneg fun _ _ => by positivity
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ 0 Y)]
  refine hmain.trans ?_
  change 3600 * B * _ * M * (zeroWeight χ M Θ Y + 8 * B * (M * Θ)) ≤
    C * M * L ^ 3 * (zeroWeight χ M Θ Y + M * Θ)
  have hceil : (⌈2 * Y⌉₊ + 1 : ℝ) ≤ Y ^ 2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * Y by linarith)
    nlinarith [sq_nonneg (Y - 4)]
  have hlog : 1 + Real.log (⌈2 * Y⌉₊ + 1 : ℝ) ≤ 3 * L := by
    have hh := Real.log_le_log (by positivity : 0 < (⌈2 * Y⌉₊ + 1 : ℝ)) hceil
    rw [Real.log_pow] at hh
    change Real.log (⌈2 * Y⌉₊ + 1 : ℝ) ≤ (2 : ℝ) * L at hh
    linarith
  have hin : zeroWeight χ M Θ Y + 8 * B * (M * Θ) ≤
      ((1 + 24 * A) * L) * (zeroWeight χ M Θ Y + M * Θ) := by
    have hh : 1 ≤ (1 + 24 * A) * L := by nlinarith
    have hb : 8 * B ≤ (1 + 24 * A) * L := by dsimp [B]; linarith
    calc
      _ ≤ ((1 + 24 * A) * L) * zeroWeight χ M Θ Y + ((1 + 24 * A) * L) * (M * Θ) := by
        exact add_le_add
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hw)
          (mul_le_mul_of_nonneg_right hb (by positivity))
      _ = _ := by ring
  calc
    _ ≤ 3600 * B * (3 * L) * M * (((1 + 24 * A) * L) * (zeroWeight χ M Θ Y + M * Θ)) := by
      gcongr
    _ = (32400 * A * (1 + 24 * A)) * (M * L ^ 3 * (zeroWeight χ M Θ Y + M * Θ)) := by dsimp [B]; ring
    _ ≤ C * (M * L ^ 3 * (zeroWeight χ M Θ Y + M * Θ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [C]
      nlinarith [sq_nonneg A]
    _ = _ := by ring

end LeanLab.Halupczok2012.Split398aMinor

/-
P0044, Cai 2002. The existence assertion in the abstract.
Source: https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Decomp118

namespace LeanLab.Cai2002

/-- Cai page 597 display 1.2. A positive count supplies a small prime and an almost prime. -/
theorem cai2002_representation_of_pos714 (N : ℕ) (hcard : 0 < S N 0.95) :
    ∃ p q : ℕ, p.Prime ∧ Nat.IsAtMostAlmostPrime 2 q ∧
      N = p + q ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) := by
  classical
  change 0 < (Finset.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) ∧
    Nat.IsAtMostAlmostPrime 2 (N - p)) (Finset.range N)).card at hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  obtain ⟨hpN, hpprime, hpsmall, halmost⟩ := Finset.mem_filter.mp hp
  exact ⟨p, N - p, hpprime, halmost, (Nat.add_sub_of_le (Finset.mem_range.mp hpN).le).symm, hpsmall⟩

/-- Cai page 597, abstract and display 1.2. The quantitative bound of pages 597 to 598
implies the existence assertion. The almost prime is at least two.
CONDITIONAL ON MainTheorem. -/
theorem cai2002_representation_of_main714 (hmain : MainTheorem) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ Nat.IsAtMostAlmostPrime 2 q ∧
        N = p + q ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) := by
  obtain ⟨N0, hbound⟩ := hmain
  refine ⟨max N0 (2 ^ 20), fun N hN hlarge => ?_⟩
  have hN20 : (2 : ℕ) ^ 20 ≤ N := (le_max_right N0 _).trans hlarge
  have h4 : 4 ≤ N := (by norm_num : 4 ≤ (2 : ℕ) ^ 20).trans hN20
  have h0 : 0 < 0.01 * C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2 := by
    have h := mul_pos (by norm_num : (0 : ℝ) < 0.01) (leaf118_scale_pos N (by omega))
    simpa only [mul_div_assoc, mul_assoc] using h
  have hpos : 0 < (S N 0.95 : ℝ) :=
    h0.trans (hbound N hN ((le_max_left N0 _).trans hlarge))
  obtain ⟨p, q, hp, hq, heq, hpsmall⟩ :=
    cai2002_representation_of_pos714 N (by exact_mod_cast hpos)
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast h4
  have hNpos : 0 < (N : ℝ) := by linarith
  have hstart : (2 : ℝ) ^ (20 : ℝ) ≤ N := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hN20
  have hpower : (2 : ℝ) ≤ (N : ℝ) ^ (0.05 : ℝ) := by
    calc
      2 = ((2 : ℝ) ^ (20 : ℝ)) ^ (0.05 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hstart (by norm_num)
  have hproduct : (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (0.05 : ℝ) = N := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hhalf : 2 * (p : ℝ) ≤ N := by
    have h := mul_le_mul_of_nonneg_left hpower
      (Real.rpow_nonneg hNpos.le (0.95 : ℝ))
    linarith
  have heqReal : (N : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast heq
  have hqReal : (2 : ℝ) ≤ q := by linarith
  exact ⟨p, q, hp, by exact_mod_cast hqReal, hq, heq, hpsmall⟩

end LeanLab.Cai2002

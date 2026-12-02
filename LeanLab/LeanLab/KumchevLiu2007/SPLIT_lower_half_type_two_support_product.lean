/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- Liu and Zhan 1997 page 382 after display 13, used in P0088 page 10
Lemma 3.2. The frequencies divisible by a fixed first variable in
the short square window are the products of that first variable
with the positive second variables in the corresponding root interval. -/
theorem type_two_support_product (x M : ℝ) (hx : 0 < x) (hM : 0 < M)
    (m : ℕ) (hm : M ≤ (m : ℝ)) :
    let N := ⌊Real.sqrt (3 * x)⌋₊
    let K := ⌊2 * Real.sqrt x / M⌋₊
    ((Finset.range (N + 1)).filter (fun n : ℕ => m ∣ n ∧ x < (n : ℝ) ^ 2)) =
      ((Finset.Icc 1 K).filter (fun n : ℕ =>
        Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x))).image (fun n => m * n) := by
  dsimp only
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let K := ⌊2 * Real.sqrt x / M⌋₊
  have hs₃ : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx.le]
    linarith
  have hLower (n : ℕ) : x < (n : ℝ) ^ 2 ↔ Real.sqrt x < n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
    rw [Real.sqrt_lt_sqrt_iff hx.le, Real.sq_sqrt (sq_nonneg (n : ℝ))]
  have hUpper (n : ℕ) : n ≤ N ↔ (n : ℝ) ≤ Real.sqrt (3 * x) := by
    exact Nat.le_floor_iff (Real.sqrt_nonneg _)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hd, hlo⟩
    obtain ⟨k, rfl⟩ := hd
    have hklo := (hLower _).mp hlo
    have hkhi := (hUpper _).mp hn
    push_cast at hklo hkhi
    have hk1 : 1 ≤ k := by
      by_contra! h
      have hk : k = 0 := by omega
      simp [hk] at hklo
      exact (Real.sqrt_nonneg x).not_gt hklo
    have hkK : k ≤ K := by
      apply Nat.le_floor
      apply (le_div_iff₀ hM).mpr
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)).trans
        (by rw [mul_comm]; exact hkhi.trans hs₃)
    exact ⟨k, ⟨⟨hk1, hkK⟩, hklo, hkhi⟩, rfl⟩
  · rintro ⟨k, ⟨_, hklo, hkhi⟩, rfl⟩
    have hc : ((m * k : ℕ) : ℝ) = (m : ℝ) * k := by push_cast; rfl
    rw [← hc] at hklo hkhi
    exact ⟨(hUpper _).mpr hkhi, dvd_mul_right _ _, (hLower _).mpr hklo⟩

end LeanLab.KumchevLiu2007.BlockSplit628

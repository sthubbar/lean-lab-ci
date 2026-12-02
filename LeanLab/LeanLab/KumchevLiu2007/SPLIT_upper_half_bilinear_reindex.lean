/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
A divisor convolution with two coefficients is the same bilinear sum
after changing variables from the product to its free cofactor. -/
theorem upper_half_bilinear_reindex (R : Finset ℕ) (N : ℕ) (a b g : ℕ → ℂ)
    (P : ℕ → Prop) [DecidablePred P]
    (hR : ∀ m ∈ R, 0 < m) (hP : ∀ n, P n → 0 < n ∧ n ≤ N) :
    (∑ m ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
      a m * b k * g (m * k)) =
    ∑ n ∈ (Finset.range (N + 1)).filter P,
      (∑ m ∈ n.divisors.filter (fun m => m ∈ R), a m * b (n / m)) * g n := by
  classical
  let S := (Finset.range (N + 1)).filter P
  have hr (m : ℕ) (hm : m ∈ R) :
      (∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
        a m * b k * g (m * k)) =
      ∑ n ∈ S.filter (fun n => m ∣ n), a m * b (n / m) * g n := by
    refine Finset.sum_nbij' (fun k => m * k) (fun n => n / m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hPk := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP _ hPk).2), hPk⟩, dvd_mul_right _ _⟩
    · intro n hn
      obtain ⟨hnS, hmn⟩ := Finset.mem_filter.mp hn
      have hnP := (Finset.mem_filter.mp hnS).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self n m).trans (hP _ hnP).2)),
          by simpa only [Nat.mul_div_cancel' hmn] using hnP⟩
    · intro k _
      exact Nat.mul_div_cancel_left k (hR _ hm)
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro k _
      rw [Nat.mul_div_cancel_left k (hR _ hm)]
  change _ = ∑ n ∈ S, (∑ m ∈ n.divisors.filter (fun m => m ∈ R), a m * b (n / m)) * g n
  rw [Finset.sum_congr rfl hr]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_comm' fun m n => ?_
  constructor
  · rintro ⟨hm, hn⟩
    obtain ⟨hnS, hmn⟩ := Finset.mem_filter.mp hn
    exact ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hmn, (hP _ (Finset.mem_filter.mp hnS).2).1.ne'⟩, hm⟩, hnS⟩
  · rintro ⟨hm, hn⟩
    obtain ⟨hmd, hmR⟩ := Finset.mem_filter.mp hm
    exact ⟨hmR, Finset.mem_filter.mpr ⟨hn, Nat.dvd_of_mem_divisors hmd⟩⟩

end LeanLab.KumchevLiu2007.BlockSplit628

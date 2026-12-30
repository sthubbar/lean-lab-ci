/-
Split the full prime window at its midpoint. The lower and upper estimate
leaves concern disjoint partial sums, and the identity leaf recombines them.
No existing statement is changed and no new definition is introduced.
-/
import LeanLab.BHP1997.SPLIT_kept52_prime_32

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Split the prime window at w into its lower and upper parts when u ≤ w ≤ v. -/
theorem leaf_full_prime_sum_midpoint_identity {u v w : ℝ} (huw : u ≤ w) (hwv : w ≤ v)
    (f : ℕ → ℂ) :
    ∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v), f p =
      ∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ w), f p +
      ∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ w < (n : ℝ) ∧ (n : ℝ) ≤ v), f p := by
  classical
  -- The proof follows from `Finset.sum_filter_add_sum_filter_not`.
  have h :=
    Finset.sum_filter_add_sum_filter_not
      (s := Finset.range (⌊v⌋₊ + 1))
      (p := fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)
      (q := fun n : ℕ => (n : ℝ) ≤ w) (f := f)
  -- Simplify the predicates using the hypotheses `huw` and `hwv`.
  have h₁ :
      (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v ∧ (n : ℝ) ≤ w) =
        fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ w := by
    funext n
    constructor
    · intro h
      rcases h with ⟨hp, hu, hvle, hwle⟩
      exact ⟨hp, hu, le_trans hvle hwle⟩
    · intro h
      rcases h with ⟨hp, hu, hwle⟩
      exact ⟨hp, hu, hwv, hwle⟩
  have h₂ :
      (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v ∧ ¬((n : ℝ) ≤ w)) =
        fun n : ℕ => n.Prime ∧ w < (n : ℝ) ∧ (n : ℝ) ≤ v := by
    funext n
    constructor
    · intro h
      rcases h with ⟨hp, hu, hvle, hnot⟩
      have hlt : w < (n : ℝ) := lt_of_not_ge hnot
      exact ⟨hp, hlt, hvle⟩
    · intro h
      rcases h with ⟨hp, hlt, hvle⟩
      have hnot : ¬((n : ℝ) ≤ w) := by
        intro hle; exact (not_lt_of_ge hle) hlt
      exact ⟨hp, huw.trans_lt? (by linarith), hvle, hnot⟩
  simpa [h₁, h₂, and_left_comm, and_assoc] using h

/-- LEAF: Bound the lower half of the prime window, from u to the midpoint w. -/
theorem leaf_full_prime_sum_lower {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ P u v w : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ w → w ≤ v → v ≤ 2 * P → w ≤ (u + v) / 2 →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ w),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
        K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: Bound the upper half of the prime window, from the midpoint w to v. -/
theorem leaf_full_prime_sum_upper {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ P u v w : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ w → u ≤ w → w ≤ v → v ≤ 2 * P → (u + v) / 2 ≤ w →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ w < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
        K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- Assembly of the midpoint identity and the two partial-window estimates. -/
theorem leaf_full_prime_sum_split {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) → P ≤ u → u ≤ v → v ≤ 2 * P → ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) → ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v), (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤ K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K₁, C₁, hlower⟩ := leaf_full_prime_sum_lower hε hε8 A' hA'
  obtain ⟨K₂, C₂, hupper⟩ := leaf_full_prime_sum_upper hε hε8 A' hA'
  refine ⟨K₁ + K₂, max C₁ C₂, ?_⟩
  intro x hx P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have huw : u ≤ (u + v) / 2 := by linarith
  have hwv : (u + v) / 2 ≤ v := by linarith
  have hPmid : P ≤ (u + v) / 2 := hPu.trans huw
  have hxlower : C₁ ≤ x := (le_max_left C₁ C₂).trans hx
  have hxupper : C₂ ≤ x := (le_max_right C₁ C₂).trans hx
  have hlow := hlower x hxlower P u v ((u + v) / 2) hPlo hPhi hPu huw hwv hv2 le_rfl t htlo hthi
  have hupp := hupper x hxupper P u v ((u + v) / 2) hPlo hPhi hPmid huw hwv hv2 le_rfl t htlo hthi
  have hid := leaf_full_prime_sum_midpoint_identity huw hwv
    (fun p : ℕ => (1 : ℂ) / (p : ℂ) ^ Thm4.half t)
  rw [hid]
  calc
    ‖(∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ (u + v) / 2),
        (1 : ℂ) / (p : ℂ) ^ Thm4.half t) +
      ∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ (u + v) / 2 < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖
        ≤ ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ (u + v) / 2),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ +
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ (u + v) / 2 < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ := norm_add_le _ _
    _ ≤ K₁ * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') +
        K₂ * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := add_le_add hlow hupp
    _ = (K₁ + K₂) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d

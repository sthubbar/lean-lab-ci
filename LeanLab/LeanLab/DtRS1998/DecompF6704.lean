/-
Split of leaf_k_1700_1799 for FREE-nv-10 task6704.

Target: for every block k in [1700, 1800), one finite prime list qs covers every
even offset j < (10^9)/2 + 1, i.e. some q in qs has q <= B + 2*j and B + 2*j - q
prime, where B = 4*10^11 + 10^9*k.

The four leaves partition the offset indices into four consecutive intervals.
Each leaf supplies one prime list, valid for all k in [1700, 1800), for one
interval.  The assembly concatenates the four lists into one qs and selects the
interval containing each offset.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp270e

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

#eval (125000001 : ℕ) = 125000001
#eval ((10 ^ 9 : ℕ) / 2 + 1) = 500000001

/-! LEAF 1: first offset interval -/

/-- LEAF. First offset interval of the [1700, 1800) window.  One prime list covers every block k with 1700 ≤ k < 1800 and every offset index 0 ≤ j < 125000001.  This leaf checks only the first quarter of the offset range. -/
theorem leaf_k_1700_1799_interval0 :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 1700 ≤ k → k < 1800 → ∀ j : ℕ, 0 ≤ j → j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
  sorry

/-! LEAF 2: second offset interval -/

/-- LEAF. Second offset interval of the [1700, 1800) window.  One prime list covers every block k with 1700 ≤ k < 1800 and every offset index 125000001 ≤ j < 250000001.  This leaf checks only the second quarter of the offset range. -/
theorem leaf_k_1700_1799_interval1 :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 1700 ≤ k → k < 1800 → ∀ j : ℕ, 125000001 ≤ j → j < 250000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
  sorry

/-! LEAF 3: third offset interval -/

/-- LEAF. Third offset interval of the [1700, 1800) window.  One prime list covers every block k with 1700 ≤ k < 1800 and every offset index 250000001 ≤ j < 375000001.  This leaf checks only the third quarter of the offset range. -/
theorem leaf_k_1700_1799_interval2 :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 1700 ≤ k → k < 1800 → ∀ j : ℕ, 250000001 ≤ j → j < 375000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
  sorry

/-! LEAF 4: fourth offset interval -/

/-- LEAF. Fourth offset interval of the [1700, 1800) window.  One prime list covers every block k with 1700 ≤ k < 1800 and every offset index 375000001 ≤ j < 500000001.  This leaf checks only the fourth quarter of the offset range. -/
theorem leaf_k_1700_1799_interval3 :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 1700 ≤ k → k < 1800 → ∀ j : ℕ, 375000001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
  sorry

/-! Assembly -/

/-- Assembly of the [1700, 1800) window from the four offset-interval leaves.  The four prime lists are concatenated into one qs, and the interval containing an offset selects its successful Boolean check. -/
theorem leaf_k_1700_1799_F6704 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 1700 ≤ k → k < 1800 →
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide
        (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
          (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨q0, hp0, hc0⟩ := leaf_k_1700_1799_interval0
  obtain ⟨q1, hp1, hc1⟩ := leaf_k_1700_1799_interval1
  obtain ⟨q2, hp2, hc2⟩ := leaf_k_1700_1799_interval2
  obtain ⟨q3, hp3, hc3⟩ := leaf_k_1700_1799_interval3
  refine ⟨q0 ++ q1 ++ q2 ++ q3, ?_, ?_⟩
  · -- every entry of the concatenated list is prime
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq | hq | hq)
    · exact hp0 q hq
    · exact hp1 q hq
    · exact hp2 q hq
    · exact hp3 q hq
  · -- the concatenated list covers every offset for every block
    intro k hklo hkhi
    rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    by_cases h0 : j < 125000001
    · have h : q0.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true :=
        hc0 k hklo hkhi j (by omega) h0
      simp only [List.any_append, h, Bool.true_or, Bool.or_true]
    · by_cases h1 : j < 250000001
      · have h : q1.any (fun q => decide
            (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true :=
          hc1 k hklo hkhi j (by omega) h1
        simp only [List.any_append, h, Bool.true_or, Bool.or_true]
      · by_cases h2 : j < 375000001
        · have h : q2.any (fun q => decide
              (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true :=
            hc2 k hklo hkhi j (by omega) h2
          simp only [List.any_append, h, Bool.true_or, Bool.or_true]
        · have h : q3.any (fun q => decide
              (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true :=
            hc3 k hklo hkhi j (by omega) (by omega)
          simp only [List.any_append, h, Bool.true_or, Bool.or_true]

#print axioms leaf_k_1700_1799_F6704

end LeanLab.DtRS1998.Decomp270e

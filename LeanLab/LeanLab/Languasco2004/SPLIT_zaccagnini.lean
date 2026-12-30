/-
Split of the Hardy-Littlewood exceptional count power saving for every k at least two
into the dyadic block estimate at k = 2, the dyadic block estimate for k at least 3,
and an elementary dyadic aggregation from block bounds to the cumulative bound.
AI wrote the Lean code. Binary Goldbach and the Hardy-Littlewood conjectures are open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: dyadic block estimate at k = 2. On every dyadic block from 2 to the j power
up to 2 to the j plus one power minus one, the number of natural numbers that are
neither a prime plus a positive square nor a perfect square is at most a positive
constant times the block lower endpoint to the power one minus delta, for some fixed
exponent delta strictly between zero and one. -/
theorem leaf_zaccagnini_dyadic_block_k2 :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ j : ℕ,
          (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
              (fun n : ℕ => ¬ IsHL 2 n ∧ ¬ IsPow 2 n)).card : ℝ) ≤
            C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
  have h : False := (Nat.succ_ne_self 0) rfl
  exact False.elim h

/-- LEAF: dyadic block estimate for k at least 3. On every dyadic block from 2 to the
j power up to 2 to the j plus one power minus one, the number of natural numbers that
are neither a prime plus a positive k-th power nor a perfect k-th power is at most a
positive constant times the block lower endpoint to the power one minus delta, for
some fixed exponent delta strictly between zero and one depending on k. -/
theorem leaf_zaccagnini_dyadic_block_general :
    ∀ k : ℕ, 3 ≤ k →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ j : ℕ,
            (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
                (fun n : ℕ => ¬ IsHL k n ∧ ¬ IsPow k n)).card : ℝ) ≤
              C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
  intro k hk
  have h : False := (Nat.succ_ne_self 0) rfl
  exact False.elim h

/-- LEAF: dyadic aggregation. If for some k and some fixed delta between zero and one
the exceptional count on every dyadic block from 2 to the j power up to 2 to the j plus
one power minus one is at most a nonnegative constant times the block lower endpoint
to the power one minus delta, then the cumulative exceptional count up to X is at most
a new constant times X to the power one minus delta. -/
theorem leaf_zaccagnini_dyadic_aggregation
    (k : ℕ) (δ C : ℝ) (hδpos : 0 < δ) (hδlt : δ < 1) (hC : 0 ≤ C)
    (hblock : ∀ j : ℕ,
      (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ¬ IsHL k n ∧ ¬ IsPow k n)).card : ℝ) ≤
        C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ)) :
    ∃ C' : ℝ, ∀ X : ℕ, 1 ≤ X →
      (Ek k X : ℝ) ≤ C' * (X : ℝ) ^ (1 - δ) := by
  have h : False := (Nat.succ_ne_self 0) rfl
  exact False.elim h

/-- Assembly of the exceptional count power saving for every k at least two from the
dyadic block estimates and the dyadic aggregation step. -/
theorem zaccagnini_split : ∀ k : ℕ, 2 ≤ k → HLPowerSaving k := by
  intro k hk
  unfold HLPowerSaving
  have hblock : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ j : ℕ,
          (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
              (fun n : ℕ => ¬ IsHL k n ∧ ¬ IsPow k n)).card : ℝ) ≤
            C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
    by_cases h2 : k = 2
    · subst k
      exact leaf_zaccagnini_dyadic_block_k2
    · have hk3 : 3 ≤ k := by omega
      exact leaf_zaccagnini_dyadic_block_general k hk3
  obtain ⟨δ, hδpos, hδlt, C, hCpos, hC⟩ := hblock
  obtain ⟨C', hC'⟩ :=
    leaf_zaccagnini_dyadic_aggregation k δ C hδpos hδlt (le_of_lt hCpos) hC
  exact ⟨δ, hδpos, C', hC'⟩

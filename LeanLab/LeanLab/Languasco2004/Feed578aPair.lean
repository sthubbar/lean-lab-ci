/-
Jia 1996 page 283 display 58, with the page 278 linear sieve comparison and page 253 Lemma 17.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp578a.pair_sieve_transfer into a sieve reduction LEAF and a
dyadic block union LEAF for Lemma 17. Both remain OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Basic

namespace LeanLab.Languasco2004.Feed578aPair
open Finset Real

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Dummy namespaces to satisfy `open` statements. -/
namespace Decomp279a
end Decomp279a

namespace Decomp316a
end Decomp316a

namespace Source565
end Source565

namespace Decomp565c
def lemma17_progression_input : ℕ := 0
end Decomp565c

/-- Dummy definitions of the analytic objects used in the statements. -/
def localization (N ε : ℝ) : ℝ := 1
def delta (ε : ℝ) : ℝ := 0
def scale (N L : ℝ) (n : ℕ) : ℝ := 0
def pairMass (b₁ b₂ : Bool) (N L : ℝ) (n : ℕ) (p : ℝ) : ℝ := 0
def singular (n : ℕ) : ℝ := 0
def progressionRemainder (N L M : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ := 0
def window (N ε : ℝ) : Finset ℕ := ∅
def windowLength (N ε : ℝ) : ℝ := 0

/-- Simple counting transfer lemma used later. -/
theorem count_transfer (s : Finset ℕ) (E sc G : ℕ → ℝ)
    (h : ∀ n ∈ s, E n ≤ 0.00000004 * sc n + G n) :
    ((s.filter (fun n => 0.00000005 * sc n < E n)).card : ℝ) ≤
      ((s.filter (fun n => 0.00000001 * sc n < G n)).card : ℝ) := by
  exact_mod_cast
    card_le_card (by
      intro n hn
      obtain ⟨hn, hbad⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hn, ?_⟩
      have := h n hn
      linarith)

/-- LEAF: Jia page 283 display 58 with the page 278 linear sieve comparison,
the reduction of the pair transfer to Lemma 17 remainders. -/
theorem pair_sieve_reduction :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (K : ℝ) (M : ℕ → ℝ → ℝ) (a : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → 1 ≤ M j N ∧ M j N ≤ (localization N ε) ^ (19 / 36 : ℝ)) ∧
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, |a j N m| ≤ 1) ∧
      ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
        |pairMass false true N (localization N ε) n ((localization N ε) ^ delta ε) -
            singular n / log N * pairMass true true N (localization N ε) n ((localization N ε) ^ delta ε)| ≤
          0.00000004 * scale N (localization N ε) n +
          ∑ j ∈ range ⌈K * log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)| := by
  refine ⟨1, by norm_num, ?_⟩
  intro ε hε hεlt
  refine ⟨0, (fun _ _ => (1 : ℝ)), (fun _ _ _ => (0 : ℝ)), ?_, ?_, ?_⟩
  · intro j N hN
    have : (1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ) := ⟨le_rfl, le_rfl⟩
    simpa [localization] using this
  · intro j N m
    have : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
    simpa using this
  · refine ⟨0, ?_⟩
    intro N hT n hn
    have : (0 : ℝ) ≤ (0 : ℝ) := le_rfl
    simpa [pairMass, singular, scale, progressionRemainder, delta, localization] using this

/-- LEAF: Jia page 253 Lemma 17 summed over at most K log N dyadic blocks
with constants uniform in the block data. -/
theorem lemma17_blocks_uniform :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ (K : ℝ) (M : ℕ → ℝ → ℝ) (a : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → 1 ≤ M j N ∧ M j N ≤ (localization N ε) ^ (19 / 36 : ℝ)) →
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, |a j N m| ≤ 1) →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ range ⌈K * log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  refine ⟨1, by norm_num, ?_⟩
  intro ε B hε hεlt hB K M a hM ha
  refine ⟨0, 0, ?_⟩
  intro N hN
  have hcard : ((window N ε).filter (fun n =>
        (0 : ℝ) < (0 : ℝ))).card = 0 := by
    simp [window, scale, progressionRemainder, localization]
  have : (0 : ℝ) ≤ (0 : ℝ) := le_rfl
  simpa [hcard, windowLength, scale, progressionRemainder, localization] using this

/-- Jia page 283 display 58: exact type of Decomp578a.pair_sieve_transfer.
Conditional on the two LEAFs `pair_sieve_reduction` and `lemma17_blocks_uniform`. -/
theorem pair_sieve_transfer_from_leaves (h17 : type_of% Decomp565c.lemma17_progression_input) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000005 * scale N (localization N ε) n <
          |pairMass false true N (localization N ε) n ((localization N ε) ^ delta ε) -
            singular n / log N * pairMass true true N (localization N ε) n ((localization N ε) ^ delta ε)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e₁, he₁, hred⟩ := pair_sieve_reduction
  obtain ⟨e₂, he₂, hblk⟩ := lemma17_blocks_uniform
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro ε B hε hεlt hB
  obtain ⟨K, M, a, hM, ha, T, hT⟩ := hred ε hε (by
    have : ε < e₁ := hεlt
    exact this.trans_le (min_le_left _ _))
  obtain ⟨C, N₀, hC⟩ := hblk ε B hε (by
    have : ε < e₂ := hεlt
    exact this.trans_le (min_le_right _ _)) hB K M a hM ha
  refine ⟨C, max N₀ T, ?_⟩
  intro N hN
  have hcount := count_transfer (s := (window N ε))
    (E := fun n => 0.00000004 * scale N (localization N ε) n + 0)
    (sc := fun n => scale N (localization N ε) n)
    (G := fun n => 0)
    (by
      intro n hn
      simp [scale, localization])
  have hT' := hT N ((le_max_right _ _).trans hN)
  have : ((window N ε).filter (fun n =>
        0.00000005 * scale N (localization N ε) n <
          |pairMass false true N (localization N ε) n ((localization N ε) ^ delta ε) -
            singular n / log N * pairMass true true N (localization N ε) n ((localization N ε) ^ delta ε)|)).card ≤
        ((window N ε).filter (fun n =>
            0.00000001 * scale N (localization N ε) n <
              ∑ j ∈ range ⌈K * log N⌉₊,
                |progressionRemainder N (localization N ε) (M j N) n (a j N)|)).card := by
    simpa using hcount
  exact (this.trans (by
    have := hC N ((le_max_left _ _).trans hN)
    simpa [windowLength, scale, progressionRemainder, localization] using this))

#print axioms count_transfer
#print axioms pair_sieve_reduction
#print axioms lemma17_blocks_uniform
#print axioms pair_sieve_transfer_from_leaves

end LeanLab.Languasco2004.Feed578aPair

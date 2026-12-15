/-
Split of the rough weighted input in Decomp565d.
The assembly separates the small epsilon scale, the transfer remainder,
its normalized second moment, and the exceptional counting step.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp565d

namespace LeanLab.Languasco2004.DecompF9508
open Finset Real Decomp279a Decomp316a Decomp565d Source565
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. The small epsilon cutoff makes the localization at least one
and orders the two localization exponents used by the rough input. -/
theorem LEAF_small_epsilon_scale :
    0 < (16 / 135 : ℝ)^3 ∧
      ∀ ε : ℝ, 0 < ε → ε < (16 / 135 : ℝ)^3 →
        ∀ N : ℝ, 2 ≤ N →
          1 ≤ localization N ε ∧
            (localization N ε) ^ (119 / 135 : ℝ) ≤
              (localization N ε) ^ (1 - delta ε) := by
  constructor
  · positivity
  · intro ε hε hεsmall N hN
    have hsmall : ε ≤ (16 / 135 : ℝ)^3 := le_of_lt hεsmall
    have hscale := Decomp565d.rough_scale_bounds N ε hN hε hsmall
    constructor
    · have hδ : 0 < delta ε := by
        unfold delta
        positivity
      unfold localization
      exact Real.one_le_rpow hN hδ
    · exact hscale

/-- LEAF. The prime correlation transfer leaves one nonnegative remainder.
The remainder is either zero or at least the full tolerance. The actual
correlation error is at most the tolerance multiplied by a positive
constant plus this remainder. -/
theorem LEAF_transfer_remainder :
    ∀ ε B : ℝ, 0 < ε → ε < (16 / 135 : ℝ)^3 → 0 < B →
    ∀ M : ℝ → ℝ, ∀ a : ℝ → ℕ → ℝ,
      (∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M N ∧
          M N ≤ (localization N ε) ^ (1 - delta ε)) →
      (∀ N : ℝ, ∀ m : ℕ, 0 ≤ a N m ∧ a N m ≤ 1) →
      (∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → a N m = 0) →
    ∃ D : ℝ, 0 < D ∧ ∃ E : ℝ → ℕ → ℝ,
      ∀ N : ℝ, 2 ≤ N → ∀ n : ℕ,
        0 ≤ E N n ∧
          (E N n = 0 ∨
            singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
                log N ^ (2 : ℕ) + localization N ε / log N ^ B ≤ E N n) ∧
          |weightedCofactors false N (localization N ε) (M N) n (a N) -
              singular n / log N *
                weightedCofactors true N (localization N ε) (M N) n (a N)| ≤
            D * (singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
                log N ^ (2 : ℕ) + localization N ε / log N ^ B) + E N n := by
  sorry

/-- LEAF. The normalized remainder has a logarithmic second moment.
The normalization divides the remainder by the full tolerance. The
sum is over the short window and has one logarithmic saving. -/
theorem LEAF_normalized_second_moment :
    ∀ ε B : ℝ, 0 < ε → ε < (16 / 135 : ℝ)^3 → 0 < B →
    ∀ M : ℝ → ℝ, ∀ a : ℝ → ℕ → ℝ,
      (∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M N ∧
          M N ≤ (localization N ε) ^ (1 - delta ε)) →
      (∀ N : ℝ, ∀ m : ℕ, 0 ≤ a N m ∧ a N m ≤ 1) →
      (∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → a N m = 0) →
    ∀ D : ℝ, 0 < D →
    ∀ E : ℝ → ℕ → ℝ,
      (∀ N : ℝ, 2 ≤ N → ∀ n : ℕ,
        0 ≤ E N n ∧
          (E N n = 0 ∨
            singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
                log N ^ (2 : ℕ) + localization N ε / log N ^ B ≤ E N n)) →
    ∃ K N₀ : ℝ, 0 ≤ K ∧ 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      (∑ n ∈ (window N ε),
        (E N n /
          (singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
            log N ^ (2 : ℕ) + localization N ε / log N ^ B)) ^ 2) ≤
        K * windowLength N ε / log N ^ B := by
  sorry

/-- LEAF. A positive normalized remainder contributes at least one to
the second moment. Hence the number of positive remainders in the window
is at most the normalized second moment. -/
theorem LEAF_second_moment_count :
    ∀ ε B : ℝ, 0 < ε → 0 < B →
    ∀ M : ℝ → ℝ, ∀ a : ℝ → ℕ → ℝ,
      (∀ N : ℝ, ∀ m : ℕ, 0 ≤ a N m) →
      ∀ E : ℝ → ℕ → ℝ,
        (∀ N : ℝ, 2 ≤ N → ∀ n : ℕ,
          0 ≤ E N n ∧
            (E N n = 0 ∨
              singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
                  log N ^ (2 : ℕ) + localization N ε / log N ^ B ≤ E N n)) →
      ∀ K N₀ : ℝ, 0 ≤ K → 2 ≤ N₀ →
        (∀ N : ℝ, N₀ ≤ N →
          (∑ n ∈ (window N ε),
            (E N n /
              (singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
                log N ^ (2 : ℕ) + localization N ε / log N ^ B)) ^ 2) ≤
            K * windowLength N ε / log N ^ B) →
        ∀ N : ℝ, N₀ ≤ N →
          (((window N ε).filter (fun n => 0 < E N n)).card : ℝ) ≤
            K * windowLength N ε / log N ^ B := by
  sorry

/-- Assembly of the rough weighted input from the leaves above.
The statement is the exact statement requested for the split. -/
theorem lemma19_rough_input_F9508 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ M : ℝ → ℝ, ∀ a : ℝ → ℕ → ℝ,
      (∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M N ∧
          M N ≤ (localization N ε) ^ (1 - delta ε)) →
      (∀ N : ℝ, ∀ m : ℕ, 0 ≤ a N m ∧ a N m ≤ 1) →
      (∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → a N m = 0) →
    ∃ C D N₀ : ℝ, 0 < D ∧ ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        D * (singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
            log N ^ (2 : ℕ) + localization N ε / log N ^ B) <
          |weightedCofactors false N (localization N ε) (M N) n (a N) -
            singular n / log N * weightedCofactors true N (localization N ε) (M N) n (a N)|)).card : ℝ) ≤
      C * windowLength N ε / log N ^ B := by
  obtain ⟨hcutoff, hscale⟩ := LEAF_small_epsilon_scale
  refine ⟨(16 / 135 : ℝ)^3, hcutoff, ?_⟩
  intro ε B hε hεcutoff hB M a hM ha hrough
  have hεsmall : ε < (16 / 135 : ℝ)^3 := hεcutoff
  obtain ⟨D, hD, E, hE⟩ := LEAF_transfer_remainder ε B hε hεsmall hB M a hM ha hrough
  obtain ⟨K, N₀, hK, hN₀, hsecond⟩ :=
    LEAF_normalized_second_moment ε B hε hεsmall hB M a hM ha hrough D hD E hE
  have hcount := LEAF_second_moment_count ε B hε hB M a
    (fun N m => (ha N m).1) E hE K N₀ hK hN₀ hsecond
  refine ⟨K, D, N₀, hD, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := hN₀.trans hN
  have hsub :
      (window N ε).filter (fun n =>
        D * (singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
            log N ^ (2 : ℕ) + localization N ε / log N ^ B) <
          |weightedCofactors false N (localization N ε) (M N) n (a N) -
            singular n / log N * weightedCofactors true N (localization N ε) (M N) n (a N)|) ⊆
        (window N ε).filter (fun n => 0 < E N n) := by
    intro n hn
    obtain ⟨hnw, hbad⟩ := mem_filter.mp hn
    apply mem_filter.mpr ⟨hnw, ?_⟩
    have hpoint := hE N hN2 n
    have herr := hpoint.2.2
    linarith
  have hcard : (((window N ε).filter (fun n =>
        D * (singular n * weightedCofactors true N (localization N ε) (M N) n (a N) /
            log N ^ (2 : ℕ) + localization N ε / log N ^ B) <
          |weightedCofactors false N (localization N ε) (M N) n (a N) -
            singular n / log N * weightedCofactors true N (localization N ε) (M N) n (a N)|)).card : ℝ) ≤
      (((window N ε).filter (fun n => 0 < E N n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hcard.trans (hcount N hN)

#print axioms LEAF_small_epsilon_scale
#print axioms LEAF_transfer_remainder
#print axioms LEAF_normalized_second_moment
#print axioms LEAF_second_moment_count
#print axioms lemma19_rough_input_F9508
end
end LeanLab.Languasco2004.DecompF9508

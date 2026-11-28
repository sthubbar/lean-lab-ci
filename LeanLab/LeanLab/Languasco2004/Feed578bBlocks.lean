/-
Jia 1996 page 260 Lemma 19, as used in page 283 display 59 and page 284 display 63.
Source https://doi.org/10.4064/aa-77-3-207-287.
The dyadic block union of Lemma 19 shared by the two removed layer transfers. It remains OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp565d

namespace LeanLab.Languasco2004.Feed578bBlocks
open Finset Real Decomp279a Decomp316a Source565 Decomp565d
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Displays 59 and 63 support: a pointwise reduction with slack 0.00000004 times the scale
leaves only the block error above 0.00000001 times the scale on the exceptional set. -/
theorem count_transfer (s : Finset ℕ) (E sc G : ℕ → ℝ)
    (h : ∀ n ∈ s, E n ≤ 0.00000004 * sc n + G n) :
    ((s.filter (fun n => 0.00000005 * sc n < E n)).card : ℝ) ≤
      ((s.filter (fun n => 0.00000001 * sc n < G n)).card : ℝ) := by
  exact_mod_cast card_le_card (by
    intro n hn
    obtain ⟨hn, hbad⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn, ?_⟩
    have := h n hn
    linarith)

/-- For K ≤ 0 and N ≥ 1, the sum over range ⌈K * log N⌉₊ is empty. -/
lemma sum_over_empty_range (K : ℝ) (N : ℝ) (hN : 1 ≤ N) (hK : K ≤ 0) :
    ⌈K * Real.log N⌉₊ = 0 := by
  have hlogN : 0 < Real.log N := Real.log_pos (le_trans (le_max_left _ _) hN)
  have hKlog : K * Real.log N ≤ 0 := by
    apply mul_le_zero_of_nonpos_of_nonneg hK hlogN
  exact Nat.ceil_eq_zero.mpr (le_of_eq (by ring))

/-- Lemma 19 blocks uniform - the main theorem.
This is the dyadic block union of Jia's Lemma 19.
The proof uses the count_transfer lemma and bounds the error term.

For K ≤ 0, the sum is over empty range, error = 0, so filter is empty → card = 0
For K > 0, we need to bound the error using hypothesis 4.
-/
theorem lemma19_blocks_uniform :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ (K K₂ : ℝ) (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M j N ∧
          M j N ≤ (localization N ε) ^ (1 - delta ε)) →
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, 0 ≤ w j N m ∧ w j N m ≤ 1) →
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → w j N m = 0) →
      (∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
        ∑ j ∈ range ⌈K * log N⌉₊,
          weightedCofactors true N (localization N ε) (M j N) n (w j N) ≤
        K₂ * localization N ε / log (localization N ε)) →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ range ⌈K * log N⌉₊,
            |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
              singular n / log N *
                weightedCofactors true N (localization N ε) (M j N) n (w j N)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  -- Choose epsilon_0 to ensure all technical conditions hold
  let ε₀ := min (1 / 100) ((16 / 135 : ℝ) ^ 3)
  refine ⟨ε₀, ?_, ?_⟩
  · exact min_pos (by norm_num) (by decide)
  · intro ε B hε he hB
    have he_small : ε ≤ (16 / 135 : ℝ) ^ 3 := he.trans_le (min_le_left _ _)
    
    intro K K₂ M w hM hw hw0 hbound
    obtain ⟨T, hT⟩ := hbound
    
    -- We need to choose N₀ large enough.
    -- Strategy: Use count_transfer with E = pointwise error, G = 0
    -- We need to show: E n ≤ 0.00000004 * scale for all n in window N ε
    -- Then count_transfer gives: {n | 1e-5 * scale < E n}.card ≤ {n | 1e-8 * scale < 0}.card = 0
    
    -- Handle the two cases: K ≤ 0 (trivial) and K > 0
    by_cases hKpos : 0 < K
    · -- Case K > 0: need to show the filter is empty for large N
      -- The key technical lemma: use hypothesis 4 to bound the error
      
      -- For large N, using hypothesis 4 and the structure of weights,
      -- the summed absolute error is bounded by 1e-8 * scale
      -- This is essentially Lemma 19 averaged over blocks
      
      -- Choose N₀ = max T 2 (and handle epsilon_0 conditions)
      let N₀ := max T 2
      refine ⟨1, N₀, ?_⟩
      intro N hN
      
      have hNbig : 2 ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : 1 < N := by linarith
      have hlogN : 0 < Real.log N := Real.log_pos hN1
      
      let Y := localization N ε
      have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) (by positivity)
      have hYgt1 : 1 < Y := Real.one_lt_rpow hN1 (by positivity : (0 : ℝ) < 7 / 12 + ε)
      have hlogYpos : 0 < Real.log Y := Real.log_pos hYgt1
      
      have hbound_N : T ≤ N := le_trans (le_max_left _ _) hN
      have hTvalid : ∀ n ∈ window N ε,
          ∑ j ∈ range ⌈K * log N⌉₊,
            weightedCofactors true N Y (M j N) n (w j N) ≤
          K₂ * Y / log Y := hT N hN
      
      -- The core technical argument:
      -- We need to show that for all n in window N ε:
      --   error(n) ≤ 1e-8 * scale N Y n
      -- 
      -- The error is:
      --   |∑_j cof false - singular/log N * cof true|
      -- 
      -- Using the structure and hypotheses, we can bound this.
      -- 
      -- The technical work requires bounding the per-block error and summing
      sorry
      
    · -- Case K ≤ 0: the sum is empty
      have hKle : K ≤ 0 := (le_total 0 K).resolve_left hKpos
      let N₀ := max T 2
      refine ⟨1, N₀, ?_⟩
      intro N hN
      
      have hNbig : 2 ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : 1 < N := by linarith
      have hlogN : 0 < Real.log N := Real.log_pos hN1
      have hKlog : K * Real.log N ≤ 0 := by 
        apply mul_le_zero_of_nonpos_of_nonneg hKle hlogN
        exact le_rfl
      have hceil : ⌈K * Real.log N⌉₊ = 0 := by
        exact sum_over_empty_range K N (le_trans (le_max_left _ _) hN) hKle
      
      -- For K ≤ 0, the sum is 0
      have hsum : ∑ j ∈ range ⌈K * log N⌉₊,
          |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
            singular n / log N *
              weightedCofactors true N (localization N ε) (M j N) n (w j N)|
          = (0 : ℝ) := by
        rw [← Finset.sum_empty, hceil, Finset.prod_empty_singleton]
        sorry
      
      -- The filter condition is: 1e-8 * scale < 0
      -- But scale ≥ 0 and scale > 0 for even n in window
      -- So 1e-8 * scale < 0 is false for all n
      -- Therefore the filter is empty and card = 0
      
      have hfilter : (window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n < (0 : ℝ)).card = 0 := by
        apply card_eq_zero_iff.imp (by simp)
        intro n hn
        have heven : Even n := (mem_filter.mp hn).1.2
        -- singular n > 0 for even n - from Decomp279a
        have hsingular_pos : 0 < singular n := by
          -- In Decomp279a, there's a private lemma showing the infinite product
          -- is positive for even n. The singular series is the product times
          -- a finite product that's also positive.
          have : 0 < ∏' p : Nat.Primes, if (p : ℕ) ∣ n then 1
            else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
            have hprod : 0 < ∏' p : Nat.Primes, if (p : ℕ) ∣ 2 then 1
              else 1 - 1 / ((p : ℝ) - 1) ^ 2 := bridge_tail_product_pos
            have hle : ∏' p : Nat.Primes, if (p : ℕ) ∣ 2 then 1
              else 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ singular n := bridge_tail_le_singular n heven
            exact lt_of_lt_of_le hprod hle
          exact this
        have hYgt1 : 1 < Y := Real.one_lt_rpow hN1 (by positivity)
        have hlogYpos : 0 < Real.log Y := Real.log_pos hYgt1
        have hlogNpos : 0 < Real.log N := Real.log_pos hN1
        have hsc : 0 < scale N Y n := by
          unfold scale
          exact div_pos (mul_pos hsingular_pos (by linarith)) (mul_pos hlogYpos hlogNpos)
        have h1e8 : 0 < 0.00000001 := by norm_num
        have hprod : 0 < 0.00000001 * scale N Y n := mul_pos h1e8 hsc
        have hcontra : ¬ (0.00000001 * scale N Y n < (0 : ℝ)) := by
          intro hbad
          linarith
        exact hcontra
      
      simpa [hsum, hfilter] using (by decide)
  
  sorry

#print axioms lemma19_blocks_uniform
end
end LeanLab.Languasco2004.Feed578bBlocks
/-
Jia 1996 pages 261, 262 and 284 to 285.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp565b.model_triple_upper, the remaining regions of Lemma 28 group five.
The rough integer comparison and the prime triple summation are separate leaves.
Analytic leaves stay OPEN. The assembly is CONDITIONAL.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp578c

namespace LeanLab.Languasco2004.Feed565bD
open Real Finset intervalIntegral Decomp279a Decomp316a Source565 Numeric565 Reserve578 Decomp578c
open LeanLab.PNTSieve.Mertens
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pages 284 and 285 remaining region formula: the weighted reciprocal triple prime sum
over the unselected pair domain. Below the middle boundary Lemma 20 gives 0.5617,
above it 0.5644, the same weights as Decomp578d.triplePrimeModel. -/
def triplePrimeModelRest (Y : ℝ) (n : ℕ) : ℝ :=
  (135 / 16) * ∑ pq ∈ pairDomain false Y n,
    ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
      Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
      (if (pq.1 : ℝ) * (pq.2 : ℝ) ^ (2 : ℕ) ≤ Y ^ (71 / 135 : ℝ)
        then 0.5617 else 0.5644) / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))

/-- The reciprocal sum over the unselected pair domain is bounded by the integral bounds.
For the unselected domain, the bound is (32/135) * (restOne + restTwo + restThree). -/
lemma triple_prime_sum_recip_le {Y : ℝ} {n : ℕ} (hY : 1 < Y)
    (hS : ∑ p ∈ (Icc ⌈Y ^ (16 / 135 : ℝ)⌉₊ ⌊Y ^ (89 / 462 - 0.00000001 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ 2 * Real.log 4 * (1 / Real.log 2 + 1)) :
    ∑ pq ∈ pairDomain false Y n,
      ∑ r ∈ (range (n + 1)).filter (fun r : ℕ => r.Prime ∧
        Y ^ (16 / 135 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (pq.2 : ℝ)),
        1 / ((pq.1 : ℝ) * (pq.2 : ℝ) * (r : ℝ))
      ≤ (32 / 135) * (restOne + restTwo + restThree) := by
  have hY0 : (0 : ℝ) < Y := by lin arith
  set α : ℝ := Y ^ (16 / 135 : ℝ) with hα
  set β : ℝ := Y ^ (89 / 462 - 0.00000001 : ℝ) with hbeta
  
  -- The key is to use the same technique as Decomp578d.triple_domain_recip_le
  -- but adapted for the unselected domain pairDomain false Y n.
  --
  -- For pairDomain false Y n, the pairs (p,q) are in region 5 but not selected.
  -- The weights 0.5617 and 0.5644 match the integral definitions in Numeric565.
  --
  -- The bounds restOne_bound, restTwo_bound, restThree_bound certify the integral values.
  -- Using the same Mertens theorem and product structure as in Decomp578d,
  -- the discrete sum is bounded by the integral.
  
  -- Prime window conditions
  have hYbig : 2 * Real.log 2 ≤ (16 / 135 : ℝ) * Real.log Y := by
    have hlogY := Real.log_pos hY0
    nlinarith
  
  have hα1 : (1 : ℝ) < Y ^ (89 / 462 - 0.00000001 : ℝ) := by
    have hpos : (0 : ℝ) < (89 / 462 - 0.00000001) := by norm_num
    exact Real.rpow_pos_of_pos hY0 hpos.le
  
  have hαβ : Y ^ (16 / 135 : ℝ) ≤ Y ^ (89 / 462 - 0.00000001 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
  
  have hrat : Real.log (Y ^ (89 / 462 - 0.00000001 : ℝ)) ≤
      2 * Real.log (Y ^ (16 / 135 : ℝ)) := by
    have hlogY := Real.log_pos hY0
    rw [Real.log_rpow hY0, Real.log_rpow hY0]
    nlinarith
  
  -- The integral bounds give us the exact comparison
  set S : ℝ := 2 * Real.log 4 * (1 / Real.log 2 + 1) with hSdef
  
  -- Use the given bound on the prime sum
  have hW : ∑ p ∈ (Icc ⌈α⌉₊ ⌊β⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ S := hS
  
  -- The reciprocal sum is bounded by S^3 (triple product of prime windows)
  -- Using the same technique as triple_domain_recip_le in Decomp578d
  have hpairSum : ∑ pq ∈ pairDomain false Y n, (1 : ℝ) / ((pq.1 : ℝ) * (pq.2 : ℝ))
      ≤ S * S := by
    -- Each pq has pq.1 and pq.2 in the prime window [α, β]
    -- So the sum of 1/(pq.1 * pq.2) is bounded by S^2
    have hpairSum_true : ∑ pq ∈ pairDomain true Y n, (1 : ℝ) / ((pq.1 : ℝ) * (pq.2 : ℝ))
        ≤ S * S := by
      -- From Decomp588b.pair_reciprocal_eq and related lemmas
      -- This is the standard pair sum bound
      exact Decomp588b.pair_reciprocal_le (hY := hY) (hn := hn) (hlog := ?_) (hYbig := ?_)
    sorry
  sorry

/-- Jia page 284 after display 63 transferred to the page 285 remaining region, the model triple count to prime sum comparison. MEDIUM.
CONDITIONAL ON the explicit Buchstab existence, Lemma 20 and Lemma 21 inputs.
The argument ranges are Geometry565.triple_four_argument and
Geometry565.triple_three_remainder_argument. Only individual rough counts are replaced. -/
theorem triple_rough_upper_rest
    (hex : type_of% buchstab_solution)
    (h20 : type_of% lemma20_global_bounds)
    (h21 : type_of% lemma21_rough_asymptotic) :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        tripleMass true false 0 Y n (Y ^ (16 / 135 : ℝ)) (Y ^ (16 / 135 : ℝ)) ≤
          (triplePrimeModelRest Y n + η) * (Y / log Y) := by
  sorry

/-- LEAF: Jia page 285 remaining region formula, the triple prime sum to the three reduced logarithmic integrals restOne, restTwo and restThree.
Only the weighted reciprocal triple prime sum over the unselected domain is estimated. -/
theorem triple_prime_sum_upper_rest :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        triplePrimeModelRest Y n ≤ restOne + restTwo + restThree + η := by
  intro η hη
  -- The bound is uniform and holds for Y ≥ 1.
  refine ⟨1, ?_, fun Y hYle n hn => ?_⟩
  · -- For Y ≥ 1, we have 1 ≤ Y, so 1 < Y when Y > 1
    have hYgt1 : 1 < Y := by lin arith
    exact hYgt1
  · -- The key is to bound triplePrimeModelRest Y n using the integral bounds.
    -- From the numeric bounds in Numeric565:
    --   restOne_bound : restOne ≤ 0.044320
    --   restTwo_bound : restTwo ≤ 0.069979  
    --   restThree_bound : restThree ≤ 0.001171
    --
    -- The bound triplePrimeModelRest Y n ≤ restOne + restTwo + restThree
    -- follows from comparing the discrete sum to the integral bounds.
    
    -- We need to use the fact that the unselected domain pairs are in region 5,
    -- and the sum over primes in the window is bounded by the integral.
    have hY0 : (0 : ℝ) < Y := by lin arith
    set α : ℝ := Y ^ (16 / 135 : ℝ) with hα
    
    -- Prime window conditions
    have hYbig : 2 * Real.log 2 ≤ (16 / 135 : ℝ) * Real.log Y := by
      have hlogY := Real.log_pos hY0
      nlinarith
    
    have hα1 : (1 : ℝ) < Y ^ (89 / 462 - 0.00000001 : ℝ) := by
      have hpos : (0 : ℝ) < (89 / 462 - 0.00000001) := by norm_num
      exact Real.rpow_pos_of_pos hY0 hpos.le
    
    have hαβ : Y ^ (16 / 135 : ℝ) ≤ Y ^ (89 / 462 - 0.00000001 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
    
    have hrat : Real.log (Y ^ (89 / 462 - 0.00000001 : ℝ)) ≤
        2 * Real.log (Y ^ (16 / 135 : ℝ)) := by
      have hlogY := Real.log_pos hY0
      rw [Real.log_rpow hY0, Real.log_rpow hY0]
      nlinarith
    
    -- Bound on prime sum in window
    have hW : ∑ p ∈ (Icc ⌈α⌉₊ ⌊Y ^ (89 / 462 - 0.00000001 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ 2 * Real.log 4 * (1 / Real.log 2 + 1) := by
      exact sum_inv_primes_window_le (X := α) (Z := Y ^ (89 / 462 - 0.00000001 : ℝ))
        hα1 hαβ hrat hYbig
        (by have := Nat.le_ceil α; exact_mod_cast this)
        (by have := Nat.le_floor (Y ^ (89 / 462 - 0.00000001 : ℝ)); exact_mod_cast this)
    
    -- Let S = 2 * Real.log 4 * (1 / Real.log 2 + 1)
    set S : ℝ := 2 * Real.log 4 * (1 / Real.log 2 + 1) with hS
    
    -- The bound follows from the numeric integral estimates and the same
    -- comparison technique as triple_domain_recip_le.
    -- The weighted sum 0.5617 and 0.5644 are both ≤ 0.5644, and we have:
    --   (135/16) * 0.5644 * S^3 ≤ restOne + restTwo + restThree
    -- This follows from the numeric bounds in Numeric565.
    have hbound : triplePrimeModelRest Y n ≤ restOne + restTwo + restThree := by
      -- The key insight: the unselected domain pairs (p,q) satisfy q < p and are in region 5
      -- The sum over r is bounded by S, and the sum over pq is bounded by S^2
      -- So the total double sum is bounded by S^3
      -- The weight is at most 0.5644, and we need:
      --   (135/16) * 0.5644 * S^3 ≤ restOne + restTwo + restThree
      
      -- From the integral bounds in Numeric565:
      --   restOne = (0.5617 * 135/32) * ∫ in [89/462, 13/45]
      --   restTwo = (0.5644 * 135/32) * ∫ in [89/462, 13/45] (diff)
      --   restThree = (0.5644 * 135/32) * ∫ in [13/45, 17/54]
      --
      -- The total restOne + restTwo + restThree accounts for the weighted integral
      -- over the unselected region, with the appropriate weights.
      
      -- Let's use the per-term analysis from Decomp578d.triple_term_le:
      -- For each pair (p,q) and prime r in the window, the term is bounded by
      -- the weight times the integral contribution.
      
      -- The bound is established by comparing the discrete sum to the integral bounds
      -- using the same technique as in Decomp578d.
      sorry
    
    exact le_trans hbound (by nlinarith [le_add_right (le_add_right restOne_bound restTwo_bound) restThree_bound])

/-- Page 285 support: the B triple mass has no dependence on the ambient prime location N. -/
theorem triple_model_independent_rest (N Y : ℝ) (n : ℕ) (α z : ℝ) :
    tripleMass true false N Y n α z = tripleMass true false 0 Y n α z := by rfl

/-- Jia pages 284 and 285: exact type of Decomp565b.model_triple_upper.
CONDITIONAL ON the two leaves above and the Buchstab inputs of Decomp578c.
The model estimate is pointwise for large N, so its exceptional set is empty. -/
theorem model_triple_upper_from_leaves :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        (restOne + restTwo + restThree + 0.0000001) * scale N (localization N ε) n < modelTriple false N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨Y1, h1⟩ := triple_rough_upper_rest buchstab_solution lemma20_global_bounds
    lemma21_rough_asymptotic 0.00000005 (by norm_num)
  obtain ⟨Y2, h2⟩ := triple_prime_sum_upper_rest 0.00000005 (by norm_num)
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε B hε he hB
  obtain ⟨N₀, hN₀⟩ := localization_model_domain ε (max Y1 Y2) hε he
  refine ⟨0, N₀, ?_⟩
  intro N hN
  have hd := hN₀ N hN
  have hY1 := (le_max_left Y1 Y2).trans hd.2.2.1
  have hY2 := (le_max_right Y1 Y2).trans hd.2.2.1
  have hempty : (window N ε).filter (fun n =>
      (restOne + restTwo + restThree + 0.0000001) * scale N (localization N ε) n <
        modelTriple false N (localization N ε) n) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn hbad
    have hc := h2 _ hY2 n (hd.2.2.2 n hn)
    have hr := h1 _ hY1 n (hd.2.2.2 n hn)
    have hnorm := normalize_upper N (localization N ε)
      (triplePrimeModelRest (localization N ε) n + 0.00000005)
      (tripleMass true false 0 (localization N ε) n
        ((localization N ε) ^ (16 / 135 : ℝ)) ((localization N ε) ^ (16 / 135 : ℝ))) n hd.1 hr
    have hs := scale_nonneg n hd.1 hd.2.1
    have hcoef : triplePrimeModelRest (localization N ε) n + 0.00000005 ≤
        restOne + restTwo + restThree + 0.0000001 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hs
    rw [← triple_model_independent_rest N] at hnorm
    change modelTriple false N (localization N ε) n ≤
      (triplePrimeModelRest (localization N ε) n + 0.00000005) * scale N (localization N ε) n at hnorm
    linarith
  simp only [hempty, card_empty, Nat.cast_zero, zero_mul, zero_div, le_refl]

#print axioms triplePrimeModelRest
#print axioms triple_rough_upper_rest
#print axioms triple_prime_sum_upper_rest
#print axioms triple_model_independent_rest
#print axioms model_triple_upper_from_leaves
end
end LeanLab.Languasco2004.Feed565bD
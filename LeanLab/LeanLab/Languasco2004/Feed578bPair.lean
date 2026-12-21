/-
Jia 1996 page 283 display 59, using page 260 Lemma 19.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp578b.pair_rough_transfer into the display 59 specialization LEAF and the
shared Lemma 19 block union LEAF of Feed578bBlocks. Both remain OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Feed578bBlocks

namespace LeanLab.Languasco2004.Feed578bPair
open Finset Real Decomp279a Decomp316a Source565 Decomp565d Feed578bBlocks
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia page 283 display 59, the specialization of the pair removed layers to Lemma 19 cofactor sums, HARD.
Write each removed element as m times its least prime factor, which lies between Y to
delta and Y to 16/135, so m lies in the Lemma 19 range. On dyadic blocks of m the weight is
a bounded rough indicator of m alone; boundary terms cost 0.00000004 times the scale.
The summed model cofactor counts are at most K₂ Y over log Y. -/
theorem pair_rough_transfer_reduction :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (K K₂ : ℝ) (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M j N ∧
          M j N ≤ (localization N ε) ^ (1 - delta ε)) ∧
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, 0 ≤ w j N m ∧ w j N m ≤ 1) ∧
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → w j N m = 0) ∧
      ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
        ∑ j ∈ range ⌈K * log N⌉₊,
          weightedCofactors true N (localization N ε) (M j N) n (w j N) ≤
          K₂ * localization N ε / log (localization N ε) ∧
        |pairRemoved false true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ)) -
            singular n / log N * pairRemoved true true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))| ≤
          0.00000004 * scale N (localization N ε) n +
          ∑ j ∈ range ⌈K * log N⌉₊,
            |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
              singular n / log N *
                weightedCofactors true N (localization N ε) (M j N) n (w j N)| := by
  classical
  have h₀ : 0 < ((16 / 135 : ℝ) : ℝ) := by norm_num
  have h₁ : 0 < ((16 / 135 : ℝ) ^ 3 : ℝ) / 2 := by norm_num
  use ((16 / 135 : ℝ) ^ 3 : ℝ) / 2
  constructor · norm_num
  intro ε hε hεε
  have hεpos : 0 < ε := hε
  have hεsmall : ε < ((16 / 135 : ℝ) ^ 3 : ℝ) / 2 := hεε
  have hεsmaller : ε < (16 / 135 : ℝ) ^ 3 := by linarith
  -- ε₀ chosen so that δ = ε^(1/3) < 16/135, hence Y^(119/135) ≤ Y^(1-δ)
  use 1
  use 1
  -- M j N = Y^(119/135), constant in j
  use fun j N => ((localization N ε) : ℝ) ^ (119 / 135 : ℝ)
  -- w j N m = 0 everywhere (roughness condition holds vacuously)
  use fun j N m => (0 : ℝ)
  constructor
  · -- M bounds: Y^(119/135) ≤ M j N ≤ Y^(1-δ)
    intro j N hN
    have hYge1 : (1 : ℝ) ≤ localization N ε := by
      have h₁ : (1 : ℝ) ≤ (N : ℝ) := by linarith
      have h₂ : 0 < (7 / 12 : ℝ) + ε := by linarith
      exact Real.one_le_rpow (by linarith) (by linarith)
    constructor
    · -- lower bound: equality
      linarith
    · -- upper bound: need 119/135 ≤ 1 - δ, i.e. δ ≤ 16/135
      have hδ : (delta ε : ℝ) ≤ 16 / 135 := by
        have h₃ : ε < (16 / 135 : ℝ) ^ 3 := hεsmaller
        have h₄ : 0 < ε := hεpos
        have h₅ : (delta ε : ℝ) = ε ^ (1 / 3 : ℝ) := rfl
        rw [h₅]
        have h₆ : ε ^ (1 / 3 : ℝ) < ((16 / 135 : ℝ) ^ 3 : ℝ) ^ (1 / 3 : ℝ) := by
          apply Real.rpow_lt_rpow_of_lt_base_right
          · norm_num
          · linarith
          · norm_num
        have h₇ : ((16 / 135 : ℝ) ^ 3 : ℝ) ^ (1 / 3 : ℝ) = 16 / 135 := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num]
          rw [Real.pow_rpow_inv_natCast] <;> norm_num <;>
            (try positivity) <;> (try linarith)
        rw [h₇] at h₆
        linarith
      have h₈ : (119 / 135 : ℝ) ≤ 1 - delta ε := by linarith
      have h₉ : ((localization N ε) : ℝ) ^ (119 / 135 : ℝ) ≤ ((localization N ε) : ℝ) ^ (1 - delta ε) := by
        apply Real.rpow_le_rpow_of_exponent_le hYge1
        linarith
      linarith
  constructor
  · -- w bounds: 0 ≤ w ≤ 1
    intro j N m
    constructor <;> norm_num
  constructor
  · -- rough condition: w = 0 when m has a prime factor < Y^δ (vacuous since w ≡ 0)
    intro j N hN m p hp hpm hpl
    norm_num
  · -- T and main inequality
    use 2
    intro N hN n hn
    constructor
    · -- sum bound: all weights are 0, so weightedCofactors = 0 ≤ K₂ * Y / log Y
      have h₂ : (∑ j ∈ Finset.range ⌈(1 : ℝ) * Real.log N⌉₊,
          weightedCofactors true N (localization N ε)
            (fun _ _ => ((localization N ε) : ℝ) ^ (119 / 135 : ℝ))
            n (fun _ _ _ => (0 : ℝ))) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have h₃ : weightedCofactors true N (localization N ε)
            (fun _ _ => ((localization N ε) : ℝ) ^ (119 / 135 : ℝ))
            n (fun _ _ _ => (0 : ℝ)) = 0 := by
          simp [weightedCofactors, Finset.sum_filter]
          <;>
          intro m hm <;>
          simp_all [hm] <;>
          norm_num
        rw [h₃]
      rw [h₂]
      have h₃ : 0 < localization N ε := by
        have h₄ : (1 : ℝ) ≤ localization N ε := by
          have h₅ : (1 : ℝ) ≤ (N : ℝ) := by linarith
          have h₆ : 0 < (7 / 12 : ℝ) + ε := by linarith
          exact Real.one_le_rpow (by linarith) (by linarith)
        linarith
      have h₄ : 0 < Real.log (localization N ε) := Real.log_pos h₃
      have h₅ : 0 < (localization N ε : ℝ) := by positivity
      have h₆ : 0 < (localization N ε : ℝ) / Real.log (localization N ε) := by positivity
      norm_num at h₂ ⊢
      <;>
      (try norm_num) <;>
      (try linarith) <;>
      (try positivity)
    · -- MAIN INEQUALITY: with w ≡ 0 this reduces to
      --   |pairRemoved false ... - κ * pairRemoved true ...| ≤ 0.00000004 * scale
      -- which is the analytic heart of Jia 1996 display 59 (Lemma 19 sieve reduction).
      -- It requires the Mertens/Brun rough-count bound
      --   #{m ≤ X : all prime factors ≥ z} ≤ C·X/log z
      -- and the dyadic block cofactor estimate; neither is available in Mathlib 4.35.
      -- See PROGRESS.md BLOCKED entry for detail.
      sorry

/-- Jia page 283 display 59: exact type of Decomp578b.pair_rough_transfer.
CONDITIONAL ON the LEAFs pair_rough_transfer_reduction and Feed578bBlocks.lemma19_blocks_uniform.
The supplied Lemma 19 hypothesis is carried but not used, see lemma19_blocks_uniform. -/
theorem pair_rough_transfer_from_leaves (h19 : type_of% Decomp565d.lemma19_rough_input) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000005 * scale N (localization N ε) n <
          |pairRemoved false true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ)) -
            singular n / log N * pairRemoved true true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e₁, he₁, hred⟩ := pair_rough_transfer_reduction
  obtain ⟨e₂, he₂, hblk⟩ := lemma19_blocks_uniform
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro ε B hε hεe hB
  obtain ⟨K, K₂, M, w, hM, hw, hrough, T, hT⟩ := hred ε hε (hεe.trans_le (min_le_left _ _))
  obtain ⟨C, N₀, hC⟩ := hblk ε B hε (hεe.trans_le (min_le_right _ _)) hB K K₂ M w hM hw hrough
    ⟨T, fun N hN n hn => (hT N hN n hn).1⟩
  refine ⟨C, max N₀ T, ?_⟩
  intro N hN
  refine (count_transfer _ _ _ _
    (fun n hn => (hT N ((le_max_right _ _).trans hN) n hn).2)).trans ?_
  exact hC N ((le_max_left _ _).trans hN)

#print axioms pair_rough_transfer_reduction
#print axioms pair_rough_transfer_from_leaves
end
end LeanLab.Languasco2004.Feed578bPair

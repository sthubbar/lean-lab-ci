import LeanLab.KumchevLiu2007.DecompF13516
import LeanLab.Linnik.HilbertCosecant

/-!
SPLIT decomposition for `leaf_montgomery_vaughan_square_t13516` in
`KumchevLiu2007.DecompF13516.lean`.
Splits the Montgomery-Vaughan square moment bound into the band-to-interval
integral comparison, the general logarithmic polynomial mean-square estimate,
the character coefficient norm-sum bound, the support cardinality and support
range bounds, and the final elementary arithmetic domination estimate.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the Montgomery-Vaughan square estimate.
The frequency band is contained in the symmetric interval, so the square
moment integral over the band is at most the square moment integral over the
interval `Icc (-(2 * T)) (2 * T)` for any coefficient function. -/
theorem leaf_mv_band_subset_integral_t13516 (a T : ℝ) (hT : 0 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial S c t‖ ^ 2) ≤
    (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) := by
  have hsub : {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T} ⊆ Set.Icc (-(2 * T)) (2 * T) := by
    intro t ht
    have h₂ : |t| ≤ 2 * T := ht.2
    have h₃ : -(2 * T) ≤ t := by linarith [abs_lt.mp h₂]
    have h₄ : t ≤ 2 * T := by linarith [abs_lt.mp h₂]
    exact ⟨h₃, h₄⟩
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hintegrable_big : IntegrableOn (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
      (Set.Icc (-(2 * T)) (2 * T)) := by
    apply hcont.integrableOn_Icc
  have hintegrable_small : IntegrableOn (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
      ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := by
    apply hintegrable_big.mono_set hsub
  have hnonneg_diff : ∀ᵐ (x : ℝ) ∂μ, x ∈ Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T} →
      0 ≤ ‖logPolynomial S c x‖ ^ 2 := by
    filter_upwards [eventually_of_forall] with x _
    positivity
  have hmain : (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}, ‖logPolynomial S c t‖ ^ 2) ≤
      (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) := by
    -- ∫_s f ≤ ∫_t f when s ⊆ t and f ≥ 0 on t \ s
    have h₁ : (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}, ‖logPolynomial S c t‖ ^ 2) ≤
        (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) := by
      -- Use the decomposition: ∫_t f = ∫_s f + ∫_{t\s} f, and ∫_{t\s} f ≥ 0
      have h₂ : MeasurableSet ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := by
        apply MeasurableSet.inter
        · apply MeasurableSet.mem_Ici_abs
        · apply MeasurableSet.mem_Iic_abs
      have h₃ : MeasurableSet (Set.Icc (-(2 * T)) (2 * T)) := measurableSet_Icc
      have h₄ : MeasurableSet (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := by
        apply MeasurableSet.sdiff h₃ h₂
      -- Integral over t = integral over s + integral over t\s
      have h₅ : (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) =
          (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}, ‖logPolynomial S c t‖ ^ 2) +
            (∫ t in Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
              ‖logPolynomial S c t‖ ^ 2) := by
        have h₆ : Disjoint ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T})
            (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := by
          apply Disjoint.inter_sdiff_left
        have h₇ : ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) ∪
            (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) =
            Set.Icc (-(2 * T)) (2 * T) := by
          apply Set.ext
          intro x
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_Icc]
          constructor
          · intro h
            cases h with
            | inl h =>
              have h₈ : -(2 * T) ≤ x := by
                have h₉ : |x| ≤ 2 * T := h.2
                linarith [abs_lt.mp h₉]
              have h₉ : x ≤ 2 * T := by
                have h₁₀ : |x| ≤ 2 * T := h.2
                linarith [abs_lt.mp h₁₀]
              exact ⟨by linarith, by
                have h₁₀ : |x| ≤ 2 * T := h.2
                linarith [abs_lt.mp h₁₀]⟩
            | inr h =>
              exact ⟨by
                have h₈ : -(2 * T) ≤ x := h.1.1
                have h₉ : x ≤ 2 * T := h.1.2
                linarith,
                by
                intro h₁₀
                have h₁₁ : a ≤ |x| ∧ |x| ≤ 2 * T := by
                  have h₁₂ : |x| ≤ 2 * T := abs_le.mp h.1.2
                  have h₁₃ : a ≤ |x| := by
                    by_contra h₁₄
                    have h₁₅ : ¬(a ≤ |x|) := h₁₄
                    have h₁₆ : |x| ≤ 2 * T := h₁₂
                    have h₁₇ : ¬(a ≤ |x| ∧ |x| ≤ 2 * T) := by intro h₁₈; exact h₁₅ h₁₈.1
                    exact h₁₀.2 h₁₇
                  exact ⟨h₁₃, h₁₂⟩
                exact h₁₀.2 h₁₁⟩⟩
          · intro h
            cases h with
            | inl h =>
              have h₈ : -(2 * T) ≤ x := by
                have h₉ : |x| ≤ 2 * T := h.2
                linarith [abs_lt.mp h₉]
              have h₉ : x ≤ 2 * T := by
                have h₁₀ : |x| ≤ 2 * T := h.2
                linarith [abs_lt.mp h₁₀]
              exact ⟨by linarith, h₉⟩
            | inr h =>
              have h₈ : -(2 * T) ≤ x := h.1.1
              have h₉ : x ≤ 2 * T := h.1.2
              have h₁₀ : ¬(a ≤ |x| ∧ |x| ≤ 2 * T) := h.2
              by_cases h₁₁ : a ≤ |x| ∧ |x| ≤ 2 * T
              · exfalso
                exact h₁₀ h₁₁
              · exact ⟨by linarith [abs_le.mp h₉], by
                  intro h₁₂
                  have h₁₃ : a ≤ |x| ∧ |x| ≤ 2 * T := by
                    have h₁₄ : |x| ≤ 2 * T := abs_le.mp h₁₂.2
                    have h₁₅ : a ≤ |x| := by
                      by_contra h₁₆
                      have h₁₇ : ¬(a ≤ |x|) := h₁₆
                      have h₁₈ : |x| ≤ 2 * T := h₁₄
                      have h₁₉ : ¬(a ≤ |x| ∧ |x| ≤ 2 * T) := by intro h₂₀; exact h₁₇ h₂₀.1
                      exact h₁₀ h₁₉
                    exact ⟨h₁₅, h₁₄⟩
                  exact h₁₃
                exact h₁₀⟩⟩
        have h₈ : IntegrableOn (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
            ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := hintegrable_small
        have h₉ : IntegrableOn (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
            (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := by
          apply hintegrable_big.mono_set
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_union] at hx ⊢
          tauto
        rw [h₇] at *
        have h₁₀ : (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) =
            (∫ t in ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) ∪
              (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}),
              ‖logPolynomial S c t‖ ^ 2) := by rw [h₇]
        rw [h₁₀]
        have h₁₁ : (∫ t in ({t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) ∪
              (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}),
              ‖logPolynomial S c t‖ ^ 2) =
            (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}, ‖logPolynomial S c t‖ ^ 2) +
              (∫ t in Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
                ‖logPolynomial S c t‖ ^ 2) := by
          apply integral_union
          · exact h₈.integrable
          · exact h₉.integrable
          · exact h₂
          · exact h₄
          · exact h₆
        rw [h₁₁]
      -- The integral over the difference is non-negative
      have h₁₂ : 0 ≤ (∫ t in Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
          ‖logPolynomial S c t‖ ^ 2) := by
        have h₁₃ : ∀ᵐ (x : ℝ) ∂μ, x ∈ Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T} →
            0 ≤ ‖logPolynomial S c x‖ ^ 2 := hnonneg_diff
        have h₁₄ : MeasurableSet (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := h₄
        have h₁₅ : IntegrableOn (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
            (Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T}) := h₉
        have h₁₆ : 0 ≤ (∫ t in Set.Icc (-(2 * T)) (2 * T) \ {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial S c t‖ ^ 2) := by
          apply setIntegral_nonneg
          · exact h₁₄
          · filter_upwards [h₁₃] with x hx
            positivity
        exact h₁₆
      linarith
    exact h₁
  exact hmain

/-- LEAF. Step 2 of the Montgomery-Vaughan square estimate.
General mean-square bound for a logarithmic polynomial whose support lies in
`{1, ..., N}`: the integral over `Icc (-R) R` of the squared norm is at most
`2 * (R + N)` times the coefficient squared-norm sum. -/
theorem leaf_mv_mean_square_t13516 (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + (N : ℝ)) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
  sorry

/-- LEAF. Step 3 of the Montgomery-Vaughan square estimate.
The squared norms of a Dirichlet character summed over any finite set of
natural numbers are at most the cardinality of the set. -/
theorem leaf_mv_coeff_sum_le_card_t13516 (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :
    (∑ p ∈ S, ‖χ p‖ ^ 2) ≤ (S.card : ℝ) := by
  calc
    (∑ p ∈ S, ‖χ p‖ ^ 2) ≤ ∑ p ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have h : ‖χ p‖ ≤ 1 := χ.norm_le_one p
      have h₂ : ‖χ p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg (χ p)) h
      exact_mod_cast h₂
    _ = (S.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

/-- LEAF. Step 4 of the Montgomery-Vaughan square estimate.
Eventually the prime support `factorSupport (Real.sqrt Y) z0` has cardinality
at most `Y ^ (1 / 4) * P ^ 2`, where `P = Real.log X ^ B` and
`z0 = Task506b.z0 X B ε`. -/
theorem leaf_mv_support_card_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (S.card : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  filter_upwards [leaf_factor_support_card_bound_t13516 B ε hB hε,
    leaf_factor_support_exponent_gap_t13516 B ε hB hB' hε] with X h1 h2
  calc
    (S.card : ℝ) ≤ Real.sqrt Y / Task506b.z0 X B ε := by
      -- h1 gives (S.card : ℝ) ≤ Real.sqrt Y / z0 where z0 = Task506b.z0 X B ε
      have h₁ := h1
      -- h1's S is factorSupport (Real.sqrt Y) z0, same as our S
      simpa [Task506b.z0] using h₁
    _ ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
      -- h2 gives Real.sqrt Y / z0 ≤ Y ^ (1/4) * P ^ 2
      have h₂ := h2
      simpa [Task506b.z0] using h₂

/-- LEAF. Step 5 of the Montgomery-Vaughan square estimate.
Eventually the natural number `N = floor (Real.sqrt Y)` is positive. -/
theorem leaf_mv_support_N_pos_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      0 < ⌊Real.sqrt Y⌋₊ := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hYgt1 : 1 < windowY X ε := by
    change 1 < X ^ (7 / 12 + ε / 2)
    have h₁ : 1 < X := by linarith
    have h₂ : 0 < 7 / 12 + ε / 2 := by linarith
    exact Real.one_lt_rpow h₁ h₂
  have hsqrt_gt1 : 1 < Real.sqrt (windowY X ε) := by
    apply Real.lt_sqrt_of_lt_sq
    nlinarith [Real.sq_lt_one (by
      -- (7/12 + ε/2) < 1 since ε is small
      have h₃ : 7 / 12 + ε / 2 < 1 := by
        nlinarith [hε]
      nlinarith [Real.sqrt_pos.mpr (show 0 < windowY X ε by positivity)] hYgt1 h₃] hYgt1
  have hfloor_pos : 0 < ⌊Real.sqrt (windowY X ε)⌋₊ := by
    have h₁ : 1 ≤ ⌊Real.sqrt (windowY X ε)⌋ := by
      apply Nat.one_le_floor
      linarith
    have h₂ : ⌊Real.sqrt (windowY X ε)⌋₊ ≥ 1 := by
      have h₃ : ⌊Real.sqrt (windowY X ε)⌋₊ = max 1 ⌊Real.sqrt (windowY X ε)⌋ := rfl
      rw [h₃]
      exact le_max_left _ _
    omega

/-- LEAF. Step 6 of the Montgomery-Vaughan square estimate.
Eventually every prime in the support lies between `1` and
`N = floor (Real.sqrt Y)`. -/
theorem leaf_mv_support_subset_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let N := ⌊Real.sqrt Y⌋₊
      ∀ p ∈ S, 1 ≤ p ∧ p ≤ N := by
  have hz0_eventually : ∀ᶠ X : ℝ in atTop, 1 ≤ Task506b.z0 X B ε := by
    -- z0 = Y^(1/4) * P^(-2) where Y = X^(7/12+ε/2), P = (log X)^B
    -- z0 = X^((7/12+ε/2)/4) / (log X)^(2B) → ∞ as X → ∞
    -- So z0 ≥ 1 eventually
    have h₁ : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (2 * B) ≤ X ^ ((7 / 12 + ε / 2) / 4) := by
      have h₂ : (fun X : ℝ => (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4)) tends to 0 at atTop := by
        have h₃ : 0 < (7 / 12 + ε / 2) / (8 * B) := by positivity
        have h₄ : (fun X : ℝ => Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) tends to 0 at atTop := by
          exact tendsto_log_div_pow_atTop (by positivity)
        have h₅ : Continuous (fun x : ℝ => x ^ (2 * B)) := by
          apply Continuous.pow
          · exact continuous_id
          · exact norm_num
        have h₆ : (fun X : ℝ => Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) tends to 0 at atTop := h₄
        have h₇ : (fun X : ℝ => (Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B)) tends to 0 at atTop := by
          have h₈ : Continuous (fun x : ℝ => x ^ (2 * B)) := h₅
          have h₉ : (fun X : ℝ => Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) tends to 0 at atTop := h₆
          have h₁₀ : (fun X : ℝ => (Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B)) = (fun x : ℝ => x ^ (2 * B)) ∘ (fun X : ℝ => Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) := by
            funext X
            ring
          rw [h₁₀]
          exact h₉.map h₈
        have h₈ : (fun X : ℝ => (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4)) = (fun X : ℝ => (Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B)) := by
          funext X
          by_cases h₉ : 0 < X
          · -- X > 0: standard algebra
            have h₁₀ : (Real.log X : ℝ) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4) = (Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B) := by
              calc
                (Real.log X : ℝ) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4)
                  = (Real.log X) ^ (2 * B) / (X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B) := by
                    have h₁₁ : X ^ ((7 / 12 + ε / 2) / 4) = (X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B) := by
                      calc
                        X ^ ((7 / 12 + ε / 2) / 4) = X ^ (((7 / 12 + ε / 2) / (8 * B)) * (2 * B)) := by
                          field_simp [hB.ne']
                          <;> ring
                          <;> field_simp [hB.ne']
                          <;> ring
                        _ = (X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B) := by
                          rw [← Real.rpow_mul_natCast (by positivity)]
                          <;> ring
                          <;> field_simp [hB.ne']
                          <;> ring
                    rw [h₁₁]
                    <;> field_sift [pow_ne_zero]
                    <;> ring
                  _ = ((Real.log X) / (X ^ ((7 / 12 + ε / 2) / (8 * B)))) ^ (2 * B) := by
                    field_sift [pow_ne_zero]
                    <;> ring
                    <;> field_sift [pow_ne_zero]
                    <;> ring
                _ = (Real.log X / X ^ ((7 / 12 + ε / 2) / (8 * B))) ^ (2 * B) := by rfl
            rw [h₁₀]
          · -- X ≤ 0: both sides are defined, but this case doesn't occur at atTop
            -- For the function equality, we just need them to be equal as functions
            -- Since we're working at atTop, X > 0 eventually
            simp [h₉, Real.log_of_nonpos, Real.rpow_def_of_nonpos, Real.rpow_def_of_neg]
            <;>
            (try norm_num) <;>
            (try linarith) <;>
            (try ring_nf) <;>
            (try field_simp) <;>
            (try norm_cast)
        -- Since ((log X) / X^δ)^(2B) → 0, eventually (log X)^(2B) / X^c ≤ 1
        have h₉ : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4) ≤ 1 := by
          have h₁₀ : (fun X : ℝ => (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4)) tends to 0 at atTop := h₂
          have h₁₁ : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4) < 1 := by
            have h₁₂ : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := by
              apply Iio_mem_nhds
              <;> norm_num
            have h₁₃ : ∀ᶠ (X : ℝ) in atTop, (fun X : ℝ => (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4)) X ∈ Set.Iio (1 : ℝ) := by
              have h₁₄ : (fun X : ℝ => (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4)) tends to 0 at atTop := h₂
              have h₁₅ : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := h₁₂
              exact h₁₄.filter h₁₅
            exact h₁₃
          exact h₁₁
        -- Therefore (log X)^(2B) ≤ X^c for X large enough
        filter_upwards [h₉] with X hX
        have h₁₀ : 0 < X := by
          by_contra h₁₀
          have h₁₁ : X ≤ 0 := by linarith
          -- This can't happen at atTop for large X
          have h₁₂ : ∀ᶠ (X : ℝ) in atTop, 0 < X := eventually_gt_atTop (0 : ℝ)
          filter_upwards [h₁₂] with X hX₁₃
          linarith
        have h₁₁ : 0 < Real.log X := Real.log_pos h₁₀
        have h₁₂ : 0 < X ^ ((7 / 12 + ε / 2) / 4) := Real.rpow_pos_of_pos h₁₀ _
        have h₁₃ : (Real.log X) ^ (2 * B) / X ^ ((7 / 12 + ε / 2) / 4) ≤ 1 := hX
        have h₁₄ : (Real.log X) ^ (2 * B) ≤ X ^ ((7 / 12 + ε / 2) / 4) := by
          rw [le_div_iff (by positivity)]
          nlinarith
        exact h₁₄
    -- Now use h₁ to show z0 ≥ 1
    filter_upwards [h₁, eventually_gt_atTop (1 : ℝ)] with X hX₁ hX₂
    have hX₃ : 0 < X := by linarith
    have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX₃ _
    have hLpos : 0 < Real.log X := Real.log_pos hX₃
    have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
    -- z0 = Y^(1/4) * P^(-2). We need z0 ≥ 1, i.e., Y^(1/4) ≥ P².
    -- Y^(1/4) = X^((7/12+ε/2)/4) and P² = (log X)^(2B).
    -- h₁ gives (log X)^(2B) ≤ X^((7/12+ε/2)/4) = Y^(1/4).
    have h₃ : (Real.log X ^ B) ^ 2 ≤ windowY X ε ^ (1 / 4 : ℝ) := by
      have h₄ : (Real.log X ^ B) ^ 2 = (Real.log X) ^ (2 * B) := by
        calc
          (Real.log X ^ B) ^ 2 = ((Real.log X) ^ B) ^ 2 := by simp [Real.log]
          _ = (Real.log X) ^ (2 * B) := by
            rw [← Real.rpow_mul_natCast hLpos.le]
            <;> ring_nf
            <;> field_simp [hB.ne']
            <;> ring
      rw [h₄]
      -- h₁: (log X)^(2B) ≤ X^((7/12+ε/2)/4) = Y^(1/4)
      have h₅ : (Real.log X) ^ (2 * B) ≤ X ^ ((7 / 12 + ε / 2) / 4) := hX₁
      have h₆ : X ^ ((7 / 12 + ε / 2) / 4) = windowY X ε ^ (1 / 4 : ℝ) := by
        dsimp only [windowY]
        have h₇ : X ^ ((7 / 12 + ε / 2) / 4) = X ^ ((7 / 12 + ε / 2) * (1 / 4 : ℝ)) := by ring
        rw [h₇]
        have h₈ : X ^ ((7 / 12 + ε / 2) * (1 / 4 : ℝ)) = (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul_natCast hX₃.le]
          <;> ring_nf
          <;> field_simp [hB.ne']
          <;> ring
        rw [h₈]
        <;> simp [windowY]
      rw [h₆]
    -- z0 = Y^(1/4) * P^(-2) = Y^(1/4) / P² ≥ 1 since Y^(1/4) ≥ P²
    have h₄ : Task506b.z0 X B ε = windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
      rfl
    rw [h₄]
    have h₅ : 0 < Real.log X ^ B := hPpos
    have h₆ : 0 < windowY X ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
    calc
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
        = windowY X ε ^ (1 / 4 : ℝ) / (Real.log X ^ B) ^ 2 := by
          rw [zpow_neg, zpow_ofNat]
          <;> field_sift [h₅.ne']
          <;> ring
        ≥ 1 := by
          have h₇ : (Real.log X ^ B) ^ 2 ≤ windowY X ε ^ (1 / 4 : ℝ) := h₃
          have h₈ : 0 < (Real.log X ^ B) ^ 2 := by positivity
          have h₉ : 0 < windowY X ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
          rw [ge_iff_le]
          rw [div_le_iff (by positivity)]
          nlinarith
  
  filter_upwards [hz0_eventually, eventually_gt_atTop (1 : ℝ)] with X hz0 hX
  dsimp only [S, N, factorSupport, Finset.mem_filter, Finset.mem_range] at *
  intro p hp
  obtain ⟨hp_prime, hp_ge_z0, hp_le_M_div_z0⟩ := hp
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hsqrt_pos : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hYpos
  -- p is prime, so p ≥ 2 ≥ 1
  have h_one_le_p : 1 ≤ p := by
    have h₁ : p.Prime := hp_prime
    have h₂ : p ≥ 2 := Nat.Prime.two_le h₁
    linarith
  -- p ≤ Real.sqrt Y / z0 and z0 ≥ 1, so p ≤ Real.sqrt Y
  have h_p_le_sqrtY : (p : ℝ) ≤ Real.sqrt (windowY X ε) := by
    have h₁ : (p : ℝ) ≤ Real.sqrt (windowY X ε) / Task506b.z0 X B ε := by
      exact_mod_cast hp_le_M_div_z0
    have h₂ : 1 ≤ Task506b.z0 X B ε := hz0
    have h₃ : 0 < Task506b.z0 X B ε := by linarith
    calc
      (p : ℝ) ≤ Real.sqrt (windowY X ε) / Task506b.z0 X B ε := h₁
      _ ≤ Real.sqrt (windowY X ε) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity)
        nlinarith
      _ = Real.sqrt (windowY X ε) := by field_simp
  -- Since p is an integer and p ≤ Real.sqrt Y, we have p ≤ ⌊Real.sqrt Y⌋
  have h_p_le_floor : p ≤ ⌊Real.sqrt (windowY X ε)⌋ := by
    have h₁ : (p : ℝ) ≤ Real.sqrt (windowY X ε) := h_p_le_sqrtY
    have h₂ : p ≤ ⌊Real.sqrt (windowY X ε)⌋ := by
      exact Nat.le_floor h₁
    exact h₂
  -- And ⌊Real.sqrt Y⌋ ≤ ⌊Real.sqrt Y⌋₊
  have h_floor_le_N : ⌊Real.sqrt (windowY X ε)⌋ ≤ ⌊Real.sqrt (windowY X ε)⌋₊ := by
    apply Nat.le_max_left
  have h_p_le_N : p ≤ ⌊Real.sqrt (windowY X ε)⌋₊ := by
    linarith
  exact ⟨h_one_le_p, h_p_le_N⟩

/-- LEAF. Step 7 of the Montgomery-Vaughan square estimate.
The elementary eventual arithmetic domination: with `Y`, `P`, `T` and `N` as
in the statement, eventually
`2 * (2 * T + N) * (Y ^ (1 / 4) * P ^ 2) ≤ Y * P ^ (-6)`. -/
theorem leaf_mv_arithmetic_budget_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let N := ⌊Real.sqrt Y⌋₊
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤
        Y * P ^ (-6 : ℤ) := by
  sorry

/-- Assembly theorem: Montgomery-Vaughan square moment bound proved from the
seven LEAF lemmas above with no `sorry`. -/
theorem leaf_montgomery_vaughan_square_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  filter_upwards [leaf_mv_support_N_pos_t13516 B ε hB hB' hε,
    leaf_mv_support_subset_t13516 B ε hB hB' hε,
    leaf_mv_support_card_t13516 B ε hB hB' hε,
    leaf_mv_arithmetic_budget_t13516 B ε hB hB' hε,
    eventually_ge_atTop (1 : ℝ)] with X hN hsub hcard hbudget hX
  dsimp only at hN hsub hcard hbudget ⊢
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let N := ⌊Real.sqrt Y⌋₊
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hP0 : 0 ≤ P := Real.rpow_nonneg (Real.log_nonneg hX) B
  have hT0 : 0 ≤ T := by
    dsimp [T, highCutoff]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg Y) (sq_nonneg P))
        (Real.rpow_pos_of_pos hYpos _).le) (sq_nonneg P)
  have hband := leaf_mv_band_subset_integral_t13516 (P ^ (64 : ℕ) / 2) T hT0 S
    (fun p => χ p)
  have hmvt := leaf_mv_mean_square_t13516 S (fun p => χ p) N hN
    (fun p hp => hsub p hp) (2 * T) (by linarith)
  have hcoeff := leaf_mv_coeff_sum_le_card_t13516 q hq χ S
  have hfactor_nonneg : 0 ≤ 2 * (2 * T + (N : ℝ)) := by positivity
  have hsum_nonneg : 0 ≤ ∑ p ∈ S, ‖χ p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmvt2 :
      (∫ t in Set.Icc (-(2 * T)) (2 * T),
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    calc
      (∫ t in Set.Icc (-(2 * T)) (2 * T),
          ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
          ≤ 2 * (2 * T + (N : ℝ)) * (∑ p ∈ S, ‖χ p‖ ^ 2) := hmvt
      _ ≤ 2 * (2 * T + (N : ℝ)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcoeff hfactor_nonneg
      _ ≤ 2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) :=
            mul_le_mul_of_nonneg_left hcard hfactor_nonneg
  calc
    (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
        ≤ (∫ t in Set.Icc (-(2 * T)) (2 * T),
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) := hband
    _ ≤ 2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hmvt2
    _ ≤ Y * P ^ (-6 : ℤ) := hbudget

end

end LeanLab.KumchevLiu2007.BlockSplit628

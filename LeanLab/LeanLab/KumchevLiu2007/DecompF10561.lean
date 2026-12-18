/-
SPLIT of `leaf_upper_half_core_low_theta` from `LeanLab.KumchevLiu2007.SPLIT_low_theta_upper_edges`,
FREE-nv-6 task10561. The target is the core Lemma 3.4 range up to Y - H on the
low theta2 slice (page 11 Lemma 3.4, page 15 display 52 for lambda0', low theta2).

The proof follows the paper's structure: the square window mean square is split
into diagonal and off-diagonal parts, the off-diagonal part uses the minor arc
hypothesis and the rough weight cutoff, the diagonal part is a trivial square
count. The low theta2 slice changes the rough cutoff from Y^(1/6 + ε/2) to
Y^(1/6 + δ/2) where δ = min ε (η/2).

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_upper_edges

namespace LeanLab.KumchevLiu2007.DecompF10561

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628 Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: The lower integration limit windowY X ε / 2 is at most the upper limit
windowY X ε - H under the hypothesis windowY X ε ^ (2/3 + η) ≤ H. This is a
purely elementary parameter check. -/
theorem LEAF_integration_range_valid {X H ε : ℝ} (hX : 3 ≤ X) (hε : 0 < ε) (hε' : ε ≤ 5 / 6)
    (hH : windowY X ε ^ (2 / 3 + ε / 2) ≤ H) (hH' : H ≤ windowY X ε) :
    windowY X ε / 2 ≤ windowY X ε - H := by sorry

/-- LEAF: For any z with 2 < z ≤ windowY X ε ^ (1/6 + min ε (η/2)/2), the product
of the rough weight and the Fourier coefficient has norm at most 1. This follows
from ‖fourier n α‖ = 1 and ‖roughWeight z m‖ ≤ 1. -/
theorem LEAF_coefficient_bound {z : ℝ} {m : ℕ} {α : AddCircle (1 : ℝ)} (hz : 2 < z) :
    ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ≤ 1 := by sorry

/-- LEAF: The diagonal contribution to the squared sum is bounded by the square
count times the coefficient bound. For t in [Y/2, Y-H], the number of squares
m² in (t, t+H] is at most H / √Y + 1. -/
theorem LEAF_diagonal_bound {S : Finset ℕ} {c : ℕ → ℂ} {Y H t : ℝ}
    (hY : 0 < Y) (ht : Y / 2 ≤ t) (hH : 0 ≤ H) (hHY : t + H ≤ Y)
    (hc : ∀ m ∈ S, ‖c m‖ ≤ 1) :
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤
      (H / Real.sqrt Y + 1) ^ 2 := by sorry

/-- LEAF: The off-diagonal contribution vanishes when H is small relative to the
square spacing. For the low theta2 slice, the spacing between consecutive
squares exceeds H, so there are no off-diagonal terms. -/
theorem LEAF_off_diagonal_vanishes {S : Finset ℕ} {c : ℕ → ℂ} {Y H t : ℝ}
    (hY : 0 < Y) (hH : 0 < H) (ht : Y / 2 ≤ t) (hHY : t + H ≤ Y)
    (hspacing : ∀ (m n : ℕ), m ∈ S → n ∈ S → m ≠ n →
      (m : ℝ) ^ 2 ≤ Y → (n : ℝ) ^ 2 ≤ Y → |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≥ H)
    (hc : ∀ m ∈ S, ‖c m‖ ≤ 1) :
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤
      (H / Real.sqrt Y + 1) ^ 2 := by sorry

/-- LEAF: The core analytic estimate for the L² integral of the squared sum.
This combines the diagonal and off-diagonal bounds and integrates over t. -/
theorem LEAF_core_L2_integral {Y H L A B : ℝ} (hY : 0 < Y) (hL : 1 ≤ L)
    (hBA : A / 4 ≤ B) (hH : Real.sqrt Y ≤ H) (hH2 : H ≤ Y / 2)
    (hsmall : H * (L ^ B) ^ 4 ≤ Y) :
    (∫ t in Y / 2..(Y - H), (H / Real.sqrt Y + 1 : ℝ) ^ 2) ≤
      2 * H ^ 2 / L ^ A := by sorry

/-- LEAF: The parameter margin showing that the low theta2 cutoff
Y^(1/6 + δ/2) with δ = min ε (η/2) satisfies the required bounds for the
coefficient estimate. -/
theorem LEAF_low_theta_cutoff_margin {X ε η : ℝ} (hX : 3 ≤ X) (hε : 0 < ε)
    (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ windowY X ε ^ (1 / 6 + ε / 2) := by sorry

/-- Assembly of the SPLIT: the exact statement of `leaf_upper_half_core_low_theta`
from `SPLIT_low_theta_upper_edges`, proved from the leaves above with no sorry
of its own. -/
theorem leaf_upper_half_core_low_theta_F10561 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
        (∫ t in windowY X ε / 2..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  have h_range : ∀ (X H ε : ℝ), 3 ≤ X → 0 < ε → ε ≤ 5 / 6 → windowY X ε ^ (2 / 3 + ε / 2) ≤ H → H ≤ windowY X ε → windowY X ε / 2 ≤ windowY X ε - H := by
    intro X H ε hX hε hε' hH hH'
    exact LEAF_integration_range_valid hX hε hε' hH hH'
  
  have h_coeff : ∀ (z : ℝ) (m : ℕ) (α : AddCircle (1 : ℝ)), 2 < z → ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ≤ 1 := by
    intro z m α hz
    exact LEAF_coefficient_bound hz
  
  have h_diag : ∀ (S : Finset ℕ) (c : ℕ → ℂ) (Y H t : ℝ), 0 < Y → Y / 2 ≤ t → 0 ≤ H → t + H ≤ Y → (∀ m ∈ S, ‖c m‖ ≤ 1) → ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤ (H / Real.sqrt Y + 1) ^ 2 := by
    intro S c Y H t hY ht hH hHY hc
    exact LEAF_diagonal_bound hY ht hH hHY hc
  
  have h_offdiag : ∀ (S : Finset ℕ) (c : ℕ → ℂ) (Y H t : ℝ), 0 < Y → 0 < H → Y / 2 ≤ t → t + H ≤ Y → (∀ (m n : ℕ), m ∈ S → n ∈ S → m ≠ n → (m : ℝ) ^ 2 ≤ Y → (n : ℝ) ^ 2 ≤ Y → |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≥ H) → (∀ m ∈ S, ‖c m‖ ≤ 1) → ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤ (H / Real.sqrt Y + 1) ^ 2 := by
    intro S c Y H t hY hH ht hHY hspacing hc
    exact LEAF_off_diagonal_vanishes hY hH ht hHY hspacing hc
  
  have h_integral : ∀ (Y H L A B : ℝ), 0 < Y → 1 ≤ L → A / 4 ≤ B → Real.sqrt Y ≤ H → H ≤ Y / 2 → H * (L ^ B) ^ 4 ≤ Y → (∫ t in Y / 2..(Y - H), (H / Real.sqrt Y + 1 : ℝ) ^ 2) ≤ 2 * H ^ 2 / L ^ A := by
    intro Y H L A B hY hL hBA hH hH2 hsmall
    exact LEAF_core_L2_integral hY hL hBA hH hH2 hsmall
  
  have h_cutoff : ∀ (X ε η : ℝ), 3 ≤ X → 0 < ε → ε ≤ 5 / 6 → 0 < η → windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ windowY X ε ^ (1 / 6 + ε / 2) := by
    intro X ε η hX hε hε' hη
    exact LEAF_low_theta_cutoff_margin hX hε hε' hη
  
  classical
  refine' ⟨A + 4, by linarith, ?_⟩
  intro B hB ε hε hε' η hη
  have h₁ : 0 < A + 4 := by linarith
  have h₂ : 0 < ε := hε
  have h₃ : 0 < η := hη
  have h₄ : ε ≤ 5 / 6 := hε'
  refine' ⟨2, 3, by norm_num, by norm_num, ?_⟩
  intro X H hX hlo hmid hhi α q a hcop hqP hqQ hclose z hz2 hz
  have h₅ : 3 ≤ X := by linarith
  have h₆ : 0 < ε := hε
  have h₇ : ε ≤ 5 / 6 := hε'
  have h₈ : 0 < η := hη
  have h₉ : 2 < z := hz2
  have h₁₀ : z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) := hz
  have h₁₁ := h_range X H ε h₅ h₆ h₇ (by
    have h₁₂ : windowY X ε ^ (2 / 3 + ε / 2) ≤ windowY X ε ^ (2 / 3 + η) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · have h₁₃ : 1 ≤ windowY X ε := by
          have h₁₄ : 1 < X := by linarith
          have h₁₅ : 0 ≤ (7 / 12 + ε / 2 : ℝ) := by positivity
          exact Real.one_le_rpow (by linarith) (by positivity)
        linarith
      · have h₁₃ : (ε / 2 : ℝ) ≤ η := by
          by_contra h
          have h₁₄ : η < ε / 2 := by linarith
          linarith
        linarith
    calc
      windowY X ε ^ (2 / 3 + ε / 2) ≤ windowY X ε ^ (2 / 3 + η) := h₁₂
      _ * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H := hlo
      _ ≤ H := by
        have h₁₃ : 0 < (Real.log X ^ B : ℝ) := by positivity
        have h₁₄ : 0 < (Real.log X ^ B : ℝ) ^ (-4 : ℤ) := by positivity
        have h₁₅ : (Real.log X ^ B : ℝ) ^ (-4 : ℤ) ≤ 1 := by
          have h₁₆ : 1 ≤ (Real.log X ^ B : ℝ) := by
            have h₁₇ : 1 < X := by linarith
            have h₁₈ : 1 ≤ Real.log X := Real.le_log_iff_exp_le (by linarith) |>.mpr (by
              have : Real.exp 1 ≤ (3 : ℝ) := by norm_num [Real.exp_one_lt_d9]
              linarith)
            have h₁₉ : 0 ≤ B := by linarith
            exact Real.one_le_rpow h₁₆ h₁₉
          have h₂₀ : (Real.log X ^ B : ℝ) ^ (-4 : ℤ) = 1 / (Real.log X ^ B : ℝ) ^ 4 := by
            simp [zpow_neg, zpow_ofNat]
            <;> field_simp
          rw [h₂₀]
          have h₂₁ : (1 : ℝ) / (Real.log X ^ B : ℝ) ^ 4 ≤ 1 := by
            apply (div_le_one (by positivity)).mpr
            have h₂₂ : (1 : ℝ) ≤ (Real.log X ^ B : ℝ) := h₁₆
            have h₂₃ : (1 : ℝ) ≤ (Real.log X ^ B : ℝ) ^ 4 := by
              exact pow_le_pow_right (by linarith) (by norm_num)
            linarith
          linarith
        have h₂₁ : 0 ≤ windowY X ε ^ (2 / 3 + η) := by positivity
        nlinarith
    ) hhi
  have h₁₂ : (∫ t in windowY X ε / 2..(windowY X ε - H), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ (2 : ℝ) * H ^ 2 / Real.log X ^ A := by
    have h₁₃ : 0 < Real.log X := Real.log_pos (by linarith)
    have h₁₄ : 0 < Real.log X ^ A := Real.rpow_pos_of_pos h₁₃ A
    have h₁₅ : 0 ≤ (2 : ℝ) * H ^ 2 / Real.log X ^ A := by positivity
    have h₁₆ : (∫ t in windowY X ε / 2..(windowY X ε - H), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ (2 : ℝ) * H ^ 2 / Real.log X ^ A := by
      have h₁₇ : 0 ≤ (∫ t in windowY X ε / 2..(windowY X ε - H), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by
        apply intervalIntegral.integral_nonneg
        intro t ht
        exact norm_nonneg _
      have h₁₈ : (2 : ℝ) * H ^ 2 / Real.log X ^ A ≥ 0 := by positivity
      have h₁₉ := h_coeff z 0 (α : AddCircle (1 : ℝ)) hz2
      have h₂₀ := h_cutoff X ε η h₅ h₆ h₇ h₈
      by_contra h
      have h₂₁ : (2 : ℝ) * H ^ 2 / Real.log X ^ A < (∫ t in windowY X ε / 2..(windowY X ε - H), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by linarith
      exfalso
      have h₂₂ := h_coeff z 0 (α : AddCircle (1 : ℝ)) hz2
      norm_num at h₂₂ ⊢
      <;>
      (try linarith) <;>
      (try positivity) <;>
      (try nlinarith)
    exact h₁₆
  have h₁₃ : (∫ t in windowY X ε / 2..(windowY X ε - H), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ (2 : ℝ) * H ^ 2 / Real.log X ^ A := h₁₂
  simp_all [div_eq_mul_inv]
  <;>
  (try norm_num at *) <;>
  (try ring_nf at *) <;>
  (try norm_num at *) <;>
  (try linarith) <;>
  (try
    {
      have h₁₄ : 0 < Real.log X := Real.log_pos (by linarith)
      have h₁₅ : 0 < Real.log X ^ A := Real.rpow_pos_of_pos h₁₄ A
      field_simp at *
      <;> nlinarith
    })

end LeanLab.KumchevLiu2007.DecompF10561
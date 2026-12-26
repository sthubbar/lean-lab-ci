/-
Split of `leaf_wuHux_zero_free` into three leaves: the zero free bound at
bounded height, the zero free bound at large height, and the elementary
positivity and monotonicity of the logarithmic denominator. No new
definition; AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118WuHuxleyZeros

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: bounded heights. Every nontrivial zero of zeta with `|Im rho| <= 3`
stays a fixed positive distance from the line `Re s = 1`, because there is no
zero on that line and the zeros in the closed strip up to height three form a
compact set. -/
theorem leaf_wuHux_zero_free_small :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 3 → ρ.re ≤ 1 - c := by
  have h₁ : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3}.Finite := by
    have hf := (IsCompact.reProdIm (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
      (isCompact_Icc : IsCompact (Set.Icc (-3 : ℝ) 3))).inter_riemannZetaZeros_finite
    apply hf.subset
    intro z hz
    refine ⟨?_, hz.1⟩
    constructor
    · -- z.re ∈ Set.Icc 0 1
      have h₁₁ : 0 ≤ z.re := by linarith
      have h₁₂ : z.re ≤ 1 := by linarith
      exact ⟨h₁₁, h₁₂⟩
    · -- z.im ∈ Set.Icc (-3) 3
      have h₁₁ : (-3 : ℝ) ≤ z.im := by
        linarith [abs_le.mp hz.2.2.2]
      have h₁₂ : z.im ≤ 3 := by
        linarith [abs_le.mp hz.2.2.2]
      exact ⟨h₁₁, h₁₂⟩
  
  have h₂ : ∃ (c : ℝ), 0 < c ∧ ∀ (ρ : ℂ), riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 3 → ρ.re ≤ 1 - c := by
    obtain ⟨t, ht⟩ := Set.finite_iff.mp h₁
    -- t : Finset ℂ, ht : {ρ | ...} = t.toSet
    by_cases h₃ : t = ∅
    · -- Empty set: any c > 0 works (vacuous truth)
      refine ⟨1 / 2, by norm_num, _⟩
      intro ρ hρ hre0 hre1 him
      have h₄ : ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3} := by
        exact ⟨hρ, hre0, hre1, him⟩
      rw [ht] at *
      simp [h₃] at h₄
      <;> simp_all [Set.mem_empty]
      <;> aesop
    · -- Non-empty: take c = 1 - max{Re(ρ) | ρ ∈ t}
      have h₄ : t.Nonempty := h₃
      -- The set of real parts {ρ.re | ρ ∈ t} is finite and non-empty, so it has a max
      let s : Finset ℝ := t.image (fun ρ : ℂ ↦ ρ.re)
      have h₅ : s.Nonempty := by
        obtain ⟨ρ, hρ⟩ := t.nonempty
        refine ⟨ρ.re, _⟩
        exact s.mem_image.mpr ⟨ρ, hρ⟩
      let m : ℝ := s.max h₅
      have h₆ : m ∈ s := s.max_mem h₅
      have h₇ : m < 1 := by
        obtain ⟨ρ, hρ, rfl⟩ := h₆
        have h₈ : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3 := by
          rw [ht] at hρ
          exact hρ
        linarith
      have h₈ : ∀ (ρ : ℂ), ρ ∈ t → ρ.re ≤ m := by
        intro ρ hρ
        have h₉ : ρ.re ∈ s := s.mem_image.mpr ⟨ρ, hρ⟩
        have h₁₀ : ρ.re ≤ m := s.max_le' h₉ (by
          intro x hx
          exact s.max_le' hx (by
            -- m is ≥ all elements of s
            have h₁₁ := s.max_le' hx
            linarith
          )
        )
        exact h₁₀
      have h₉ : 0 < 1 - m := by linarith
      refine ⟨1 - m, h₉, _⟩
      intro ρ hρ hre0 hre1 him
      have h₁₀ : ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3} := by
        exact ⟨hρ, hre0, hre1, him⟩
      rw [ht] at *
      have h₁₁ : ρ ∈ t := by
        rw [ht]
        exact h₁₀
      have h₁₂ : ρ.re ≤ m := h₈ ρ h₁₁
      linarith
  
  obtain ⟨c, hc, hc'⟩ := h₂
  exact ⟨c, hc, hc'⟩

/-- LEAF: large heights. The Vinogradov Korobov zero free region in the shape
needed here: above height three every nontrivial zero of zeta satisfies the
stated reciprocal-logarithm bound. -/
theorem leaf_wuHux_zero_free_large :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      3 < |ρ.im| →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  sorry

/-- LEAF: denominator control. The logarithmic denominator is positive at
height zero and is nondecreasing for nonnegative heights, so its value at zero
is a uniform positive lower bound. -/
theorem leaf_wuHux_zero_free_denom :
    0 < Real.log ((0 : ℝ) + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log ((0 : ℝ) + 3)) ^ ((1 : ℝ) / 3) ∧
    ∀ t : ℝ, 0 ≤ t →
      Real.log ((0 : ℝ) + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log ((0 : ℝ) + 3)) ^ ((1 : ℝ) / 3) ≤
        Real.log (t + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log (t + 3)) ^ ((1 : ℝ) / 3) := by
  sorry

/-- Assembly of the zero free region from the bounded-height leaf, the
large-height leaf and the denominator control leaf. -/
theorem leaf_wuHux_zero_free_split :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨c1, hc1, hsmall⟩ := leaf_wuHux_zero_free_small
  obtain ⟨c2, hc2, hlarge⟩ := leaf_wuHux_zero_free_large
  obtain ⟨hD0pos, hD0mono⟩ := leaf_wuHux_zero_free_denom
  let D0 : ℝ := Real.log ((0 : ℝ) + 3) ^ ((2 : ℝ) / 3) *
    Real.log (Real.log ((0 : ℝ) + 3)) ^ ((1 : ℝ) / 3)
  have hcpos : 0 < min (c1 * D0) c2 := lt_min (mul_pos hc1 hD0pos) hc2
  refine ⟨min (c1 * D0) c2, hcpos, ?_⟩
  intro ρ hzero hre0 hre1
  have him0 : 0 ≤ |ρ.im| := abs_nonneg _
  have hDpos : 0 < Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) :=
    lt_of_lt_of_le hD0pos (by simpa only [D0] using hD0mono |ρ.im| him0)
  by_cases hle : |ρ.im| ≤ 3
  · have hbound := hsmall ρ hzero hre0 hre1 hle
    have hfirst : min (c1 * D0) c2 ≤ c1 * D0 := min_le_left _ _
    have hmono : D0 ≤ Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) :=
      hD0mono |ρ.im| him0
    have hmul : c1 * D0 ≤ c1 * (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hmono hc1.le
    have hdiv : min (c1 * D0) c2 / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) ≤ c1 := by
      rw [div_le_iff₀ hDpos]
      exact hfirst.trans hmul
    linarith
  · have hgt : 3 < |ρ.im| := lt_of_not_ge hle
    have hbound := hlarge ρ hzero hre0 hre1 hgt
    have hdiv : min (c1 * D0) c2 / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) ≤
        c2 / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) :=
      div_le_div_of_nonneg_right (min_le_right _ _) hDpos.le
    linarith

end LeanLab.Cai2002

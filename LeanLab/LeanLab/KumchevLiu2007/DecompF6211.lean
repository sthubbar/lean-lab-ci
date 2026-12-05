/-
SPLIT of `lemma33_mean_square` of `LeanLab.KumchevLiu2007.Lemma33MeanSquare1123`,
FREE-nv-11 task6211. The target is Lemma 3.3 of Kumchev and Liu 2007 page 10 in
the uniform mean square form used on page 12 Case 3 of Lemma 3.4.

The proof splits on whether M*K*X is at most 1. The small case is elementary and
already proved inline in the target file. The large case is the analytic content:
the truncated Perron formula with an optimally chosen twist.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma33MeanSquare1123
import LeanLab.KumchevLiu2007.PerronUniform628

namespace LeanLab.KumchevLiu2007.DecompF6211

open Finset LeanLab.KumchevLiu2007.Lemma33Perron1122

/-- LEAF: the small case M*K*X at most 1 of the uniform mean square Lemma 3.3.
When the product is at most 1, the error term (X*M*K)⁻¹ is at least 1, and the
trivial bound ‖bilinB‖ ≤ M*K*X gives ‖bilinB‖ ≤ (X*M*K)⁻¹, so a' = 0, b' = 0
and C = 1 work. This step is the elementary estimate; the bound is
`norm_bilinB_le` from the Perron file. -/
theorem small_case_F6211 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (M K : ℕ) (a b : ℕ → ℂ)
    (s : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ),
    0 < X → (∀ i n, ‖F i n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
    (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) → (∀ i, 0 ≤ w i) →
    (M : ℝ) * K * X ≤ 1 →
    ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ∑ i ∈ s, w i * ‖bilinB a b (F i) M K‖ ^ 2 ≤
        (C * Real.log (2 * M * K * X)) ^ 2 * ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 +
          (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2 := by
  refine ⟨1, zero_le_one, ?_⟩
  intro X M K a b s w F hX hF hM hK ha hb hw hsmall
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro m
    simp
  · intro k
    simp
  · have hB : ∀ i ∈ s, ‖bilinB a b (F i) M K‖ ≤ (M : ℝ) * K * X := by
      intro i hi
      exact norm_bilinB_le a b (F i) M K X (fun n => hF i n) ha hb
    have hMK : 1 ≤ (M : ℝ) * K := by
      have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    have he : 1 ≤ (X * M * K)⁻¹ := by
      rw [le_inv_comm₀ zero_lt_one (by positivity)]
      nlinarith
    have hsq : ∀ i ∈ s,
        ‖bilinB a b (F i) M K‖ ^ 2 ≤ ((X * M * K)⁻¹) ^ 2 := by
      intro i hi
      have hnonneg : 0 ≤ ‖bilinB a b (F i) M K‖ := norm_nonneg _
      have hbound := hB i hi
      nlinarith [sq_nonneg (‖bilinB a b (F i) M K‖ - (X * M * K)⁻¹)]
    calc
      (∑ i ∈ s, w i * ‖bilinB a b (F i) M K‖ ^ 2) ≤
          ∑ i ∈ s, w i * ((X * M * K)⁻¹) ^ 2 :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hsq i hi) (hw i))
      _ = (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2 :=
        (Finset.sum_mul s w (((X * M * K)⁻¹) ^ 2)).symm
      _ ≤ (1 * Real.log (2 * M * K * X)) ^ 2 *
            ∑ i ∈ s, w i * ‖bilinFull (fun _ => 0) (fun _ => 0) (F i) M K‖ ^ 2 +
          (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2 := by
        have hzero : (∑ i ∈ s,
            w i * ‖bilinFull (fun _ => 0) (fun _ => 0) (F i) M K‖ ^ 2) = 0 := by
          simp [bilinFull]
        rw [hzero]
        ring_nf
        linarith

/-- LEAF: the large case 1 < M*K*X of the uniform mean square Lemma 3.3.
When the product exceeds 1 the logarithm is positive and the truncated Perron
formula with an optimally chosen twist gives a uniform pair a', b'. The route
uses the proof of Kumchev 2006 Lemma 2.7: the indicator of m < k is written
as a Perron integral, the variables separate, Cauchy-Schwarz against the kernel
gives a log factor, and the truncation error is absorbed into (X*M*K)⁻¹. -/
theorem large_case_F6211 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (M K : ℕ) (a b : ℕ → ℂ)
    (s : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ),
    0 < X → (∀ i n, ‖F i n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
    (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) → (∀ i, 0 ≤ w i) →
    1 < (M : ℝ) * K * X →
    ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ∑ i ∈ s, w i * ‖bilinB a b (F i) M K‖ ^ 2 ≤
        (C * Real.log (2 * M * K * X)) ^ 2 * ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 +
          (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := LeanLab.KumchevLiu2007.BlockSplit628.lemma33_mean_square_clean
  refine ⟨C, hC0, ?_⟩
  intro X M K a b s w F hX hF hM hK ha hb hw hBig
  exact hC X M K a b s w F hX hF hM hK ha hb hw

/-- Assembly of the SPLIT: `lemma33_mean_square` from the two case leaves.
The small case gives C = 1; the large case gives some C ≥ 0. Take the maximum
of the two constants and case split on whether M*K*X ≤ 1. -/
theorem lemma33_mean_square_F6211 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (M K : ℕ) (a b : ℕ → ℂ)
    (s : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ),
    0 < X → (∀ i n, ‖F i n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
    (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) → (∀ i, 0 ≤ w i) →
    ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ∑ i ∈ s, w i * ‖bilinB a b (F i) M K‖ ^ 2 ≤
        (C * Real.log (2 * M * K * X)) ^ 2 * ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 +
          (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := small_case_F6211
  obtain ⟨C₂, hC₂0, hC₂⟩ := large_case_F6211
  have hmax0 : 0 ≤ max C₁ C₂ := le_trans hC₁0 (le_max_left _ _)
  refine ⟨max C₁ C₂, hmax0, ?_⟩
  intro X M K a b s w F hX hF hM hK ha hb hw
  by_cases hs : (M : ℝ) * K * X ≤ 1
  · obtain ⟨a', b', ha', hb', hbd⟩ := hC₁ X M K a b s w F hX hF hM hK ha hb hw hs
    refine ⟨a', b', ha', hb', ?_⟩
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    set L := Real.log (2 * M * K * X) with hLdef
    have hsq : (C₁ * L) ^ 2 ≤ (max C₁ C₂ * L) ^ 2 := by
      have hdiff : (max C₁ C₂ * L) ^ 2 - (C₁ * L) ^ 2 = L ^ 2 * ((max C₁ C₂) ^ 2 - C₁ ^ 2) := by ring
      have hnonneg : 0 ≤ L ^ 2 * ((max C₁ C₂) ^ 2 - C₁ ^ 2) := by
        apply mul_nonneg (sq_nonneg _)
        nlinarith [sq_nonneg C₁, sq_nonneg (max C₁ C₂)]
      linarith
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    have h1 : (C₁ * L) ^ 2 *
        ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 ≤
        (max C₁ C₂ * L) ^ 2 *
        ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq hsum_nonneg
    rw [hLdef]
    linarith
  · push_neg at hs
    obtain ⟨a', b', ha', hb', hbd⟩ := hC₂ X M K a b s w F hX hF hM hK ha hb hw hs
    refine ⟨a', b', ha', hb', ?_⟩
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    set L := Real.log (2 * M * K * X) with hLdef
    have hL : 0 ≤ L :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ 2 * M * K * X := by
          have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
          have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
          nlinarith
        exact this)
    have hsq : (C₂ * L) ^ 2 ≤ (max C₁ C₂ * L) ^ 2 := by
      have h1 : 0 ≤ C₂ * L := mul_nonneg hC₂0 hL
      have hle : C₂ * L ≤ max C₁ C₂ * L := mul_le_mul_of_nonneg_right hC hL
      exact pow_le_pow_left₀ h1 hle 2
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    have h1 : (C₂ * L) ^ 2 *
        ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 ≤
        (max C₁ C₂ * L) ^ 2 *
        ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq hsum_nonneg
    rw [hLdef]
    linarith

#print axioms LeanLab.KumchevLiu2007.DecompF6211.small_case_F6211
#print axioms LeanLab.KumchevLiu2007.DecompF6211.large_case_F6211
#print axioms LeanLab.KumchevLiu2007.DecompF6211.lemma33_mean_square_F6211

end LeanLab.KumchevLiu2007.DecompF6211

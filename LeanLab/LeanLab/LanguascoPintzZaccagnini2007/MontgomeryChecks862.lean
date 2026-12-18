import LeanLab.LanguascoPintzZaccagnini2007.DecompF10213
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Counterexamples to two auxiliary bounds in DecompF10213.
The source comparison is Montgomery 1971 page 66 display 8.11.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

/-- At one evaluation point, a constant coefficient on the full interval makes the
left side quadratic in the interval length. -/
theorem not_montgomery_off_diagonal_spacing862 :
    ¬ ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₂ * (1 + δ⁻¹) * (P.card : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  rintro ⟨C, _, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * C))
  have hN1 : 1 ≤ N := by
    exact_mod_cast (le_max_left (1 : ℝ) (2 * C)).trans hN.le
  have hC : 2 * C < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hcard : (Finset.Icc N (2 * N)).card = N + 1 := by
    rw [Nat.card_Icc]
    omega
  have hpos : 0 < ((Finset.Icc N (2 * N)).card : ℝ) := by rw [hcard]; positivity
  have hk : C * 2 < ((Finset.Icc N (2 * N)).card : ℝ) := by
    rw [hcard]
    push_cast
    linarith
  have hbad := mul_lt_mul_of_pos_right hk hpos
  have hbound := h N (fun _ => 1) {0} 0 1 2 hN1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp) (by simp)
  have hbound' : ((Finset.Icc N (2 * N)).card : ℝ) ^ 2 ≤
      C * 2 * ((Finset.Icc N (2 * N)).card : ℝ) := by
    norm_num at hbound ⊢
    exact hbound
  nlinarith


/-- A polynomial supported at one has constant modulus on every evaluation point.
A bound for the full sum must depend on the number of points. -/
theorem not_montgomery_diagonal_bound862 :
    ¬ ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₃ * (N : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  rintro ⟨C, _, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let e : ℕ ↪ ℂ := ⟨fun n => (n : ℂ) * Complex.I, fun i j hij => by
    have h := congrArg Complex.im hij
    simp at h
    exact_mod_cast h⟩
  let P := (Finset.range m).map e
  have hP : ∀ s ∈ P, (0 : ℝ) ≤ s.re ∧ |s.im| ≤ max 2 (m : ℝ) := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hs
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
    change 0 ≤ ((j : ℂ) * Complex.I).re ∧ |((j : ℂ) * Complex.I).im| ≤ max 2 (m : ℝ)
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j), true_and, le_refl]
    exact hjm.trans (le_max_right _ _)
  have hSep : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → (1 : ℝ) ≤ |s.im - t.im| := by
    intro s hs t ht hst
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    have hij : i ≠ j := fun h => hst (congrArg e h)
    change 1 ≤ |((i : ℂ) * Complex.I).im - ((j : ℂ) * Complex.I).im|
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero]
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hj : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hbound := h 1 (fun n => if n = 1 then 1 else 0) P 0 1 (max 2 (m : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_max_left _ _) hP hSep
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  norm_num [hIcc, P] at hbound
  exact (not_lt_of_ge hbound) hm

/-- Montgomery page 66 display 8.11 at `θ = 1`.
The zeta bound is at least one, so the pointwise bound suffices at this endpoint. -/
theorem montgomery_thm8_4_theta_one862 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s : ℂ, 1 ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ)) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  obtain ⟨C, hC, hbase⟩ := leaf_montgomery_vaughan_base_1129
  refine ⟨C, hC, ?_⟩
  intro N a P σ₀ δ T M hN hσ hσ' hδ hT hM hP hsep
  have hζ : 1 ≤ ‖riemannZeta (2 : ℂ)‖ := by
    rw [riemannZeta_two, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hM1 : 1 ≤ M := hζ.trans (hM 2 (by norm_num) (by simp; linarith) (by norm_num))
  have hδ0 : 0 ≤ 1 + δ⁻¹ := by positivity
  have hW : 0 ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) :=
    Finset.sum_nonneg fun n _ => by positivity
  have hmul : (P.card : ℝ) * (N : ℝ) ≤ (P.card : ℝ) * M * (N : ℝ) := by
    have hCard : (P.card : ℝ) ≤ (P.card : ℝ) * M := by
      simpa using mul_le_mul_of_nonneg_left hM1 (show (0 : ℝ) ≤ P.card by positivity)
    exact mul_le_mul_of_nonneg_right hCard (by positivity)
  exact (hbase N a P σ₀ δ T hN hσ hσ' hδ hT hP hsep).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul) (mul_nonneg hC hδ0)) hW)

end LeanLab.LPZ2007

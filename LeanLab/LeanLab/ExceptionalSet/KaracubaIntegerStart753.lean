import LeanLab.ExceptionalSet.Lemma9Proved1129
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The derivative estimate on a block with integer left endpoint. AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.Task753

open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Karacuba Theorem 1, page 244, with an integer left endpoint.
The derivative orders form a finite set, and the function is smooth on a neighbourhood. -/
theorem karacubaTheorem1_integer_start753 :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ N : ℤ, ∀ P n : ℕ, 0 < P → 2 ≤ n →
        ∀ (f : ℝ → ℝ) (T : Finset ℕ),
        (∃ U : Set ℝ, IsOpen U ∧ Set.Icc (N : ℝ) ((N : ℝ) + P) ⊆ U ∧
          ContDiffOn ℝ (n + 1 : ℕ) f U) →
        (∀ x ∈ Set.Icc (N : ℝ) ((N : ℝ) + P),
          |iteratedDeriv (n + 1) f x / (n + 1).factorial| ≤
            (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ)))) →
        T ⊆ Finset.Icc 2 n → c0 * n ≤ T.card →
        (∀ s ∈ T, ∀ x ∈ Set.Icc (N : ℝ) ((N : ℝ) + P),
          (P : ℝ) ^ (-(c2 * s)) ≤ |iteratedDeriv s f x / s.factorial| ∧
          |iteratedDeriv s f x / s.factorial| ≤ (P : ℝ) ^ (-(c3 * s))) →
        ∀ P₁ : ℕ, 0 < P₁ → P₁ ≤ P →
          ‖∑ x ∈ Finset.Ico N (N + (P₁ : ℤ)), eC (f (x : ℝ))‖ ≤
            A * (P : ℝ) ^ (1 - γ / (n : ℝ) ^ 2) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 h01 h11 h24
  obtain ⟨A, γ, hA, hγ, h⟩ :=
    karacubaThm1Named_proved c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 h01 h11 h24
  refine ⟨A, γ, hA, hγ, ?_⟩
  intro N P n hP hn f T hdiff htop hT hcard hder P₁ hP₁ hP₁P
  let shift (x : ℝ) := x + (N : ℝ)
  let g (x : ℝ) := f (shift x)
  have hshift (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) P) :
      shift x ∈ Set.Icc (N : ℝ) ((N : ℝ) + P) := by
    exact ⟨by dsimp [shift]; linarith [hx.1], by dsimp [shift]; linarith [hx.2]⟩
  have hg : KarHyp c0 c1 c2 c3 0 P n g T := by
    refine ⟨?_, ?_, hT, hcard, ?_⟩
    · obtain ⟨U, hU, hsub, hC⟩ := hdiff
      have hshiftC : ContDiff ℝ (n + 1 : ℕ) shift := by dsimp [shift]; fun_prop
      refine ⟨shift ⁻¹' U, hU.preimage hshiftC.continuous, ?_,
        hC.comp hshiftC.contDiffOn (fun _ hx => hx)⟩
      intro x hx
      apply hsub (hshift x ?_)
      simpa only [Nat.cast_zero, zero_add] using hx
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) P := by simpa only [Nat.cast_zero, zero_add] using hx
      simpa only [g, shift, iteratedDeriv_comp_add_const] using htop (shift x) (hshift x hx')
    · intro s hs x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) P := by simpa only [Nat.cast_zero, zero_add] using hx
      simpa only [g, shift, iteratedDeriv_comp_add_const] using hder s hs (shift x) (hshift x hx')
  have hsum : (∑ x ∈ Finset.Ico N (N + (P₁ : ℤ)), eC (f (x : ℝ))) =
      ∑ x ∈ Finset.Ico (0 : ℕ) P₁, eC (g (x : ℝ)) := by
    refine Finset.sum_nbij' (fun x : ℤ => (x - N).toNat) (fun x : ℕ => N + (x : ℤ))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      omega
    · intro x _
      omega
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      have hcast : (((x - N).toNat : ℕ) : ℤ) + N = x := by omega
      have hcast' : (((x - N).toNat : ℕ) : ℝ) + (N : ℝ) = (x : ℝ) := by exact_mod_cast hcast
      dsimp only [g, shift]
      rw [hcast']
  rw [hsum]
  simpa only [zero_add] using h 0 P n hP hn g T hg P₁ hP₁ hP₁P

end LeanLab.ExceptionalSet.Task753

#print axioms LeanLab.ExceptionalSet.Task753.karacubaTheorem1_integer_start753

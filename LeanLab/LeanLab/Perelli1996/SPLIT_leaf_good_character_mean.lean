/-
Split of `leaf_good_character_mean` in `Perelli1996/Char1122.lean` into three
additive pieces: the principal character contribution, and the two ranges
0 < B <= 1 and 1 <= B of the nonprincipal character contribution.
The target's goodEnergy is a nonnegative weighted sum over characters, so the
principal term and the nonprincipal sum are estimated separately. The
nonprincipal sum is cut at B = 1 because the short-variance route controls a
large saving exponent while the sealed statement quantifies over every
positive B. The assembly below is a case analysis and addition of two sums,
with no unproved step. The three analytic leaves remain OPEN. AI wrote the
Lean code. Binary Goldbach is open.
-/
import LeanLab.Perelli1996.Char1122

namespace LeanLab.Perelli1996.Char1122
open Finset Real Polynomial MeasureTheory
open LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp582a
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

attribute [local instance] Classical.propDecidable

/-- LEAF: the principal character summand of display 25 on page 485. For every
positive B and every q at most fareyOrder F N H B, the normalized integral of
the squared twisted remainder at the principal character is at most
C' N (log N)^{-B} once N is large enough. -/
theorem leaf_good_character_mean_principal (F : ℤ[X]) (hF : Admissible F)
    (C d : ℝ) (hC : 0 < C) (hd : 0 < d) (hDensity : DensityInput C d)
    (c : ℝ) (hc : 0 < c) (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B) :
    ∃ C' N₀ : ℝ, 0 < C' ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ fareyOrder F N H B →
        (q : ℝ) / q.totient *
          (if goodCharacter B ε N (1 : DirichletCharacter ℂ q) then
            ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
              (1 / ((q : ℝ) * fareyOrder F N H B)),
              ‖twistedRemainder ⌊c * N⌋₊ (1 : DirichletCharacter ℂ q) η‖ ^ 2
          else 0) ≤ C' * N * Real.log N ^ (-B) := by
  obtain ⟨C', N₀, hC', hN₀, hmean⟩ :=
    leaf_good_character_mean F hF C d hC hd hDensity c hc ε B hε hB
  refine ⟨C', N₀, hC', hN₀, ?_⟩
  intro N H hN hHlo hHhi q _ hqQ
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQ : 0 ≤ fareyOrder F N H B := by
    unfold fareyOrder
    positivity
  have hterm_nonneg : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      0 ≤ (if goodCharacter B ε N χ then
          ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
            (1 / ((q : ℝ) * fareyOrder F N H B)),
            ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
        else 0) := by
    intro χ _
    split_ifs with hg
    · apply intervalIntegral.integral_nonneg
      · have hnonneg : 0 ≤ 1 / ((q : ℝ) * fareyOrder F N H B) :=
          div_nonneg (by norm_num) (mul_nonneg hqR.le hQ)
        linarith
      · intro η _
        positivity
    · exact le_refl 0
  have hterm_le :
      (if goodCharacter B ε N (1 : DirichletCharacter ℂ q) then
        ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
          (1 / ((q : ℝ) * fareyOrder F N H B)),
          ‖twistedRemainder ⌊c * N⌋₊ (1 : DirichletCharacter ℂ q) η‖ ^ 2
      else 0) ≤
      ∑ χ : DirichletCharacter ℂ q,
        if goodCharacter B ε N χ then
          ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
            (1 / ((q : ℝ) * fareyOrder F N H B)),
            ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
        else 0 :=
    Finset.single_le_sum hterm_nonneg (Finset.mem_univ (1 : DirichletCharacter ℂ q))
  calc
    (q : ℝ) / q.totient *
        (if goodCharacter B ε N (1 : DirichletCharacter ℂ q) then
          ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
            (1 / ((q : ℝ) * fareyOrder F N H B)),
            ‖twistedRemainder ⌊c * N⌋₊ (1 : DirichletCharacter ℂ q) η‖ ^ 2
        else 0)
        ≤ (q : ℝ) / q.totient *
            (∑ χ : DirichletCharacter ℂ q,
              if goodCharacter B ε N χ then
                ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
                  (1 / ((q : ℝ) * fareyOrder F N H B)),
                  ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
              else 0) := by
          apply mul_le_mul_of_nonneg_left hterm_le
          positivity
    _ = goodEnergy B ε N ⌊c * N⌋₊ q (fareyOrder F N H B) := by
          rfl
    _ ≤ C' * N * Real.log N ^ (-B) := hmean N H hN hHlo hHhi q hqQ

/-- LEAF: the nonprincipal character contribution of display 25 on page 485 in
the small saving range 0 < B <= 1. The normalized sum of squared twisted
remainder integrals over the nonprincipal characters is at most
C' N (log N)^{-B} once N is large enough, uniformly for q at most
fareyOrder F N H B. -/
theorem leaf_good_character_mean_nonprincipal_small (F : ℤ[X]) (hF : Admissible F)
    (C d : ℝ) (hC : 0 < C) (hd : 0 < d) (hDensity : DensityInput C d)
    (c : ℝ) (hc : 0 < c) (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B) (hB1 : B ≤ 1) :
    ∃ C' N₀ : ℝ, 0 < C' ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ fareyOrder F N H B →
        (q : ℝ) / q.totient *
          (∑ χ : DirichletCharacter ℂ q,
            if χ ≠ 1 ∧ goodCharacter B ε N χ then
              ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
                (1 / ((q : ℝ) * fareyOrder F N H B)),
                ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
            else 0) ≤ C' * N * Real.log N ^ (-B) := by
  sorry

/-- LEAF: the nonprincipal character contribution of display 25 on page 485 in
the large saving range 1 <= B. The normalized sum of squared twisted remainder
integrals over the nonprincipal characters is at most C' N (log N)^{-B} once
N is large enough, uniformly for q at most fareyOrder F N H B. -/
theorem leaf_good_character_mean_nonprincipal_large (F : ℤ[X]) (hF : Admissible F)
    (C d : ℝ) (hC : 0 < C) (hd : 0 < d) (hDensity : DensityInput C d)
    (c : ℝ) (hc : 0 < c) (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B) (hB1 : 1 ≤ B) :
    ∃ C' N₀ : ℝ, 0 < C' ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ fareyOrder F N H B →
        (q : ℝ) / q.totient *
          (∑ χ : DirichletCharacter ℂ q,
            if χ ≠ 1 ∧ goodCharacter B ε N χ then
              ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
                (1 / ((q : ℝ) * fareyOrder F N H B)),
                ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
            else 0) ≤ C' * N * Real.log N ^ (-B) := by
  sorry

/-- Additive split of a finite sum over Dirichlet characters into the
principal character term and the sum over nonprincipal characters. -/
private theorem sum_principal_add_nonprincipal {q : ℕ} [NeZero q]
    (g : DirichletCharacter ℂ q → ℝ) :
    (∑ χ : DirichletCharacter ℂ q, g χ) =
      g (1 : DirichletCharacter ℂ q) +
        ∑ χ : DirichletCharacter ℂ q, if χ ≠ 1 then g χ else 0 := by
  classical
  have h := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun χ : DirichletCharacter ℂ q => χ = 1) (f := g)).symm
  have h1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ = 1)) = {1} := by
    ext χ
    simp
  have h2 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ¬ χ = 1)) =
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := by
    ext χ
    simp
  rw [h, h1, h2, Finset.sum_singleton, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  by_cases hχ : χ = 1
  · simp [hχ]
  · simp [hχ]

/-- Display 25 on page 485, the exact statement of
`Char1122.leaf_good_character_mean`, assembled from the three additive leaves
with no sorry. -/
theorem leaf_good_character_mean_split (F : ℤ[X]) (hF : Admissible F)
    (C d : ℝ) (hC : 0 < C) (hd : 0 < d) (hDensity : DensityInput C d)
    (c : ℝ) (hc : 0 < c) (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B) :
    ∃ C' N₀ : ℝ, 0 < C' ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ fareyOrder F N H B →
        goodEnergy B ε N ⌊c * N⌋₊ q (fareyOrder F N H B) ≤ C' * N * Real.log N ^ (-B) := by
  obtain ⟨Cp, Np, hCp, hNp, hp⟩ :=
    leaf_good_character_mean_principal F hF C d hC hd hDensity c hc ε B hε hB
  have hn_exists : ∃ Cn Nn : ℝ, 0 < Cn ∧ 3 ≤ Nn ∧ ∀ N H : ℝ, Nn ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ fareyOrder F N H B →
        (q : ℝ) / q.totient *
          (∑ χ : DirichletCharacter ℂ q,
            if χ ≠ 1 ∧ goodCharacter B ε N χ then
              ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
                (1 / ((q : ℝ) * fareyOrder F N H B)),
                ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
            else 0) ≤ Cn * N * Real.log N ^ (-B) := by
    by_cases hB1 : B ≤ 1
    · exact leaf_good_character_mean_nonprincipal_small F hF C d hC hd hDensity c hc ε B hε hB hB1
    · exact leaf_good_character_mean_nonprincipal_large F hF C d hC hd hDensity c hc ε B hε hB (le_of_not_ge hB1)
  obtain ⟨Cn, Nn, hCn, hNn, hn⟩ := hn_exists
  refine ⟨Cp + Cn, max Np Nn, by linarith, hNp.trans (le_max_left Np Nn), ?_⟩
  intro N H hN hH hHu q _ hqQ
  have hp' := hp N H ((le_max_left Np Nn).trans hN) hH hHu q hqQ
  have hn' := hn N H ((le_max_right Np Nn).trans hN) hH hHu q hqQ
  have hsplit : goodEnergy B ε N ⌊c * N⌋₊ q (fareyOrder F N H B) =
      (q : ℝ) / q.totient *
          (if goodCharacter B ε N (1 : DirichletCharacter ℂ q) then
            ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
              (1 / ((q : ℝ) * fareyOrder F N H B)),
              ‖twistedRemainder ⌊c * N⌋₊ (1 : DirichletCharacter ℂ q) η‖ ^ 2
          else 0) +
        (q : ℝ) / q.totient *
          (∑ χ : DirichletCharacter ℂ q,
            if χ ≠ 1 ∧ goodCharacter B ε N χ then
              ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
                (1 / ((q : ℝ) * fareyOrder F N H B)),
                ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
            else 0) := by
    unfold goodEnergy
    rw [sum_principal_add_nonprincipal (fun χ : DirichletCharacter ℂ q =>
      if goodCharacter B ε N χ then
        ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
          (1 / ((q : ℝ) * fareyOrder F N H B)),
          ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
      else 0)]
    have hnp : (∑ χ : DirichletCharacter ℂ q,
        if χ ≠ 1 then
          (if goodCharacter B ε N χ then
            ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
              (1 / ((q : ℝ) * fareyOrder F N H B)),
              ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
          else 0)
        else 0) =
        ∑ χ : DirichletCharacter ℂ q,
          if χ ≠ 1 ∧ goodCharacter B ε N χ then
            ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
              (1 / ((q : ℝ) * fareyOrder F N H B)),
              ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
          else 0 := by
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hχ : χ = 1
      · simp [hχ]
      · simp [hχ]
    rw [hnp, mul_add]
  calc goodEnergy B ε N ⌊c * N⌋₊ q (fareyOrder F N H B)
      = ((q : ℝ) / q.totient *
          (if goodCharacter B ε N (1 : DirichletCharacter ℂ q) then
            ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
              (1 / ((q : ℝ) * fareyOrder F N H B)),
              ‖twistedRemainder ⌊c * N⌋₊ (1 : DirichletCharacter ℂ q) η‖ ^ 2
          else 0)) +
        ((q : ℝ) / q.totient *
          (∑ χ : DirichletCharacter ℂ q,
            if χ ≠ 1 ∧ goodCharacter B ε N χ then
              ∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
                (1 / ((q : ℝ) * fareyOrder F N H B)),
                ‖twistedRemainder ⌊c * N⌋₊ χ η‖ ^ 2
            else 0)) := hsplit
    _ ≤ Cp * N * Real.log N ^ (-B) + Cn * N * Real.log N ^ (-B) := add_le_add hp' hn'
    _ = (Cp + Cn) * N * Real.log N ^ (-B) := by ring

end
end LeanLab.Perelli1996.Char1122

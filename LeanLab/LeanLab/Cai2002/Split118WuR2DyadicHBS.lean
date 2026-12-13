/-
Relation 3.11 of Wu page 121, split along the case distinction of pages 121 to 125.
Split of the HARD LEAF `leaf_wu_R2_case_one_dyadic_l`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128. ROUTE BURST burst-20261212, session S2, unit S2-01,
target Cai2002, branch claude/Cai2002-S2-b1212. See notes/burst-20261212/Cai2002-S2-b1212.md.

Wu proves 3.11, for every dyadic box of S_j, in two cases on the sizes of the N_k, with
T = y log^(-6A - lambda - 68) x, y = x^theta, lambda the exponent of the hybrid large sieve of
Lemmas 2.6 and 2.8:
* LEAF `leaf_wu_hb_S_long_variable`, class MEDIUM: some N_k at least T. Wu: then k at most j and
  partial summation with the Polya-Vinogradov inequality bounds S_j by
  (the product of the other N_k) Q'^(1/2) log^2 x, summed over Q'^2 characters.
* LEAF `leaf_wu_hb_S_short_variables`, class HARD: all N_k below T, relation 3.12; Perron's
  formula, the shift of the line to Re s = 1/2, then 3.13 by Cauchy-Schwarz and Lemmas 2.6, 2.8,
  and 3.14 by Lemma 2.7. The constant lambda is existential, as in Lemma 2.8.
* PROVED `leaf_wu_hb_S_bound`'s statement as `wu_hb_S_bound_of_cases`, the exact statement of
  relation 3.11 for every box, from the two LEAFs: the cases are exhaustive, and the two LEAFs
  are stated for every B at least B0 and every r at least r0, so one B and one r serve both.

QUESTION carried from S1-b1211: m, h, z depend on chi here as in the parent.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBDefs

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Wu 1993 page 121, relation 3.11 when some variable of the box is at least
T = x^theta / log^(6A + lam + 68) x, lam at least 0 arbitrary: by partial summation and
Polya-Vinogradov, S_j is small, so the sum over f, chi of |S_j| is O(Q' y log^(-A-14) x). Stated
for every B at least B0 and r at least r0; the maximum over h, z is the arbitrary Z, H in range
as in the parent; the QUESTION on m depending on chi stays. Class MEDIUM. -/
theorem leaf_wu_hb_S_long_variable :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∀ lam : ℝ, 0 ≤ lam →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ r0 : ℝ, 0 < r0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ r : ℝ, r0 ≤ r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∀ jl : ℕ, 2 ^ jl ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∀ j ∈ Icc 1 4, ∀ i : Fin (2 * j) → ℕ,
        (∃ k : Fin (2 * j + 1), x ^ θ / log x ^ (6 * A + lam + 68) ≤ wuBoxN j jl i k) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
                  (fun l => if l.Coprime (M f χ) ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ then g l else 0)
                  χ (Z f χ) (H f χ) (wuBoxN j jl i)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 14) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 pages 121 to 125, relation 3.11 in the case 3.12, every variable of the box
below T = x^theta / log^(6A + lam + 68) x: Perron, the line moved to Re s = 1/2, then 3.13 by
Cauchy-Schwarz with Lemmas 2.6 and 2.8 and 3.14 by Lemma 2.7. The constant lam of Lemma 2.8 is
existential. Stated for every B at least B0 and r at least r0. The QUESTION on m depending on
chi stays. Class HARD. -/
theorem leaf_wu_hb_S_short_variables :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∃ lam : ℝ, 0 ≤ lam ∧
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ r0 : ℝ, 0 < r0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ r : ℝ, r0 ≤ r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∀ jl : ℕ, 2 ^ jl ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∀ j ∈ Icc 1 4, ∀ i : Fin (2 * j) → ℕ,
        (∀ k : Fin (2 * j + 1), wuBoxN j jl i k < x ^ θ / log x ^ (6 * A + lam + 68)) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
                  (fun l => if l.Coprime (M f χ) ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ then g l else 0)
                  χ (Z f χ) (H f χ) (wuBoxN j jl i)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 14) := by
  sorry

open Classical in
/-- Wu 1993 page 121, relation 3.11 for every dyadic box, from the two LEAFs: the box has some
N_k at least T or all N_k below T; take B the larger of the two thresholds B0 and r the larger of
the two r0. Exact: the sum over f, chi of |S_j| at most K Q' y log^(-A-14) x. -/
theorem wu_hb_S_bound_of_cases :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∀ jl : ℕ, 2 ^ jl ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∀ j ∈ Icc 1 4, ∀ i : Fin (2 * j) → ℕ,
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
                  (fun l => if l.Coprime (M f χ) ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ then g l else 0)
                  χ (Z f χ) (H f χ) (wuBoxN j jl i)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 14) := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨lam, hlam, B1, hB1, r1, hr1, H1⟩ :=
    leaf_wu_hb_S_short_variables θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨B2, hB2, r2, hr2, H2⟩ :=
    leaf_wu_hb_S_long_variable θ ε A hε hε1 hθ hθc hθ1 hA lam hlam
  have hBm : B1 ≤ max B1 B2 := le_max_left _ _
  have hBm2 : B2 ≤ max B1 B2 := le_max_right _ _
  have hrm : r1 ≤ max r1 r2 := le_max_left _ _
  have hrm2 : r2 ≤ max r1 r2 := le_max_right _ _
  obtain ⟨K1, hK1, x1, G1⟩ := H1 (max B1 B2) hBm (max r1 r2) hrm
  obtain ⟨K2, hK2, x2, G2⟩ := H2 (max B1 B2) hBm2 (max r1 r2) hrm2
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1,
    max K1 K2, lt_max_of_lt_left hK1, max (max x1 x2) 3, ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQ1 hQ2 jl hjl j hj i
  have hxa : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxb : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ0 : 0 < Q' := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog _) hQ1
  have hfac : 0 ≤ Q' * x ^ θ / Real.log x ^ (A + 14) :=
    div_nonneg (mul_nonneg hQ0.le (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hlog.le _)
  have hK : ∀ K : ℝ, K * Q' * x ^ θ / Real.log x ^ (A + 14) =
      K * (Q' * x ^ θ / Real.log x ^ (A + 14)) := fun K => by ring
  by_cases hk : ∃ k : Fin (2 * j + 1), x ^ θ / Real.log x ^ (6 * A + lam + 68) ≤ wuBoxN j jl i k
  · refine (G2 x hxb g hg M H Z hMHZ Q' hQ1 hQ2 jl hjl j hj i hk).trans ?_
    rw [hK, hK]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
  · push_neg at hk
    refine (G1 x hxa g hg M H Z hMHZ Q' hQ1 hQ2 jl hjl j hj i hk).trans ?_
    rw [hK, hK]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfac

#print axioms wu_hb_S_bound_of_cases

end LeanLab.Cai2002

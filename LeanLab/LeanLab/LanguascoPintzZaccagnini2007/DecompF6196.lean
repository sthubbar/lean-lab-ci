import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129

/-!
SPLIT of `leaf_jutila_mellin211_1129`, Jutila 1977 page 50 display 2.11: the full Mellin series
`∑'_{n ≥ 1} a(n) χ(n) e^(-n/X) n^(-ρ) C(n, χ)` converges absolutely and is `≪_ε 1` at the page 52
parameters with `D = Q^2 T`. The printed route uses Mellin's transformation to an integral over
`Re s = 0` bounded by display 2.1; the termwise exponential decay gives summability.

Leaves:
* `LEAF_mellin_summable1129` — absolute convergence of the series from the factor `e^(-n/X)`.
* `LEAF_mellin_norm_bound1129` — the uniform `≪_ε 1` bound on the summed series, the content
  of the Mellin transformation argument of display 2.11 together with display 2.1.

Assembly: `leaf_jutila_mellin211_1129_F6196` chains the two leaves into the target statement.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF. Summability of the Mellin series of display 2.11 at the page 52 parameters.
The factor `e^(-n/X)` decays exponentially, so the series converges absolutely for any
`D ≥ 1` and any zero `ρ` with `Re ρ ≥ 0`. This is the "converges absolutely because of the
factor `e^(-n/X)`" step of the printed note. -/
theorem LEAF_mellin_summable1129 (ε D : ℝ) (hε : 0 < ε) (hD : 1 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hre : 0 ≤ z.2.2.re) :
    Summable (fun n : ℕ => jutF1129 ε D z n) := by
  sorry

/-- LEAF. The uniform `≪_ε 1` bound for the full Mellin series of display 2.11 at the page 52
parameters with `D = Q^2 T`. This is the content of Mellin's transformation applied to
display 2.2 of Lemma-1, together with the bound `∑' r⁻¹ M(it, χ, ψ_r) ≪ R z₂` from display 2.1
and condition 2.8: the integral over `Re s = 0` is `≪_ε 1`. The vanishing `L(ρ, χ) = 0` removes
the residue at `w = 0`. -/
theorem LEAF_mellin_norm_bound1129 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∃ K D₀ : ℝ, 0 ≤ K ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ, 0 ≤ z.2.2.re →
        ‖∑' n : ℕ, jutF1129 ε D z n‖ ≤ K := by
  sorry

/-- Assembly of `leaf_jutila_mellin211_1129` from the two leaves above. The statement is
byte-identical to the target `leaf_jutila_mellin211_1129` in `SPLIT_jutila_detect1129.lean`. -/
theorem leaf_jutila_mellin211_1129_F6196 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ K D₀ : ℝ, 0 ≤ K ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T → ∀ z ∈ jutilaRect481 α T Q, z.1 ≠ 1 →
        Summable (fun n : ℕ => jutF1129 ε (Q ^ 2 * T) z n) ∧
          ‖∑' n : ℕ, jutF1129 ε (Q ^ 2 * T) z n‖ ≤ K := by
  intro ε hε hε1
  obtain ⟨K, D₀, hK, hbound⟩ := LEAF_mellin_norm_bound1129 ε hε hε1
  refine ⟨K, D₀, hK, ?_⟩
  intro α T Q hα hα1 hT hD0 z hz hz1
  have hD : 1 ≤ Q ^ 2 * T := by
    have hQ1 : 1 ≤ Q := by
      have := hz.1
      have hQ := jutilaRect481_one_le1129 hz
      linarith
    nlinarith
  have hre : 0 ≤ z.2.2.re := by
    have hα' : 1 - ε ≤ z.2.2.re := le_trans hα hz.2.2.2.2.1
    have hpos : 0 < 1 - ε := by linarith
    linarith
  have hsum := LEAF_mellin_summable1129 ε (Q ^ 2 * T) hε hD z hre
  have hnorm := hbound (Q ^ 2 * T) hD0 z hre
  exact ⟨hsum, hnorm⟩

end

end LeanLab.LPZ2007

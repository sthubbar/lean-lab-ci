import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129

/-!
Shared vectors and positive weights for the Jutila display 3.7 proof.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 page 53, display 3.7, the vector `C(n, χ_j) χ_j(n) n^(-s_j)` at the shifted point
`s_j = ρ_j - α` of page 52. -/
def jutV1129 (ε D α : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  ((jutC1129 (jutR1129 ε D) z.1 n : ℝ) : ℂ) * z.2.1 (n : ZMod z.1) *
    (n : ℂ) ^ (-(z.2.2 - (α : ℂ)))

/-- Jutila 1977 page 52, display 3.3, without the factor `C(n, χ)²` that display 3.7 of page 53
moves into the bilinear form: `b_n = n⁻¹ (e^(-n/N) - e^(-n/M))`. -/
def jutB1129 (M N : ℝ) (n : ℕ) : ℝ := (Real.exp (-(n / N)) - Real.exp (-(n / M))) / n

/-- Positivity of the weights `b_n` of display 3.3 for `0 < M < N` and `n ≥ 1`. -/
theorem jutB_pos1129 (M N : ℝ) (hM : 0 < M) (hMN : M < N) (n : ℕ) (hn : 1 ≤ n) :
    0 < jutB1129 M N n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold jutB1129
  apply div_pos _ hn0
  rw [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hn0 hM hMN

end

end LeanLab.LPZ2007

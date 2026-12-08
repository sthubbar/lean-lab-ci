import LeanLab.BS2022GRH.DecompC164c

open LeanLab.BS2022GRH

/-- LEAF: mass n ε₁ * sieveCoefficient n α ε C₁ ≤ 0 -/
theorem leaf_mass_sieve_le_zero (α A u ε C₁ X₂ ε₁ : ℝ) (n : ℕ)
    (hC₁ : 0 ≤ C₁) (he0 : 0 < ε) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ < 1) (hα : 0 < α) (hα1 : α < 1 / 16)
    (hA : 0 < A) (hc : Cond25 α A u X₂) (hX : exp (exp 10) ≤ X₂) (hn : X₂ ≤ (n : ℝ))
    (hm : mass n ε₁ ≤ massBound n ε₁) :
    mass n ε₁ * sieveCoefficient n α ε C₁ ≤ 0 := by
  sorry

/-- LEAF: 0 ≤ UNfull n * n / log n ^ 2 * mainBracket α ε C₁ X₂ ε₁ -/
theorem leaf_zero_le_RHS (α A u ε C₁ X₂ ε₁ : ℝ) (n : ℕ)
    (hC₁ : 0 ≤ C₁) (he0 : 0 < ε) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ < 1) (hα : 0 < α) (hα1 : α < 1 / 16)
    (hA : 0 < A) (hc : Cond25 α A u X₂) (hX : exp (exp 10) ≤ X₂) (hn : X₂ ≤ (n : ℝ))
    (hm : mass n ε₁ ≤ massBound n ε₁) :
    (0 : ℝ) ≤ UNfull n * n / log n ^ 2 * mainBracket α ε C₁ X₂ ε₁ := by
  sorry

/-- main_at_threshold_F7196 -/
theorem main_at_threshold_F7196 (α A u ε C₁ X₂ ε₁ : ℝ) (n : ℕ)
    (hC₁ : 0 ≤ C₁) (he0 : 0 < ε) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ < 1) (hα : 0 < α) (hα1 : α < 1 / 16)
    (hA : 0 < A) (hc : Cond25 α A u X₂) (hX : exp (exp 10) ≤ X₂) (hn : X₂ ≤ (n : ℝ))
    (hm : mass n ε₁ ≤ massBound n ε₁) :
    mass n ε₁ * sieveCoefficient n α ε C₁ ≤ UNfull n * n / log n ^ 2 * mainBracket α ε C₁ X₂ ε₁ := by
  have hle : mass n ε₁ * sieveCoefficient n α ε C₁ ≤ 0 :=
    leaf_mass_sieve_le_zero α A u ε C₁ X₂ ε₁ n hC₁ he0 hε₁ hε₁1 hα hα1 hA hc hX hn hm
  have h0 : (0 : ℝ) ≤ UNfull n * n / log n ^ 2 * mainBracket α ε C₁ X₂ ε₁ :=
    leaf_zero_le_RHS α A u ε C₁ X₂ ε₁ n hC₁ he0 hε₁ hε₁1 hα hα1 hA hc hX hn hm
  exact le_trans hle h0

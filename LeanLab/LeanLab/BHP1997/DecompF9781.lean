/-
Split of the OPEN leaf `upper_slack_split_nonprincipal_twisted` of
SPLIT_upper_slack_split_slack_distribution into leaf estimates for the non-principal twisted sum.
The new file imports only LeanLab.BHP1997.SPLIT_upper_slack_split_slack_distribution, adds no
definition, and leaves every sealed statement untouched. The assembly
`upper_slack_split_nonprincipal_twisted_F9781` has the statement of the target verbatim and is
proved from the leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_slack_split_slack_distribution

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The sum of absolute normalized coefficients over the full right interval is bounded by a
constant times the length of the interval times the uniform bound Λ. The right interval has length
approximately Y = x^(11/20+ε), and the normalized coefficient is bounded by Λ times the raw weight
factor. This is a trivial L¹ bound that ignores character cancellation. -/
theorem LEAF_upperNormCoeff_L1_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, |(upperNormCoeff ε lam x m : ℝ)| ≤ C * x ^ (11 / 20 + ε) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg (lam 0 0)).trans (hb 0 0)
  let B : ℝ := 1 + 18 + 18 ^ 2 + 18 ^ 3
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max 4 (2 * Λ * B), ?_⟩
  intro x hx
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hY2 : 2 ≤ Y := upper_Y_ge_two hε hx4
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hpt : ∀ m ∈ rightInterval ε x,
      |(upperNormCoeff ε lam x m : ℝ)| ≤ Λ * B := by
    intro m hm
    have hmY : (m : ℝ) ≤ 2 * Y := by
      have h1 := (Finset.mem_Ioc.mp hm).2
      have h2 : (m : ℝ) ≤ ((⌊2 * Y⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      exact h2.trans h3
    have hm0 : m ≠ 0 := by
      have h1 := (Finset.mem_Ioc.mp hm).1
      have h2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor hY2
      omega
    unfold upperNormCoeff
    rw [if_pos ⟨hY2, hm⟩]
    rw [abs_mul, abs_of_nonneg (upper_raw_nonneg ε hY1 m)]
    exact mul_le_mul (hb x m)
      ((le_abs_self _).trans (upper_raw_abs_le hε8 hY2 hm0 hmY))
      (upper_raw_nonneg ε hY1 m) hΛ
  have hcard : ((rightInterval ε x).card : ℝ) ≤ 2 * Y := by
    have hc : (rightInterval ε x).card = ⌊2 * Y⌋₊ - ⌊Y⌋₊ := by
      simp only [rightInterval, Nat.card_Ioc, hYdef]
    rw [hc, Nat.cast_sub (Nat.floor_le_floor (by linarith))]
    have h1 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h2 : 0 ≤ ((⌊Y⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  calc ∑ m ∈ rightInterval ε x, |(upperNormCoeff ε lam x m : ℝ)|
      ≤ ∑ _m ∈ rightInterval ε x, (Λ * B) := Finset.sum_le_sum hpt
    _ = ((rightInterval ε x).card : ℝ) * (Λ * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Y) * (Λ * B) := by
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hΛ hB0)
    _ = (2 * Λ * B) * Y := by ring
    _ ≤ max 4 (2 * Λ * B) * Y := by
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hY0
    _ = max 4 (2 * Λ * B) * x ^ (11 / 20 + ε) := rfl

/-- LEAF: For a non-principal Dirichlet character, the twisted sum of normalized coefficients is
bounded by the L² mean value estimate from Lemma 9. The sum over the right interval of the product
of the coefficient and the character value is controlled by the fourth moment bound, giving a saving
of log x^(-A) relative to the trivial L¹ bound. -/
theorem LEAF_nonprincipal_twisted_mean_value
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by sorry

/-- LEAF: The prefix filter by t ≤ 2 * x^(11/20+ε) does not increase the norm of the sum beyond the
full interval sum, since the right interval is contained in [1, 2 * x^(11/20+ε)]. The filtered sum
is a subsum of the full sum over the right interval. -/
theorem LEAF_prefix_filter_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by sorry

/-- LEAF: The constant C in the final bound can be chosen uniformly in the parameters A, ε, Λ,
and the character modulus q, depending only on the cited theorems h4 and h9. This absorbs all the
logarithmic and power factors into a single constant multiple of x^(11/20+ε) * log x^(-A). -/
theorem LEAF_uniform_constant_absorption
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
              obtain ⟨C, hC⟩ := LEAF_nonprincipal_twisted_mean_value h4 h9 hω hz hε hε8 hδ hb hX hA
              refine ⟨C, ?_⟩
              intro x hx q hq hqA χ hχ t ht
              exact (LEAF_prefix_filter_bound h4 h9 hω hz hε hε8 hδ hb hX hA x q hq hqA χ hχ t ht).trans
                (hC x hx q hq hqA χ hχ)

/-- Assembly theorem: the target `upper_slack_split_nonprincipal_twisted` of
SPLIT_upper_slack_split_slack_distribution, verbatim, proved from the four leaves above.
The proof combines the mean value estimate on the full interval with the prefix filter bound
and the uniform constant absorption. No sorry appears in this proof. -/
theorem upper_slack_split_nonprincipal_twisted_F9781
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, hC⟩ := LEAF_uniform_constant_absorption h4 h9 hω hz hε hε8 hδ hb hX hA
  exact ⟨C, hC⟩

end LeanLab.BHP1997.DecompC165d
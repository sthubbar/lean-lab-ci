/-
Split of the OPEN theorem `upper_slack_split_nonprincipal_twisted` in
SPLIT_upper_slack_split_slack_distribution. The prefix is divided at
`x ^ (11 / 20 + ε)`. Below that point the right interval has no element, so the twisted sum is
empty. Above that point the prefix is the entire right interval, which is the remaining analytic
estimate. The new file imports the target module, adds no definition, and leaves every existing
statement untouched. The assembly has the target statement verbatim and has no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_slack_split_slack_distribution

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the empty-prefix step for a non-principal character. When the cut is at most
`x ^ (11 / 20 + ε)`, every element of the right interval is larger than the cut. The filtered sum
is therefore empty and its norm is exactly zero. This is an identity for a nonempty finite prefix
shape and is strictly easier than the target estimate. -/
theorem upper_slack_split_nonprincipal_twisted_empty_prefix_F6090
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) {q : ℕ} (hq : 1 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {x : ℝ} {t : ℝ} (ht : t ≤ x ^ (11 / 20 + ε)) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ = 0 := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hm
    rw [rightInterval] at hm
    obtain ⟨h1, -⟩ := Finset.mem_Ioc.mp hm
    have h1' : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      have h2 : (⌊x ^ (11 / 20 + ε)⌋₊ + 1 : ℕ) ≤ m := Nat.succ_le_of_lt h1
      exact_mod_cast h2
    have hlt : x ^ (11 / 20 + ε) < ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    intro hmt
    linarith
  rw [hempty]
  simp only [Finset.sum_empty, norm_zero]

/-- LEAF: the nonempty-prefix estimate for a non-principal character. Above
`x ^ (11 / 20 + ε)` the filtered prefix is the whole right interval. The requested estimate is the
reciprocal-log power saving for the twisted coefficient sum on that interval. This leaf isolates
the remaining analytic step and omits the empty-prefix range, so it is strictly easier than the
target. The bounded rescaling and its eventual lower bound are the same assumptions as in the
target. -/
theorem upper_slack_split_nonprincipal_twisted_nonempty_prefix_F6090
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        x ^ (11 / 20 + ε) < t → t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The target `upper_slack_split_nonprincipal_twisted`, with the statement copied verbatim.
The filtered prefix is empty below `x ^ (11 / 20 + ε)` and is handled by the first leaf. Above
that point the second leaf gives the estimate. The constant is enlarged to at least four so the
power factor and the logarithmic factor are nonnegative, and the two leaf estimates combine by
monotonicity in the constant. -/
theorem upper_slack_split_nonprincipal_twisted_F6090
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
  obtain ⟨C₀, hC₀⟩ :=
    upper_slack_split_nonprincipal_twisted_nonempty_prefix_F6090
      h4 h9 hω hz hε hε8 hδ hb hX hA
  refine ⟨max C₀ 4, ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  have hC₀x : C₀ ≤ x := le_trans (le_max_left _ _) hx
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx4
  have hR0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg hY0 (Real.rpow_nonneg hL0 _)
  have hmono : C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max C₀ 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY0) (Real.rpow_nonneg hL0 _)
  by_cases hts : t ≤ x ^ (11 / 20 + ε)
  · have hz := upper_slack_split_nonprincipal_twisted_empty_prefix_F6090
        h4 h9 hω hz hε hε8 hδ hb hX hA hq hχ ht
    rw [hz]
    exact le_trans (mul_nonneg (mul_nonneg (le_max_right _ _) hY0) (Real.rpow_nonneg hL0 _)) hmono
  · have h1 := hC₀ x hC₀x q hq hqx χ hχ t (lt_of_not_ge hts) ht
    exact le_trans h1 hmono

end LeanLab.BHP1997.DecompC165d

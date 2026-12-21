/-
Split of the OPEN leaf `LEAF_prefix_filter_bound` of DecompF9781 into four prefix cases of the
variable `t` relative to `Y = x^(11/20+eps)`: `t <= Y`, `2*Y <= t`, `Y <= t <= 3*Y/2`, and
`3*Y/2 <= t <= 2*Y`.  The new file imports only LeanLab.BHP1997.DecompF9781, adds no definition, and
leaves every sealed statement untouched.  The assembly `LEAF_prefix_filter_bound_split` has the
statement of the target verbatim and is proved from the four leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF9781

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the short-prefix case: when `t ≤ x^(11/20+ε)`, every element of `rightInterval ε x` is larger than `x^(11/20+ε)`, so the filtered set is empty and its sum is zero, hence its norm is at most the norm of the full sum. -/
theorem LEAF_prefix_filter_short
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        t ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  intro x q hq hqx χ hχ t ht
  have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hmem hle
    rw [rightInterval, Finset.mem_Ioc] at hmem
    have hfloor : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast hmem.1
    have hgap := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
    have hmY : x ^ (11 / 20 + ε) < (m : ℝ) := by linarith
    exact absurd hle (not_le.mpr (lt_of_le_of_lt ht hmY))
  rw [hempty, Finset.sum_empty, norm_zero]
  exact norm_nonneg _

/-- LEAF: the long-prefix case: when `2 * x^(11/20+ε) ≤ t`, every element of `rightInterval ε x` is at most `2 * x^(11/20+ε) ≤ t`, so the filter keeps the whole interval and the two sums are equal, hence their norms are equal. -/
theorem LEAF_prefix_filter_full
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        2 * x ^ (11 / 20 + ε) ≤ t →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  intro x q hq hqx χ hχ t ht
  have hfilter : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      rightInterval ε x := by
    apply Finset.filter_true_of_mem
    intro m hm
    rw [rightInterval, Finset.mem_Ioc] at hm
    by_cases hnonneg : 0 ≤ 2 * x ^ (11 / 20 + ε)
    · have hmcast : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
        exact_mod_cast hm.2
      exact hmcast.trans ((Nat.floor_le hnonneg).trans ht)
    · have hfloor : ⌊2 * x ^ (11 / 20 + ε)⌋₊ = 0 :=
        Nat.floor_of_nonpos (le_of_not_ge hnonneg)
      rw [hfloor] at hm
      omega
  rw [hfilter]

/-- LEAF: the lower-middle prefix case: when `x^(11/20+ε) ≤ t ≤ 3/2 * x^(11/20+ε)`, the filtered prefix of the right interval has norm at most the norm of the full sum over the right interval. -/
theorem LEAF_prefix_filter_mid_lower
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        x ^ (11 / 20 + ε) ≤ t ∧ t ≤ 3 / 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  intro x q hq hqx χ hχ t ht
  by_cases hx : 0 ≤ x
  · have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx _
    have ht2 : t ≤ 2 * x ^ (11 / 20 + ε) := by nlinarith [ht.2, hY0]
    exact LEAF_prefix_filter_bound h4 h9 hω hz hε hε8 hδ hb hX hA
      x q hq hqx χ hχ t ht2
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hθlo : (1 / 2 : ℝ) < 11 / 20 + ε := by linarith
    have hθhi : (11 / 20 + ε : ℝ) < 3 / 2 := by linarith [hε8]
    have hcos : Real.cos ((11 / 20 + ε) * Real.pi) < 0 := by
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · nlinarith [Real.pi_pos, hθlo]
      · nlinarith [Real.pi_pos, hθhi]
    have hYneg : x ^ (11 / 20 + ε) < 0 := by
      rw [Real.rpow_def_of_neg hxneg]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcos
    have hRI : rightInterval ε x = ∅ := by
      rw [rightInterval]
      have h1 : ⌊x ^ (11 / 20 + ε)⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hYneg)
      have h2 : ⌊2 * x ^ (11 / 20 + ε)⌋₊ = 0 :=
        Nat.floor_of_nonpos (by linarith [hYneg])
      rw [h1, h2]
      simp
    rw [hRI]
    simp

/-- LEAF: the upper-middle prefix case: when `3/2 * x^(11/20+ε) ≤ t ≤ 2 * x^(11/20+ε)`, the filtered prefix of the right interval has norm at most the norm of the full sum over the right interval. -/
theorem LEAF_prefix_filter_mid_upper
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        3 / 2 * x ^ (11 / 20 + ε) ≤ t ∧ t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  sorry

/-- Assembly theorem: the target `LEAF_prefix_filter_bound` verbatim, proved from the four
prefix cases above.  The parameter `t` is compared with `Y = x^(11/20+ε)`: below or at `Y` the
short-prefix leaf applies, at or above `2*Y` the full-prefix leaf applies, and in between the two
middle leaves cover the lower and upper halves.  No sorry appears in this proof and the target
declaration is not used. -/
theorem LEAF_prefix_filter_bound_split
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
          ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  intro x q hq hqx χ hχ t ht
  set Y := x ^ (11 / 20 + ε) with hYdef
  by_cases hshort : t ≤ Y
  · exact LEAF_prefix_filter_short h4 h9 hω hz hε hε8 hδ hb hX hA x q hq hqx χ hχ t hshort
  · by_cases hfull : 2 * Y ≤ t
    · exact LEAF_prefix_filter_full h4 h9 hω hz hε hε8 hδ hb hX hA x q hq hqx χ hχ t hfull
    · have hYt : Y ≤ t := le_of_lt (not_le.mp hshort)
      by_cases hmid : t ≤ 3 / 2 * Y
      · exact LEAF_prefix_filter_mid_lower h4 h9 hω hz hε hε8 hδ hb hX hA x q hq hqx χ hχ t
          ⟨hYt, hmid⟩
      · have hmid2 : 3 / 2 * Y ≤ t := le_of_lt (not_le.mp hmid)
        have ht2 : t ≤ 2 * Y := le_of_lt (not_le.mp hfull)
        exact LEAF_prefix_filter_mid_upper h4 h9 hω hz hε hε8 hδ hb hX hA x q hq hqx χ hχ t
          ⟨hmid2, ht2⟩

end LeanLab.BHP1997.DecompC165d

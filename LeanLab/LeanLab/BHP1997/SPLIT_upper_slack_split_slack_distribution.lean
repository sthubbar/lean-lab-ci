/-
Split of the OPEN leaf `upper_slack_split_slack_distribution` of
SPLIT_upper_slack_split_rescaled_short_distribution into three leaves: the short character sum for a
non-principal character, where the density term vanishes and only the twisted coefficient sum is
asked for; the principal character with a short prefix, where the range of summation is empty and the
sum is zero; and the principal character with a long prefix, which carries the arithmetic content.
The new file imports only LeanLab.BHP1997.SPLIT_upper_slack_split_rescaled_short_distribution, adds no
definition, and leaves every sealed statement untouched. The assembly
`upper_slack_split_slack_distribution_split` has the statement of the target verbatim and is proved
from the three leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_slack_split_rescaled_short_distribution

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the non-principal half of the short distribution condition. For a character that is not
the principal one the density carries the factor zero, so the condition reduces to a uniform bound
for the twisted coefficient sum over a prefix of the right interval, with nothing subtracted. Only
the character sums are asked for, never the principal case, which makes this strictly weaker than
the target. It is not vacuous: at `lam = 1`, `Λ = 1` the hypotheses hold, and the summand is the
normalized weight times a character value. -/
theorem upper_slack_split_nonprincipal_twisted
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
  sorry

/-- LEAF: the boundary case of the principal character. At `χ = 1` the summand is the normalized
weight minus the density, and on a prefix `t ≤ x ^ (11/20+eps)` that prefix meets no element of the
right interval at all, since every `m` there exceeds the left end, which is the floor of
`x ^ (11/20+eps)`. The sum is therefore empty, the norm is zero, and any nonnegative constant
serves. This is the trivial short-prefix half of the principal case, strictly weaker than the
target, and its hypotheses are the target's own. -/
theorem upper_slack_split_principal_short_prefix
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ = 1 → ∀ t : ℝ, t ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ *
              ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
                upperDeletedIntegral ω ε + δ : ℝ)) /
              Real.log (x ^ (11 / 20 + ε)))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine ⟨4, ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  -- Every element of the right interval exceeds `x^(11/20+eps)`, hence the prefix is empty.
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
  exact mul_nonneg (mul_nonneg (by norm_num) hY0) (Real.rpow_nonneg (Real.log_nonneg hx1) _)

/-- LEAF: the long-prefix half of the principal character, where the density is actually met. On
`x ^ (11/20+eps) ≤ t ≤ 2 * x ^ (11/20+eps)` the prefix is the whole right interval and the main term
of the coefficient is cancelled against the density, the slack `delta` paying for the edges, so the
short character sum is small at the reciprocal-log density. The non-principal characters are removed
and the prefix is restricted to the upper half, so this is strictly weaker than the target. -/
theorem upper_slack_split_principal_long_prefix
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ = 1 → ∀ t : ℝ,
        x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ *
              ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
                upperDeletedIntegral ω ε + δ : ℝ)) /
              Real.log (x ^ (11 / 20 + ε)))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The target `upper_slack_split_slack_distribution` of
SPLIT_upper_slack_split_rescaled_short_distribution, verbatim, assembled from the three leaves. Fix
the exponent `A` and take the three constants, then the largest of them and four, so that `x >= 4`
and both `x ^ (11/20+eps)` and `Real.log x ^ (-A)` are nonnegative and every leaf constant is below
the assembled one. A character is either the principal one or not; when it is not, the density term
carries the factor zero and the non-principal leaf gives the bound; when it is, split the prefix at
`x ^ (11/20+eps)`, the short side being empty by the second leaf and the long side the third. No
other input is used and the target declaration is not used. -/
theorem upper_slack_split_slack_distribution_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) :
    Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  intro A hA
  obtain ⟨Cn, hn⟩ :=
    upper_slack_split_nonprincipal_twisted h4 h9 hω hz hε hε8 hδ hb hX hA
  obtain ⟨Cs, hs⟩ :=
    upper_slack_split_principal_short_prefix h4 h9 hω hz hε hε8 hδ hb hX hA
  obtain ⟨Cl, hl⟩ :=
    upper_slack_split_principal_long_prefix h4 h9 hω hz hε hε8 hδ hb hX hA
  refine ⟨max (max (max Cn Cs) Cl) 4, ?_⟩
  intro x hx q hq hqx χ t ht
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  have hxn : Cn ≤ x :=
    le_trans (le_trans (le_trans (le_max_left Cn Cs) (le_max_left _ Cl)) (le_max_left _ 4)) hx
  have hxs : Cs ≤ x :=
    le_trans (le_trans (le_trans (le_max_right Cn Cs) (le_max_left _ Cl)) (le_max_left _ 4)) hx
  have hxl : Cl ≤ x :=
    le_trans (le_trans (le_max_right (max Cn Cs) Cl) (le_max_left _ 4)) hx
  have hXnn : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hLnn : (0 : ℝ) ≤ Real.log x ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hCnC : Cn ≤ max (max (max Cn Cs) Cl) 4 :=
    le_trans (le_trans (le_max_left Cn Cs) (le_max_left _ Cl)) (le_max_left _ 4)
  have hCsC : Cs ≤ max (max (max Cn Cs) Cl) 4 :=
    le_trans (le_trans (le_max_right Cn Cs) (le_max_left _ Cl)) (le_max_left _ 4)
  have hClC : Cl ≤ max (max (max Cn Cs) Cl) 4 :=
    le_trans (le_max_right (max Cn Cs) Cl) (le_max_left _ 4)
  have hmono : ∀ {c : ℝ}, c ≤ max (max (max Cn Cs) Cl) 4 →
      c * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max (max Cn Cs) Cl) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro c hc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hXnn) hLnn
  by_cases hχ : χ = 1
  · by_cases hts : t ≤ x ^ (11 / 20 + ε)
    · have h1 := hs x hxs q hq hqx χ hχ t hts
      exact le_trans h1 (hmono hCsC)
    · have h1 := hl x hxl q hq hqx χ hχ t (le_of_lt (lt_of_not_ge hts)) ht
      exact le_trans h1 (hmono hClC)
  · have hd : Thm2.delta χ = 0 := by
      simp [Thm2.delta, hχ]
    have h1 : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
        Cn * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hn x hxn q hq hqx χ hχ t ht
    have h2 : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
        max (max (max Cn Cs) Cl) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      le_trans h1 (hmono hCnC)
    simpa only [hd, zero_mul, zero_div, sub_zero] using h2

/-- The kept part of `k_m` is at most `k_m`, term by term. -/
theorem nonprincipal_false_kept_le (ε Y : ℝ) (m : ℕ) : upperKept ε Y m ≤ upperK ε Y m := by
  unfold upperKept upperK
  apply Finset.sum_le_sum; intro p1 _
  apply Finset.sum_le_sum; intro p2 _
  apply Finset.sum_le_sum; intro p3 _
  split_ifs
  · exact le_rfl
  · exact upperRough_nonneg _ _

/-- The raw weight dominates the rough indicator, by the four term identity. -/
theorem nonprincipal_false_rough_le_raw (ε : ℝ) {Y : ℝ} (hY : 1 ≤ Y) (m : ℕ) :
    upperRough m (Y ^ upperC4 ε) ≤ upperRawWeight ε Y m := by
  have h := upper_rough_four_term ε hY m
  have hk := nonprincipal_false_kept_le ε Y m
  unfold upperRawWeight
  linarith

/-- The raw weight is nonnegative. -/
theorem nonprincipal_false_raw_nonneg (ε : ℝ) {Y : ℝ} (hY : 1 ≤ Y) (m : ℕ) :
    0 ≤ upperRawWeight ε Y m :=
  le_trans (upperRough_nonneg _ _) (nonprincipal_false_rough_le_raw ε hY m)

/-- The raw weight is at least one at a prime `p ≥ Y`. -/
theorem nonprincipal_false_raw_prime {ε Y : ℝ} (hε : 0 < ε) (hY : 1 ≤ Y) {p : ℕ}
    (hp : p.Prime) (hpY : Y ≤ (p : ℝ)) : 1 ≤ upperRawWeight ε Y p := by
  have h := nonprincipal_false_rough_le_raw ε hY p
  have hc : Y ^ upperC4 ε ≤ Y := by
    calc Y ^ upperC4 ε ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY (by unfold upperC4; norm_num; linarith)
      _ = Y := Real.rpow_one Y
  have hr : upperRough p (Y ^ upperC4 ε) = 1 := by
    unfold upperRough
    rw [if_pos]
    intro q hq
    rw [Nat.Prime.primeFactors hp, Finset.mem_singleton] at hq
    subst hq
    linarith
  linarith

/-- The values of `χ₄`. -/
theorem nonprincipal_false_chi4_vals (u : ZMod 4) :
    ZMod.χ₄ u = 0 ∨ ZMod.χ₄ u = 1 ∨ ZMod.χ₄ u = -1 := by
  fin_cases u <;> decide

/-- `χ₄` squares to one at odd naturals. -/
theorem nonprincipal_false_chi4_odd {m : ℕ} (hm : m % 2 = 1) :
    ZMod.χ₄ (m : ZMod 4) ^ 2 = 1 := by
  rw [← ZMod.natCast_mod m 4]
  have h : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases h with h | h <;> rw [h] <;> decide

/-- The primes in the right interval weigh at least `0.4 Y`, from Chebyshev's bounds. -/
theorem nonprincipal_false_theta_gap
    (hθ : ∀ x : ℝ, 10 ^ 8 ≤ x → 0.9 * x ≤ Chebyshev.theta x) {Y : ℝ} (hY : 10 ^ 8 ≤ Y) :
    4 / 10 * Y ≤ ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, Real.log p := by
  have hY0 : 0 ≤ Y := by linarith
  have h1 := hθ (2 * Y) (by linarith)
  have h2 := Chebyshev.theta_le_log4_mul_x hY0
  have hl4 : Real.log 4 < 13863 / 10000 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have hmono : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit : Chebyshev.theta (2 * Y) = Chebyshev.theta Y +
      ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, Real.log p := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      ← Finset.Icc_union_Ioc_eq_Icc (Nat.zero_le _) hmono, Finset.filter_union,
      Finset.sum_union]
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha hb
    omega
  nlinarith

set_option maxHeartbeats 2000000 in
/-- FALSE, as written in Lean: the LEAF `upper_slack_split_nonprincipal_twisted` fails under its
own hypotheses. Its conclusion is asked for every admissible rescaling `lam`; take `lam = 2` and
`lam = 2 + χ₄(m)`, both between one and three, at `A = 2`, modulus four, the character `χ₄` and the
full prefix `t = 2 x ^ (11/20+ε)`. The difference of the two twisted sums is the raw weight summed
over the odd `m` of the right interval, which is at least the number of primes there, of order
`Y / log Y` by Chebyshev's bounds, not `O (Y / log x ^ 2)`. The cited inputs play no role. The
Chebyshev lower bound `hθ` is proved in the lab as `AlmostPrimes.Decomp1528c.theta_ge_09_large`. -/
theorem upper_slack_split_nonprincipal_twisted_false
    (hθ : ∀ x : ℝ, 10 ^ 8 ≤ x → 0.9 * x ≤ Chebyshev.theta x)
    (_h4 : Thm4.Theorem4Paper) (_h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (_hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (_hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (∀ (lam : ℝ → ℕ → ℝ) (Λ : ℝ), (∀ x m, |lam x m| ≤ Λ) →
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) →
      ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro H
  set c : ℕ → ℤ := fun m => ZMod.χ₄ (m : ZMod 4) with hcdef
  have hcv : ∀ m, c m = 0 ∨ c m = 1 ∨ c m = -1 := fun m => nonprincipal_false_chi4_vals _
  set lam1 : ℝ → ℕ → ℝ := fun _ _ => 2 with hlam1
  set lam2 : ℝ → ℕ → ℝ := fun _ m => 2 + (c m : ℝ) with hlam2
  have hb1 : ∀ x m, |lam1 x m| ≤ 3 := by intro x m; rw [hlam1]; norm_num
  have hb2 : ∀ x m, |lam2 x m| ≤ 3 := by
    intro x m; rw [hlam2]
    rcases hcv m with h | h | h <;> simp only [h] <;> norm_num
  have hX1 : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam1 x m :=
    ⟨0, fun _ _ _ _ => by rw [hlam1]; norm_num⟩
  have hX2 : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam2 x m := by
    refine ⟨0, fun _ _ m _ => ?_⟩
    rw [hlam2]
    rcases hcv m with h | h | h <;> simp only [h] <;> norm_num
  obtain ⟨C1, h1⟩ := H lam1 3 hb1 hX1 2 two_pos
  obtain ⟨C2, h2⟩ := H lam2 3 hb2 hX2 2 two_pos
  set C : ℝ := max C1 C2 with hC
  set x : ℝ := max (max C (10 ^ 16)) (Real.exp (20 * (|C| + 1))) with hx
  have hxC : C ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx16 : (10 : ℝ) ^ 16 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hxe : Real.exp (20 * (|C| + 1)) ≤ x := le_max_right _ _
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 20 * (|C| + 1) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hCabs : 0 ≤ |C| := abs_nonneg C
  have hlogpos : 0 < Real.log x := by linarith
  set a : ℝ := 11 / 20 + ε with ha
  have ha1 : a ≤ 1 := by
    rw [ha]; have : (1 : ℝ) / 10 ^ 8 ≤ 1 / 4 := by norm_num
    linarith
  set Y : ℝ := x ^ a with hY
  have hY8 : (10 : ℝ) ^ 8 ≤ Y := by
    have hhalf : x ^ (1 / 2 : ℝ) ≤ Y :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [ha]; linarith)
    have hs : (10 : ℝ) ^ 8 ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)]
      linarith [show ((10 : ℝ) ^ 8) ^ 2 = 10 ^ 16 by norm_num]
    linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYx : Y ≤ x := by
    calc Y ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha1
      _ = x := Real.rpow_one x
  have hlog2Y : Real.log (2 * Y) ≤ 2 * Real.log x := by
    rw [← Real.log_rpow hx0, Real.rpow_two]
    apply Real.log_le_log (by linarith)
    nlinarith
  -- the character χ₄ at modulus four
  set χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) with hχ
  have hχm : ∀ m : ℕ, χ (m : ZMod 4) = ((c m : ℤ) : ℂ) := by
    intro m; rw [hχ, MulChar.ringHomComp_apply]; rfl
  have hχ1 : χ ≠ 1 := by
    intro h
    have hu : IsUnit (3 : ZMod 4) := isUnit_of_mul_eq_one 3 3 (by decide)
    have e1 : χ (3 : ZMod 4) = 1 := by rw [h]; exact MulChar.one_apply hu
    have e2 : χ (3 : ZMod 4) = -1 := by
      rw [hχ, MulChar.ringHomComp_apply]
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      rw [this]; simp
    rw [e1] at e2; norm_num at e2
  have hq : ((4 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]; push_cast; nlinarith
  -- the prefix is the whole interval
  set J := rightInterval ε x with hJ
  set F := J.filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y) with hF
  have hFJ : F = J := by
    rw [hF]
    apply Finset.filter_true_of_mem
    intro m hm
    rw [hJ, rightInterval] at hm
    have h2 := (Finset.mem_Ioc.mp hm).2
    have : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast h2
    exact le_trans this (Nat.floor_le (by rw [← ha, ← hY]; linarith))
  have hY2 : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := by rw [← ha, ← hY]; linarith
  -- the weight
  set W : ℕ → ℝ := fun m => upperRawWeight ε (x ^ (11 / 20 + ε)) m with hW
  have hcoef1 : ∀ m ∈ J, upperNormCoeff ε lam1 x m = 2 * W m := by
    intro m hm; unfold upperNormCoeff; rw [if_pos ⟨hY2, hm⟩]
  have hcoef2 : ∀ m ∈ J, upperNormCoeff ε lam2 x m = (2 + (c m : ℝ)) * W m := by
    intro m hm; unfold upperNormCoeff; rw [if_pos ⟨hY2, hm⟩]
  set S1 := ∑ m ∈ F, ((upperNormCoeff ε lam1 x m : ℂ) * χ (m : ZMod 4)) with hS1
  set S2 := ∑ m ∈ F, ((upperNormCoeff ε lam2 x m : ℂ) * χ (m : ZMod 4)) with hS2
  set R : ℝ := ∑ m ∈ J, ((c m : ℝ) ^ 2 * W m) with hR
  have hdiff : S2 - S1 = (R : ℂ) := by
    rw [hS1, hS2, hFJ, ← Finset.sum_sub_distrib, hR]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    rw [hcoef1 m hm, hcoef2 m hm, hχm]
    push_cast
    ring
  have hC1 : C1 ≤ C := le_max_left _ _
  have hC2 : C2 ≤ C := le_max_right _ _
  have hE : ∀ c' : ℝ, c' ≤ C → c' * Y * Real.log x ^ (-(2 : ℝ)) ≤
      C * Y * Real.log x ^ (-(2 : ℝ)) := by
    intro c' hc'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hY0.le)
      (Real.rpow_nonneg hlogpos.le _)
  have b1 := h1 x (le_trans hC1 hxC) 4 (by norm_num) hq χ hχ1 (2 * Y) le_rfl
  have b2 := h2 x (le_trans hC2 hxC) 4 (by norm_num) hq χ hχ1 (2 * Y) le_rfl
  rw [← hF, ← hS1] at b1
  rw [← hF, ← hS2] at b2
  have hRle : R ≤ 2 * (C * Y * Real.log x ^ (-(2 : ℝ))) := by
    have : ‖(R : ℂ)‖ ≤ ‖S2‖ + ‖S1‖ := by rw [← hdiff]; exact norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    have := le_abs_self R
    linarith [hE _ hC1, hE _ hC2]
  -- primes in J
  set P := J.filter Nat.Prime with hP
  have hJ' : J = Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by rw [hJ, rightInterval]
  have hPcard : (P.card : ℝ) ≤ R := by
    have hsub : P ⊆ J := Finset.filter_subset _ _
    have hnn : ∀ m ∈ J, 0 ≤ (c m : ℝ) ^ 2 * W m := fun m _ =>
      mul_nonneg (sq_nonneg _) (nonprincipal_false_raw_nonneg ε (by linarith) m)
    calc (P.card : ℝ) = ∑ m ∈ P, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ P, ((c m : ℝ) ^ 2 * W m) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [hP, Finset.mem_filter] at hm
          have hmJ := hm.1
          rw [hJ'] at hmJ
          have hlo := (Finset.mem_Ioc.mp hmJ).1
          have hYm : Y ≤ (m : ℝ) := by
            have := Nat.lt_floor_add_one Y
            have : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlo
            linarith
          have hm3 : 3 ≤ m := by
            have : (3 : ℝ) ≤ (m : ℝ) := by linarith
            exact_mod_cast this
          have hodd : m % 2 = 1 := by
            rcases hm.2.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h
              <;> omega
          have hc2 : (c m : ℝ) ^ 2 = 1 := by
            have := nonprincipal_false_chi4_odd hodd
            exact_mod_cast this
          rw [hc2, one_mul]
          exact nonprincipal_false_raw_prime hε (by linarith) hm.2 (by rw [← ha, ← hY]; exact hYm)
      _ ≤ R := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
  have hgap := nonprincipal_false_theta_gap hθ hY8
  rw [← hJ'] at hgap
  have hlogP : ∑ p ∈ P, Real.log p ≤ (P.card : ℝ) * Real.log (2 * Y) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    rw [hP, Finset.mem_filter, hJ'] at hp
    have hp1 : 1 ≤ p := hp.2.one_lt.le
    have hhi := (Finset.mem_Ioc.mp hp.1).2
    have : (p : ℝ) ≤ 2 * Y :=
      le_trans (by exact_mod_cast hhi) (Nat.floor_le (by linarith))
    exact Real.log_le_log (by exact_mod_cast hp1) this
  -- combine
  rw [Real.rpow_neg hlogpos.le, Real.rpow_two] at hRle
  have hl2 : 0 < Real.log x ^ 2 := by positivity
  have hPn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have k1 : 4 / 10 * Y ≤ (P.card : ℝ) * (2 * Real.log x) :=
    le_trans hgap (le_trans hlogP (mul_le_mul_of_nonneg_left hlog2Y hPn))
  have k2 : (P.card : ℝ) * Real.log x ^ 2 ≤ 2 * C * Y := by
    have := le_trans hPcard hRle
    have h' := mul_le_mul_of_nonneg_right this hl2.le
    calc (P.card : ℝ) * Real.log x ^ 2 ≤ 2 * (C * Y * (Real.log x ^ 2)⁻¹) * Real.log x ^ 2 := h'
      _ = 2 * C * Y := by field_simp
  have k3 : 4 / 10 * Y * Real.log x ≤ 4 * C * Y := by nlinarith
  have hCle : C ≤ |C| + 1 := by linarith [le_abs_self C]
  nlinarith

end LeanLab.BHP1997.DecompC165d

/-
The h_m block of g_m with p1 >= Y^eps for one dyadic block P <= p1 < 2P with
P <= Y^c1, Y = x^(11/20+eps). Split of the LEAF statement upD52_leaf_lemma33_block of
Prep1122UpD52BigBlocks.lean into three leaves, each strictly easier, by the vanishing of
the coefficients on an empty block and by the two symmetric Mellin tails
|t| >= exp((log x)^(1/3)).

upD52_leaf_lemma33_block_split has the exact statement of upD52_leaf_lemma33_block and is
PROVED from those leaves: in the empty regime 2 P <= Y^eps the coefficient-vanishing leaf
shows every c x P m is zero, so both integrals vanish and the right side is nonnegative;
otherwise the negative and the positive tail estimates are added.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51
import LeanLab.BHP1997.UpD52PrincipalReflection

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: empty block, the coefficient identity. If 2 * (P : ℝ) <= (x ^ (11/20+eps)) ^ eps,
then no prime factor p of k / n satisfies both (x ^ (11/20+eps)) ^ eps <= (p : ℝ) and
p < 2 * P, so the inner prime-factor filter is empty for every n and every m, and hence
every c x P m = 0. One identity, the trivial regime of the block bound: rewrite with hc,
then Finset.filter_eq_empty_iff closes the filter, and the empty sum is zero. -/
theorem upD52_leaf_lemma33_block_empty_vanish {ε : ℝ}
    (a : ℝ → ℕ → ℝ) (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    {x : ℝ} {P : ℕ} (hPempty : 2 * (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ ε) :
    ∀ m : ℕ, c x P m = 0 := by
  intro m
  rw [hc x P m]
  refine Finset.sum_eq_zero (fun n _ => ?_)
  have hfilt : ((m / n).primeFactors.filter (fun p : ℕ =>
        ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hcond
    have hp_lt : (p : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hcond.2.2
    linarith [hcond.1.2]
  rw [hfilt, Finset.sum_empty, mul_zero]

/-- LEAF: the positive Mellin tail of the block bound. With Y = x ^ (11/20+eps) and
a = Y / (q * sieveQ eps x), the integral of ‖S(t)‖^2 / (a^2 + t^2) over
t in [exp((log x)^(1/3)), Y], where S(t) is the character sum over rightInterval eps x of
c x P m against the principal character modulo q, m ^ (-1/2 - it), is at most
C * (Y / a^2) * log x ^ (-A). One estimate, the positive half of the block bound. HARD. -/
theorem upD52_leaf_lemma33_block_pos_tail (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ, 1 ≤ P →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- CONDITIONAL on Theorem 4, Lemma 9 and upD52_leaf_lemma33_block_pos_tail.
The negative principal Mellin tail equals the positive tail by reflection.
P0069 pages 43 and 48. -/
theorem upD52_leaf_lemma33_block_neg_tail (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ, 1 ≤ P →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := upD52_leaf_lemma33_block_pos_tail h4 h9 hε hε8 a ha c hc A hA
  refine ⟨C, fun x hx P hxP hP q hq1 hqQ => ?_⟩
  rw [upD52_principal_integral_reflect]
  exact hC x hx P hxP hP q hq1 hqQ

/-- The exact statement of upD52_leaf_lemma33_block, proved from the three LEAFs
upD52_leaf_lemma33_block_empty_vanish, upD52_leaf_lemma33_block_neg_tail and
upD52_leaf_lemma33_block_pos_tail. In the empty regime 2 P <= Y^eps the coefficients vanish,
so both integrals are zero and the right side is nonnegative; otherwise the negative and the
positive tail estimates are added and bounded by (C_neg + C_pos) * (Y / a^2) * log x ^ (-A)
with the constant taken as |C_neg| + |C_pos| + 1. PROVED from those LEAFs, so CONDITIONAL on
them. -/
theorem upD52_leaf_lemma33_block_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ, 1 ≤ P →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C₁, hC₁⟩ := upD52_leaf_lemma33_block_neg_tail h4 h9 hε hε8 a ha c hc A hA
  obtain ⟨C₂, hC₂⟩ := upD52_leaf_lemma33_block_pos_tail h4 h9 hε hε8 a ha c hc A hA
  refine ⟨|C₁| + |C₂| + 1, fun x hx P hP1 hPc1 q hq1 hqQ => ?_⟩
  have hC1nn : 0 ≤ |C₁| := abs_nonneg _
  have hC2nn : 0 ≤ |C₂| := abs_nonneg _
  have hSpos : (0 : ℝ) ≤ |C₁| + |C₂| + 1 := by linarith
  have hS1 : (1 : ℝ) ≤ |C₁| + |C₂| + 1 := by linarith
  have hx1 : 1 ≤ x := le_trans hS1 hx
  have hx0 : 0 ≤ x := by linarith
  have hC1x : C₁ ≤ x :=
    le_trans (by linarith [le_abs_self C₁] : C₁ ≤ |C₁| + |C₂| + 1) hx
  have hC2x : C₂ ≤ x :=
    le_trans (by linarith [le_abs_self C₂] : C₂ ≤ |C₁| + |C₂| + 1) hx
  have hSC : C₁ + C₂ ≤ |C₁| + |C₂| + 1 := by
    have h1 := le_abs_self C₁
    have h2 := le_abs_self C₂
    linarith
  have hR : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := by
    have : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
    positivity
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have h1 := hC₁ x hC1x P hP1 hPc1 q hq1 hqQ
  have h2 := hC₂ x hC2x P hP1 hPc1 q hq1 hqQ
  have hsum : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
      (C₁ + C₂) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A) := by
    have hadd := add_le_add h1 h2
    have heq : (C₁ + C₂) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) =
        C₁ * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A) +
          C₂ * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A) := by ring
    rw [heq]
    exact hadd
  by_cases hPem : 2 * (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ ε
  · have hzero : ∀ m : ℕ, c x P m = 0 :=
      upD52_leaf_lemma33_block_empty_vanish a c hc hPem
    simp only [hzero, Complex.ofReal_zero, zero_mul, zero_div, Finset.sum_const_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, add_zero]
    exact mul_nonneg (mul_nonneg hSpos hR) hL
  · exact le_trans hsum (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSC hR) hL)

end LeanLab.BHP1997.DecompC165d

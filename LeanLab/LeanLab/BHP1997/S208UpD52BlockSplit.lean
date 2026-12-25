/-
P0069 Baker, Harman, Pintz 1997, pages 20, 46, 47, 49 and 50, burst-20261129 session S2, unit
S2-08. Split of the LEAF `s130w_leaf_lemma33_block_wellspaced` of `S130UpD52Wellspaced`, the
one interval well spaced bound for the block h_m of the proof of Lemma 34.

Page 49: "Let h_m be the contribution to g_m from n ~ N, p1 ~ P. With N(s, chi) the sum over
p1 ~ P of chi(p1) p1^(-s) we know from Lemma 5 that (3.2) holds, and of course if P >= Y^eps we
may obtain (5.1) and (5.2) from Lemma 33." The sentence has two inputs, and they are the two
LEAFs here.

1. `s208_leaf_prime_block_32`, Lemma 5 of page 20: the prime polynomial over u < p <= v inside
   a block P <= u <= v <= 2P with Y^eps / 2 <= P <= Y^c1 satisfies (3.2) for T0 <= |t| <= Y.
   This is the short range twin of `kept52_prime_32`, whose range is Y^c1 <= P <= Y.
2. `s208_leaf_block_lemma32`, Lemma 32 with j = 8 and the remarks before Lemma 33, displays
   5.10 to 5.12: given (3.2) for the prime polynomial as a hypothesis, the one interval bound
   for every block that can be nonempty, Y^eps < 2P.

`s130w_leaf_lemma33_block_wellspaced_of_leaves` has the exact statement of the unit. It is
PROVED from the two LEAFs: the blocks with 2P <= Y^eps carry no prime at all, since the block
asks P <= p1 < 2P and Y^eps <= p1 at once, so the coefficient vanishes there and the bound is
trivial; this is the paper's own restriction "if P >= Y^eps", made exact. The other blocks are
LEAF 2 fed with LEAF 1, and the constant is made positive.

`upD52_leaf_lemma33_block_of_leaves` has the exact statement of the LEAF
`upD52_leaf_lemma33_block` of `Prep1122UpD52BigBlocks`, unit S2-06, PROVED from the same two
LEAFs through the page 47 step `s130w_of_wellspaced_indexed`.

No new definition, no existing statement changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S130UpD52Wellspaced

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: P0069 page 20, Lemma 5, used on page 49 as "With N(s, chi) the sum over p1 ~ P of
chi(p1) p1^(-s) we know from Lemma 5 that (3.2) holds": the prime polynomial over u < p <= v,
with P <= u <= v <= 2P and Y^eps / 2 <= P <= Y^c1, at the principal character mod q <= Q
satisfies (3.2) of page 11, sup norm at most P^(1/2) L^(-A'), for T0 <= |t| <= Y,
T0 = exp(L^(1/3)). The paper's proof is a contour argument with the zero free region (3.32);
for the principal character the region needed is of Vinogradov Korobov type. CITED,
unconditional in the literature. Class HARD. Short range twin of `kept52_prime_32`. -/
theorem s208_leaf_prime_block_32 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: P0069 pages 46 and 47, Lemma 32 with j = 8 and the remarks before Lemma 33, displays
5.10 to 5.12, case 5.13 of Lemma 33, applied on page 49 to the block h_m: given (3.2) for the
prime polynomial of the block as the hypothesis H5 and (3.1) for the n and psi factor, the mean
square over a well spaced set in one interval of length T2 = Y/(q Q) inside T0 <= |t| <= Y is
at most Y L^(-A), uniformly in P with Y^eps < 2P and P <= Y^c1. Principal character.
CONDITIONAL on the cited Theorem 4 and Lemma 9. Class HARD. On which factor carries (3.2) in
5.11 see the notes. -/
theorem s208_leaf_block_lemma32 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ :=
    s130w_leaf_lemma33_block_wellspaced h4 h9 hε hε8 a ha c hc A hA
  refine ⟨max C 1, fun x hx P hP hPc q hq1 hqQ u v huv hlen hrange S hS hsp => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right C 1).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hYpos : 0 < (x ^ (11 / 20 + ε)) ^ ε :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx0 _) _
  have hP1 : 1 ≤ P := by
    by_contra h
    have hP0 : P = 0 := Nat.lt_one_iff.mp (not_le.mp h)
    rw [hP0] at hP
    simp at hP
    linarith
  refine (hC x hxC P hP1 hPc q hq1 hqQ u v huv hlen hrange S hS hsp).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hx0.le _))
    (Real.rpow_nonneg (Real.log_nonneg hx1) _)

/-- P0069 page 49, "if P >= Y^eps": a block with 2P <= Y^eps holds no prime p1 with
P <= p1 < 2P and Y^eps <= p1, so the block coefficient h_m vanishes identically. PROVED. -/
theorem s208_block_coeff_eq_zero {Yε : ℝ} (a : ℕ → ℝ) (ns : ℕ → Finset ℕ) (R : ℕ → Prop)
    (P : ℕ) (hP : 2 * (P : ℝ) ≤ Yε) (k : ℕ) :
    ∑ n ∈ ns k, a n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
        (R p ∧ Yε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
      upperRough (k / n / p) (p : ℝ) = 0 := by
  refine Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
  exfalso
  obtain ⟨⟨_, h1⟩, _, h2⟩ := (Finset.mem_filter.mp hp).2
  have h3 : (p : ℝ) < 2 * (P : ℝ) := by exact_mod_cast h2
  linarith

/-- P0069 pages 47 and 49 to 50, Lemma 33 case 5.13 for the block h_m, with the exact statement
of the LEAF `s130w_leaf_lemma33_block_wellspaced`. PROVED from the two LEAFs
`s208_leaf_prime_block_32` and `s208_leaf_block_lemma32`: the blocks with 2P <= Y^eps have a
vanishing coefficient by `s208_block_coeff_eq_zero`, the others are Lemma 32 with Lemma 5.
CONDITIONAL on the cited Theorem 4 and Lemma 9 and on the two LEAFs. -/
theorem s130w_leaf_lemma33_block_wellspaced_of_leaves :
    type_of% @s130w_leaf_lemma33_block_wellspaced := by
  intro h4 h9 ε hε hε8 a B ha c hc A hA
  obtain ⟨C, hC⟩ := s208_leaf_block_lemma32 h4 h9 hε hε8 a ha c hc
    (s208_leaf_prime_block_32 hε hε8) A hA
  refine ⟨max C 1, fun x hx P _ hPc q hq1 hqQ u v huv hlen hrange S hS hsp => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right C 1).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hL0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  by_cases hP : (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ)
  · refine (hC x hxC P hP hPc q hq1 hqQ u v huv hlen hrange S hS hsp).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) hY0) hL0
  · have hzero : ∀ k, c x P k = 0 := by
      intro k
      rw [hc]
      convert s208_block_coeff_eq_zero (a x)
        (fun k : ℕ => k.divisors.filter (fun n : ℕ => (n : ℝ) ≤
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)))
        (fun p : ℕ => Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) P (not_lt.mp hP) k
    calc _ = 0 := Finset.sum_eq_zero (fun t _ => by simp [hzero])
      _ ≤ _ := mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right C 1)) hY0) hL0

/-- P0069 pages 47 to 50, Lemma 33 case 5.13 for the block h_m, with the exact statement of the
LEAF `upD52_leaf_lemma33_block` of `Prep1122UpD52BigBlocks`, unit S2-06. PROVED from the two
LEAFs `s208_leaf_prime_block_32` and `s208_leaf_block_lemma32`, through
`s130w_leaf_lemma33_block_wellspaced_of_leaves` and the page 47 step
`s130w_of_wellspaced_indexed`, indexed by P. CONDITIONAL on the cited Theorem 4 and Lemma 9
and on the two LEAFs. -/
theorem upD52_leaf_lemma33_block_of_leaves : type_of% @upD52_leaf_lemma33_block := by
  intro h4 h9 ε hε hε8 a B ha c hc
  have key := s130w_of_wellspaced_indexed (ε := ε)
    (fun x (P : ℕ) => 1 ≤ P ∧ (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε) c
    (fun A hA => by
      obtain ⟨C, hC⟩ :=
        s130w_leaf_lemma33_block_wellspaced_of_leaves h4 h9 hε hε8 a ha c hc A hA
      exact ⟨C, fun x hx P hP => hC x hx P hP.1 hP.2⟩)
  intro A hA
  obtain ⟨C, hC⟩ := key A hA
  exact ⟨C, fun x hx P hP1 hP2 => hC x hx P ⟨hP1, hP2⟩⟩

end LeanLab.BHP1997.DecompC165d

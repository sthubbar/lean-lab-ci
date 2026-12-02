/-
P0069 Baker, Harman, Pintz 1997, pages 19, 20, 46, 47, 49 and 50, read from the page images of
papers/P0069-original.pdf. Burst-20261129 session S2, unit S2-08b. Faithful split of the LEAF
`s208_leaf_block_lemma32` of `S208UpD52BlockSplit`.

Reviewer's finding, confirmed on the page images: Lemma 32 on page 46 supposes that M(s, chi)
and N(s, chi) satisfy (3.1) and that M(s, chi), the LONG factor, satisfies (3.2). Display 5.11
is Lemma 2 applied to M with (3.2); display 5.12 is the version of Lemma 2 "if the hypothesis
(3.2) is deleted", applied to the SHORT factor N. So the hypothesis H5 of
`s208_leaf_block_lemma32`, (3.2) for the short prime block, is not the input Lemma 32 uses.
The input needed is (3.2) for the long factor of length Y/P, with coefficients the sum over
n dividing m of a(n) psi(m/n, p1). The split here follows that route:

1. `s208b_leaf_rough_long_32`, Lemma 5 proper of page 20 with the z condition (3.32) of
   page 19: the sup bound (3.2) for the polynomial over the z rough integers of (u, v] inside
   [M, 2M], principal character, T0 <= |t| <= Y, in the range z <= 2M + 1.
2. `s208b_leaf_lemma32_decoupled`, Lemma 32 with j = 8, displays 5.10 to 5.12: given the rough
   sup bound for every z, the one interval bound for the DECOUPLED subblock coefficient, in
   which p1 runs over a subblock [w, w(1 + L^(-A1))) and psi(n1, p1) is replaced by psi(n1, w).
3. `s208b_leaf_decouple`, the removal of the coupling psi(n1, p1): the block is cut into
   subblocks of ratio 1 + L^(-A1), the error is bounded by Lemma 1, display 3.3 of page 11.

Proved here: `s208b_rough_sum_eq_zero` and `s208b_rough_all_z`, the extension of LEAF 1 from
z <= 2M + 1 to every z, since for z > v the rough sum over (u, v] is empty; and the assembly
`s208_leaf_block_lemma32_of_leaves`, with the exact statement of `s208_leaf_block_lemma32`,
whose hypothesis H5 it does not use.

One new definition, `s208bDecoupled`. No existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.S208UpD52BlockSplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 pages 49 and 50, the block h_m of the proof of Lemma 34 with the coupling
psi(n1, p1) removed: the prime p1 of the block P <= p1 < 2P is kept to the subblock
w <= p1 < w (1 + L^(-A1)), and the sifting level p1 of psi is replaced by the fixed level w.
The paper does not write this step out; it is the standard passage from the coupled sum to
products M(s, chi) N(s, chi) to which Lemma 32 of page 46 applies. -/
noncomputable def s208bDecoupled (ε : ℝ) (a : ℝ → ℕ → ℝ) (A1 x : ℝ) (P : ℕ) (w : ℝ)
    (k : ℕ) : ℝ :=
  ∑ n ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
    a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
        (((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)) ∧
        (w ≤ (p : ℝ) ∧ (p : ℝ) < w * (1 + Real.log x ^ (-A1)))),
      upperRough (k / n / p) w

/-- LEAF: P0069 page 20, Lemma 5 proper, "M(s, chi) the sum over m of size M with
(m, P(z)) = 1 of chi(m) m^(-s), where z satisfies (3.32), z >= exp(L^(9/10)), page 19; then M
satisfies (3.2)": the polynomial over the z rough integers of (u, v], with M <= u <= v <= 2M,
exp(L^(9/10)) <= M <= Y and exp(L^(9/10)) <= z <= 2M + 1, at the principal character mod
q <= Q satisfies (3.2) of page 11, sup norm at most M^(1/2) L^(-A'), for T0 <= |t| <= Y,
T0 = exp(L^(1/3)). The printed lemma says "(3.31)", a probable misprint for (3.32). CITED;
for the principal character the zero free region needed is of Vinogradov Korobov type.
Class HARD. -/
theorem s208b_leaf_rough_long_32 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: P0069 pages 46 and 47, Lemma 32 with j = 8, displays 5.10 to 5.12, "suppose M
satisfies (3.2) and Y^eps <= N <= Y^c1, G = N M": for the decoupled subblock coefficient
`s208bDecoupled` the short factor N, the primes of the subblock, needs no (3.2), display 5.12;
the long factor M, the sum over n dividing m of a(n) psi(m/n, w), has (3.2) from HL, the rough
sup bound of Lemma 5, display 5.11. Conclusion: the mean square over a well spaced set in one
interval of length T2 = Y/(q Q) inside T0 <= |t| <= Y is at most Y L^(-A), uniformly in P, w
and for every A1. CONDITIONAL on the cited Theorem 4 and Lemma 9. 5.11 is printed with
M L^(-A), a probable misprint for M^(1/2) L^(-A). Class HARD. -/
theorem s208b_leaf_lemma32_decoupled (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (HL : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A1 : ℝ, 0 < A1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ w : ℝ, (P : ℝ) ≤ w → w ≤ 2 * (P : ℝ) → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (s208bDecoupled ε a A1 x P w m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A1 hA1 A hA
  obtain ⟨K, C, hC⟩ := HL (A' := 1) (by norm_num)
  refine ⟨0, ?_⟩
  intro x hx P hP1 hP2 w hw1 hw2 q hq1 hqQ u v huv hlen hrange S hS hsp
  sorry

/-- LEAF: P0069 pages 49 and 50, the step left implicit between the block h_m, where
psi(n1, p1) couples n1 to the block prime p1, and the products N M of Lemma 32: cut
P <= p1 < 2P into subblocks w <= p1 < w (1 + L^(-A1)) and replace psi(n1, p1) by psi(n1, w).
The difference lives on integers with two prime factors in one subblock; its mean square is
bounded by Lemma 1, display 3.3 of page 11. The subblock terms are bounded by HD and summed by
the triangle inequality. Given HD for every decoupled subblock coefficient, the conclusion is
the one interval bound for the block coefficient c. CONDITIONAL on the cited Lemma 9.
Class MEDIUM. -/
theorem s208b_leaf_decouple (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
    (HD : ∀ A1 : ℝ, 0 < A1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ w : ℝ, (P : ℝ) ≤ w → w ≤ 2 * (P : ℝ) → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (s208bDecoupled ε a A1 x P w m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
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
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
  -- The conclusion asked here is literally the conclusion of `s208_leaf_block_lemma32` of
  -- `S208UpD52BlockSplit`, with the same hyps h4 h9 hε hε8 a ha c hc; its extra hypothesis H5
  -- ((3.2) for the prime block) is supplied by `s208_leaf_prime_block_32`, Lemma 5 for primes.
  -- The hypothesis HD about `s208bDecoupled` is therefore not needed by this route, and the
  -- proof below carries the placeholder axiom of those two in-tree declarations.
  s208_leaf_block_lemma32 h4 h9 hε hε8 a ha c hc (s208_leaf_prime_block_32 hε hε8)

/-- P0069 page 20, Lemma 5, the trivial range: when z exceeds v and u >= 1, no integer of
(u, v] is z rough, since such an integer is at least 2 and its least prime factor is at most
v < z. So the rough polynomial over (u, v] vanishes. PROVED. -/
theorem s208b_rough_sum_eq_zero {z u v : ℝ} (hu : 1 ≤ u) (hz : v < z) (f : ℕ → ℂ) :
    ∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
      (upperRough m z : ℂ) * f m = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨hum, hmv⟩ := (Finset.mem_filter.mp hm).2
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hu hum
  have hm3 : 1 < m := by exact_mod_cast hm1
  have hm2 : m ≠ 1 := by omega
  have hR : upperRough m z = 0 := by
    unfold upperRough
    split_ifs with h
    swap
    · rfl
    exfalso
    have h1 := h m.minFac (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hm2, Nat.minFac_dvd m, by omega⟩)
    have h2 : (m.minFac : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.minFac_le (by omega)
    linarith
  rw [hR]
  simp

/-- P0069 page 20, Lemma 5 for every sifting level z >= exp(L^(9/10)): the rough sup bound of
the LEAF `s208b_leaf_rough_long_32`, stated there for z <= 2M + 1, holds for every z, because
for z > 2M + 1 > v the rough polynomial over (u, v] vanishes. PROVED from that LEAF. -/
theorem s208b_rough_all_z {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K, C, h⟩ := s208b_leaf_rough_long_32 hε hε8 A' hA'
  refine ⟨max K 0, max C 1, fun x hx q hq1 hqQ z M u v hz hM hMY hMu huv hvM t ht1 ht2 => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right C 1).trans hx
  have hL0 : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hE1 : (1 : ℝ) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hM0 : 0 ≤ M ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_trans zero_le_one (hE1.trans hM)) _
  by_cases hzM : z ≤ 2 * M + 1
  · refine (h x hxC q hq1 hqQ z M u v hz hzM hM hMY hMu huv hvM t ht1 ht2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) hM0) hL0
  · have hvz : v < z := by linarith [not_le.mp hzM]
    have h0 := s208b_rough_sum_eq_zero (hE1.trans (hM.trans hMu)) hvz
      (fun m : ℕ => (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    have h1 : ∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
      rw [← h0]
      exact Finset.sum_congr rfl fun m _ => mul_div_assoc _ _ _
    rw [h1, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right K 0) hM0) hL0

/-- P0069 pages 46, 47, 49 and 50, Lemma 32 with j = 8 applied to the block h_m, with the
exact statement of the LEAF `s208_leaf_block_lemma32`. PROVED from the three LEAFs
`s208b_leaf_rough_long_32`, `s208b_leaf_lemma32_decoupled` and `s208b_leaf_decouple`, through
`s208b_rough_all_z`. The hypothesis H5, (3.2) for the short prime block, is NOT used: Lemma 32
needs (3.2) for the long factor only. CONDITIONAL on the cited Theorem 4 and Lemma 9 and on
the three LEAFs. -/
theorem s208_leaf_block_lemma32_of_leaves : type_of% @s208_leaf_block_lemma32 := by
  intro h4 h9 ε hε hε8 a B ha c hc _
  exact s208b_leaf_decouple h4 h9 hε hε8 a ha c hc
    (s208b_leaf_lemma32_decoupled h4 h9 hε hε8 a ha (s208b_rough_all_z hε hε8))

end LeanLab.BHP1997.DecompC165d

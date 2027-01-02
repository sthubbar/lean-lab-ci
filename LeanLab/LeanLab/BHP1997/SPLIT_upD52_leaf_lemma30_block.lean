/-
Split of the one-block estimate of Lemma 30 for the principal character, conclusion 5.2
of page 43 for one dyadic block n ~ N. The coefficient is decomposed pointwise into two
contributions: the truncated Moebius divisor sum of the sifted indicator, and the residual.
Each contribution is bounded on each of the two t ranges as a separate LEAF, four in all.
The assembly adds the two components by the elementary square bound |u + v|^2 <=
2 |u|^2 + 2 |v|^2 and combines the two ranges. No new definition, and no existing statement
is changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51
import LeanLab.BHP1997.UpD52IntegralGlue
import LeanLab.BHP1997.UpD52PrincipalReflection
import LeanLab.BHP1997.S130Lemma30Block

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- Splitting a sum with coefficient b = b1 + b2 into two weighted Dirichlet polynomials:
on any t range away from zero, the weighted square integral is at most twice each part. -/
private theorem upD52_split_sum_sq_le (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0)
    (χ : ℕ → ℂ) (b b1 b2 : ℕ → ℝ) (hb : ∀ m ∈ S, b m = b1 m + b2 m)
    (T a d : ℝ) (had : a ≤ d) (h0 : ∀ t ∈ Set.uIcc a d, t ≠ 0) :
    (∫ t in a..d, ‖∑ m ∈ S, (b m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤
      2 * (∫ t in a..d, ‖∑ m ∈ S, (b1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      2 * (∫ t in a..d, ‖∑ m ∈ S, (b2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) := by
  have Ib := upD52_intble S hS χ b T a d h0
  have I1 := upD52_intble S hS χ b1 T a d h0
  have I2 := upD52_intble S hS χ b2 T a d h0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (I1.const_mul 2) (I2.const_mul 2)]
  refine intervalIntegral.integral_mono_on had Ib ((I1.const_mul 2).add (I2.const_mul 2))
    (fun t ht => ?_)
  have hsum : (∑ m ∈ S, (b m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (∑ m ∈ S, (b1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, (b2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hb m hm]
    push_cast
    ring
  rw [hsum]
  set u := ∑ m ∈ S, (b1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  set v := ∑ m ∈ S, (b2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hsq : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    have h2 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]
    linarith
  have htne : t ≠ 0 := by
    have ht' : t ∈ Set.uIcc a d := by rwa [Set.uIcc_of_le had]
    exact h0 t ht'
  have hd : 0 < T ^ 2 + t ^ 2 := by
    have : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    nlinarith [sq_nonneg T]
  calc ‖u + v‖ ^ 2 / (T ^ 2 + t ^ 2)
      ≤ (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) / (T ^ 2 + t ^ 2) :=
        div_le_div_of_nonneg_right hsq hd.le
    _ = 2 * (‖u‖ ^ 2 / (T ^ 2 + t ^ 2)) + 2 * (‖v‖ ^ 2 / (T ^ 2 + t ^ 2)) := by ring

/-- LEAF: the first part of the coefficient split of Lemma 30, the truncated divisor sum contribution G1, on the positive t range, bounded by the window kernel -/
theorem upD52_split_block_G1_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  sorry

/-- CONDITIONAL on Theorem 4, Lemma 9 and upD52_split_block_G1_pos.
The negative principal Mellin tail equals the positive tail by reflection.
P0069 pages 43 and 44. -/
theorem upD52_split_block_G1_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := upD52_split_block_G1_pos h4 h9 hε hε8 a ha A hA
  refine ⟨C, fun x hx N hxN hN q hq1 hqQ => ?_⟩
  rw [upD52_principal_integral_reflect]
  exact hC x hx N hxN hN q hq1 hqQ

/-- P0069 pages 43 to 45, the G2 remainder of Lemma 30 on the positive
principal range of display 5.2. The finite Möbius estimate and the
verified hybrid mean square supply the bound. -/
theorem upD52_split_block_G2_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  clear h4 h9
  intro A hA
  let U (_ : ℝ) (N m : ℕ) := m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N)
  obtain ⟨C, hC⟩ := l30s_G2_weighted_subinterval_of_band l30s_tgamma_band hε hε8 a ha U
    (fun _ _ _ => Finset.filter_subset _ _) A hA
  refine ⟨max C 1, fun x hx N _ _ q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hm := hC x ((le_max_left _ _).trans hx) N q hq hqQ
    ({1} : Finset (DirichletCharacter ℂ q))
    (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) (by linarith [Real.exp_pos (Real.log x ^ (1 / 3 : ℝ))]) le_rfl
  rw [Finset.sum_singleton] at hm
  refine hm.trans ?_
  gcongr
  exact le_max_left C 1

/-- CONDITIONAL on Theorem 4, Lemma 9 and upD52_split_block_G2_pos.
The negative principal Mellin tail equals the positive tail by reflection.
P0069 pages 43 and 44. -/
theorem upD52_split_block_G2_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := upD52_split_block_G2_pos h4 h9 hε hε8 a ha A hA
  refine ⟨C, fun x hx N hxN hN q hq1 hqQ => ?_⟩
  rw [upD52_principal_integral_reflect]
  exact hC x hx N hxN hN q hq1 hqQ

theorem upD52_leaf_lemma30_block_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x N k, c x N k = ∑ n ∈ k.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N),
        a x n * upperRough (k / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)  := by
  intro A hA
  obtain ⟨C1n, h1n⟩ := upD52_split_block_G1_neg h4 h9 hε hε8 a ha A hA
  obtain ⟨C1p, h1p⟩ := upD52_split_block_G1_pos h4 h9 hε hε8 a ha A hA
  obtain ⟨C2n, h2n⟩ := upD52_split_block_G2_neg h4 h9 hε hε8 a ha A hA
  obtain ⟨C2p, h2p⟩ := upD52_split_block_G2_pos h4 h9 hε hε8 a ha A hA
  let Mterm : ℝ := 2 * (|C1n| + |C1p| + |C2n| + |C2p|)
  let B0 : ℝ := max C1n C1p
  let B1 : ℝ := max C2n C2p
  let A0 : ℝ := max B0 B1
  let X := max A0 Mterm
  let Cf : ℝ := max X 1
  refine ⟨Cf, fun x hx N hN hNb q hq1 hqQ => ?_⟩
  have hX_le : X ≤ Cf := le_max_left _ _
  have hCf1 : 1 ≤ Cf := le_max_right _ _
  have hxC1n : C1n ≤ x := by
    have h1 : C1n ≤ B0 := le_max_left _ _
    have h2 : B0 ≤ A0 := le_max_left _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hxC1p : C1p ≤ x := by
    have h1 : C1p ≤ B0 := le_max_right _ _
    have h2 : B0 ≤ A0 := le_max_left _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hxC2n : C2n ≤ x := by
    have h1 : C2n ≤ B1 := le_max_left _ _
    have h2 : B1 ≤ A0 := le_max_right _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hxC2p : C2p ≤ x := by
    have h1 : C2p ≤ B1 := le_max_right _ _
    have h2 : B1 ≤ A0 := le_max_right _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hx1 : 1 ≤ x := le_trans hCf1 hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hD_nonneg : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hL_nonneg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hS : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
    intro m hm
    unfold rightInterval at hm
    rw [Finset.mem_Ioc] at hm
    omega
  have hcd : ∀ m ∈ rightInterval ε x, c x N m = ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) + ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) := by
    intro m hm
    rw [hc x N m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    ring
  have hI1n := h1n x hxC1n N hN hNb q hq1 hqQ
  have hI1p := h1p x hxC1p N hN hNb q hq1 hqQ
  have hI2n := h2n x hxC2n N hN hNb q hq1 hqQ
  have hI2p := h2p x hxC2p N hN hNb q hq1 hqQ
  by_cases hTY : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have had_neg : (-x ^ (11 / 20 + ε) : ℝ) ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by linarith
    have h0neg : ∀ t ∈ Set.uIcc (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ))), t ≠ 0 := by
      intro t ht h0
      rw [Set.uIcc_of_le had_neg] at ht
      have hle : t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := ht.2
      rw [h0] at hle
      have hT0pos : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
      linarith
    have h0pos : ∀ t ∈ Set.uIcc (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)), t ≠ 0 := by
      intro t ht h0
      rw [Set.uIcc_of_le hTY] at ht
      have hge : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t := ht.1
      rw [h0] at hge
      have hT0pos : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
      linarith
    have hneg_split := upD52_split_sum_sq_le (rightInterval ε x) hS
      (fun m => (1 : DirichletCharacter ℂ q) (m : ZMod q)) (fun m => c x N m)
      (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ)) (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ))
      hcd (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (-(x ^ (11 / 20 + ε))) (-(Real.exp (Real.log x ^ (1 / 3 : ℝ)))) had_neg h0neg
    have hpos_split := upD52_split_sum_sq_le (rightInterval ε x) hS
      (fun m => (1 : DirichletCharacter ℂ q) (m : ZMod q)) (fun m => c x N m)
      (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ)) (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ))
      hcd (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY h0pos
    have hneg_c : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
      have h1 : 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI1n (by norm_num)
      have h2 : 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI2n (by norm_num)
      have habs1 : C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C1n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1n) hD_nonneg) hL_nonneg
      have habs2 : C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C2n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2n) hD_nonneg) hL_nonneg
      have hsplit' : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := hneg_split
      have h12 : 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add h1 h2
      have h34 : 2 * (C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) ≤
          2 * (|C1n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left habs1 (by norm_num))
          (mul_le_mul_of_nonneg_left habs2 (by norm_num))
      have h5 : 2 * (|C1n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) =
          2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by ring
      exact le_trans (le_trans (le_trans hsplit' h12) h34) (le_of_eq h5)
    have hpos_c : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
      have h1 : 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI1p (by norm_num)
      have h2 : 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI2p (by norm_num)
      have habs1 : C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C1p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1p) hD_nonneg) hL_nonneg
      have habs2 : C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C2p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2p) hD_nonneg) hL_nonneg
      have hsplit' : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := hpos_split
      have h12 : 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add h1 h2
      have h34 : 2 * (C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) ≤
          2 * (|C1p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left habs1 (by norm_num))
          (mul_le_mul_of_nonneg_left habs2 (by norm_num))
      have h5 : 2 * (|C1p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) =
          2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by ring
      exact le_trans (le_trans (le_trans hsplit' h12) h34) (le_of_eq h5)
    have hcoef_le : 2 * (|C1n| + |C2n|) + 2 * (|C1p| + |C2p|) ≤ Cf := by
      have hMe : Mterm ≤ Cf := le_trans (le_max_right _ _) hX_le
      have heq : 2 * (|C1n| + |C2n|) + 2 * (|C1p| + |C2p|) = Mterm := by
        dsimp only [Mterm]; ring
      rw [heq]; exact hMe
    have hsum_le : 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) + 2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤
        Cf * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
      have heq : 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) + 2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) =
          (2 * (|C1n| + |C2n|) + 2 * (|C1p| + |C2p|)) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hD_nonneg) hL_nonneg
    have hadd : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) +
        2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := add_le_add hneg_c hpos_c
    exact le_trans hadd hsum_le
  · have hYT : x ^ (11 / 20 + ε) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := le_of_not_ge hTY
    have hrev_neg := upD52_reversed
      (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
      (fun t => by positivity) (-(x ^ (11 / 20 + ε))) (-(Real.exp (Real.log x ^ (1 / 3 : ℝ)))) (by linarith)
    have hrev_pos := upD52_reversed
      (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
      (fun t => by positivity) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) (by linarith)
    have hleft : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 0 := by
      exact le_trans (add_le_add hrev_neg hrev_pos) (by norm_num)
    have hright : 0 ≤ Cf * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
      mul_nonneg (mul_nonneg (by linarith) hD_nonneg) hL_nonneg
    exact le_trans hleft hright

end LeanLab.BHP1997.DecompC165d

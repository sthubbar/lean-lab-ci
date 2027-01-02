/-
Split of theorem l30s_G2_even_piece in LeanLab.BHP1997.SPLIT_l30s_G2_block into two
leaves by the residue-class cut of the even divisor filter modulo four: the terms with
n divisible by four and the remaining even terms n congruent to two modulo four. Each
leaf is the display 5.1 weighted integral estimate with the exceptional set cardinality
bound for one smaller part of the even one dyadic block G2 coefficient sum, and the
assembly theorem l30s_G2_even_piece_split has the exact target statement and is proved
from the two leaves through the available summation theorem l30s_sumU, without using
the target theorem. Both leaves follow from the even block estimate by a divisor mask.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l30s_G2_block

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the display 5.1 weighted integral estimate with the exceptional set cardinality bound for the part of the even one dyadic block G2 coefficient sum whose divisor n is divisible by four, obtained from the even piece by the residue-class cut n % 4 = 0.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem l30s_G2_even_piece_divfour (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0)).filter
                    (fun n : ℕ => n % 4 = 0),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let b (x : ℝ) (n : ℕ) := if n % 4 = 0 then a x n else 0
  obtain ⟨C, hC⟩ := ha
  have hC0 : 0 ≤ C := by
    have h := hC 0 1
    simp at h
    exact (abs_nonneg _).trans h
  have hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    refine ⟨C, fun x n => ?_⟩
    by_cases h : n % 4 = 0
    · simpa only [b, ite_eq_left h] using hC x n
    · simpa only [b, ite_eq_right h, abs_zero] using
        mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n.divisors.card) B)
  have hsum (S : Finset ℕ) (x : ℝ) (f : ℕ → ℝ) :
      (∑ n ∈ S, b x n * f n) =
        ∑ n ∈ S.filter (fun n : ℕ => n % 4 = 0), a x n * f n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n % 4 = 0 <;> simp [b, h]
  simpa only [hsum] using l30s_G2_even_piece h4 h9 hε hε8 b hb

/-- LEAF: the display 5.1 weighted integral estimate with the exceptional set cardinality bound for the part of the even one dyadic block G2 coefficient sum whose divisor n is not divisible by four, obtained from the even piece by the residue-class cut not n % 4 = 0.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem l30s_G2_even_piece_divfour_ne (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0)).filter
                    (fun n : ℕ => ¬ (n % 4 = 0)),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let b (x : ℝ) (n : ℕ) := if n % 4 ≠ 0 then a x n else 0
  obtain ⟨C, hC⟩ := ha
  have hC0 : 0 ≤ C := by
    have h := hC 0 1
    simp at h
    exact (abs_nonneg _).trans h
  have hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    refine ⟨C, fun x n => ?_⟩
    by_cases h : n % 4 ≠ 0
    · simpa only [b, ite_eq_left h] using hC x n
    · simpa only [b, ite_eq_right h, abs_zero] using
        mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n.divisors.card) B)
  have hsum (S : Finset ℕ) (x : ℝ) (f : ℕ → ℝ) :
      (∑ n ∈ S, b x n * f n) =
        ∑ n ∈ S.filter (fun n : ℕ => n % 4 ≠ 0), a x n * f n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n % 4 ≠ 0 <;> simp [b, h]
  simpa only [hsum] using l30s_G2_even_piece h4 h9 hε hε8 b hb

/-- Assemble the two residue-class pieces of the even block estimate with the uniform
summation helper. The coefficient identity is the filter partition of the even terms at
n % 4 = 0, and the two exceptional sets are combined by that helper. -/
theorem l30s_G2_even_piece_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E0, hE0⟩ := l30s_G2_even_piece_divfour h4 h9 hε hε8 a ha
  obtain ⟨E1, hE1⟩ := l30s_G2_even_piece_divfour_ne h4 h9 hε hε8 a ha
  refine l30s_sumU (ε := ε) (κ := ℕ) (ι := Fin 2) 1 (fun _ => Finset.univ)
    (fun j i x m => ∑ n ∈ ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0)).filter (fun n : ℕ =>
          if i = 0 then n % 4 = 0 else ¬ (n % 4 = 0)), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)))
    (fun j x m => ∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ))) ?_ ?_ ?_
  · exact ⟨Real.exp 2, fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
      have h : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
      simp only [Finset.card_univ, Fintype.card_fin, pow_one]
      push_cast
      exact h⟩
  · refine ⟨0, fun x _ j m _ => ?_⟩
    simp only [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      show ((0 : Fin 2) = 0) = True by decide,
      show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
    exact (Finset.sum_filter_add_sum_filter_not ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0)) (fun n : ℕ => n % 4 = 0) (fun n => a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)))).symm
  · refine ⟨fun j i A x q => if i = 0 then E0 j A x q else E1 j A x q, fun A hA A' hA' => ?_⟩
    obtain ⟨C0, hC0⟩ := hE0 A hA A' hA'
    obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
    refine ⟨max (max C0 C1) (Real.exp 1), fun x hx j i _ q hq1 hq2 => ?_⟩
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hL1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hL0 : 0 < Real.log x := by linarith
    have hC0le : C0 ≤ max (max C0 C1) (Real.exp 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hC1le : C1 ≤ max (max C0 C1) (Real.exp 1) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hx0' : C0 ≤ x := le_trans hC0le hx
    have hx1' : C1 ≤ x := le_trans hC1le hx
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hKq : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0.le _)
    have hKX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') :=
      mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg hL0.le _)
    fin_cases i
    · have h := hC0 x hx0' j q hq1 hq2
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · calc C0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
            = C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) *
              ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
              mul_le_mul_of_nonneg_right hC0le hKq
          _ = max (max C0 C1) (Real.exp 1) * (q : ℝ) ^ (1 / 2 : ℝ) *
              Real.log x ^ (-2 * A) := by ring
      · calc C0 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')
            = C0 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) :=
              mul_le_mul_of_nonneg_right hC0le hKX
          _ = max (max C0 C1) (Real.exp 1) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by ring
    · have h := hC1 x hx1' j q hq1 hq2
      simp only [Fin.mk_one, Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · calc C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
            = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) *
              ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
              mul_le_mul_of_nonneg_right hC1le hKq
          _ = max (max C0 C1) (Real.exp 1) * (q : ℝ) ^ (1 / 2 : ℝ) *
              Real.log x ^ (-2 * A) := by ring
      · calc C1 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')
            = C1 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) :=
              mul_le_mul_of_nonneg_right hC1le hKX
          _ = max (max C0 C1) (Real.exp 1) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d

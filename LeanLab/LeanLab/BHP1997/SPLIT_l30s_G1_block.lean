/-
Split of the block estimate into lower and upper divisor-cutoff pieces.
The lower piece keeps the divisors below x ^ (ε / 4), and the upper piece
keeps the remaining divisors in the original filter. The assembly recombines
the two pieces with the uniform summation helper from the imported module.
No existing statement is changed and no new definition is introduced.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S130Lemma30Block
import LeanLab.BHP1997.Lemma30Dyadic988

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF lower divisor-cutoff block estimate. This is the part of the
coefficient below x ^ (ε / 4) inside the original divisor filter. The
remaining upper piece is separate, so this estimate is strictly weaker
than the full block estimate.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem l30s_G1_split_lower (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j),
                  a x n * (∑ d ∈ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2))).filter
                      (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 4)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  have hcut : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x ^ (ε / 4) ∧ x ^ (ε / 4) ≤ x ^ (ε / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact ⟨Real.one_le_rpow hx (by linarith),
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)⟩
  obtain ⟨E, hE⟩ := Lemma30.lemma34_truncated_dyadic_display51_cutoff h9
    (fun η hη => LeanLab.Akeno2026.Decomp86.card_divisors_le_rpow hη)
    hε hε8 a ha (fun x => x ^ (ε / 4)) hcut
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨max C 1, fun x hx j q hq hqQ => ?_⟩
  have hx1 := (le_max_right C 1).trans hx
  have hsmall : x ^ (ε / 4) ≤ x ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hdiv (l : ℕ) (P : ℕ) :
      ((P.divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ x ^ (ε / 2))).filter
        (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 4))) =
      P.divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ x ^ (ε / 4)) := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h =>
      ⟨⟨h.1, h.2.1, h.2.2.trans hsmall⟩, h.2.2⟩⟩
  obtain ⟨hc, hi⟩ := hC x ((le_max_left C 1).trans hx) j q hq hqQ
  have hl := Real.log_nonneg hx1
  refine ⟨hc.trans ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  · have h := hi.trans (show _ ≤ max C 1 *
        (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') by
      gcongr
      exact le_max_left _ _)
    simpa only [hdiv] using h

/-- LEAF upper divisor-cutoff block estimate. This is the part of the
coefficient above the lower cutoff inside the original divisor filter.
The lower piece is separate, so this estimate is strictly weaker than
the full block estimate.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem l30s_G1_split_upper (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j),
                  a x n * (∑ d ∈ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2))).filter
                      (fun d : ℕ => ¬ ((d : ℝ) ≤ x ^ (ε / 4))),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let b (x : ℝ) (n : ℕ) := -a x n
  have hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    simpa [b] using ha
  obtain ⟨E1, hE1⟩ := Lemma30.lemma34_truncated_dyadic_display51 h9
    (fun η hη => LeanLab.Akeno2026.Decomp86.card_divisors_le_rpow hη) hε hε8 a ha
  obtain ⟨E2, hE2⟩ := l30s_G1_split_lower h4 h9 hε hε8 b hb
  let N (j : ℕ) (x : ℝ) (m : ℕ) := (m.divisors.filter (fun n : ℕ =>
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
      (fun n : ℕ => Nat.log 2 n = j)
  let D (x : ℝ) (l : ℕ) := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
    (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ x ^ (ε / 2))
  let gFull (j : ℕ) (x : ℝ) (m : ℕ) := ∑ n ∈ N j x m,
    a x n * ∑ d ∈ D x (m / n), (ArithmeticFunction.moebius d : ℝ)
  let gLower (j : ℕ) (x : ℝ) (m : ℕ) := ∑ n ∈ N j x m,
    b x n * ∑ d ∈ (D x (m / n)).filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 4)),
      (ArithmeticFunction.moebius d : ℝ)
  let gUpper (j : ℕ) (x : ℝ) (m : ℕ) := ∑ n ∈ N j x m,
    a x n * ∑ d ∈ (D x (m / n)).filter (fun d : ℕ => ¬ ((d : ℝ) ≤ x ^ (ε / 4))),
      (ArithmeticFunction.moebius d : ℝ)
  refine l30s_sumU (ε := ε) (κ := ℕ) (ι := Fin 2) 1 (fun _ => Finset.univ)
    (fun j i x m => if i = 0 then gFull j x m else gLower j x m) gUpper
    ⟨Real.exp 2, fun x hx => ?_⟩ ⟨0, fun x _ j m _ => ?_⟩
    ⟨fun j i A x q => if i = 0 then E1 j A x q else E2 j A x q, fun A hA A' hA' => ?_⟩
  · have hx0 : 0 < x := (Real.exp_pos 2).trans_le hx
    have hl : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
    simpa using hl
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte, gFull, gLower, gUpper]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have h := Finset.sum_filter_add_sum_filter_not
      (s := D x (m / n)) (p := fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 4))
      (f := fun d => (ArithmeticFunction.moebius d : ℝ))
    rw [← h]
    dsimp [b]
    ring
  · obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
    obtain ⟨C2, hC2⟩ := hE2 A hA A' hA'
    let C := max (max |C1| |C2|) (Real.exp 1)
    refine ⟨C, fun x hx j i _ q hq hqQ => ?_⟩
    have hxe := (show Real.exp 1 ≤ C from le_max_right _ _).trans hx
    have hx0 := (Real.exp_pos _).trans_le hxe
    have hL : 0 ≤ Real.log x := zero_le_one.trans ((Real.le_log_iff_exp_le hx0).mpr hxe)
    have h1 : C1 ≤ C := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : C2 ≤ C := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hcard : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL _)
    have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') := by positivity
    fin_cases i
    · have h := hC1 x (h1.trans hx) j q hq hqQ
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 hcard
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 hX
    · have h := hC2 x (h2.trans hx) j q hq hqQ
      simp only [Fin.mk_one, Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 hcard
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 hX

/-- Assemble the lower and upper divisor-cutoff estimates with the uniform
summation helper. The coefficient identity is the filter partition at
x ^ (ε / 4), and the two exceptional sets are combined by that helper. -/
theorem l30s_G1_block_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j),
                  a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E1, hE1⟩ := l30s_G1_split_lower h4 h9 hε hε8 a ha
  obtain ⟨E2, hE2⟩ := l30s_G1_split_upper h4 h9 hε hε8 a ha
  let gLower : ℕ → ℝ → ℕ → ℝ := fun j x m => ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
          (fun n : ℕ => Nat.log 2 n = j),
      a x n * (∑ d ∈ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2))).filter
                      (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 4)), (ArithmeticFunction.moebius d : ℝ))
  let gUpper : ℕ → ℝ → ℕ → ℝ := fun j x m => ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
          (fun n : ℕ => Nat.log 2 n = j),
      a x n * (∑ d ∈ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2))).filter
                      (fun d : ℕ => ¬ ((d : ℝ) ≤ x ^ (ε / 4))), (ArithmeticFunction.moebius d : ℝ))
  refine l30s_sumU (ε := ε) (κ := ℕ) (ι := Fin 2) 1 (fun _ => Finset.univ)
    (fun j i x m => if i = 0 then gLower j x m else gUpper j x m)
    (fun j x m => ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
          (fun n : ℕ => Nat.log 2 n = j),
      a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))
    ⟨Real.exp 2, fun x hx => ?_⟩ ⟨0, fun x _ j m _ => ?_⟩
    ⟨fun j i A x q => if i = 0 then E1 j A x q else E2 j A x q, fun A hA A' hA' => ?_⟩
  · have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
    have : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
    simp only [Finset.card_univ, Fintype.card_fin, pow_one]; push_cast; exact this
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte, gLower, gUpper]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← mul_add]
    congr 1
    rw [Finset.sum_filter_add_sum_filter_not]
  · obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
    obtain ⟨C2, hC2⟩ := hE2 A hA A' hA'
    refine ⟨max (max |C1| |C2|) (Real.exp 1), fun x hx j i _ q hq1 hq2 => ?_⟩
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hL0 : 0 < Real.log x := by
      have : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
      linarith
    have hm1 : |C1| ≤ max (max |C1| |C2|) (Real.exp 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : |C2| ≤ max (max |C1| |C2|) (Real.exp 1) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hK1 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0.le _)
    have hK2 : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') :=
      mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg hL0.le _)
    fin_cases i
    · have h := hC1 x ((le_abs_self C1).trans (hm1.trans hx)) j q hq1 hq2
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C1).trans hm1) hK1
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C1).trans hm1) hK2
    · have h := hC2 x ((le_abs_self C2).trans (hm2.trans hx)) j q hq1 hq2
      simp only [Fin.mk_one, Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C2).trans hm2) hK1
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C2).trans hm2) hK2

end LeanLab.BHP1997.DecompC165d

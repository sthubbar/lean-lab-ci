/-
Split of the upper divisor-cutoff block estimate by a parity cut on the
characters. The upper piece is bounded separately on characters taking the
value one at minus one and on the remaining characters, and the assembly
takes the union of the two exceptional sets. No existing statement is changed
and no new definition is introduced.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l30s_G1_block

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF even-character estimate of the upper divisor-cutoff block. There is
an exceptional set with the stated cardinality bound and the contribution of
the nonprincipal characters with value one at minus one is bounded by the
displayed right side. This is strictly weaker than the full upper estimate. -/
theorem l30s_G1_split_upper_even (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1)).filter (fun χ => χ (-1 : ZMod q) = 1),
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
  sorry

/-- LEAF odd-character estimate of the upper divisor-cutoff block. There is
an exceptional set with the stated cardinality bound and the contribution of
the nonprincipal characters not taking the value one at minus one is bounded
by the displayed right side. This is strictly weaker than the full upper
estimate, since the even characters are excluded from the sum. -/
theorem l30s_G1_split_upper_odd (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1)).filter (fun χ => ¬ (χ (-1 : ZMod q) = 1)),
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
  sorry

/-- Assemble the even and odd character estimates by taking the union of the
exceptional sets. The character sum is split by the parity predicate, the two
excluded sets are combined with the cardinal union bound, and the leading
constants are merged. -/
theorem l30s_G1_split_upper_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  obtain ⟨E1, hE1⟩ :=
    l30s_G1_split_upper_even h4 h9 hε hε8 a ha
  obtain ⟨E2, hE2⟩ :=
    l30s_G1_split_upper_odd h4 h9 hε hε8 a ha
  refine ⟨fun j A x q => E1 j A x q ∪ E2 j A x q, ?_⟩
  intro A hA A' hA'
  obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
  obtain ⟨C2, hC2⟩ := hE2 A hA A' hA'
  let m : ℝ := max (max |C1| |C2|) 1
  let C : ℝ := 2 * m
  refine ⟨C, fun x hx j q hq1 hq2 => ?_⟩
  have hm1 : |C1| ≤ m := by
    dsimp [m]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm2 : |C2| ≤ m := by
    dsimp [m]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hCge1 : 1 ≤ C := by
    dsimp [C]
    have h1 : (1 : ℝ) ≤ m := by
      dsimp [m]
      exact le_max_right _ _
    linarith
  have hx1 : 1 ≤ x := le_trans hCge1 hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hC1x : C1 ≤ x := by
    have hC1C : C1 ≤ C := le_trans (le_abs_self C1) (by linarith [hm1])
    exact le_trans hC1C hx
  have hC2x : C2 ≤ x := by
    have hC2C : C2 ≤ C := le_trans (le_abs_self C2) (by linarith [hm2])
    exact le_trans hC2C hx
  have h1 := hC1 x hC1x j q hq1 hq2
  have h2 := hC2 x hC2x j q hq1 hq2
  have hsum_abs : |C1| + |C2| ≤ C := by
    dsimp [C]
    linarith [hm1, hm2]
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hKcard : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0 _)
  have hKint : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg hL0 _)
  constructor
  · have hcard_nat :
        (E1 j A x q ∪ E2 j A x q).card ≤ (E1 j A x q).card + (E2 j A x q).card :=
      Finset.card_union_le _ _
    have hcard_real :
        ((E1 j A x q ∪ E2 j A x q).card : ℝ) ≤
          ((E1 j A x q).card : ℝ) + ((E2 j A x q).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hKcard' : (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) =
        (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := rfl
    have hcard1 : ((E1 j A x q).card : ℝ) ≤
        |C1| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
      calc
        ((E1 j A x q).card : ℝ)
            ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := h1.1
        _ = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
        _ ≤ |C1| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C1) hKcard
    have hcard2 : ((E2 j A x q).card : ℝ) ≤
        |C2| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
      calc
        ((E2 j A x q).card : ℝ)
            ≤ C2 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := h2.1
        _ = C2 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
        _ ≤ |C2| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C2) hKcard
    calc
      ((E1 j A x q ∪ E2 j A x q).card : ℝ)
          ≤ ((E1 j A x q).card : ℝ) + ((E2 j A x q).card : ℝ) := hcard_real
      _ ≤ |C1| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) +
            |C2| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            add_le_add hcard1 hcard2
      _ = (|C1| + |C2|) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ C * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            mul_le_mul_of_nonneg_right hsum_abs hKcard
      _ = C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · let F : DirichletCharacter ℂ q → ℝ := fun χ =>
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
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)
    let P : DirichletCharacter ℂ q → Prop := fun χ => χ (-1 : ZMod q) = 1
    let sU : Finset (DirichletCharacter ℂ q) :=
      ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
        (E1 j A x q ∪ E2 j A x q)).filter (· ≠ 1)
    let s1 : Finset (DirichletCharacter ℂ q) :=
      ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1 j A x q).filter (· ≠ 1)
    let s2 : Finset (DirichletCharacter ℂ q) :=
      ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2 j A x q).filter (· ≠ 1)
    have hF_nonneg : ∀ χ, 0 ≤ F χ := by
      intro χ
      have hT : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg t))
    have hsU1 : sU ⊆ s1 := by
      intro χ hχ
      simp only [sU, s1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hχ ⊢
      exact ⟨hχ.1.1, hχ.2⟩
    have hsU2 : sU ⊆ s2 := by
      intro χ hχ
      simp only [sU, s2, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hχ ⊢
      exact ⟨hχ.1.2, hχ.2⟩
    have hsub1 : sU.filter P ⊆ s1.filter P := Finset.filter_subset_filter P hsU1
    have hsub2 : sU.filter (fun χ => ¬ P χ) ⊆ s2.filter (fun χ => ¬ P χ) :=
      Finset.filter_subset_filter (fun χ => ¬ P χ) hsU2
    have hEven : ∑ χ ∈ sU.filter P, F χ ≤ |C1| *
        ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by
      have hmono : ∑ χ ∈ sU.filter P, F χ ≤ ∑ χ ∈ s1.filter P, F χ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun χ _ _ => hF_nonneg χ)
      have hsum1 : ∑ χ ∈ s1.filter P, F χ ≤ C1 *
          (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := h1.2
      calc
        ∑ χ ∈ sU.filter P, F χ ≤ ∑ χ ∈ s1.filter P, F χ := hmono
        _ ≤ C1 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') := hsum1
        _ = C1 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')) := by ring
        _ ≤ |C1| * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')) :=
              mul_le_mul_of_nonneg_right (le_abs_self C1) hKint
    have hOdd : ∑ χ ∈ sU.filter (fun χ => ¬ P χ), F χ ≤ |C2| *
        ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by
      have hmono : ∑ χ ∈ sU.filter (fun χ => ¬ P χ), F χ ≤
            ∑ χ ∈ s2.filter (fun χ => ¬ P χ), F χ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun χ _ _ => hF_nonneg χ)
      have hsum2 : ∑ χ ∈ s2.filter (fun χ => ¬ P χ), F χ ≤ C2 *
          (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := h2.2
      calc
        ∑ χ ∈ sU.filter (fun χ => ¬ P χ), F χ ≤
              ∑ χ ∈ s2.filter (fun χ => ¬ P χ), F χ := hmono
        _ ≤ C2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') := hsum2
        _ = C2 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')) := by ring
        _ ≤ |C2| * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')) :=
              mul_le_mul_of_nonneg_right (le_abs_self C2) hKint
    have hsplit := Finset.sum_filter_add_sum_filter_not sU P F
    change ∑ χ ∈ sU, F χ ≤ C *
      (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A')
    calc
      ∑ χ ∈ sU, F χ =
          ∑ χ ∈ sU.filter P, F χ + ∑ χ ∈ sU.filter (fun χ => ¬ P χ), F χ := hsplit.symm
      _ ≤ |C1| * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) +
          |C2| * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) := add_le_add hEven hOdd
      _ = (|C1| + |C2|) *
          ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) := by ring
      _ ≤ C * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right hsum_abs hKint
      _ = C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d

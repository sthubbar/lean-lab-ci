/-
Split of the open leaf upK_split_one_group_51 of LeanLab.BHP1997.SPLIT_upK_box_51.
The target statement is kept unchanged; the old declaration is neither imported nor used.

One fixed arrangement g other than 1, 3, 5, 7 is bounded on the symmetric t interval.
The interval is cut at zero into its negative half and its positive half.

* Leaf 1 is the exceptional set size estimate together with the estimate on the negative half interval.
* Leaf 2 is the exceptional set size estimate together with the estimate on the positive half interval.

The assembly takes the union of the two exceptional families. The union keeps the size estimate
because both families have the same size bound, and the sum over characters outside the union is at
most the sum outside each half family, so the two half estimates add.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upK_box_51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: first half of the single arrangement estimate. For one fixed arrangement g not equal to
1, 3, 5 or 7, this gives an exceptional family with the same size estimate as the target, and the
mean square integral estimate over the negative half interval from minus x to the power 11/20 plus
epsilon up to zero. Non-vacuous: at q = 1 the sum over nonprincipal characters is empty, and at a
box with no prime factors the coefficient is zero. -/
theorem upK_split_one_group_51_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (g : Fin 12) (hg1 : g ≠ 1) (hg3 : g ≠ 3) (hg5 : g ≠ 5) (hg7 : g ≠ 7)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..0,
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')  := by
  sorry

/-- LEAF: second half of the single arrangement estimate. For one fixed arrangement g not equal
to 1, 3, 5 or 7, this gives an exceptional family with the same size estimate as the target, and
the mean square integral estimate over the positive half interval from zero up to x to the power
11/20 plus epsilon. Non-vacuous: at q = 1 the sum over nonprincipal characters is empty. -/
theorem upK_split_one_group_51_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (g : Fin 12) (hg1 : g ≠ 1) (hg3 : g ≠ 3) (hg5 : g ≠ 5) (hg7 : g ≠ 7)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in 0..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')  := by
  sorry

private theorem upK_merge_two_halves
    (q : ℕ) (E1 E2 : Finset (DirichletCharacter ℂ q))
    (f : DirichletCharacter ℂ q → ℝ → ℝ)
    {a b C1 C2 K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hcard1 : (E1.card : ℝ) ≤ C1 * K)
    (hcard2 : (E2.card : ℝ) ≤ C2 * K)
    (hintneg : ∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (f χ) volume a 0)
    (hintpos : ∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (f χ) volume 0 b)
    (hnonnegneg : ∀ χ : DirichletCharacter ℂ q, 0 ≤ ∫ t in a..0, f χ t)
    (hnonnegpos : ∀ χ : DirichletCharacter ℂ q, 0 ≤ ∫ t in 0..b, f χ t)
    (hneg : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1).filter (· ≠ 1),
        ∫ t in a..0, f χ t ≤ C1 * R)
    (hpos : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2).filter (· ≠ 1),
        ∫ t in 0..b, f χ t ≤ C2 * R) :
    ((E1 ∪ E2).card : ℝ) ≤ (max (2 * (|C1| + |C2|)) 1) * K ∧
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1),
        ∫ t in a..b, f χ t ≤ (max (2 * (|C1| + |C2|)) 1) * R := by
  classical
  set C0 := |C1| + |C2| with hC0def
  set C := max (2 * C0) 1 with hCdef
  have hC0nn : 0 ≤ C0 := add_nonneg (abs_nonneg C1) (abs_nonneg C2)
  have hC0le : C0 ≤ C := by
    have h : C0 ≤ 2 * C0 := by linarith
    exact le_trans h (le_max_left _ _)
  have h2C0le : 2 * C0 ≤ C := le_max_left _ _
  have hC1C0 : C1 ≤ C0 := by
    have h := le_abs_self C1
    have h2 := abs_nonneg C2
    linarith
  have hC2C0 : C2 ≤ C0 := by
    have h := le_abs_self C2
    have h2 := abs_nonneg C1
    linarith
  have hsumC : C1 + C2 ≤ C0 := by
    have h1 := le_abs_self C1
    have h2 := le_abs_self C2
    linarith
  constructor
  · calc ((E1 ∪ E2).card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by
          exact_mod_cast Finset.card_union_le E1 E2
      _ ≤ C1 * K + C2 * K := add_le_add hcard1 hcard2
      _ = (C1 + C2) * K := by ring
      _ ≤ C0 * K := mul_le_mul_of_nonneg_right hsumC hK
      _ ≤ C * K := mul_le_mul_of_nonneg_right hC0le hK
  · have hsum_expand :
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1),
          ∫ t in a..b, f χ t =
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1),
          ∫ t in a..0, f χ t) +
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1),
          ∫ t in 0..b, f χ t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun χ _ => ?_
      exact (intervalIntegral.integral_add_adjacent_intervals (hintneg χ) (hintpos χ)).symm
    rw [hsum_expand]
    have hsub1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1) ⊆
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1).filter (· ≠ 1) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hχ ⊢
      exact ⟨hχ.1.1, hχ.2⟩
    have hsub2 : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1) ⊆
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2).filter (· ≠ 1) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hχ ⊢
      exact ⟨hχ.1.2, hχ.2⟩
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun χ _ _ => hnonnegneg χ
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun χ _ _ => hnonnegpos χ
    have hneg_le : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1).filter (· ≠ 1),
        ∫ t in a..0, f χ t ≤ C0 * R :=
      le_trans hneg (mul_le_mul_of_nonneg_right hC1C0 hR)
    have hpos_le : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2).filter (· ≠ 1),
        ∫ t in 0..b, f χ t ≤ C0 * R :=
      le_trans hpos (mul_le_mul_of_nonneg_right hC2C0 hR)
    calc (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1),
            ∫ t in a..0, f χ t) +
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 ∪ E2)).filter (· ≠ 1),
            ∫ t in 0..b, f χ t)
        ≤ (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1).filter (· ≠ 1),
            ∫ t in a..0, f χ t) +
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2).filter (· ≠ 1),
            ∫ t in 0..b, f χ t) := add_le_add hle1 hle2
      _ ≤ C0 * R + C0 * R := add_le_add hneg_le hpos_le
      _ = (2 * C0) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right h2C0le hR

theorem upK_split_one_group_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (g : Fin 12) (hg1 : g ≠ 1) (hg3 : g ≠ 3) (hg5 : g ≠ 5) (hg7 : g ≠ 7)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') 
  := by
  classical
  obtain ⟨E1, hE1⟩ := upK_split_one_group_51_neg h4 h9 g hg1 hg3 hg5 hg7 hε hε8
  obtain ⟨E2, hE2⟩ := upK_split_one_group_51_pos h4 h9 g hg1 hg3 hg5 hg7 hε hε8
  refine ⟨fun A x q => E1 A x q ∪ E2 A x q, fun A hA A' hA' => ?_⟩
  obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
  obtain ⟨C2, hC2⟩ := hE2 A hA A' hA'
  refine ⟨max (2 * (|C1| + |C2|)) 1, fun x hx q hq hqQ => ?_⟩
  have hC1x : C1 ≤ x := by
    have h1 : C1 ≤ |C1| := le_abs_self C1
    have h2 : 0 ≤ |C2| := abs_nonneg C2
    have h3 : (0 : ℝ) ≤ |C1| + |C2| := add_nonneg (abs_nonneg C1) (abs_nonneg C2)
    have h4 : |C1| + |C2| ≤ 2 * (|C1| + |C2|) := by linarith
    have h5 : 2 * (|C1| + |C2|) ≤ max (2 * (|C1| + |C2|)) 1 := le_max_left _ _
    exact le_trans (by linarith) (le_trans h5 hx)
  have hC2x : C2 ≤ x := by
    have h1 : C2 ≤ |C2| := le_abs_self C2
    have h2 : 0 ≤ |C1| := abs_nonneg C1
    have h3 : (0 : ℝ) ≤ |C1| + |C2| := add_nonneg (abs_nonneg C1) (abs_nonneg C2)
    have h4 : |C1| + |C2| ≤ 2 * (|C1| + |C2|) := by linarith
    have h5 : 2 * (|C1| + |C2|) ≤ max (2 * (|C1| + |C2|)) 1 := le_max_left _ _
    exact le_trans (by linarith) (le_trans h5 hx)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have h1x := hC1 x hC1x q hq hqQ
  have h2x := hC2 x hC2x q hq hqQ
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQ1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
  have hdenpos : (0 : ℝ) < (q : ℝ) * (sieveQ ε x : ℝ) := mul_pos hqpos hQpos
  have hT0pos : 0 < x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ)) := div_pos hY0 hdenpos
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) *
      Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0 _)
  have hR0 : 0 ≤ (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) ^ 2) *
      Real.log x ^ (-A') := by
    have hX : 0 ≤ x ^ (11 / 20 + ε) /
        (x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) ^ 2 := by positivity
    exact mul_nonneg hX (Real.rpow_nonneg hL0 _)
  let K : ℝ := (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
  have hK' : 0 ≤ K := by simpa only [K] using hK
  constructor
  · have hC1C0 : C1 ≤ |C1| + |C2| := by linarith [le_abs_self C1, abs_nonneg C2]
    have hC2C0 : C2 ≤ |C1| + |C2| := by linarith [le_abs_self C2, abs_nonneg C1]
    have hnn : 0 ≤ |C1| + |C2| := add_nonneg (abs_nonneg C1) (abs_nonneg C2)
    have hC0card : C1 + C2 ≤ max (2 * (|C1| + |C2|)) 1 := by
      have hle2 : |C1| + |C2| ≤ 2 * (|C1| + |C2|) := by linarith
      have hlemax : 2 * (|C1| + |C2|) ≤ max (2 * (|C1| + |C2|)) 1 := le_max_left _ _
      linarith
    have hcardcalc : ((E1 A x q ∪ E2 A x q).card : ℝ) ≤
        max (2 * (|C1| + |C2|)) 1 * K := by
      calc ((E1 A x q ∪ E2 A x q).card : ℝ)
          ≤ (E1 A x q).card + (E2 A x q).card := by
            exact_mod_cast Finset.card_union_le (E1 A x q) (E2 A x q)
        _ ≤ C1 * K + C2 * K := add_le_add
            (by simpa only [K, mul_assoc] using h1x.1)
            (by simpa only [K, mul_assoc] using h2x.1)
        _ = (C1 + C2) * K := by ring
        _ ≤ max (2 * (|C1| + |C2|)) 1 * K :=
            mul_le_mul_of_nonneg_right hC0card hK'
    simpa only [K, mul_assoc] using hcardcalc
  · intro i
    let coeff : ℕ → ℝ := fun m =>
      ∑ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
              (p : ℝ) < (p1 : ℝ)),
          ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
                (p : ℝ) < (p2 : ℝ)),
            if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                (fun a b c : ℝ =>
                  upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                    (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                  ∀ j < g, ¬ upperPairRegion ε
                    (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                    (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                  (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                  (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                  (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
              then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0
    let f : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
      ‖∑ m ∈ rightInterval ε x, (((coeff m : ℝ) : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
        (((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) + t ^ 2)
    let R : ℝ := (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) ^ 2) *
      Real.log x ^ (-A')
    have hR' : 0 ≤ R := by simpa only [R] using hR0
    have hcard1 : ((E1 A x q).card : ℝ) ≤ C1 * K := by
      simpa only [K, mul_assoc] using h1x.1
    have hcard2 : ((E2 A x q).card : ℝ) ≤ C2 * K := by
      simpa only [K, mul_assoc] using h2x.1
    have hs : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
      intro m hm
      have h := Finset.mem_Ioc.mp (by simpa only [rightInterval] using hm)
      omega
    have hintneg : ∀ χ : DirichletCharacter ℂ q,
        IntervalIntegrable (f χ) volume (-(x ^ (11 / 20 + ε))) 0 := by
      intro χ
      have hcont := upK_window_continuous (rightInterval ε x) hs
        (fun m : ℕ => (coeff m : ℂ) * χ (m : ZMod q))
        (T0 := x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) hT0pos
      have heq : (fun t : ℝ => ‖∑ m ∈ rightInterval ε x,
          (((coeff m : ℂ) * χ (m : ZMod q)) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) ^ 2 + t ^ 2)) = f χ := by
        funext t
        simp only [f]
      have hcont' : Continuous (f χ) := by
        rw [← heq]
        exact hcont
      exact hcont'.intervalIntegrable _ _
    have hintpos : ∀ χ : DirichletCharacter ℂ q,
        IntervalIntegrable (f χ) volume 0 (x ^ (11 / 20 + ε)) := by
      intro χ
      have hcont := upK_window_continuous (rightInterval ε x) hs
        (fun m : ℕ => (coeff m : ℂ) * χ (m : ZMod q))
        (T0 := x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) hT0pos
      have heq : (fun t : ℝ => ‖∑ m ∈ rightInterval ε x,
          (((coeff m : ℂ) * χ (m : ZMod q)) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ))) ^ 2 + t ^ 2)) = f χ := by
        funext t
        simp only [f]
      have hcont' : Continuous (f χ) := by
        rw [← heq]
        exact hcont
      exact hcont'.intervalIntegrable _ _
    have hnonnegneg : ∀ χ : DirichletCharacter ℂ q,
        0 ≤ ∫ t in (-(x ^ (11 / 20 + ε)))..0, f χ t := by
      intro χ
      refine intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_
      simp only [f]
      positivity
    have hnonnegpos : ∀ χ : DirichletCharacter ℂ q,
        0 ≤ ∫ t in 0..(x ^ (11 / 20 + ε)), f χ t := by
      intro χ
      refine intervalIntegral.integral_nonneg (le_of_lt hY0) fun t _ => ?_
      simp only [f]
      positivity
    have hneg : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1 A x q).filter (· ≠ 1),
        ∫ t in (-(x ^ (11 / 20 + ε)))..0, f χ t ≤ C1 * R := by
      simpa only [f, coeff, R, mul_assoc] using h1x.2 i
    have hpos : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2 A x q).filter (· ≠ 1),
        ∫ t in 0..(x ^ (11 / 20 + ε)), f χ t ≤ C2 * R := by
      simpa only [f, coeff, R, mul_assoc] using h2x.2 i
    have hres := upK_merge_two_halves q (E1 A x q) (E2 A x q) f hK' hR'
      hcard1 hcard2 hintneg hintpos hnonnegneg hnonnegpos hneg hpos
    simpa only [R, mul_assoc] using hres.2


end LeanLab.BHP1997.DecompC165d

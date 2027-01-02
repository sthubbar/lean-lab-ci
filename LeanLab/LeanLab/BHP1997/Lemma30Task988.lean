/- P0069 pages 43 to 49. Lemma 30 for the proof of Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30G1988
import LeanLab.BHP1997.SPLIT_l30s_G2_block
import LeanLab.Akeno2026.Decomp86

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b MeasureTheory

/-- CONDITIONAL on Theorem 4 and Lemma 9. The remainder in the truncated
Möbius expansion obeys display 5.1 for any selection of the divisors up to
the Lemma 34 cutoff. Pages 43 to 45 and 49. -/
theorem lemma34_remainder_display51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (keep : ℝ → ℕ → Bool) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) ∧
                    keep x n),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                    Decomp312a.truncatedMobiusWeight (m / n)
                      (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 2))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let cap (x : ℝ) := (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  let b (x : ℝ) (n : ℕ) := if keep x n then a x n else 0
  let rem (x : ℝ) (l : ℕ) := upperRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
    Decomp312a.truncatedMobiusWeight l (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 2))
  have hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    obtain ⟨C, hC⟩ := ha
    have hC0 : 0 ≤ C := by
      have h := hC 0 1
      simp at h
      exact (abs_nonneg _).trans h
    refine ⟨C, fun x n => ?_⟩
    by_cases hn : keep x n
    · simpa [b, hn] using hC x n
    · simpa [b, hn] using
        mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n.divisors.card) B)
  let Ix (x : ℝ) := Finset.range (Nat.log 2 ⌊2 * Y x⌋₊ + 1)
  let u (j : ℕ) (x : ℝ) (m : ℕ) := ∑ n ∈
    (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ cap x)).filter (fun n => Nat.log 2 n = j),
      b x n * rem x (m / n)
  let w (x : ℝ) (m : ℕ) := ∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ cap x ∧ keep x n),
    a x n * rem x (m / n)
  have hε1 : ε ≤ 9 / 20 := by norm_num at hε8 ⊢; linarith
  obtain ⟨C0, hC0⟩ := l34L_card hε hε1
  obtain ⟨E, hE⟩ := l30s_G2_block_split h4 h9 hε hε8 b hb
  refine l34L_sum (ε := ε) 2 Ix u w
    ⟨C0, fun x hx => by dsimp [Ix, Y]; rw [Finset.card_range]; push_cast; exact hC0 x hx⟩
    ⟨0, fun x _ m hm => ?_⟩ ⟨E, fun A hA A' hA' => ?_⟩
  · have hpart : (∑ j ∈ Ix x, u j x m) =
        ∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ cap x), b x n * rem x (m / n) := by
      exact Finset.sum_fiberwise_of_maps_to
        (fun n hn => l34L_mem hm (Nat.divisor_le (Finset.mem_filter.mp hn).1)) _
    rw [hpart]
    unfold w
    rw [← Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : keep x n <;> simp [b, hp]
  · obtain ⟨C, hC⟩ := hE A hA A' hA'
    exact ⟨C, fun x hx j _ q hq1 hqQ => hC x hx j q hq1 hqQ⟩

/-- CONDITIONAL on Theorem 4, Lemma 9 and the divisor-count power bound.
Pages 43 to 45 and 49. The full supported Lemma 34 coefficient has the
display 5.1 estimate by its truncated Möbius term and remainder. -/
theorem lemma34_rough_supported_display51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
    {ε B : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ)
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hcut : ∀ (x : ℝ) (n : ℕ), (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) → a x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, a x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) : ℝ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let bound (x : ℝ) := (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  let z (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let u (x : ℝ) (m : ℕ) := ∑ n ∈ m.divisors, a x n *
    Decomp312a.truncatedMobiusWeight (m / n) (z x) (x ^ (ε / 2))
  let v (x : ℝ) (m : ℕ) := ∑ n ∈ m.divisors, a x n *
    (upperRough (m / n) (z x) - Decomp312a.truncatedMobiusWeight (m / n) (z x) (x ^ (ε / 2)))
  let w (x : ℝ) (m : ℕ) := ∑ n ∈ m.divisors, a x n * upperRough (m / n) (z x)
  have hv (x : ℝ) (m : ℕ) :
      (∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ bound x),
        a x n * (upperRough (m / n) (z x) -
          Decomp312a.truncatedMobiusWeight (m / n) (z x) (x ^ (ε / 2)))) = v x m := by
    unfold v
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have h : bound x < (n : ℝ) := by
      apply lt_of_not_ge
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [hcut x n h, zero_mul]
  refine l34s_add (ε := ε) u v w ⟨0, fun x _ m _ => ?_⟩ ?_ ?_
  · unfold u v w
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · refine ⟨fun _ _ _ => ∅, fun A hA A' hA' => ?_⟩
    obtain ⟨C, hC0, hC⟩ := Lemma30.lemma34_truncated_display51 h9 hgrowth hε hε8 a ha hcut A' hA'
    refine ⟨max C (Real.exp 1), fun x hx q hq hqQ => ?_⟩
    have hxC := (le_max_left C (Real.exp 1)).trans hx
    have hxe := (le_max_right C (Real.exp 1)).trans hx
    have hx0 : 0 < x := (Real.exp_pos _).trans_le hxe
    have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
    constructor
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hh := hC x hxC q hq hqQ
      simp only [Finset.sdiff_empty]
      refine hh.trans ?_
      have hfactor : 0 ≤ (Y x / (Y x / ((q : ℝ) * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by dsimp [Y]; positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfactor
  · dsimp only [bound, Y, z] at hv
    simpa only [Bool.coe_sort_true, and_true, hv] using
      lemma34_remainder_display51 h4 h9 hε hε8 a ha (fun _ _ => true)

/-- CONDITIONAL on Theorem 4 and Lemma 9. Pages 43 to 45 and 49.
Any restriction of the Lemma 34 divisor weight whose retained indices
stay below the paper's cutoff satisfies display 5.1. -/
theorem lemma34_rough_cut_of_bound (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (keep : ℝ → ℕ → Prop)
    (hkeep : ∀ (x : ℝ) (n : ℕ), 1 ≤ x → keep x n →
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (keep x),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let b (x : ℝ) (n : ℕ) := if 1 ≤ x ∧ keep x n then a x n else 0
  have hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    obtain ⟨C, hC⟩ := ha
    have hC0 : 0 ≤ C := by
      have h := hC 0 1
      simp at h
      exact (abs_nonneg _).trans h
    refine ⟨C, fun x n => ?_⟩
    by_cases hp : 1 ≤ x ∧ keep x n
    · simpa [b, hp] using hC x n
    · simpa [b, hp] using mul_nonneg hC0
        (Real.rpow_nonneg (Nat.cast_nonneg n.divisors.card) B)
  have hsupp : ∀ (x : ℝ) (n : ℕ),
      (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) → b x n = 0 := by
    intro x n hn
    unfold b
    rw [ite_eq_right]
    rintro ⟨hx1, hp⟩
    exact not_lt_of_ge (hkeep x n hx1 hp) hn
  obtain ⟨E, hE⟩ := lemma34_rough_supported_display51 h4 h9
    (fun η hη => LeanLab.Akeno2026.Decomp86.card_divisors_le_rpow hη) hε hε8 b hb hsupp
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨max C 1, fun x hx q hq1 hqQ => ?_⟩
  have hxC := (le_max_left C 1).trans hx
  have hx1 := (le_max_right C 1).trans hx
  obtain ⟨hc, hI⟩ := hC x hxC q hq1 hqQ
  have hsum (m : ℕ) :
      (∑ n ∈ m.divisors.filter (keep x), a x n *
        upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) =
      ∑ n ∈ m.divisors, b x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : keep x n
    · rw [ite_eq_left hp, show b x n = a x n from ite_eq_left ⟨hx1, hp⟩]
    · rw [ite_eq_right hp, show b x n = 0 from ite_eq_right (fun h => hp h.2), zero_mul]
  have hL := Real.log_nonneg hx1
  refine ⟨hc.trans ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  · have hI' := hI.trans (show _ ≤ max C 1 * (Y x / (Y x / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') by
        gcongr
        exact le_max_left _ _)
    simpa only [← hsum, Y] using hI'

end LeanLab.BHP1997.DecompC165d

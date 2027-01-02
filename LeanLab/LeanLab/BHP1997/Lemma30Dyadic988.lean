/- P0069 pages 43 to 49. Lemma 30 for the proof of Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30G1988
import LeanLab.Akeno2026.Decomp86

namespace LeanLab.BHP1997.Lemma30

open Classical Complex MeasureTheory Filter DecompC165b

/-- CONDITIONAL on Lemma 9 and the divisor-count power bound.
Pages 43 to 45 and 49. A single constant in display 5.1 controls all
dyadic blocks of the truncated Möbius coefficient. -/
theorem lemma34_truncated_dyadic_display51_cutoff (h9 : MeanValue132.Lemma9)
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (Dcut : ℝ → ℝ) (hDcut : ∀ᶠ x : ℝ in atTop, 1 ≤ Dcut x ∧ Dcut x ≤ x ^ (ε / 2)) :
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
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ Dcut x),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  obtain ⟨C₀, hC₀⟩ := ha
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 0 1
    simp at h
    exact (abs_nonneg _).trans h
  refine ⟨fun _ _ _ _ => ∅, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC0, hC⟩ := lemma34_truncated_display51_cutoff h9 hgrowth (B := B) hε hε8 C₀ Dcut hDcut A' hA'
  refine ⟨max C (Real.exp 1), fun x hx j q hq hqQ => ?_⟩
  have hxC := (le_max_left C (Real.exp 1)).trans hx
  have hxe := (le_max_right C (Real.exp 1)).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxe
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let cap (x : ℝ) := (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  let b (x : ℝ) (n : ℕ) := if (n : ℝ) ≤ cap x ∧ Nat.log 2 n = j then a x n else 0
  have hb : ∀ x n, |b x n| ≤ C₀ * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    intro x n
    by_cases h : (n : ℝ) ≤ cap x ∧ Nat.log 2 n = j
    · simpa [b, h] using hC₀ x n
    · simpa [b, h] using mul_nonneg hC₀0 (Real.rpow_nonneg (Nat.cast_nonneg n.divisors.card) B)
  have hcut : ∀ (x : ℝ) (n : ℕ), cap x < (n : ℝ) → b x n = 0 := by
    intro x n h
    simp [b, not_le.mpr h]
  have hsum (m : ℕ) (f : ℕ → ℝ) :
      (∑ n ∈ (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ cap x)).filter
        (fun n => Nat.log 2 n = j), a x n * f n) =
        ∑ n ∈ m.divisors, b x n * f n := by
    rw [Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : (n : ℝ) ≤ cap x ∧ Nat.log 2 n = j
    · simp [b, h, h.1, h.2]
    · have h' : ¬ (Nat.log 2 n = j ∧ (n : ℝ) ≤ cap x) := fun hn => h hn.symm
      simp [b, h, h']
  constructor
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · simp only [Finset.sdiff_empty]
    have h := hC b hb hcut x hxC q hq hqQ
    have hfactor : 0 ≤ (Y x / (Y x / ((q : ℝ) * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') := by dsimp [Y]; positivity
    rw [mul_assoc] at h ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hfactor)
    simpa only [← hsum, cap, Y, Thm4.half] using h

/-- CONDITIONAL on Lemma 9 and the divisor-count power bound.
Pages 43 to 45 and 49. A single constant in display 5.1 controls all
dyadic blocks of the truncated Möbius coefficient. -/
theorem lemma34_truncated_dyadic_display51 (h9 : MeanValue132.Lemma9)
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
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
  apply lemma34_truncated_dyadic_display51_cutoff h9 hgrowth hε hε8 a ha (fun x => x ^ (ε / 2))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact ⟨Real.one_le_rpow hx (by linarith), le_rfl⟩

end LeanLab.BHP1997.Lemma30

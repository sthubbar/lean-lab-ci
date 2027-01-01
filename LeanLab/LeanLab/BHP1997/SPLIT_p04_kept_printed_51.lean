/-
Split of the sealed statement p04_kept_printed_51 into smaller leaves.
The cases are the dyadic split of the kept coefficient, the logarithmic box count,
the Cauchy Schwarz window inequality, and the one-box weighted moment estimate.
The assembly theorem p04_kept_printed_51_split has the exact target statement and is
proved from the new leaves without using the target theorem.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122KeptBoxes

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the Cauchy Schwarz step over a finite family of pieces inside the display 5.1 window integral: the integral of the squared norm of a sum of S many coefficient sequences divided by the weight is at most the cardinality of S times the sum of the individual integrals. This step absorbs a log power number of dyadic boxes because the exponent A is arbitrary. -/
theorem p04_kept_leaf_window_cs {ι : Type*} (S : Finset ι) (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ≠ 0) (c : ι → ℕ → ℂ) {T0 a b : ℝ} (hT : 0 < T0) (hab : a ≤ b) :
    ∫ t in a..b, ‖∑ m ∈ s, (∑ i ∈ S, c i m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T0 ^ 2 + t ^ 2) ≤
      (S.card : ℝ) * ∑ i ∈ S, ∫ t in a..b,
        ‖∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T0 ^ 2 + t ^ 2) := by
  exact upK_window_cs S s hs c hT hab

/-- LEAF: the box count estimate: the number of dyadic logarithm boxes for the three ordered prime factors below 2 times x to the power 11 over 20 plus epsilon is at most five times the logarithm of x once x is at least 3 and epsilon is in the tiny positive range. -/
theorem p04_kept_leaf_box_count {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 3 ≤ x) :
    ((Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Real.log x := by
  exact upK_box_count hε hε8 hx

/-- LEAF: the dyadic split identity for the kept coefficient: for m at most N, inserting the indicator that the three dyadic logarithm indices equal the box index i and summing over all boxes leaves the kept triple sum unchanged. -/
theorem p04_kept_leaf_dyadic (ε Y : ℝ) {N m : ℕ} (hm : m ≤ N) :
    upperKept ε Y m =
      ∑ i ∈ (Finset.range (Nat.log 2 N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1)) ×ˢ
          (Finset.range (Nat.log 2 N + 1)),
        (∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
                    (Real.log p3 / Real.log Y)
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) := by
  exact upK_kept_dyadic ε Y hm

/-- LEAF: the one-box weighted moment estimate for the kept coefficient: with the exceptional set family and its cardinality bound, every fixed dyadic box of the three ordered prime factors satisfies the printed display 5.1 integral bound with the printed prefactor. This is the single estimate left to the analytic moment input. -/
theorem p04_kept_leaf_box_estimate (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                        (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                        (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                    then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') := by
  sorry

/-- The assembly of the kept printed estimate from the four new leaves: dyadic split, box count, Cauchy Schwarz, and the one-box moment bound. -/
theorem p04_kept_printed_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤ C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := p04_kept_leaf_box_estimate h4 h9 hε hε8
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA (A' + 6) (by linarith)
  refine ⟨max (max C 3) (5 ^ 6 * max C 0), fun x hx q hq hqQ => ?_⟩
  have hxC : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hCout : 5 ^ 6 * max C 0 ≤ max (max C 3) (5 ^ 6 * max C 0) := le_max_right _ _
  have hCC : C ≤ max (max C 3) (5 ^ 6 * max C 0) := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨hcard, hbox⟩ := hC x hxC q hq hqQ
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hQ1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hqQpos : (0 : ℝ) < (q : ℝ) * (sieveQ ε x : ℝ) := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hQ1
    positivity
  have hT : 0 < x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ)) := div_pos hY0 hqQpos
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < Real.log x := by linarith
  have hW : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := by positivity
  refine ⟨le_trans hcard (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hL0.le _)), ?_⟩
  set K := Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1 with hKdef
  have hJ : ∀ m ∈ rightInterval ε x, m ≠ 0 ∧ m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := by
    intro m hm
    have h := Finset.mem_Ioc.mp hm
    exact ⟨by omega, h.2⟩
  have hrw : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ∑ m ∈ rightInterval ε x, (∑ i ∈ (Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K),
          (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    intro χ t
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [p04_kept_leaf_dyadic ε (x ^ (11 / 20 + ε)) (hJ m hm).2, ← Finset.sum_mul]
    push_cast
    rfl
  set P : ℝ := C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
    Real.log x ^ (-(A' + 6)) with hP
  have hcardB : (((Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K)).card : ℝ) =
      (K : ℝ) ^ 3 := by
    simp [Finset.card_product]; ring
  have hK : (K : ℝ) ≤ 5 * Real.log x := p04_kept_leaf_box_count hε hε8 hx3
  calc _ = ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (∑ i ∈ (Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K),
                  (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hrw χ t]
    _ ≤ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          (((Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K)).card : ℝ) *
          ∑ i ∈ (Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K),
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) :=
        Finset.sum_le_sum fun χ _ => p04_kept_leaf_window_cs _ _ (fun m hm => (hJ m hm).1) _ hT
          (neg_le_self hY0.le)
    _ = (((Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K)).card : ℝ) *
          ∑ i ∈ (Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K),
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (((Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K)).card : ℝ) *
          ∑ _i ∈ (Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K), P :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbox i) (Nat.cast_nonneg _)
    _ = (K : ℝ) ^ 3 * (K : ℝ) ^ 3 * P := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardB]; ring
    _ ≤ max (max C 3) (5 ^ 6 * max C 0) *
          (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
        have hsplit : Real.log x ^ (-(A' + 6)) = Real.log x ^ (-A') * (Real.log x ^ 6)⁻¹ := by
          rw [show -(A' + 6) = -A' + -6 by ring, Real.rpow_add hL0, Real.rpow_neg hL0.le (6 : ℝ),
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hLA : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hL0.le _
        have hL6 : 0 < Real.log x ^ 6 := by positivity
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        have hK6 : (K : ℝ) ^ 3 * (K : ℝ) ^ 3 ≤ 5 ^ 6 * Real.log x ^ 6 := by
          have := pow_le_pow_left₀ hK0 hK 6
          calc (K : ℝ) ^ 3 * (K : ℝ) ^ 3 = (K : ℝ) ^ 6 := by ring
            _ ≤ (5 * Real.log x) ^ 6 := this
            _ = 5 ^ 6 * Real.log x ^ 6 := by ring
        have hPle : P ≤ max C 0 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            (Real.log x ^ (-A') * (Real.log x ^ 6)⁻¹) := by
          rw [hP, hsplit]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
            (mul_nonneg hLA (inv_nonneg.mpr hL6.le))
        have hM0 : 0 ≤ max C 0 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            (Real.log x ^ (-A') * (Real.log x ^ 6)⁻¹) :=
          mul_nonneg (mul_nonneg (le_max_right _ _) hW) (mul_nonneg hLA (inv_nonneg.mpr hL6.le))
        calc (K : ℝ) ^ 3 * (K : ℝ) ^ 3 * P
            ≤ (K : ℝ) ^ 3 * (K : ℝ) ^ 3 * (max C 0 *
                (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
                (Real.log x ^ (-A') * (Real.log x ^ 6)⁻¹)) :=
              mul_le_mul_of_nonneg_left hPle (by positivity)
          _ ≤ (5 ^ 6 * Real.log x ^ 6) * (max C 0 *
                (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
                (Real.log x ^ (-A') * (Real.log x ^ 6)⁻¹)) :=
              mul_le_mul_of_nonneg_right hK6 hM0
          _ = (5 ^ 6 * max C 0) *
                (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
                Real.log x ^ (-A') := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCout hW) hLA

end LeanLab.BHP1997.DecompC165d

import LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Minor

/-!
Split of `leaf_kawada_display35` of `Decomp598Theorem6LeavesKawadaS136Minor`: the weighted mean
square of the minor arc integrals in Halupczok Theorem 2.2, display 2.4, adapted from Kawada
Theorem 2, display 3.5, with the argument of section 4 for `k = 2`.

Section 4 of the source proves the display in these steps, one leaf each:
* (4.1) Bessel's inequality in the `k` window: the sum of the squared `k` integrals is at most the
  integral of `|P2|^2 |P3|^2` over the minor arcs; LEAF `leaf_bessel_k_sum`.
* (4.2) to (4.4) the expansion of `|P2|^2` over the shift `r = p1 - p2`, which is a multiple of
  `q`, with the pair count `R_1(r;q,a) ≪ Y / q * log^2`; LEAF `leaf_pair_count_diagonal`.
* the two elementary summation steps, the weight `q` of the shifts `r ≡ 0 (mod q)` over `q ≤ Q`
  becoming the divisor weight `τ(r)`, and Cauchy Schwarz with that weight; LEAVES
  `leaf_divisor_rearrangement` and `leaf_cauchy_schwarz_divisor_weight`.
* Bessel's inequality in the shift `r`; LEAF `leaf_bessel_shift_sum`.
* `∑_{r ≤ Y} τ(r)^2 ≪ Y log^3`; LEAF `leaf_divisor_second_moment`.
* Lemma 2, the minor arc bound `max |P3| ≪ Y log^{-C}`, so that the fourth moment of `P3` on the
  minor arcs is `Y^2 log^{-2C}` times its second moment; LEAF `leaf_minor_fourth_moment`.
* `∫ |P3|^2 = ∑_{2X1 - X2 - Y < n ≤ 2X1 + 2Y - X2} Λ(n)^2 ≪ Y log`; LEAF `leaf_parseval_p3`.
Their product is `Y^3 log^{9/2 - C}`, at most `Y^3 log^{5 - C}` because `log Y` is at least `1`
on the range; the assembly spends the spare half log power there.

The assembly `leaf_kawada_display35_split` has the statement of `leaf_kawada_display35` byte for byte.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Minor

open Finset MeasureTheory
open scoped Classical
open LeanLab.Halupczok2012 LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawada

/-- LEAF: Bessel's inequality in the `k` window, Kawada display (4.1) for `k = 2`. The family
`α ↦ e(2kα)` is orthonormal on `unitDom X1`, an interval of length one, so the sum of the squared
projections of `P2 * P3` on the `k` in `kRange X1 Y` is at most the squared norm of `P2 * P3` on
the minor arcs. Strictly easier than the display: one inequality, no constant, no hypothesis. -/
theorem leaf_bessel_k_sum (A C X1 X2 Y : ℝ) (q2 : ℕ) (a2 : ℤ) :
    ∑ k ∈ kRange X1 Y, ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ^ 2
      ≤ ∫ α in unitDom X1 \ kMajor A C Y, ‖P2 X2 Y q2 a2 α‖ ^ 2 * ‖P3 X1 X2 Y α‖ ^ 2 := by
  sorry

/-- LEAF: Kawada displays (4.2) to (4.4) for `k = 2`. Expanding `|P2|^2` into the shifts
`r = p1 - p2` of the two primes, both `≡ a2 (q2)`, so only `r` divisible by `q2` occur, and
bounding the number of pairs with shift `r` by `≪ Y / q2 * log^2` turns the minor arc integral of
`|P2|^2 |P3|^2` into the divisor weighted sum of the shift coefficients. The power of `log` is the
square in (4.4), and `q2 ≤ Q2` is what makes `Y / q2` no loss against the weight `q2` outside. -/
theorem leaf_pair_count_diagonal (A ε : ℝ) (hε : 0 < ε) :
    ∃ K2 Y0 : ℝ, 0 < K2 ∧
    ∀ C B c1 c3 : ℝ, 0 < c1 → 0 < c3 → 0 < B → ∀ a2 : ℤ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∀ q2 : ℕ, 1 ≤ q2 → (q2 : ℝ) ≤ Q2 →
      ∫ α in unitDom X1 \ kMajor A C Y, ‖P2 X2 Y q2 a2 α‖ ^ 2 * ‖P3 X1 X2 Y α‖ ^ 2
        ≤ K2 * (Y * Real.log Y ^ (2 : ℝ)) / (q2 : ℝ) *
            ∑ r ∈ Icc 1 ⌊Y⌋₊,
              (if q2 ∣ r then
                ‖∫ α in unitDom X1 \ kMajor A C Y,
                  ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖
              else 0) := by
  sorry

/-- LEAF: the elementary summation of Kawada (4.5): the shifts `r` divisible by `q`, counted over
`q` in `Icc 1 N` with the weight `q` on the outside, cost at most the divisor weight `τ(r)` per
shift, since the divisors of a positive `r` are at most its divisor count. -/
theorem leaf_divisor_rearrangement (N R : ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 R, (if q ∣ r then f r else 0)
      ≤ ∑ r ∈ Icc 1 R, ((Nat.divisors r).card : ℝ) * f r := by
  sorry

/-- LEAF: Cauchy Schwarz with the divisor weight of Kawada (4.5), `∑ τ(r) |c(r)| ≤
(∑ τ(r)^2)^{1/2} (∑ |c(r)|^2)^{1/2}`, in the square root form used by the assembly. -/
theorem leaf_cauchy_schwarz_divisor_weight (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ s, ((Nat.divisors r).card : ℝ) * f r
      ≤ Real.sqrt (∑ r ∈ s, ((Nat.divisors r).card : ℝ) ^ 2) *
          Real.sqrt (∑ r ∈ s, f r ^ 2) := by
  sorry

/-- LEAF: Bessel's inequality in the shift `r`. The family `α ↦ e(-rα)` is orthonormal on
`unitDom X1`, so the squared shift coefficients of `|P3|^2` sum to at most the squared norm of
`|P3|^2`, that is the fourth moment of `P3` on the minor arcs, as in the second half of Kawada
(4.5). Strictly easier than the display: one inequality, no constant, no hypothesis. -/
theorem leaf_bessel_shift_sum (A C X1 X2 Y : ℝ) :
    Real.sqrt (∑ r ∈ Icc 1 ⌊Y⌋₊,
        ‖∫ α in unitDom X1 \ kMajor A C Y,
          ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖ ^ 2)
      ≤ Real.sqrt (∫ α in unitDom X1 \ kMajor A C Y, ‖P3 X1 X2 Y α‖ ^ 4) := by
  sorry

/-- LEAF: the divisor function second moment `∑_{r ≤ Y} τ(r)^2 ≪ Y log^3` of Kawada (4.5), in the
square root form used by the assembly. -/
theorem leaf_divisor_second_moment :
    ∃ K6 Y0 : ℝ, 0 < K6 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      Real.sqrt (∑ r ∈ Icc 1 ⌊Y⌋₊, ((Nat.divisors r).card : ℝ) ^ 2)
        ≤ K6 * Y ^ (1 / 2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ) := by
  sorry

/-- LEAF: Kawada Lemma 2, the minor arc bound for the prime exponential sum, in the form the
display uses: `‖P3‖ ≪ Y log^{-C}` on `unitDom X1 \ kMajor A C Y`, so the fourth moment of `P3`
there is `Y^2 log^{-2C}` times its second moment on the whole unit interval. The major arcs of
`kMajor A C Y` have `Q1 = log^C` and `Δ = Y^{-1} log^{2A + 2C + 2}`, exactly the ranges Lemma 2
needs. This is the one analytic input of the display that is not Bessel or a count. -/
theorem leaf_minor_fourth_moment (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (C : ℝ) :
    ∃ K4 Y0 : ℝ, 0 < K4 ∧ ∀ c1 : ℝ, 0 < c1 →
    ∀ X1 X2 Y : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      Real.sqrt (∫ α in unitDom X1 \ kMajor A C Y, ‖P3 X1 X2 Y α‖ ^ 4)
        ≤ K4 * Y * Real.log Y ^ (-C) *
            Real.sqrt (∫ α in unitDom X1, ‖P3 X1 X2 Y α‖ ^ 2) := by
  sorry

/-- LEAF: Parseval for `P3`, `∫ |P3|^2 = ∑_{n in the window} Λ(n)^2 ≪ Y log`, with the window of
length `3Y` and `log(2X1 + 2Y) ≪ log Y` on the range `X1^{2/3 + ε} ≪ Y ≤ X1`. -/
theorem leaf_parseval_p3 (ε : ℝ) (hε : 0 < ε) :
    ∃ K5 Y0 : ℝ, 0 < K5 ∧ ∀ c1 : ℝ, 0 < c1 →
    ∀ X1 X2 Y : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      Real.sqrt (∫ α in unitDom X1, ‖P3 X1 X2 Y α‖ ^ 2)
        ≤ K5 * Y ^ (1 / 2 : ℝ) * Real.log Y ^ (1 : ℝ) := by
  sorry


/-- Assembly: `leaf_kawada_display35` from the eight leaves above. Statement identical to
`Decomp598Theorem6LeavesKawadaS136Minor.leaf_kawada_display35`. -/
theorem leaf_kawada_display35_split :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (q2 : ℝ) * ∑ k ∈ kRange X1 Y,
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ^ 2 ≤
          K * Y ^ 3 * Real.log Y ^ (5 - C)  := by
  intro A ε hA hε
  obtain ⟨K2, Y2, hK2, hP⟩ := leaf_pair_count_diagonal A ε hε
  obtain ⟨K6, Y6, hK6, hD⟩ := leaf_divisor_second_moment
  refine ⟨0, fun C _ => ?_⟩
  obtain ⟨K4, Y4, hK4, hM⟩ := leaf_minor_fourth_moment A ε hA hε C
  refine ⟨1, one_pos, fun c1 c3 hc1 hc3 a2 => ?_⟩
  obtain ⟨K5, Y5, hK5, hE⟩ := leaf_parseval_p3 ε hε
  refine ⟨K2 * K6 * K4 * K5,
    max (max (max Y2 Y4) (max Y5 Y6)) (max (Real.exp 1) 1), ?_⟩
  intro X1 X2 Y Q2 hY0 e1 e2 e3 e4 hQ1 hQ2
  have hYB : max (max Y2 Y4) (max Y5 Y6) ≤ Y :=
    le_trans (le_max_left (max (max Y2 Y4) (max Y5 Y6)) (max (Real.exp 1) 1)) hY0
  have hYE : max (Real.exp 1) 1 ≤ Y :=
    le_trans (le_max_right (max (max Y2 Y4) (max Y5 Y6)) (max (Real.exp 1) 1)) hY0
  have hY2 : Y2 ≤ Y :=
    le_trans (le_trans (le_max_left Y2 Y4) (le_max_left (max Y2 Y4) (max Y5 Y6))) hYB
  have hY4 : Y4 ≤ Y :=
    le_trans (le_trans (le_max_right Y2 Y4) (le_max_left (max Y2 Y4) (max Y5 Y6))) hYB
  have hY5 : Y5 ≤ Y :=
    le_trans (le_trans (le_max_left Y5 Y6) (le_max_right (max Y2 Y4) (max Y5 Y6))) hYB
  have hY6 : Y6 ≤ Y :=
    le_trans (le_trans (le_max_right Y5 Y6) (le_max_right (max Y2 Y4) (max Y5 Y6))) hYB
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_left (Real.exp 1) 1) hYE
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hY1 : 1 ≤ Y := le_trans (by have h := Real.add_one_le_exp 1; linarith) hYe
  have hL1 : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hLpos : 0 < Real.log Y := by linarith
  have hL2 : 0 ≤ Real.log Y ^ (2 : ℝ) := Real.rpow_nonneg hLpos.le 2
  have hQpos : (0 : ℝ) < Q2 := by linarith
  have hYcomb : Y * Y ^ (1 / 2 : ℝ) * Y * Y ^ (1 / 2 : ℝ) = Y ^ 3 := by
    have h1 : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hYpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc Y * Y ^ (1 / 2 : ℝ) * Y * Y ^ (1 / 2 : ℝ)
        = Y * Y * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
      _ = Y * Y * Y := by rw [h1]
      _ = Y ^ 3 := by ring
  have hLcomb : Real.log Y ^ (2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ) * Real.log Y ^ (-C) *
        Real.log Y ^ (1 : ℝ) = Real.log Y ^ (9 / 2 - C) := by
    have ha : Real.log Y ^ (2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ) = Real.log Y ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_add hLpos, show (2 : ℝ) + 3 / 2 = 7 / 2 by norm_num]
    have hb : Real.log Y ^ (-C) * Real.log Y ^ (1 : ℝ) = Real.log Y ^ (-C + 1) := by
      rw [← Real.rpow_add hLpos]
    calc Real.log Y ^ (2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ) * Real.log Y ^ (-C) *
          Real.log Y ^ (1 : ℝ)
        = (Real.log Y ^ (2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ)) *
            (Real.log Y ^ (-C) * Real.log Y ^ (1 : ℝ)) := by ring
      _ = Real.log Y ^ (7 / 2 : ℝ) * Real.log Y ^ (-C + 1) := by rw [ha, hb]
      _ = Real.log Y ^ (9 / 2 - C) := by
        rw [← Real.rpow_add hLpos, show (7 / 2 : ℝ) + (-C + 1) = 9 / 2 - C by ring]
  have hstep : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊,
      (q2 : ℝ) * ∑ k ∈ kRange X1 Y,
          ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ^ 2
        ≤ K2 * (Y * Real.log Y ^ (2 : ℝ)) *
            ∑ r ∈ Icc 1 ⌊Y⌋₊,
              (if q2 ∣ r then
                ‖∫ α in unitDom X1 \ kMajor A C Y,
                  ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖
              else 0) := by
    intro q2 hq
    obtain ⟨hq1, hqN⟩ := mem_Icc.mp hq
    have hqpos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq1
    have hqne : (q2 : ℝ) ≠ 0 := ne_of_gt hqpos
    have hqQ : (q2 : ℝ) ≤ Q2 := le_trans (by exact_mod_cast hqN) (Nat.floor_le hQpos.le)
    calc (q2 : ℝ) * ∑ k ∈ kRange X1 Y,
          ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ^ 2
        ≤ (q2 : ℝ) * ∫ α in unitDom X1 \ kMajor A C Y,
            ‖P2 X2 Y q2 a2 α‖ ^ 2 * ‖P3 X1 X2 Y α‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (leaf_bessel_k_sum A C X1 X2 Y q2 a2) hqpos.le
      _ ≤ (q2 : ℝ) * (K2 * (Y * Real.log Y ^ (2 : ℝ)) / (q2 : ℝ) *
            ∑ r ∈ Icc 1 ⌊Y⌋₊,
              (if q2 ∣ r then
                ‖∫ α in unitDom X1 \ kMajor A C Y,
                  ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖
              else 0)) :=
          mul_le_mul_of_nonneg_left
            (hP C 1 c1 c3 hc1 hc3 one_pos a2 X1 X2 Y Q2 hY2 e1 e2 e3 e4 hQ1 hQ2 q2 hq1 hqQ)
            hqpos.le
      _ = K2 * (Y * Real.log Y ^ (2 : ℝ)) *
            ∑ r ∈ Icc 1 ⌊Y⌋₊,
              (if q2 ∣ r then
                ‖∫ α in unitDom X1 \ kMajor A C Y,
                  ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖
              else 0) := by
          field_simp
  calc ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (q2 : ℝ) * ∑ k ∈ kRange X1 Y,
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ^ 2
      ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, K2 * (Y * Real.log Y ^ (2 : ℝ)) *
          ∑ r ∈ Icc 1 ⌊Y⌋₊,
            (if q2 ∣ r then
              ‖∫ α in unitDom X1 \ kMajor A C Y,
                ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖
            else 0) := sum_le_sum hstep
    _ = K2 * (Y * Real.log Y ^ (2 : ℝ)) *
          ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ r ∈ Icc 1 ⌊Y⌋₊,
            (if q2 ∣ r then
              ‖∫ α in unitDom X1 \ kMajor A C Y,
                ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖
            else 0) := by rw [Finset.mul_sum]
    _ ≤ K2 * (Y * Real.log Y ^ (2 : ℝ)) *
          ∑ r ∈ Icc 1 ⌊Y⌋₊, ((Nat.divisors r).card : ℝ) *
            ‖∫ α in unitDom X1 \ kMajor A C Y,
              ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖ :=
        mul_le_mul_of_nonneg_left
          (leaf_divisor_rearrangement ⌊Q2⌋₊ ⌊Y⌋₊ _
            (fun r => norm_nonneg _)) (by positivity)
    _ ≤ K2 * (Y * Real.log Y ^ (2 : ℝ)) *
          (Real.sqrt (∑ r ∈ Icc 1 ⌊Y⌋₊, ((Nat.divisors r).card : ℝ) ^ 2) *
            Real.sqrt (∑ r ∈ Icc 1 ⌊Y⌋₊,
              ‖∫ α in unitDom X1 \ kMajor A C Y,
                ((‖P3 X1 X2 Y α‖ ^ 2 : ℝ) : ℂ) * eA (-(r : ℝ) * α)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (leaf_cauchy_schwarz_divisor_weight _ _) (by positivity)
    _ ≤ K2 * (Y * Real.log Y ^ (2 : ℝ)) *
          ((K6 * Y ^ (1 / 2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ)) *
            (K4 * Y * Real.log Y ^ (-C) *
              (K5 * Y ^ (1 / 2 : ℝ) * Real.log Y ^ (1 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul (hD Y hY6) ?_ (Real.sqrt_nonneg _) (by positivity)
        refine (leaf_bessel_shift_sum A C X1 X2 Y).trans ?_
        refine (hM c1 hc1 X1 X2 Y hY4 e1 e2 e3 e4).trans ?_
        exact mul_le_mul_of_nonneg_left (hE c1 hc1 X1 X2 Y hY5 e1 e2 e3 e4) (by positivity)
    _ = (K2 * K6 * K4 * K5) * (Y * Y ^ (1 / 2 : ℝ) * Y * Y ^ (1 / 2 : ℝ)) *
          (Real.log Y ^ (2 : ℝ) * Real.log Y ^ (3 / 2 : ℝ) * Real.log Y ^ (-C) *
            Real.log Y ^ (1 : ℝ)) := by ring
    _ = (K2 * K6 * K4 * K5) * Y ^ 3 * Real.log Y ^ (9 / 2 - C) := by
        rw [hYcomb, hLcomb]
    _ ≤ (K2 * K6 * K4 * K5) * Y ^ 3 * Real.log Y ^ (5 - C) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)

end LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Minor

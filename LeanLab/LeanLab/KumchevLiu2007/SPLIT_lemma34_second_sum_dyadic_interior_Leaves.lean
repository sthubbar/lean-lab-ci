/-
Kumchev and Liu 2007, P0088, page 11 Lemma 3.4 and page 15, the paragraph
after display 52. Leaves for the two open declarations
`leaf_interior_left_half` and `leaf_interior_right_half` of
`SPLIT_lemma34_second_sum_dyadic`.

The reduction `leaf_interior_left_half_of_core` of `InteriorHalvesAux` already
cuts each leaf down to its core: eps below 1/6 and H below Y (log X)^(A/2),
Y = windowY X eps. Here each core is cut once more, at H = x, where x = Y / 4
on the left half and x = Y / 2 on the right half, so that the t range is the
dyadic range [x, 2 x] of Lemma 3.4.

* H at most x: Lemma 3.4 of page 11 with x, y = H, (m, k) = (p, m / p) and
  z = z1 = Y^(1/6 + eps/2), as the paper applies it on page 15. One HARD leaf
  per half states that instance with the hypotheses of Lemma 3.4 written with
  L = log x. Three MEDIUM leaves check those hypotheses from the hypotheses of
  the parent for large X: the size of the window, the comparison of the sieve
  cutoff z0 with x^(1/4) L^(-2B), and the range of z1. The transfer of the
  condition on alpha to display 41 is proved here.
* H between x and Y (log X)^(A/2): this band is outside the hypothesis
  y at most x of Lemma 3.4; one HARD leaf per half.

The assembly proves both parent statements from the leaves, byte identical.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 11 Lemma 3.4 applied on page 15 to the second sum of display 52,
with x = Y / 4, y = H, (m, k) = (p, m / p), a_p the indicator of the primes of one
dyadic block between z1 and z0, and z = w, on the left half [Y / 4, Y / 2] of the t window,
which is the range [x, 2 x] of the lemma. The hypotheses are those of
Lemma 3.4 with L = log x: x^(1/2) at most y at most x, display 41, M at most
x^(1/4) L^(-2B) and 2 at most z at most y x^(-1/2) L^(-2B).
Class HARD. -/
theorem leaf_left_half_lemma34_instance (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ (squareWindow (Y)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  sorry

/-- LEAF: the band of H between x = Y / 4 and Y (log X)^(A/2), Y = windowY X eps,
on the left half [Y / 4, Y / 2] of the t window, for eps below 1/6. This band lies in the
written H range of the parent but outside the hypothesis y at most x of
P0088 page 11 Lemma 3.4 as applied on page 15; it needs a reduction to
y at most x, for example by cutting the short interval into pieces of length
at most x and using the Cauchy Schwarz inequality, with B large enough that
q stays below x L^(-B') for the B' of Lemma 3.4.
Class HARD. -/
theorem leaf_left_half_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H →
        H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

/-- LEAF: P0088 page 11 Lemma 3.4 applied on page 15 to the second sum of display 52,
with x = Y / 2, y = H, (m, k) = (p, m / p), a_p the indicator of the primes of one
dyadic block between z1 and z0, and z = w, on the right half [Y / 2, Y] of the t window,
which is the range [x, 2 x] of the lemma. The hypotheses are those of
Lemma 3.4 with L = log x: x^(1/2) at most y at most x, display 41, M at most
x^(1/4) L^(-2B) and 2 at most z at most y x^(-1/2) L^(-2B). On this half t + H may pass Y, so the sum keeps the summation
condition m^2 below Y, which Lemma 3.4 removes with the variant
U at most mk below U' of Lemma 3.3 of page 10.
Class HARD. -/
theorem leaf_right_half_lemma34_instance (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ (squareWindow (Y)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  sorry

/-- LEAF: the band of H between x = Y / 2 and Y (log X)^(A/2), Y = windowY X eps,
on the right half [Y / 2, Y] of the t window, for eps below 1/6. This band lies in the
written H range of the parent but outside the hypothesis y at most x of
P0088 page 11 Lemma 3.4 as applied on page 15; it needs a reduction to
y at most x, for example by cutting the short interval into pieces of length
at most x and using the Cauchy Schwarz inequality, with B large enough that
q stays below x L^(-B') for the B' of Lemma 3.4.
Class HARD. -/
theorem leaf_right_half_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 2 < H →
        H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        (∫ t in (windowY X ε / 2)..(windowY X ε),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry
/-- Lab lemma: for s > 0 and c > 0 the quotient x ^ s / c passes any bound K. -/
private lemma exists_rpow_div_ge (s c K : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → K ≤ X ^ s / c := by
  refine ⟨max 1 ((max K 0 * c + 1) ^ (1 / s)), le_max_left _ _, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : (max K 0 * c + 1) ^ (1 / s) ≤ X := (le_max_right _ _).trans hX
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hM1 : 0 ≤ max K 0 * c + 1 := by nlinarith
  have hstep : max K 0 * c + 1 ≤ X ^ s := by
    calc max K 0 * c + 1 = ((max K 0 * c + 1) ^ (1 / s)) ^ s := by
          rw [one_div, Real.rpow_inv_rpow hM1 hs.ne']
      _ ≤ X ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hM1 _) hX2 hs.le
  have hcK : max K 0 * c ≤ X ^ s := by linarith
  have h2 : max K 0 * c / c = max K 0 := by
    rw [mul_div_cancel_right₀ (max K 0) hc.ne']
  calc K ≤ max K 0 := le_max_left _ _
    _ = max K 0 * c / c := h2.symm
    _ ≤ X ^ s / c := by gcongr

/-- Lab lemma: for 1/2 < s the log of x ^ s / c is eventually at least half the log of x,
the constant c being at least one. -/
private lemma eventually_log_half_le_log (s c : ℝ) (hs : 1 / 2 < s) (hc : 1 ≤ c) :
    ∀ᶠ X : ℝ in Filter.atTop, Real.log X / 2 ≤ Real.log (X ^ s / c) := by
  have hpos : 0 < s - 1 / 2 := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop (Real.log c / (s - 1 / 2))),
    Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hX0 : 0 < X := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hX0 s)) (ne_of_gt hc0),
    Real.log_rpow hX0]
  have h1 : Real.log c ≤ (s - 1 / 2) * Real.log X := by
    have h2 := mul_le_mul_of_nonneg_left hX hpos.le
    rw [mul_comm (s - 1 / 2) (Real.log c / (s - 1 / 2))] at h2
    rwa [div_mul_cancel₀ (Real.log c) hpos.ne'] at h2
  nlinarith

/-- LEAF: P0088 page 15, the size of the window Y = windowY X eps = X^(7/12 + eps/2)
of display 34 against x = Y / c, c between 2 and 4, for large X: x passes any
given x0, L = log x is positive, at most log X and at least half of log X, and
x^(1/2) is at most H for H at least X^(7/18 + eps). These are the conditions
x sufficiently large and x^(1/2) at most y of Lemma 3.4 of page 11, and the
comparison of L^(-A) with (log X)^(-A).
Class MEDIUM. -/
theorem leaf_window_basic (A ε c x0 : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) (hε6 : ε < 1 / 6)
    (hc2 : 2 ≤ c) (hc4 : c ≤ 4) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
      x0 ≤ windowY X ε / c ∧ 0 < Real.log (windowY X ε / c) ∧
      Real.log (windowY X ε / c) ≤ Real.log X ∧ Real.sqrt (windowY X ε / c) ≤ H ∧
      Real.log X ^ A ≤ (2 : ℝ) ^ A * Real.log (windowY X ε / c) ^ A := by
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hs : 0 < 7 / 12 + ε / 2 := by linarith
  have hs2 : 1 / 2 < 7 / 12 + ε / 2 := by linarith
  have hs1 : 7 / 12 + ε / 2 ≤ 1 := by linarith
  obtain ⟨X1, hX11, hX1⟩ := exists_rpow_div_ge (7 / 12 + ε / 2) c (max x0 1) hs hc0
  obtain ⟨X2, hX21, hX2⟩ := exists_rpow_div_ge (7 / 12 + ε / 2) c 2 hs hc0
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.1 (eventually_log_half_le_log _ _ hs2 hc1)
  have hTwo : (2 : ℝ) ≤ max (max X1 X2) (max X3 2) :=
    (le_max_right X3 2).trans (le_max_right (max X1 X2) (max X3 2))
  refine ⟨max (max X1 X2) (max X3 2), hTwo, ?_⟩
  intro X H hX hH
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2' : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3' : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX1n : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hXs : 0 < X ^ (7 / 12 + ε / 2) := Real.rpow_pos_of_pos hXpos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hX1 X hX1'
    simpa only [windowY] using (le_max_left x0 1).trans h
  · have h := hX2 X hX2'
    simp only [windowY]
    exact Real.log_pos (by linarith)
  · have hsX : X ^ (7 / 12 + ε / 2) ≤ X := by
      have h := Real.rpow_le_rpow_of_exponent_le hX1n hs1
      rwa [Real.rpow_one] at h
    have hdiv : X ^ (7 / 12 + ε / 2) / c ≤ X :=
      (div_le_self hXs.le hc1).trans hsX
    simp only [windowY]
    exact Real.log_le_log (by positivity) hdiv
  · have hstep1 : Real.sqrt (windowY X ε / c) ≤ X ^ (7 / 24 + ε / 4) := by
      have h1 : Real.sqrt (windowY X ε / c) ≤ Real.sqrt (windowY X ε) :=
        Real.sqrt_le_sqrt (div_le_self (by simp only [windowY]; positivity) hc1)
      have h2 : Real.sqrt (windowY X ε) ≤ X ^ (7 / 24 + ε / 4) := by
        have h3 : Real.sqrt (windowY X ε) = (X ^ (7 / 12 + ε / 2)) ^ (1 / 2 : ℝ) := by
          simp only [windowY, Real.sqrt_eq_rpow]
        rw [h3, ← Real.rpow_mul hXpos.le]
        have h4 : (7 / 12 + ε / 2) * (1 / 2) = 7 / 24 + ε / 4 := by ring
        rw [h4]
      exact h1.trans h2
    have hstep3 : X ^ (7 / 24 + ε / 4) ≤ X ^ (7 / 18 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1n (by linarith)
    linarith
  · have hhalf : Real.log X / 2 ≤ Real.log (windowY X ε / c) := by
      simpa only [windowY] using hX3 X hX3'
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX1n
    have h4 : 2 * (Real.log X / 2) = Real.log X := by ring
    have h2 : (2 * (Real.log X / 2)) ^ A = (2 : ℝ) ^ A * (Real.log X / 2) ^ A :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h3 : (Real.log X / 2) ^ A ≤ Real.log (windowY X ε / c) ^ A :=
      Real.rpow_le_rpow (by linarith) hhalf hA
    calc Real.log X ^ A = (2 * (Real.log X / 2)) ^ A := by rw [h4]
      _ = (2 : ℝ) ^ A * (Real.log X / 2) ^ A := h2
      _ ≤ (2 : ℝ) ^ A * Real.log (windowY X ε / c) ^ A :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) A)

/-- Lab lemma: for 1 ≤ B, 0 < w, w ≤ 2/3 L and 2 ≤ c ≤ 4, the power c^(1/4)
is at most the square of the ratio of the B-th powers of L and w. -/
private lemma cutoff_core (B L w c : ℝ) (hB : 1 ≤ B) (hL : 0 < L) (hw : 0 < w)
    (hwL : w ≤ 2 / 3 * L) (hc2 : 2 ≤ c) (hc4 : c ≤ 4) :
    c ^ (1 / 4 : ℝ) * (w ^ B) ^ 2 ≤ (L ^ B) ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hLw : 3 / 2 ≤ L / w := by
    rw [le_div_iff₀ hw]
    nlinarith
  have hR1 : 1 ≤ L / w := by linarith
  have hRle : (L / w) ^ (1 : ℝ) ≤ (L / w) ^ B :=
    Real.rpow_le_rpow_of_exponent_le hR1 hB
  rw [Real.rpow_one] at hRle
  have hB1 : (3 / 2 : ℝ) ≤ (L / w) ^ B := hLw.trans hRle
  have hc2' : c ^ (1 / 4 : ℝ) ≤ 2 := by
    have h1 : c ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hc0.le hc4 (by norm_num)
    have h2 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    linarith
  have hdiv : (L / w) ^ B = L ^ B / w ^ B := Real.div_rpow hL.le hw.le B
  have h9 : (9 / 4 : ℝ) ≤ ((L / w) ^ B) ^ 2 := by rw [hdiv]; nlinarith
  rw [hdiv] at h9
  have hq : (0 : ℝ) < w ^ B := Real.rpow_pos_of_pos hw B
  have hp : (0 : ℝ) < L ^ B := Real.rpow_pos_of_pos hL B
  have hcancel : (L ^ B / w ^ B) ^ 2 * (w ^ B) ^ 2 = (L ^ B) ^ 2 := by
    field_simp
  have hstep1 : c ^ (1 / 4 : ℝ) * (w ^ B) ^ 2 ≤ (9 / 4) * (w ^ B) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith : c ^ (1 / 4 : ℝ) ≤ 9 / 4) (by positivity)
  have hstep2 : (9 / 4) * (w ^ B) ^ 2 ≤ (L ^ B) ^ 2 := by
    calc (9 / 4) * (w ^ B) ^ 2 ≤ (L ^ B / w ^ B) ^ 2 * (w ^ B) ^ 2 :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = (L ^ B) ^ 2 := hcancel
  exact hstep1.trans hstep2

/-- LEAF: P0088 page 15, the remark after display 52 that the choice of z0 in
display 34 is set by the hypothesis on M in Lemma 3.4: for B at least one and
large X, the sieve cutoff z0 = Y^(1/4) (log X)^(-2B) is at most
x^(1/4) L^(-2B) with x = Y / c, c between 2 and 4, and L = log x.
Class MEDIUM. -/
theorem leaf_window_cutoff (B ε c : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) (hε6 : ε < 1 / 6)
    (hc2 : 2 ≤ c) (hc4 : c ≤ 4) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤
        (windowY X ε / c) ^ (1 / 4 : ℝ) * (Real.log (windowY X ε / c) ^ B) ^ (-2 : ℤ) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hs2 : 1 / 2 < 7 / 12 + ε / 2 := by linarith
  have hs23 : 7 / 12 + ε / 2 ≤ 2 / 3 := by linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1
    (eventually_log_half_le_log (7 / 12 + ε / 2) c hs2 hc1)
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (12 * Real.log 4)))
  have hc2' : (2 : ℝ) ≤ max (max X1 X2) 2 := le_max_right (max X1 X2) 2
  refine ⟨max (max X1 X2) 2, hc2', ?_⟩
  intro X hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2' : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2'' : (2 : ℝ) ≤ X := (le_max_right (max X1 X2) 2).trans hX
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by
    have h := hX2 X hX2'
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hwhalf : Real.log X / 2 ≤ Real.log (windowY X ε / c) := by
    simpa only [windowY] using hX1 X hX1'
  have hwpos : 0 < Real.log (windowY X ε / c) := by linarith
  have hwle : Real.log (windowY X ε / c) ≤ 2 / 3 * Real.log X := by
    rw [windowY, Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hXpos _)) (ne_of_gt hc0),
      Real.log_rpow hXpos]
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
    nlinarith
  have hmain := cutoff_core B (Real.log X) (Real.log (windowY X ε / c)) c hB hLpos hwpos hwle
    hc2 hc4
  have hYpos : 0 < windowY X ε := by
    rw [windowY]
    exact Real.rpow_pos_of_pos hXpos _
  have hYu : 0 < windowY X ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
  have hYc : (windowY X ε / c) ^ (1 / 4 : ℝ) =
      windowY X ε ^ (1 / 4 : ℝ) / c ^ (1 / 4 : ℝ) := Real.div_rpow hYpos.le hc0.le _
  have hq2 : (0 : ℝ) < (Real.log (windowY X ε / c) ^ B) ^ 2 := by positivity
  have hp2 : (0 : ℝ) < (Real.log X ^ B) ^ 2 := by positivity
  have hcq : (0 : ℝ) < c ^ (1 / 4 : ℝ) * (Real.log (windowY X ε / c) ^ B) ^ 2 := by
    have := Real.rpow_pos_of_pos hc0 (1 / 4 : ℝ)
    positivity
  simp only [zpow_neg]
  have hinv : ((Real.log X ^ B) ^ 2)⁻¹ ≤
      (c ^ (1 / 4 : ℝ) * (Real.log (windowY X ε / c) ^ B) ^ 2)⁻¹ :=
    (inv_le_inv₀ hp2 hcq).mpr hmain
  have hmul := mul_le_mul_of_nonneg_left hinv hYu.le
  have hsplit2 : windowY X ε ^ (1 / 4 : ℝ) *
        (c ^ (1 / 4 : ℝ) * (Real.log (windowY X ε / c) ^ B) ^ 2)⁻¹
      = (windowY X ε / c) ^ (1 / 4 : ℝ) * ((Real.log (windowY X ε / c) ^ B) ^ 2)⁻¹ := by
    rw [hYc, div_eq_mul_inv, mul_inv]
    ring
  exact hmul.trans_eq hsplit2

/-- Lab lemma: for k ≥ 0 and δ > 0 the square of the k-th power of log x is at most
x ^ δ for large x. -/
private lemma exists_log_rpow_sq_le (k δ : ℝ) (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → (Real.log X ^ k) ^ 2 ≤ X ^ δ := by
  set r := δ / (8 * (k + 1)) with hrdef
  have hk1 : 0 < k + 1 := by linarith
  have hr : 0 < r := by
    rw [hrdef]
    positivity
  have hexp : 2 * r * k ≤ δ / 4 := by
    have h1 : 2 * r * k = (k / (k + 1)) * (δ / 4) := by
      rw [hrdef]
      field_simp
      ring
    have h2 : k / (k + 1) ≤ 1 := (div_le_one hk1).mpr (by linarith)
    have h3 : 0 ≤ δ / 4 := by linarith
    calc 2 * r * k = (k / (k + 1)) * (δ / 4) := h1
      _ ≤ 1 * (δ / 4) := mul_le_mul_of_nonneg_right h2 h3
      _ = δ / 4 := one_mul _
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 * δ / 4)).eventually
      (Filter.eventually_ge_atTop (r ^ (-(2 * k)))))
  refine ⟨max X1 2, le_max_right X1 2, ?_⟩
  intro X hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : (2 : ℝ) ≤ X := (le_max_right X1 2).trans hX
  have hX1n : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXc : r ^ (-(2 * k)) ≤ X ^ (3 * δ / 4) := hX1 X hX1'
  have hlog : Real.log X ≤ X ^ r / r := Real.log_le_rpow_div hX0.le hr
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1n
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hB2 : 0 ≤ 2 * k := by linarith
  have hstep1 : (Real.log X ^ k) ^ 2 = Real.log X ^ (2 * k) := by
    rw [sq, ← Real.rpow_add hlogpos]
    congr 1
    ring
  have hstep2 : Real.log X ^ (2 * k) ≤ (X ^ r / r) ^ (2 * k) :=
    Real.rpow_le_rpow hlog0 hlog hB2
  have hsplit : (X ^ r / r) ^ (2 * k) = X ^ (r * (2 * k)) * r ^ (-(2 * k)) := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos hX0 r).le hr.le, ← Real.rpow_mul hX0.le,
      div_eq_mul_inv, ← Real.rpow_neg hr.le]
  have hexp2 : r * (2 * k) ≤ δ / 4 := by linarith [hexp]
  have hstep3 : X ^ (r * (2 * k)) ≤ X ^ (δ / 4) :=
    Real.rpow_le_rpow_of_exponent_le hX1n hexp2
  have hstep4 : X ^ (δ / 4) * r ^ (-(2 * k)) ≤ X ^ δ := by
    have h1 : X ^ (δ / 4) * r ^ (-(2 * k)) ≤ X ^ (δ / 4) * X ^ (3 * δ / 4) :=
      mul_le_mul_of_nonneg_left hXc (Real.rpow_nonneg (le_of_lt hX0) _)
    have h2 : X ^ (δ / 4) * X ^ (3 * δ / 4) = X ^ δ := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring
    rw [h2] at h1
    exact h1
  calc (Real.log X ^ k) ^ 2 = Real.log X ^ (2 * k) := hstep1
    _ ≤ (X ^ r / r) ^ (2 * k) := hstep2
    _ = X ^ (r * (2 * k)) * r ^ (-(2 * k)) := hsplit
    _ ≤ X ^ (δ / 4) * r ^ (-(2 * k)) :=
        mul_le_mul_of_nonneg_right hstep3 (Real.rpow_nonneg (le_of_lt hr) _)
    _ ≤ X ^ δ := hstep4

/-- LEAF: P0088 page 15, the note after display 52 that the condition on
theta2 ensures z1 at most H Y^(-1/2) L^(-2B): for eps below 1/6, large X and
H at least X^(7/18 + eps), the rough cutoff z1 = Y^(1/6 + eps/2) is at least 2
and at most H x^(-1/2) L^(-2B) with x = Y / c, c between 2 and 4, L = log x.
Class MEDIUM. -/
theorem leaf_window_rough (B ε c : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hε6 : ε < 1 / 6)
    (hc2 : 2 ≤ c) (hc4 : c ≤ 4) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
      2 ≤ windowY X ε ^ (1 / 6 + ε / 2) ∧
      windowY X ε ^ (1 / 6 + ε / 2) ≤
        H / Real.sqrt (windowY X ε / c) * (Real.log (windowY X ε / c) ^ B) ^ (-2 : ℤ) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hδ : 0 < 3 * ε / 8 - ε ^ 2 / 4 := by nlinarith
  have hs : 0 < (7 / 12 + ε / 2) * (1 / 6 + ε / 2) := by
    have : 0 < 7 / 12 + ε / 2 := by linarith
    have : 0 < 1 / 6 + ε / 2 := by linarith
    positivity
  obtain ⟨X1, hX11, hX1⟩ := exists_rpow_div_ge ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) 1 2 hs
    (by norm_num)
  obtain ⟨X2, hX21, hX2⟩ := exists_log_rpow_sq_le B (3 * ε / 8 - ε ^ 2 / 4) hB hδ
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.1
    (eventually_log_half_le_log (7 / 12 + ε / 2) c (by linarith) hc1)
  have hc2' : (2 : ℝ) ≤ max (max X1 X2) (max X3 2) :=
    (le_max_right X3 2).trans (le_max_right (max X1 X2) (max X3 2))
  refine ⟨max (max X1 X2) (max X3 2), hc2', ?_⟩
  intro X H hX hH
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2' : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3' : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX1n : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := by
    rw [windowY]
    exact Real.rpow_pos_of_pos hXpos _
  have hYt : windowY X ε ^ (1 / 6 + ε / 2) = X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) := by
    rw [windowY, Real.rpow_mul hXpos.le]
  constructor
  · rw [hYt]
    simpa using hX1 X hX1'
  · have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1n
    have hwle : Real.log (windowY X ε / c) ≤ Real.log X := by
      have hs1 : 7 / 12 + ε / 2 ≤ 1 := by linarith
      have hsX : X ^ (7 / 12 + ε / 2) ≤ X := by
        have h := Real.rpow_le_rpow_of_exponent_le hX1n hs1
        rwa [Real.rpow_one] at h
      have hdiv : X ^ (7 / 12 + ε / 2) / c ≤ X :=
        (div_le_self (by positivity) hc1).trans hsX
      simp only [windowY]
      exact Real.log_le_log (by positivity) hdiv
    have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hwhalf : Real.log X / 2 ≤ Real.log (windowY X ε / c) := by
      simpa only [windowY] using hX3 X hX3'
    have hw0 : 0 ≤ Real.log (windowY X ε / c) := by linarith
    have hwpos : 0 < Real.log (windowY X ε / c) := by linarith
    have hW : (Real.log (windowY X ε / c) ^ B) ^ 2 ≤ X ^ (3 * ε / 8 - ε ^ 2 / 4) := by
      have h1 : Real.log (windowY X ε / c) ^ B ≤ Real.log X ^ B :=
        Real.rpow_le_rpow hw0 hwle hB
      exact (pow_le_pow_left₀ (Real.rpow_nonneg hw0 B) h1 2).trans (hX2 X hX2')
    have hsqrt : Real.sqrt (windowY X ε / c) ≤ X ^ ((7 / 12 + ε / 2) * (1 / 2)) := by
      have h1 : Real.sqrt (windowY X ε / c) ≤ Real.sqrt (windowY X ε) :=
        Real.sqrt_le_sqrt (div_le_self hYpos.le hc1)
      have h2 : Real.sqrt (windowY X ε) = X ^ ((7 / 12 + ε / 2) * (1 / 2)) := by
        simp only [windowY, Real.sqrt_eq_rpow]
        rw [Real.rpow_mul hXpos.le]
      rw [← h2]
      exact h1
    have hprod : windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε / c) *
          (Real.log (windowY X ε / c) ^ B) ^ 2 ≤
        X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * X ^ ((7 / 12 + ε / 2) * (1 / 2)) *
          X ^ (3 * ε / 8 - ε ^ 2 / 4) := by
      have hs1 : windowY X ε ^ (1 / 6 + ε / 2) ≤
          X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) := by
        rw [hYt]
      have hfirst := mul_le_mul hs1 hsqrt (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (le_of_lt hXpos) _)
      exact mul_le_mul hfirst hW (by positivity) (by positivity)
    have hfin : windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε / c) *
        (Real.log (windowY X ε / c) ^ B) ^ 2 ≤ H := by
      refine hprod.trans ?_
      have hcomb : (7 / 12 + ε / 2) * (1 / 6 + ε / 2) + (7 / 12 + ε / 2) * (1 / 2) +
          (3 * ε / 8 - ε ^ 2 / 4) = 7 / 18 + ε := by ring
      calc X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * X ^ ((7 / 12 + ε / 2) * (1 / 2)) *
            X ^ (3 * ε / 8 - ε ^ 2 / 4)
          = X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2) + (7 / 12 + ε / 2) * (1 / 2) +
              (3 * ε / 8 - ε ^ 2 / 4)) := by
              rw [Real.rpow_add hXpos, Real.rpow_add hXpos]
        _ = X ^ (7 / 18 + ε) := by rw [hcomb]
        _ ≤ H := hH
    simp only [zpow_neg, zpow_natCast]
    have hden : 0 < Real.sqrt (windowY X ε / c) * (Real.log (windowY X ε / c) ^ B) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hYpos hc0))
        (pow_pos (Real.rpow_pos_of_pos hwpos B) 2)
    have key : windowY X ε ^ (1 / 6 + ε / 2) ≤
        H / (Real.sqrt (windowY X ε / c) * (Real.log (windowY X ε / c) ^ B) ^ 2) := by
      rw [le_div_iff₀ hden]
      have hassoc : windowY X ε ^ (1 / 6 + ε / 2) *
            (Real.sqrt (windowY X ε / c) * (Real.log (windowY X ε / c) ^ B) ^ 2)
          = windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε / c) *
            (Real.log (windowY X ε / c) ^ B) ^ 2 := by ring
      rw [hassoc]
      exact hfin
    have hconv : H / (Real.sqrt (windowY X ε / c) * (Real.log (windowY X ε / c) ^ B) ^ 2)
        = H / Real.sqrt (windowY X ε / c) * ((Real.log (windowY X ε / c) ^ B) ^ 2)⁻¹ := by
      ring
    exact key.trans (le_of_eq hconv)

/-- P0088 page 10 display 41 from the hypothesis on alpha of the parent, with
L = log X replaced by any smaller positive l: l^B at most q at most H l^(-B)
and |alpha - a / q| below q^(-2). -/
theorem display41_transfer {l L B H α : ℝ} {q : ℕ} {a : ℤ} (hl : 0 < l) (hlL : l ≤ L)
    (hB : 0 ≤ B) (hqP : L ^ B < (q : ℝ)) (hqQ : (q : ℝ) ≤ H / L ^ B)
    (hclose : |(q : ℝ) * α - a| < (H / L ^ B)⁻¹) :
    l ^ B ≤ (q : ℝ) ∧ (q : ℝ) ≤ H / l ^ B ∧
      |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  have hlB : l ^ B ≤ L ^ B := Real.rpow_le_rpow hl.le hlL hB
  have hlpos : 0 < l ^ B := Real.rpow_pos_of_pos hl B
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le hlpos (hlB.trans hqP.le)
  have hqn : 0 < q := by exact_mod_cast hq0
  have hLpos : 0 < L ^ B := lt_of_lt_of_le hlpos hlB
  have hHL : 0 < H / L ^ B := lt_of_lt_of_le hq0 hqQ
  have hH : 0 ≤ H := by
    by_contra hneg
    push Not at hneg
    linarith [div_neg_of_neg_of_pos hneg hLpos]
  refine ⟨hlB.trans hqP.le, hqQ.trans (div_le_div_of_nonneg_left hH hlpos hlB), ?_⟩
  exact display41_of_minor hqn hqQ hclose

/-- The core of `leaf_interior_left_half`, eps below 1/6 and H below
Y (log X)^(A/2), from the leaves: the Lemma 3.4 instance with x = Y / 4 for
H at most x, and the band leaf above x. -/
theorem core_interior_left_half_from_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_left_half_lemma34_instance A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_left_half_band A hA
  refine ⟨max (max B1 B2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun B hB ε hε hε6 => ?_⟩
  have hBB1 : B1 ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hBB2 : B2 ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hB1' : 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C1, x0, hC1, hx0, k1⟩ := h1 B hBB1
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B hBB2 ε hε hε6
  obtain ⟨X3, hX3, k3⟩ := leaf_window_basic A ε 4 x0 hA.le hε hε6 (by norm_num) (by norm_num)
  obtain ⟨X4, hX4, k4⟩ := leaf_window_cutoff B ε 4 hB1' hε hε6 (by norm_num) (by norm_num)
  obtain ⟨X5, hX5, k5⟩ := leaf_window_rough B ε 4 (by linarith) hε hε6 (by norm_num)
    (by norm_num)
  have hCpos : 0 < max ((2 : ℝ) ^ A * C1) C2 := lt_of_lt_of_le hC2 (le_max_right _ _)
  refine ⟨max ((2 : ℝ) ^ A * C1) C2, max (max X2 X3) (max X4 X5), hCpos,
    hX2.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X H hX hHl hHu hHband α q a hcop hqP hqQ hclose M hM htop hlow
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX3' : X3 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX4' : X4 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX5' : X5 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL A
  have hq : (0 : ℝ) ≤ H ^ 2 / Real.log X ^ A := div_nonneg (sq_nonneg _) hLA.le
  have hkey : ∀ c : ℝ, c * H ^ 2 / Real.log X ^ A = c * (H ^ 2 / Real.log X ^ A) :=
    fun c => by ring
  by_cases hHx : H ≤ windowY X ε / 4
  · obtain ⟨hx0Y, hlpos, hlL, hsq, hpowA⟩ := k3 X H hX3' hHl
    have hz0 := k4 X hX4'
    obtain ⟨hw2, hwH⟩ := k5 X H hX5' hHl
    obtain ⟨hq1, hq2, hq3⟩ := display41_transfer hlpos hlL (by linarith : (0 : ℝ) ≤ B)
      hqP hqQ hclose
    have e := k1 (windowY X ε) (windowY X ε ^ (1 / 6 + ε / 2))
      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ))
      (windowY X ε ^ (1 / 6 + ε / 2)) H α q a M hx0Y hsq hHx hcop hq1 hq2 hq3 hM
      (htop.le.trans hz0) hw2 hwH
    have hlA : 0 < Real.log (windowY X ε / 4) ^ A := Real.rpow_pos_of_pos hlpos A
    have hstep : C1 * H ^ 2 / Real.log (windowY X ε / 4) ^ A ≤
        ((2 : ℝ) ^ A * C1) * H ^ 2 / Real.log X ^ A := by
      rw [div_le_div_iff₀ hlA hLA]
      have hm := mul_le_mul_of_nonneg_left hpowA (mul_nonneg hC1.le (sq_nonneg H))
      calc C1 * H ^ 2 * Real.log X ^ A
          ≤ C1 * H ^ 2 * ((2 : ℝ) ^ A * Real.log (windowY X ε / 4) ^ A) := hm
        _ = (2 : ℝ) ^ A * C1 * H ^ 2 * Real.log (windowY X ε / 4) ^ A := by ring
    rw [hkey] at hstep ⊢
    exact e.trans (hstep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq))
  · push Not at hHx
    have e := k2 X H hX2' hHl hHu hHx hHband α q a hcop hqP hqQ hclose M hM htop hlow
    rw [hkey] at e ⊢
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)

/-- `leaf_interior_left_half` of `SPLIT_lemma34_second_sum_dyadic`, with
exactly its statement, from the leaves of this file through the proved
reduction `leaf_interior_left_half_of_core`. -/
theorem leaf_interior_left_half_from_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A :=
  leaf_interior_left_half_of_core A (core_interior_left_half_from_leaves A hA)

/-- The core of `leaf_interior_right_half`, eps below 1/6 and H below
Y (log X)^(A/2), from the leaves: the Lemma 3.4 instance with x = Y / 2 for
H at most x, and the band leaf above x. -/
theorem core_interior_right_half_from_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        (∫ t in (windowY X ε / 2)..(windowY X ε),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_right_half_lemma34_instance A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_right_half_band A hA
  refine ⟨max (max B1 B2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun B hB ε hε hε6 => ?_⟩
  have hBB1 : B1 ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hBB2 : B2 ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hB1' : 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C1, x0, hC1, hx0, k1⟩ := h1 B hBB1
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B hBB2 ε hε hε6
  obtain ⟨X3, hX3, k3⟩ := leaf_window_basic A ε 2 x0 hA.le hε hε6 (by norm_num) (by norm_num)
  obtain ⟨X4, hX4, k4⟩ := leaf_window_cutoff B ε 2 hB1' hε hε6 (by norm_num) (by norm_num)
  obtain ⟨X5, hX5, k5⟩ := leaf_window_rough B ε 2 (by linarith) hε hε6 (by norm_num)
    (by norm_num)
  have hCpos : 0 < max ((2 : ℝ) ^ A * C1) C2 := lt_of_lt_of_le hC2 (le_max_right _ _)
  refine ⟨max ((2 : ℝ) ^ A * C1) C2, max (max X2 X3) (max X4 X5), hCpos,
    hX2.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X H hX hHl hHu hHband α q a hcop hqP hqQ hclose M hM htop hlow
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX3' : X3 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX4' : X4 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX5' : X5 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL A
  have hq : (0 : ℝ) ≤ H ^ 2 / Real.log X ^ A := div_nonneg (sq_nonneg _) hLA.le
  have hkey : ∀ c : ℝ, c * H ^ 2 / Real.log X ^ A = c * (H ^ 2 / Real.log X ^ A) :=
    fun c => by ring
  by_cases hHx : H ≤ windowY X ε / 2
  · obtain ⟨hx0Y, hlpos, hlL, hsq, hpowA⟩ := k3 X H hX3' hHl
    have hz0 := k4 X hX4'
    obtain ⟨hw2, hwH⟩ := k5 X H hX5' hHl
    obtain ⟨hq1, hq2, hq3⟩ := display41_transfer hlpos hlL (by linarith : (0 : ℝ) ≤ B)
      hqP hqQ hclose
    have e := k1 (windowY X ε) (windowY X ε ^ (1 / 6 + ε / 2))
      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ))
      (windowY X ε ^ (1 / 6 + ε / 2)) H α q a M hx0Y hsq hHx hcop hq1 hq2 hq3 hM
      (htop.le.trans hz0) hw2 hwH
    have hlA : 0 < Real.log (windowY X ε / 2) ^ A := Real.rpow_pos_of_pos hlpos A
    have hstep : C1 * H ^ 2 / Real.log (windowY X ε / 2) ^ A ≤
        ((2 : ℝ) ^ A * C1) * H ^ 2 / Real.log X ^ A := by
      rw [div_le_div_iff₀ hlA hLA]
      have hm := mul_le_mul_of_nonneg_left hpowA (mul_nonneg hC1.le (sq_nonneg H))
      calc C1 * H ^ 2 * Real.log X ^ A
          ≤ C1 * H ^ 2 * ((2 : ℝ) ^ A * Real.log (windowY X ε / 2) ^ A) := hm
        _ = (2 : ℝ) ^ A * C1 * H ^ 2 * Real.log (windowY X ε / 2) ^ A := by ring
    rw [hkey] at hstep ⊢
    exact e.trans (hstep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq))
  · push Not at hHx
    have e := k2 X H hX2' hHl hHu hHx hHband α q a hcop hqP hqQ hclose M hM htop hlow
    rw [hkey] at e ⊢
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)

/-- `leaf_interior_right_half` of `SPLIT_lemma34_second_sum_dyadic`, with
exactly its statement, from the leaves of this file through the proved
reduction `leaf_interior_right_half_of_core`. -/
theorem leaf_interior_right_half_from_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        (∫ t in (windowY X ε / 2)..(windowY X ε),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A :=
  leaf_interior_right_half_of_core A (core_interior_right_half_from_leaves A hA)

#print axioms leaf_interior_left_half_from_leaves
#print axioms leaf_interior_right_half_from_leaves

end LeanLab.KumchevLiu2007.Eq33RouteD

/-
Split of `huxley_psi_short` into seven lemmas: an elementary window-size
estimate, the finite-sum identity converting the filtered von Mangoldt sum to
a Chebyshev difference, a trivial bound for very short integer intervals, and
four one-sided bounds on two length ranges for the short-interval prime number
theorem.  The assembly combines them without a gap.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_thetaChi_short

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the window is eventually a positive length.  For every `ε` in
`(0, 7/18]`, all sufficiently large `X` satisfy `X - windowY X ε ≥ 2`, so the
window lies above `1` and `Real.log X` is positive.  Elementary growth estimate
from `7/12 + ε/2 ≤ 7/9 < 1`. -/
theorem split_window_large (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ X1 : ℝ, 0 < X1 ∧ ∀ X : ℝ, X1 ≤ X →
      2 ≤ X - windowY X ε ∧ 0 < X ∧ 0 < Real.log X := by
  sorry

/-- LEAF: the finite-sum identity.  For `0 ≤ X`, `1 ≤ u ≤ v ≤ X`, the sum of
`vonMangoldt m - 1` over the integers `m` in `[u, v)` equals the difference of
Chebyshev `psi` at the two ceiling endpoints minus the integer count.  This is
just the definition of `psi` and the cardinality of a natural interval. -/
theorem split_sum_eq_psi_ceil
    (X u v : ℝ) (hX : 0 ≤ X) (hu : 1 ≤ u) (huv : u ≤ v) (hvX : v ≤ X) :
    ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1)
      = ((Chebyshev.psi ((Nat.ceil v - 1 : ℕ) : ℝ) -
            Chebyshev.psi ((Nat.ceil u - 1 : ℕ) : ℝ) : ℝ) : ℂ)
          - ((Nat.ceil v - Nat.ceil u : ℕ) : ℂ) := by
  sorry

/-- LEAF: the trivial bound on very short integer intervals.  If `n ≤ m ≤ X`
and the integer interval length `m - n` is at most `X^(7/12 + ε/8)`, then the
Chebyshev increment minus `m - n` is bounded by `C Y (log X)^(-A)`.  The proof
bounds each von Mangoldt term by `Real.log X` and absorbs the polynomial
shortness `X^(7/12 + ε/8)` against `windowY X ε` and the logarithmic saving. -/
theorem split_psi_short_tiny
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ 0 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ n m : ℕ, X - windowY X ε - 1 ≤ (n : ℝ) → (m : ℝ) ≤ X → n ≤ m →
        ((m - n : ℕ) : ℝ) ≤ X ^ (7 / 12 + ε / 8) →
        ‖((Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) : ℝ) : ℂ)
            - ((m - n : ℕ) : ℂ)‖
          ≤ C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: the upper one-sided estimate on the lower length range.  For integer
endpoints `n ≤ m` in the window `[X - Y - 1, X]` with `X^(7/12 + ε/8) ≤ m - n
≤ Y/2`, one has `psi(m) - psi(n) - (m - n) ≤ C Y (log X)^(-A)`.  This is one
half of the short-interval prime number estimate on lengths well below the full
window. -/
theorem split_psi_short_low_upper
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ 0 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ n m : ℕ, X - windowY X ε - 1 ≤ (n : ℝ) → (m : ℝ) ≤ X → n ≤ m →
        X ^ (7 / 12 + ε / 8) ≤ ((m - n : ℕ) : ℝ) →
        ((m - n : ℕ) : ℝ) ≤ windowY X ε / 2 →
        Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) - ((m - n : ℕ) : ℝ)
          ≤ C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: the lower one-sided estimate on the lower length range.  For integer
endpoints `n ≤ m` in the window `[X - Y - 1, X]` with `X^(7/12 + ε/8) ≤ m - n
≤ Y/2`, one has `-C Y (log X)^(-A) ≤ psi(m) - psi(n) - (m - n)`.  This is the
other half on lengths up to half of the window. -/
theorem split_psi_short_low_lower
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ 0 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ n m : ℕ, X - windowY X ε - 1 ≤ (n : ℝ) → (m : ℝ) ≤ X → n ≤ m →
        X ^ (7 / 12 + ε / 8) ≤ ((m - n : ℕ) : ℝ) →
        ((m - n : ℕ) : ℝ) ≤ windowY X ε / 2 →
        -(C * windowY X ε * Real.log X ^ (-A))
          ≤ Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) - ((m - n : ℕ) : ℝ) := by
  sorry

/-- LEAF: the upper one-sided estimate on the upper length range.  For integer
endpoints `n ≤ m` in the window `[X - Y - 1, X]` with `Y/2 ≤ m - n ≤ Y + 1`,
one has `psi(m) - psi(n) - (m - n) ≤ C Y (log X)^(-A)`.  This is the upper
side on lengths comparable to the full window. -/
theorem split_psi_short_high_upper
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ 0 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ n m : ℕ, X - windowY X ε - 1 ≤ (n : ℝ) → (m : ℝ) ≤ X → n ≤ m →
        windowY X ε / 2 ≤ ((m - n : ℕ) : ℝ) →
        ((m - n : ℕ) : ℝ) ≤ windowY X ε + 1 →
        Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) - ((m - n : ℕ) : ℝ)
          ≤ C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: the lower one-sided estimate on the upper length range.  For integer
endpoints `n ≤ m` in the window `[X - Y - 1, X]` with `Y/2 ≤ m - n ≤ Y + 1`,
one has `-C Y (log X)^(-A) ≤ psi(m) - psi(n) - (m - n)`.  This is the lower
side on lengths comparable to the full window. -/
theorem split_psi_short_high_lower
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ 0 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ n m : ℕ, X - windowY X ε - 1 ≤ (n : ℝ) → (m : ℝ) ≤ X → n ≤ m →
        windowY X ε / 2 ≤ ((m - n : ℕ) : ℝ) →
        ((m - n : ℕ) : ℝ) ≤ windowY X ε + 1 →
        -(C * windowY X ε * Real.log X ^ (-A))
          ≤ Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) - ((m - n : ℕ) : ℝ) := by
  sorry

/-- Private helper: the complex norm of a real difference is the real absolute
value. -/
private lemma split_norm_real_sub_nat (A : ℝ) (k : ℕ) :
    ‖((A : ℂ) - (k : ℂ))‖ = |A - (k : ℝ)| := by
  have h : ((A - (k : ℝ) : ℝ) : ℂ) = (A : ℂ) - (k : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [← h, Complex.norm_real, Real.norm_eq_abs]

/-- Private helper: matching upper and lower one-sided bounds give the
two-sided absolute value bound. -/
private lemma split_abs_le_of_two_sided {x q C1 C2 C : ℝ}
    (hq : 0 ≤ q) (hC1 : C1 ≤ C) (hC2 : C2 ≤ C)
    (hu : x ≤ C1 * q) (hl : -(C2 * q) ≤ x) : |x| ≤ C * q := by
  rw [abs_le]
  constructor
  · have h2 : C2 * q ≤ C * q := mul_le_mul_of_nonneg_right hC2 hq
    linarith
  · have h1 : C1 * q ≤ C * q := mul_le_mul_of_nonneg_right hC1 hq
    linarith

/-- Assembly: the exact statement of `huxley_psi_short`, proved from the seven
leaves above.  The finite-sum identity rewrites the target as the Chebyshev
difference at the ceiling endpoints; the trivial leaf handles intervals shorter
than `X^(7/12 + ε/8)`, and the four one-sided range leaves handle all longer
intervals according to whether their length is at most or at least half of the
window. -/
theorem huxley_psi_short_split :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA ε hε hε'
  obtain ⟨Xw, hXw0, hwindow⟩ := split_window_large ε hε hε'
  obtain ⟨C2, X2, hC2, hX20, h2⟩ := split_psi_short_tiny A ε hA hε hε'
  obtain ⟨C3, X3, hC3, hX30, h3⟩ := split_psi_short_low_upper A ε hA hε hε'
  obtain ⟨C4, X4, hC4, hX40, h4⟩ := split_psi_short_low_lower A ε hA hε hε'
  obtain ⟨C5, X5, hC5, hX50, h5⟩ := split_psi_short_high_upper A ε hA hε hε'
  obtain ⟨C6, X6, hC6, hX60, h6⟩ := split_psi_short_high_lower A ε hA hε hε'
  refine ⟨C2 + C3 + C4 + C5 + C6,
    Xw + X2 + X3 + X4 + X5 + X6, by linarith, ?_⟩
  intro X hX u v hu huv hv
  have hXXw : Xw ≤ X := by linarith
  have hXX2 : X2 ≤ X := by linarith
  have hXX3 : X3 ≤ X := by linarith
  have hXX4 : X4 ≤ X := by linarith
  have hXX5 : X5 ≤ X := by linarith
  have hXX6 : X6 ≤ X := by linarith
  obtain ⟨hXY, hXpos, hlogpos⟩ := hwindow X hXXw
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hX0 : 0 ≤ X := hXpos.le
  have hsum := split_sum_eq_psi_ceil X u v hX0 hu1 huv hv
  have hceil_ule : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
  have hceil_vle : v ≤ (Nat.ceil v : ℝ) := Nat.le_ceil v
  have hceil_lt : (Nat.ceil v : ℝ) < v + 1 := Nat.ceil_lt_add_one hv0
  have hceil_u1 : 1 ≤ Nat.ceil u := by
    have : (1 : ℝ) ≤ (Nat.ceil u : ℝ) := le_trans hu1 hceil_ule
    exact_mod_cast this
  have hceil_ule_ceil : Nat.ceil u ≤ Nat.ceil v := Nat.ceil_mono huv
  let n : ℕ := Nat.ceil u - 1
  let m : ℕ := Nat.ceil v - 1
  have hnm_nat : n ≤ m := by
    dsimp [n, m]
    omega
  have hmn_eq : (m - n : ℕ) = Nat.ceil v - Nat.ceil u := by
    dsimp [n, m]
    omega
  have hncast : (n : ℝ) = (Nat.ceil u : ℝ) - 1 := by
    dsimp [n]
    rw [Nat.cast_sub hceil_u1]
    norm_num
  have hmcast : (m : ℝ) = (Nat.ceil v : ℝ) - 1 := by
    dsimp [m]
    have hv1 : 1 ≤ Nat.ceil v := le_trans hceil_u1 hceil_ule_ceil
    rw [Nat.cast_sub hv1]
    norm_num
  have hn_lower : X - windowY X ε - 1 ≤ (n : ℝ) := by
    rw [hncast]
    linarith
  have hmX : (m : ℝ) ≤ X := by
    rw [hmcast]
    linarith
  have hsum' : (∑ k ∈ (Finset.range (⌊X⌋₊ + 1)).filter
        (fun k : ℕ => u ≤ (k : ℝ) ∧ (k : ℝ) < v),
        (((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) - 1))
      = ((Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) : ℝ) : ℂ)
          - ((m - n : ℕ) : ℂ) := by
    have h := hsum
    rw [hmn_eq]
    dsimp [m, n] at h ⊢
    exact h
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hlogA : 0 < Real.log X ^ (-A) := Real.rpow_pos_of_pos hlogpos _
  have hq : 0 ≤ windowY X ε * Real.log X ^ (-A) := (mul_pos hYpos hlogA).le
  have hC23 : C2 ≤ C2 + C3 + C4 + C5 + C6 := by linarith
  have hC33 : C3 ≤ C2 + C3 + C4 + C5 + C6 := by linarith
  have hC43 : C4 ≤ C2 + C3 + C4 + C5 + C6 := by linarith
  have hC53 : C5 ≤ C2 + C3 + C4 + C5 + C6 := by linarith
  have hC63 : C6 ≤ C2 + C3 + C4 + C5 + C6 := by linarith
  rw [hsum']
  change ‖((Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) : ℝ) : ℂ)
      - ((m - n : ℕ) : ℂ)‖ ≤ (C2 + C3 + C4 + C5 + C6) * windowY X ε * Real.log X ^ (-A)
  rw [split_norm_real_sub_nat]
  set x : ℝ := Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) - ((m - n : ℕ) : ℝ)
  rw [mul_assoc]
  by_cases hsmall : ((m - n : ℕ) : ℝ) ≤ X ^ (7 / 12 + ε / 8)
  · have ht := h2 X hXX2 n m hn_lower hmX hnm_nat hsmall
    have ht' : ‖((Chebyshev.psi (m : ℝ) - Chebyshev.psi (n : ℝ) : ℝ) : ℂ)
        - ((m - n : ℕ) : ℂ)‖ ≤ C2 * (windowY X ε * Real.log X ^ (-A)) := by
      simpa only [mul_assoc] using ht
    rw [split_norm_real_sub_nat] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_right hC23 hq)
  · have hWle : X ^ (7 / 12 + ε / 8) ≤ ((m - n : ℕ) : ℝ) := le_of_lt (lt_of_not_ge hsmall)
    by_cases hlow : ((m - n : ℕ) : ℝ) ≤ windowY X ε / 2
    · have hup := h3 X hXX3 n m hn_lower hmX hnm_nat hWle hlow
      have hlw := h4 X hXX4 n m hn_lower hmX hnm_nat hWle hlow
      have hup' : x ≤ C3 * (windowY X ε * Real.log X ^ (-A)) := by
        dsimp [x]
        simpa only [mul_assoc] using hup
      have hlw' : -(C4 * (windowY X ε * Real.log X ^ (-A))) ≤ x := by
        dsimp [x]
        simpa only [mul_assoc] using hlw
      exact split_abs_le_of_two_sided hq hC33 hC43 hup' hlw'
    · have hlow' : windowY X ε / 2 ≤ ((m - n : ℕ) : ℝ) := le_of_lt (lt_of_not_ge hlow)
      have hm_n_le : ((m - n : ℕ) : ℝ) ≤ windowY X ε + 1 := by
        have hmncast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by
          exact_mod_cast (Nat.cast_sub hnm_nat : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ))
        rw [hmncast, hncast, hmcast]
        have hvu : v - u ≤ windowY X ε := by linarith
        linarith
      have hup := h5 X hXX5 n m hn_lower hmX hnm_nat hlow' hm_n_le
      have hlw := h6 X hXX6 n m hn_lower hmX hnm_nat hlow' hm_n_le
      have hup' : x ≤ C5 * (windowY X ε * Real.log X ^ (-A)) := by
        dsimp [x]
        simpa only [mul_assoc] using hup
      have hlw' : -(C6 * (windowY X ε * Real.log X ^ (-A))) ≤ x := by
        dsimp [x]
        simpa only [mul_assoc] using hlw
      exact split_abs_le_of_two_sided hq hC53 hC63 hup' hlw'

end LeanLab.KumchevLiu2007.Split1122A12Corr

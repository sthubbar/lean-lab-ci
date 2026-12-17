import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width

/-!
Finite moving-window identities for hypothesis A2.2 of Kumchev and Liu.
They apply to the fixed-width windows before transfer to relative width.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open MeasureTheory Task556a
open scoped BigOperators

/-- P0088 page 15, finite energy calculation for hypothesis A2.2.
The product of two moving-window indicators integrates to their clipped overlap. -/
theorem short_window_indicator_pair (m n : ℕ) (u a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b,
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
      (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
    max 0 (min b (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
      max a (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - u)) := by
  have h := Task674.short_pair_integral ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) u a b 1 hab
  rw [mul_one] at h
  convert h using 1
  congr 1
  funext t
  by_cases hm : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;>
    by_cases hn : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u <;> simp [hm, hn]

/-- P0088 page 15, finite energy calculation for hypothesis A2.2.
The integral of the squared window sum splits into diagonal and distinct-index terms. -/
theorem short_square_energy_eq_diagonal_add (S : Finset ℕ) (c : ℕ → ℂ) (u a b : ℝ) :
    (∫ t in a..b, ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ S, ‖c m‖ ^ 2 *
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
      (∫ t in a..b,
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
        (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  let w (m : ℕ) (t : ℝ) : ℝ :=
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then 1 else 0
  change _ = (∑ m ∈ S, ‖c m‖ ^ 2 * ∫ t in a..b, w m t) +
    ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re * ∫ t in a..b, w m t * w n t
  have forward (l r : ℝ) (hlr : l ≤ r) :
      (∫ t in l..r, ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
      (∑ m ∈ S, ‖c m‖ ^ 2 * ∫ t in l..r, w m t) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re * ∫ t in l..r, w m t * w n t := by
    let term (m n : ℕ) :=
      (c m * (starRingEnd ℂ) (c n)).re * ∫ t in l..r, w m t * w n t
    calc
      _ = ∑ m ∈ S, ∑ n ∈ S, term m n := by
        rw [Task674.short_sum_energy_eq_pairs S c u l r hlr]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [term, w]
        rw [short_window_indicator_pair m n u l r hlr, mul_comm]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m hm
        rw [← Finset.add_sum_erase S (term m) hm, Finset.filter_ne']
        congr 1
        dsimp only [term]
        have hdiag : (c m * (starRingEnd ℂ) (c m)).re = ‖c m‖ ^ 2 := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hdiag]
        congr 1
        apply congrArg (fun f : ℝ → ℝ => ∫ t in l..r, f t)
        funext t
        dsimp [w]
        split_ifs <;> norm_num
  rcases le_total a b with hab | hba
  · exact forward a b hab
  · rw [intervalIntegral.integral_symm b a, forward b a hba, neg_add]
    simp only [← Finset.sum_neg_distrib, ← mul_neg, ← intervalIntegral.integral_symm b a]

/-- P0088 page 15, the fixed-width diagonal in hypothesis A2.2.
For coefficients bounded by eta the diagonal is bounded by eta squared
times the window width times the size of the support. -/
theorem short_square_energy_diagonal_le (S : Finset ℕ) (c : ℕ → ℂ)
    (u a b η : ℝ) (hu : 0 ≤ u) (hab : a ≤ b) (hc : ∀ m ∈ S, ‖c m‖ ≤ η) :
    (∑ m ∈ S, ‖c m‖ ^ 2 *
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
        η ^ 2 * u * (S.card : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ S, η ^ 2 * u := by
      apply Finset.sum_le_sum
      intro m hm
      have h := short_window_indicator_pair m m u a b hab
      have hindicator :
          (fun t : ℝ =>
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
          fun t : ℝ => if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then 1 else 0 := by
        funext t
        split_ifs <;> norm_num
      have hpair := congrArg (fun f : ℝ → ℝ => ∫ t in a..b, f t) hindicator
      rw [hpair] at h
      rw [h]
      have hwidth := Task674.short_overlap_le_triangle ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) u a b
      simp only [sub_self, abs_zero, sub_zero, max_eq_right hu] at hwidth
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2)
        hwidth (le_max_left _ _) (sq_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- P0088 page 15, the scale of the fixed-width diagonal in hypothesis A2.2.
A square window and the indicated power margin absorb the coefficient and logarithm factors. -/
theorem short_square_energy_diagonal_scaled {Y W P u a b : ℝ} (c : ℕ → ℂ)
    (hY : 1 ≤ Y) (hP : 0 < P) (hW : Y ^ (5 / 8 : ℝ) ≤ W)
    (hmargin : P ^ 8 ≤ Y ^ (1 / 8 : ℝ)) (hu : 0 ≤ u) (hupper : u ≤ 3 * W)
    (hab : a ≤ b) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3 * P ^ 2) :
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
        54 * W ^ 2 * P ^ (-4 : ℤ) := by
  have hYpos : 0 < Y := by linarith
  have hW0 : 0 ≤ W := (Real.rpow_nonneg hYpos.le _).trans hW
  have hcard : ((squareWindow Y).card : ℝ) ≤ 2 * Real.sqrt Y := by
    linarith [BlockSplit628.squareWindow_card_le Y, Real.one_le_sqrt.mpr hY]
  have hscale : Real.sqrt Y * P ^ 8 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hmargin (Real.sqrt_nonneg Y)
    _ = Y ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]
      norm_num
    _ ≤ W := hW
  calc
    _ ≤ (3 * P ^ 2) ^ 2 * u * ((squareWindow Y).card : ℝ) :=
      short_square_energy_diagonal_le _ c u a b _ hu hab hc
    _ ≤ (3 * P ^ 2) ^ 2 * (3 * W) * (2 * Real.sqrt Y) := by
      gcongr
    _ = 54 * W * Real.sqrt Y * P ^ 4 := by ring
    _ ≤ 54 * W ^ 2 * P ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
      calc
        _ = 54 * W * (Real.sqrt Y * P ^ 8) := by ring
        _ ≤ 54 * W * W := mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = _ := by ring

/-- P0088 page 15, the large-X parameters for the diagonal in hypothesis A2.2.
Eight powers of P are eventually bounded by Y to the one eighth. -/
theorem semiprime_window_diagonal_parameters (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X ≥ X0, 3 ≤ X ∧ 1 ≤ windowY X ε ∧ 1 ≤ Real.log X ^ B ∧
      (Real.log X ^ B) ^ 8 ≤ windowY X ε ^ (1 / 8 : ℝ) := by
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (blockSquareWidth_eventually (2 * B) ε (by positivity) hε)
  refine ⟨X0, ?_⟩
  intro X hX
  obtain ⟨hX3, hwidth, _⟩ := hX0 X hX
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hY : 1 ≤ windowY X ε :=
    Real.one_le_rpow (by linarith) (by linarith : 0 ≤ 7 / 12 + ε / 2)
  refine ⟨hX3, hY, Real.one_le_rpow hL1 hB.le, ?_⟩
  have hP : (Real.log X ^ (2 * B)) ^ 4 = (Real.log X ^ B) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log X),
      ← Real.rpow_mul (by linarith : 0 ≤ Real.log X)]
    norm_num
    ring_nf
  rw [← hP]
  exact hwidth.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))

/-- P0088 page 5 hypothesis A2.2. Two powers of logarithmic saving are
insufficient to reach the required scale when B exceeds one half. -/
theorem two_log_powers_eventually_exceed_target {B C : ℝ} (hB : 1 / 2 < B) :
    ∀ᶠ X : ℝ in Filter.atTop,
      C * (Real.log X ^ B) ^ (-4 : ℤ) < (Real.log X) ^ (-2 : ℤ) := by
  have hexponent : 0 < 4 * B - 2 := by linarith
  have hlimit := (tendsto_rpow_atTop hexponent).comp Real.tendsto_log_atTop
  filter_upwards [hlimit.eventually (Filter.eventually_gt_atTop C),
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with X hC hL
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
  rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, ← one_div,
    div_lt_div_iff₀ (pow_pos hP 4) (pow_pos hL 2), one_mul]
  have hpow : (Real.log X) ^ 2 * (Real.log X) ^ (4 * B - 2) =
      (Real.log X ^ B) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL, ← Real.rpow_natCast,
      ← Real.rpow_mul hL.le]
    norm_num
    ring_nf
  rw [← hpow, mul_comm (Real.log X ^ 2)]
  exact mul_lt_mul_of_pos_right hC (pow_pos hL 2)

example :
    (∫ t in (0 : ℝ)..4,
      (if t < (2 : ℝ) ^ 2 ∧ (2 : ℝ) ^ 2 ≤ t + 1 then (1 : ℝ) else 0) *
      (if t < (2 : ℝ) ^ 2 ∧ (2 : ℝ) ^ 2 ≤ t + 1 then (1 : ℝ) else 0)) = 1 := by
  have h := short_window_indicator_pair 2 2 1 0 4 (by norm_num)
  norm_num at h ⊢
  exact h

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

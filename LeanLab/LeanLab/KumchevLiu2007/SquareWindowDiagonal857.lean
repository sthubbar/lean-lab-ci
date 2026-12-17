import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.KumchevLiu2007.Eq33RouteC
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
The diagonal in a fixed square window for P0088 page 5 hypothesis A2.2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a
open scoped BigOperators

/-- The square window energy is the sum of the diagonal and the ordered
off-diagonal pairs. Each pair carries its own clipped overlap. -/
theorem square_window_energy_diagonal_split (Y u a b : ℝ) (c : ℕ → ℂ)
    (hab : 0 ≤ Y → a ≤ b) :
    (∫ t in a..b, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 * (∫ t in a..b,
      if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in a..b,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  classical
  by_cases hY : 0 ≤ Y
  · have hab' := hab hY
    let S := squareWindow Y
    let F (m n : ℕ) := (c m * (starRingEnd ℂ) (c n)).re *
      (∫ t in a..b,
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
        (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
    have hF (m n : ℕ) : F m n =
        max 0 (min b (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
          max a (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - u)) *
          (c m * (starRingEnd ℂ) (c n)).re := by
      have h := Task674.short_pair_integral ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) u a b 1 hab'
      rw [mul_one] at h
      have hmul : (∫ t in a..b,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
          ∫ t in a..b, if (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
            (t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u) then (1 : ℝ) else 0 := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        split_ifs <;> simp_all
      dsimp only [F]
      rw [hmul, h, mul_comm]
    have hdiag (m : ℕ) : F m m = ‖c m‖ ^ 2 *
        (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
      dsimp only [F]
      rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      split_ifs <;> simp
    rw [Task674.short_sum_energy_eq_pairs S c u a b hab']
    simp_rw [← hF]
    have hsum : (∑ m ∈ S, ∑ n ∈ S, F m n) =
        ∑ m ∈ S, (F m m + ∑ n ∈ S.filter (fun n => n ≠ m), F m n) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.filter_ne', Finset.add_sum_erase _ _ hm]
    rw [hsum, Finset.sum_add_distrib]
    simp only [hdiag, S, F]
  · have hEmpty : squareWindow Y = ∅ := by
      unfold squareWindow
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hY)]
      apply Finset.filter_eq_empty_iff.mpr
      intro m _ hm
      exact (not_lt_of_ge (Nat.cast_nonneg m)) hm.2
    simp [hEmpty]

/-- Each diagonal indicator is integrated over length at most u. -/
theorem short_square_diagonal_le {Y u a b K : ℝ} (hab : a ≤ b) (hu : 0 ≤ u)
    (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ K) :
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
      (Real.sqrt Y + 1) * K ^ 2 * u := by
  classical
  have hI (m : ℕ) :
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
    have h := Task674.short_pair_integral ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) u a b 1 hab
    simp only [and_self, min_self, max_self, mul_one] at h
    rw [h, max_le_iff]
    exact ⟨hu, by linarith [min_le_right b ((m : ℝ) ^ 2), le_max_right a ((m : ℝ) ^ 2 - u)]⟩
  calc
    _ ≤ ∑ m ∈ squareWindow Y, K ^ 2 * u := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2) (hI m)
        (intervalIntegral.integral_nonneg_of_forall hab (fun t => by split_ifs <;> norm_num))
        (sq_nonneg K)
    _ = ((squareWindow Y).card : ℝ) * K ^ 2 * u := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Eq33RouteC.squareWindow_card_le Y) (sq_nonneg K)) hu

/-- P0088 page 15. The dyadic diagonal estimate follows from the eighth
power margin in the block length for uniformly bounded coefficients. -/
theorem short_square_diagonal_block (B ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      ∀ u : ℝ, 0 ≤ u → u ≤ 3 * W → ∀ a b : ℝ, a ≤ b →
        ∀ c : ℕ → ℂ, (∀ m ∈ squareWindow (windowY X ε), ‖c m‖ ≤ K) →
        (∑ m ∈ squareWindow (windowY X ε), ‖c m‖ ^ 2 *
          (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Z, hMargin⟩ := Filter.eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (4 * B) (7 / 96) 1 (by norm_num) one_pos)
  refine ⟨6 * K ^ 2, max 3 Z, by positivity, ?_⟩
  intro X hX W hW u hu huW a b hab c hc
  have hX1 : 1 < X := by linarith [le_max_left (3 : ℝ) Z |>.trans hX]
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  have hL : 0 < L := Real.log_pos hX1
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1.le (by positivity)
  have hroot : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  have heq : P ^ (4 : ℕ) = L ^ (4 * B) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hm : P ^ (4 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := by
    rw [heq]
    calc
      _ ≤ X ^ (7 / 96 : ℝ) := by
        simpa only [L, one_mul] using hMargin X ((le_max_right _ _).trans hX)
      _ ≤ _ := by
        rw [show Y = X ^ (7 / 12 + ε / 2) from rfl, ← Real.rpow_mul (by linarith : 0 ≤ X)]
        exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  have hsmall : Real.sqrt Y * P ^ (4 : ℕ) ≤ W := by
    calc
      _ ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)
      _ = Y ^ (5 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < Y)]
        norm_num
      _ ≤ W := hW
  have hW0 : 0 ≤ W := by linarith
  change _ ≤ 6 * K ^ 2 * W ^ 2 * P ^ (-4 : ℤ)
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  calc
    _ ≤ (Real.sqrt Y + 1) * K ^ 2 * u := short_square_diagonal_le hab hu c hc
    _ ≤ (2 * Real.sqrt Y) * K ^ 2 * (3 * W) := by
      gcongr
      linarith
    _ ≤ 6 * K ^ 2 * W ^ 2 / P ^ (4 : ℕ) := by
      apply (le_div_iff₀ (pow_pos hP 4)).mpr
      have h := mul_le_mul_of_nonneg_left hsmall
        (show 0 ≤ 6 * K ^ 2 * W by positivity)
      convert h using 1 <;> ring

/-- The principal discrete square model is uniformly bounded. The
summands have a reciprocal prime factor and a logarithm of at least
half the logarithm of the index. -/
theorem square_discrete_model_le_four (z : ℝ) (m : ℕ) :
    |∑ p ∈ (Finset.range (m + 1)).filter
      (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m),
      1 / ((p : ℝ) * Real.log ((m : ℝ) / p))| ≤ 4 := by
  classical
  let S := (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m)
  change |∑ p ∈ S, 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))| ≤ 4
  by_cases hm : 3 ≤ m
  · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hL : 1 ≤ Real.log (m : ℝ) := (Real.le_log_iff_exp_le hm0).mpr
      (Real.exp_one_lt_three.le.trans hm3)
    have hterm (p : ℕ) (hp : p ∈ S) :
        0 ≤ 1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) ∧
          1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) ≤
            (2 / Real.log (m : ℝ)) * (p : ℝ)⁻¹ := by
      obtain ⟨_, hpPrime, _, hpSq⟩ := Finset.mem_filter.mp hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
      have hpSq' : (p : ℝ) ^ 2 ≤ m := by
        exact_mod_cast (show p ^ (2 : ℕ) ≤ m by simpa only [pow_two] using hpSq)
      have hlogp := Real.log_le_log (pow_pos hp0 2) hpSq'
      rw [Real.log_pow] at hlogp
      have hlogmp : Real.log (m : ℝ) / 2 ≤ Real.log ((m : ℝ) / p) := by
        rw [Real.log_div hm0.ne' hp0.ne']
        norm_num at hlogp
        linarith
      have hLp : 0 < Real.log ((m : ℝ) / p) := by linarith
      refine ⟨one_div_nonneg.mpr (mul_nonneg hp0.le hLp.le), ?_⟩
      calc
        _ ≤ 1 / ((p : ℝ) * (Real.log (m : ℝ) / 2)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlogmp hp0.le)
        _ = _ := by field_simp
    have hSub : S ⊆ Finset.Icc 1 m := by
      intro p hp
      obtain ⟨hr, ht, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨ht.pos, Finset.mem_range_succ_iff.mp hr⟩
    have hSum : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ 1 + Real.log (m : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun p _ _ => by positivity)).trans ?_
      have hHarm := harmonic_le_one_add_log m
      rw [harmonic_eq_sum_Icc] at hHarm
      push_cast at hHarm
      exact hHarm
    rw [abs_of_nonneg (Finset.sum_nonneg (fun p hp => (hterm p hp).1))]
    calc
      _ ≤ ∑ p ∈ S, (2 / Real.log (m : ℝ)) * (p : ℝ)⁻¹ :=
        Finset.sum_le_sum (fun p hp => (hterm p hp).2)
      _ ≤ (2 / Real.log (m : ℝ)) * (1 + Real.log (m : ℝ)) := by
        rw [← Finset.mul_sum]
        gcongr
      _ ≤ 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < Real.log (m : ℝ))]
        linarith
  · have hEmpty : S = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ hp
      have h₂ := hp.1.two_le
      have h₄ : 4 ≤ p * p := Nat.mul_le_mul h₂ h₂
      omega
    simp [hEmpty]

example := square_window_energy_diagonal_split 16 4 4 8 (fun _ => 1)
  (by intro; norm_num)

example := short_square_diagonal_le (Y := 16) (u := 4) (a := 4) (b := 8) (K := 1)
  (by norm_num) (by norm_num) (fun _ => 1) (by simp)

example := short_square_diagonal_block 1 (1 / 6) 1 (by norm_num) (by norm_num)

example := square_discrete_model_le_four 2 16

end LeanLab.KumchevLiu2007.BlockSplit628

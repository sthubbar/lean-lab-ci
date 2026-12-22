import Mathlib

namespace LeanLab.BHP1997.Decomp561e

open MeasureTheory Set

/-- P0069 pages 8 and 9, displays 2.10 and 2.11. A unit period meets only a bounded
number of nearest half-integers, after translating by the phase. For each half-integer,
use intervals of width one over H and a telescoping majorant for the squared kernel. -/
theorem two_pole_weight_integral_le {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (hf0 : ∀ t, 0 ≤ f t) {a ζ H U : ℝ} (hH : 2 ≤ H) (hU : 0 ≤ U)
    (hperiod : ∀ᵐ t ∂μ, t ∈ Ioc a (a + 1))
    (hlocal : ∀ c : ℝ, ∫ t in Ioo (c - 1 / H) (c + 1 / H), f t ∂μ ≤ U) :
    (∫ t, f t *
      (if ‖((2 * (t - ζ) : ℝ) : AddCircle (1 : ℝ))‖ = 0 then H
       else min H (1 / ‖((2 * (t - ζ) : ℝ) : AddCircle (1 : ℝ))‖)) ^ 2 ∂μ) ≤
      16 * H ^ 2 * U := by
  classical
  have hH0 : 0 < H := by linarith
  let first : ℤ := ⌊2 * (a - ζ)⌋
  let poles := Finset.Icc first (first + 3)
  let n := ⌈H⌉₊ + 1
  let bins := Finset.range n
  let ball (c : ℝ) := Ioo (c - 1 / H) (c + 1 / H)
  let center (k : ℤ) := ζ + (k : ℝ) / 2
  let offset (j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / H
  let piece (k : ℤ) (j : ℕ) (t : ℝ) :=
    (ball (center k + offset j)).indicator f t + (ball (center k - offset j)).indicator f t
  let weight (j : ℕ) : ℝ := 2 * H ^ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2))
  let bound (k : ℤ) (t : ℝ) := ∑ j ∈ bins, weight j * piece k j t
  have hball (c : ℝ) : MeasurableSet (ball c) := measurableSet_Ioo
  have hpiece (k : ℤ) (j : ℕ) : Integrable (piece k j) μ :=
    (hf.indicator (hball _)).add (hf.indicator (hball _))
  have hpiece0 (k : ℤ) (j : ℕ) (t : ℝ) : 0 ≤ piece k j t := by
    exact add_nonneg (Set.indicator_nonneg (fun t _ => hf0 t) _)
      (Set.indicator_nonneg (fun t _ => hf0 t) _)
  have hweight0 (j : ℕ) : 0 ≤ weight j := by dsimp [weight]; positivity
  have hbound (k : ℤ) : Integrable (bound k) μ :=
    integrable_finsetSum _ fun j _ => (hpiece k j).const_mul (weight j)
  have hbound0 (k : ℤ) (t : ℝ) : 0 ≤ bound k t :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hweight0 j) (hpiece0 k j t)
  have hmajor : ∀ᵐ t ∂μ,
      f t * (if ‖((2 * (t - ζ) : ℝ) : AddCircle (1 : ℝ))‖ = 0 then H
        else min H (1 / ‖((2 * (t - ζ) : ℝ) : AddCircle (1 : ℝ))‖)) ^ 2 ≤
        ∑ k ∈ poles, bound k t := by
    filter_upwards [hperiod] with t ht
    let y : ℝ := 2 * (t - ζ)
    let k : ℤ := round y
    have hround : |y - (k : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have hylo : (first : ℝ) ≤ y := (Int.floor_le _).trans (by dsimp [y]; linarith [ht.1])
    have hyhi : y < (first : ℝ) + 3 := by
      have hfhi := Int.lt_floor_add_one (2 * (a - ζ))
      dsimp [y, first]
      linarith [ht.2]
    rw [abs_le] at hround
    have hk₁ : first ≤ k := by
      by_contra! h
      have hi : (k : ℝ) + 1 ≤ first := by exact_mod_cast (show k + 1 ≤ first by omega)
      linarith [hround.2]
    have hk₂ : k ≤ first + 3 := by
      by_contra! h
      have hi : (first : ℝ) + 4 ≤ k := by exact_mod_cast (show first + 4 ≤ k by omega)
      linarith [hround.1]
    have hk : k ∈ poles := Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩
    let d : ℝ := |t - center k|
    have hnorm : ‖((2 * (t - ζ) : ℝ) : AddCircle (1 : ℝ))‖ = 2 * d := by
      rw [UnitAddCircle.norm_eq]
      change |y - (k : ℝ)| = 2 * |t - center k|
      rw [show y - (k : ℝ) = 2 * (t - center k) by dsimp [y, center]; ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hd0 : 0 ≤ d := abs_nonneg _
    have hd₄ : d ≤ 1 / 4 := by
      have ha : |y - (k : ℝ)| = 2 * d := by rw [← hnorm, UnitAddCircle.norm_eq]
      linarith [abs_le.mpr hround, ha]
    let j := ⌊H * d⌋₊
    have hjlo : (j : ℝ) ≤ H * d := Nat.floor_le (mul_nonneg hH0.le hd0)
    have hjhi : H * d < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj : j ∈ bins := by
      have h₁ : H * d ≤ H := by nlinarith
      have h₂ : (j : ℝ) ≤ (⌈H⌉₊ : ℝ) := hjlo.trans (h₁.trans (Nat.le_ceil H))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h₂))
    have hdo : |d - offset j| < 1 / H := by
      apply abs_lt.mpr
      dsimp [offset]
      constructor
      · have h : (j : ℝ) / H ≤ d :=
          (div_le_iff₀ hH0).2 (by simpa [mul_comm] using hjlo)
        have he : ((j : ℝ) + 1 / 2) / H = (j : ℝ) / H + (1 / 2) / H := add_div _ _ _
        rw [he]
        have hh : (1 / 2 : ℝ) / H < 1 / H := div_lt_div_of_pos_right (by norm_num) hH0
        linarith
      · have h := (lt_div_iff₀ hH0).2 (by simpa [mul_comm] using hjhi)
        have he : ((j : ℝ) + 1) / H = ((j : ℝ) + 1 / 2) / H + (1 / 2) / H := by ring
        rw [he] at h
        have hh : (1 / 2 : ℝ) / H < 1 / H := div_lt_div_of_pos_right (by norm_num) hH0
        linarith
    have hfp : f t ≤ piece k j t := by
      by_cases hside : center k ≤ t
      · rw [show d = t - center k from abs_of_nonneg (sub_nonneg.mpr hside)] at hdo
        have hb : t ∈ ball (center k + offset j) := by
          have h := abs_lt.mp hdo
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        simp only [piece, Set.indicator_of_mem hb]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun t _ => hf0 t) _)
      · rw [show d = -(t - center k) from abs_of_neg (by linarith)] at hdo
        have hb : t ∈ ball (center k - offset j) := by
          have h := abs_lt.mp hdo
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
        simp only [piece, Set.indicator_of_mem hb]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun t _ => hf0 t) _)
    let w : ℝ := if 2 * d = 0 then H else min H (1 / (2 * d))
    have hw0 : 0 ≤ w := by
      dsimp [w]
      split
      · exact hH0.le
      · exact le_min hH0.le (by positivity)
    have hwH : w ≤ H := by dsimp [w]; split <;> simp
    have hwsq : w ^ 2 ≤ weight j := by
      by_cases hj0 : j = 0
      · have he : weight j = H ^ 2 := by simp [hj0, weight]
        rw [he]
        exact pow_le_pow_left₀ hw0 hwH 2
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj0)
        have hjp : 0 < (j : ℝ) := zero_lt_one.trans_le hj1
        have hdp : 0 < d := by
          by_contra! h
          have hz : d = 0 := le_antisymm h hd0
          rw [hz, mul_zero] at hjlo
          linarith
        have hw : w ≤ H / (2 * (j : ℝ)) := by
          dsimp [w]
          simp only [show 2 * d ≠ 0 by positivity, ite_false]
          refine (min_le_right _ _).trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
          nlinarith
        refine (pow_le_pow_left₀ hw0 hw 2).trans ?_
        rw [div_pow]
        have hden : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 2 * (2 * (j : ℝ)) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (show 0 ≤ (j : ℝ) + 1 by positivity)]
        change H ^ 2 / (2 * (j : ℝ)) ^ 2 ≤
          2 * H ^ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2))
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        exact (mul_le_mul_of_nonneg_left hden (sq_nonneg H)).trans_eq (by ring)
    rw [hnorm]
    change f t * w ^ 2 ≤ _
    calc
      _ ≤ f t * weight j := mul_le_mul_of_nonneg_left hwsq (hf0 t)
      _ ≤ weight j * piece k j t := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hfp (hweight0 j)
      _ ≤ bound k t :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hweight0 i) (hpiece0 k i t)) hj
      _ ≤ _ := Finset.single_le_sum (fun l _ => hbound0 l t) hk
  have hsum : ∑ j ∈ bins, weight j ≤ 2 * H ^ 2 := by
    have htele (m : ℕ) : ∑ j ∈ Finset.range m, weight j =
        2 * H ^ 2 * (1 - 1 / ((m : ℝ) + 1)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [weight]
        push_cast
        have h₁ : (m : ℝ) + 1 ≠ 0 := by positivity
        have h₂ : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h₁, h₂, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
        ring
    rw [htele n]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hpiece_bound (k : ℤ) (j : ℕ) : (∫ t, piece k j t ∂μ) ≤ 2 * U := by
    dsimp [piece]
    rw [integral_add (hf.indicator (hball _)) (hf.indicator (hball _)),
      integral_indicator (hball _), integral_indicator (hball _)]
    linarith [hlocal (center k + offset j), hlocal (center k - offset j)]
  have hbound_int (k : ℤ) : (∫ t, bound k t ∂μ) ≤ 4 * H ^ 2 * U := by
    dsimp [bound]
    rw [integral_finsetSum _ (fun j _ => (hpiece k j).const_mul (weight j))]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ j ∈ bins, weight j * (2 * U) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hpiece_bound k j) (hweight0 j))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)
  refine (integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (hf0 t) (sq_nonneg _))
    (integrable_finsetSum _ (fun k _ => hbound k)) hmajor).trans ?_
  rw [integral_finsetSum _ (fun k _ => hbound k)]
  calc
    _ ≤ ∑ _k ∈ poles, 4 * H ^ 2 * U := Finset.sum_le_sum (fun k _ => hbound_int k)
    _ = _ := by
      have hcard : poles.card = 4 := by
        dsimp [poles]
        rw [Int.card_Icc]
        ring_nf
        norm_num
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring

end LeanLab.BHP1997.Decomp561e

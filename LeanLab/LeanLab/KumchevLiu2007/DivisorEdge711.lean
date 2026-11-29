/-
P0088 pages 11 and 12, finite divisor estimates for the edge of display 52.
These are elementary proof inputs for the existing short divisor edge bound.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib
import LeanLab.KumchevLiu2007.KernelSumCount1122
namespace LeanLab.KumchevLiu2007.Task711
open scoped BigOperators
/-- P0088 pages 11 and 12, a derived divisor pairing bound.
If m is nonzero and at most R squared, at least half its divisors are at
most R. This uses the divisor quotient pairing, not a divisor asymptotic. -/
theorem divisor_card_le_twice_small (m : ℕ) (R : ℝ) (hm : m ≠ 0) (hR : 0 ≤ R) (hmR : (m : ℝ) ≤ R ^ 2) :
    m.divisors.card ≤ 2 * (m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R)).card := by
  classical
  let T := m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R)
  let U := m.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ R)
  have hU : U.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun d : ℕ => m / d)
    · intro d hd
      obtain ⟨hdm, hdR⟩ := Finset.mem_filter.mp hd
      have hdiv : d ∣ m := Nat.mem_divisors.mp hdm |>.1
      have hqdiv : m / d ∣ m := Nat.div_dvd_of_dvd hdiv
      have he : (d : ℝ) * (m / d : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hdiv
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨hqdiv, hm⟩, ?_⟩
      by_contra hq
      have hq' : R < (m / d : ℕ) := lt_of_not_ge hq
      have hq0 : (0 : ℝ) < (m / d : ℕ) := hR.trans_lt hq'
      have hprod : R ^ 2 < (d : ℝ) * (m / d : ℕ) := by
        calc
          R ^ 2 = R * R := by ring
          _ ≤ R * (m / d : ℕ) := mul_le_mul_of_nonneg_left hq'.le hR
          _ < (d : ℝ) * (m / d : ℕ) := mul_lt_mul_of_pos_right (lt_of_not_ge hdR) hq0
      linarith
    · intro d hd e he hde
      exact (Nat.div_eq_iff_eq_of_dvd_dvd hm
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1).mp hde
  have hpart := Finset.card_filter_add_card_filter_not
    (s := m.divisors) (fun d : ℕ => (d : ℝ) ≤ R)
  change T.card + U.card = m.divisors.card at hpart
  change m.divisors.card ≤ 2 * T.card
  omega
/-- P0088 pages 11 and 12, a derived short square count with a divisor.
Dividing every frequency index by a positive natural d changes the square
window length by d squared. The count costs H over two s d plus one. -/
theorem square_multiples_card_le (s A H : ℝ) (hs : 0 < s) (hH : 0 ≤ H) (S : Finset ℕ)
    (hS : ∀ m ∈ S, s ≤ (m : ℝ) ∧ A ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 < A + H)
    (d : ℕ) (hd : 0 < d) :
    ((S.filter (fun m => d ∣ m)).card : ℝ) ≤ H / (2 * s * d) + 1 := by
  classical
  let U := S.filter (fun m => d ∣ m)
  let T := U.image (fun m => m / d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hinj : Set.InjOn (fun m : ℕ => m / d) U := by
    intro m hm n hn he
    have hmdiv := (Finset.mem_filter.mp hm).2
    have hndiv := (Finset.mem_filter.mp hn).2
    calc m = d * (m / d) := (Nat.mul_div_cancel' hmdiv).symm
      _ = d * (n / d) := congrArg (fun k : ℕ => d * k) he
      _ = n := Nat.mul_div_cancel' hndiv
  have hcard : T.card = U.card := Finset.card_image_of_injOn hinj
  have hT : ∀ k ∈ T, s / d ≤ (k : ℝ) ∧ A / (d : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 ∧
      (k : ℝ) ^ 2 < A / (d : ℝ) ^ 2 + (H / (d : ℝ) ^ 2) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hmS, hdm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hsm, hAm, hmH⟩ := hS m hmS
    have he : (m : ℝ) = (d : ℝ) * (m / d : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdm).symm
    have hsq : ((m / d : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      rw [he]
      ring
    refine ⟨?_, ?_, ?_⟩
    · apply (div_le_iff₀ hd0).mpr
      simpa only [he, mul_comm] using hsm
    · apply (div_le_iff₀ (sq_pos_of_pos hd0)).mpr
      simpa only [hsq] using hAm
    · rw [← add_div]
      apply (lt_div_iff₀ (sq_pos_of_pos hd0)).mpr
      simpa only [hsq] using hmH
  have hc := KernelSumCount1122.card_squares_window (s / d) (A / (d : ℝ) ^ 2)
    (H / (d : ℝ) ^ 2) (by positivity) (by positivity) T hT
  rw [hcard] at hc
  change (U.card : ℝ) ≤ _
  convert hc using 1
  field_simp <;> ring

/-- P0088 pages 11 and 12, a derived finite hyperbola bound.
For indices at least s in a square window of length H and at most R
squared, the divisor mass is at most H over s times one plus log R,
plus two R. Pair divisors, count multiples, and use the Mathlib harmonic bound. -/
theorem sum_divisors_short_squares_le (s A H R : ℝ) (hs : 0 < s) (hH : 0 ≤ H) (hR : 1 ≤ R) (S : Finset ℕ)
    (hS : ∀ m ∈ S, s ≤ (m : ℝ) ∧ A ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 < A + H)
    (hmR : ∀ m ∈ S, (m : ℝ) ≤ R ^ 2) :
    (∑ m ∈ S, (m.divisors.card : ℝ)) ≤ H / s * (1 + Real.log R) + 2 * R := by
  classical
  let D := Finset.Icc 1 ⌊R⌋₊
  have hp : ∀ m ∈ S, (m.divisors.card : ℝ) ≤
      2 * (∑ d ∈ D, if d ∣ m then (1 : ℝ) else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      intro hz
      have hsm := (hS m hm).1
      rw [hz, Nat.cast_zero] at hsm
      linarith
    have hpair := divisor_card_le_twice_small m R hm0 (by linarith) (hmR m hm)
    have hsub : m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R) ⊆ D.filter (fun d => d ∣ m) := by
      intro d hd
      obtain ⟨hdm, hdR⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdm, Nat.le_floor hdR⟩, Nat.dvd_of_mem_divisors hdm⟩
    have hh := hpair.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have hh' : (m.divisors.card : ℝ) ≤ 2 * ((D.filter (fun d => d ∣ m)).card : ℝ) := by
      exact_mod_cast hh
    simpa using hh'
  have hc : ∀ d ∈ D, ((S.filter (fun m => d ∣ m)).card : ℝ) ≤ H / (2 * s * d) + 1 := by
    intro d hd
    exact square_multiples_card_le s A H hs hH S hS d (Finset.mem_Icc.mp hd).1
  have hharm : (∑ d ∈ D, 1 / (d : ℝ)) ≤ 1 + Real.log R := by
    simpa only [D, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using harmonic_floor_le_one_add_log R hR
  have hcard : (D.card : ℝ) ≤ R := by
    have he : D.card = ⌊R⌋₊ := by simp [D]
    rw [he]
    exact Nat.floor_le (by linarith)
  calc
    _ ≤ ∑ m ∈ S, 2 * (∑ d ∈ D, if d ∣ m then (1 : ℝ) else 0) := Finset.sum_le_sum hp
    _ = 2 * ∑ d ∈ D, ((S.filter (fun m => d ∣ m)).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      simp
    _ ≤ 2 * ∑ d ∈ D, (H / (2 * s * d) + 1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc) (by norm_num)
    _ = H / s * (∑ d ∈ D, 1 / (d : ℝ)) + 2 * (D.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have he : (∑ d ∈ D, H / (2 * s * d)) = H / (2 * s) * (∑ d ∈ D, 1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        field_simp
      rw [he]
      field_simp
    _ ≤ H / s * (1 + Real.log R) + 2 * R :=
      add_le_add (mul_le_mul_of_nonneg_left hharm (div_nonneg hH hs.le))
        (mul_le_mul_of_nonneg_left hcard (by norm_num))

end LeanLab.KumchevLiu2007.Task711

#print axioms LeanLab.KumchevLiu2007.Task711.divisor_card_le_twice_small

#print axioms LeanLab.KumchevLiu2007.Task711.square_multiples_card_le

#print axioms LeanLab.KumchevLiu2007.Task711.sum_divisors_short_squares_le

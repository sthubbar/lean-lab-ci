import LeanLab.BS2022GRH.SchoenfeldBitCount883
import LeanLab.LiuWang2002.P2M655Core

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real
open LeanLab.Verifications.Top50.Bits
open LeanLab.BS2022GRH.SchoenfeldBitCount883
open LeanLab.LiuWang2002.P2M655.DusartCert

set_option Elab.async false

/-- The bit map sum of an arbitrary natural weight over a window equals the
corresponding sum over the primes in the window. -/
theorem bitmap_poly_sum_eq_z3v8 (lo width : ℕ) (hlo : 2 ≤ lo)
    (hhi : lo + width ≤ 10 ^ 8) (F : ℕ → ℕ) :
    (∑ i ∈ range width,
        if (wpm lo width).testBit i then F (lo + i) else 0) =
      ∑ p ∈ (Ico lo (lo + width)).filter Nat.Prime, F p := by
  rw [← sum_filter]
  apply sum_bij (fun i _ => lo + i)
  · intro i hi
    simp only [mem_filter, mem_range, windowBitmap_bit hlo hhi] at hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hi.2.2⟩
  · intro a _ b _ hab
    omega
  · intro p hp
    obtain ⟨hI, hpprime⟩ := mem_filter.mp hp
    obtain ⟨hplo, hphi⟩ := mem_Ico.mp hI
    refine ⟨p - lo, ?_, by omega⟩
    simp only [mem_filter, mem_range, windowBitmap_bit hlo hhi]
    exact ⟨by omega, by omega, by simpa only [Nat.add_sub_of_le hplo] using hpprime⟩
  · intro i _
    rfl

private lemma coeff720720_z3v8 (j : ℕ) (hj : j < 16) :
    (((720720 / (j + 1) : ℕ)) : ℝ) = (720720 : ℝ) / (j + 1) := by
  interval_cases j <;> norm_num

private lemma term_id_z3v8 (a d j : ℕ) (ha : 0 < a) (hj : j < 16) :
    ((((d : ℕ) : ℝ) / (a : ℝ)) ^ (j + 1) / ((j : ℝ) + 1)) =
      (((720720 / (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ (16 - (j + 1)) *
        ((d : ℕ) : ℝ) ^ (j + 1)) /
        (720720 * (a : ℝ) ^ 16) := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hA : (a : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ haR
  have hJ : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h720 : (720720 : ℝ) ≠ 0 := by norm_num
  have hpow : (a : ℝ) ^ (16 - (j + 1)) * (a : ℝ) ^ (j + 1) = (a : ℝ) ^ 16 := by
    rw [← pow_add]
    congr 1
    omega
  have hJc : (720720 : ℝ) / ((j : ℝ) + 1) * ((j : ℝ) + 1) = 720720 :=
    div_mul_cancel₀ (720720 : ℝ) hJ
  rw [coeff720720_z3v8 j hj, div_pow, div_div]
  rw [div_eq_div_iff (mul_ne_zero hA hJ) (mul_ne_zero h720 (pow_ne_zero _ haR))]
  have hstep : ((720720 : ℝ) / ((j : ℝ) + 1) * ((j : ℝ) + 1)) *
        ((a : ℝ) ^ (16 - (j + 1)) * (a : ℝ) ^ (j + 1)) * ((d : ℕ) : ℝ) ^ (j + 1) =
      720720 * ((a : ℝ) ^ (16 - (j + 1)) * (a : ℝ) ^ (j + 1)) *
        ((d : ℕ) : ℝ) ^ (j + 1) := by rw [hJc]
  calc ((d : ℕ) : ℝ) ^ (j + 1) * (720720 * (a : ℝ) ^ 16)
      = 720720 * ((a : ℝ) ^ (16 - (j + 1)) * (a : ℝ) ^ (j + 1)) *
          ((d : ℕ) : ℝ) ^ (j + 1) := by rw [← hpow]; ac_rfl
    _ = ((720720 : ℝ) / ((j : ℝ) + 1) * ((j : ℝ) + 1)) *
          ((a : ℝ) ^ (16 - (j + 1)) * (a : ℝ) ^ (j + 1)) *
          ((d : ℕ) : ℝ) ^ (j + 1) := by rw [← hstep]
    _ = (((720720 : ℝ) / ((j : ℝ) + 1)) * (a : ℝ) ^ (16 - (j + 1)) *
          ((d : ℕ) : ℝ) ^ (j + 1)) *
          ((a : ℝ) ^ (j + 1) * ((j : ℝ) + 1)) := by ac_rfl

/-- Sixteen terms of the logarithm series with an integer common denominator. -/
private theorem log_weight_error16_z3v8 {a p span : ℕ} (hp : 0 < p) (hpa : p ≤ a)
    (hd : a - p ≤ span) (hw : span < a) :
    |log (p : ℝ) - (log (a : ℝ) -
      (∑ j ∈ range 16,
        ((720720 / (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ (16 - (j + 1)) *
          ((a - p : ℕ) : ℝ) ^ (j + 1)) /
        (720720 * (a : ℝ) ^ 16))| ≤
      ((span : ℝ) / a) ^ 17 / (1 - (span : ℝ) / a) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast hp.trans_le hpa
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  let x : ℝ := ((a - p : ℕ) : ℝ) / a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hwidth : (span : ℝ) / a < 1 := (div_lt_one ha).mpr (by exact_mod_cast hw)
  have hxw : x ≤ (span : ℝ) / a :=
    div_le_div_of_nonneg_right (by exact_mod_cast hd) ha.le
  have h := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_nonneg hx0]; exact hxw.trans_lt hwidth) 16
  rw [abs_of_nonneg hx0] at h
  have hquot : 1 - x = (p : ℝ) / a := by
    dsimp [x]
    rw [Nat.cast_sub hpa]
    field_simp
    ring
  rw [hquot, log_div hpR.ne' ha.ne'] at h
  have hwgt : (∑ i ∈ range 16, x ^ (i + 1) / (i + 1)) =
      (∑ j ∈ range 16,
        ((720720 / (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ (16 - (j + 1)) *
          ((a - p : ℕ) : ℝ) ^ (j + 1)) /
        (720720 * (a : ℝ) ^ 16) := by
    dsimp [x]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    exact term_id_z3v8 a (a - p) j (by omega) (Finset.mem_range.mp hj)
  rw [hwgt] at h
  rw [show log (p : ℝ) - (log (a : ℝ) -
      (∑ j ∈ range 16,
        ((720720 / (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ (16 - (j + 1)) *
          ((a - p : ℕ) : ℝ) ^ (j + 1)) /
        (720720 * (a : ℝ) ^ 16)) =
      (∑ j ∈ range 16,
        ((720720 / (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ (16 - (j + 1)) *
          ((a - p : ℕ) : ℝ) ^ (j + 1)) /
        (720720 * (a : ℝ) ^ 16) +
        (log (p : ℝ) - log (a : ℝ)) by ring]
  refine h.trans ?_
  gcongr
  linarith

set_option maxHeartbeats 0 in
theorem horner16_eq_z3v8 (a d : ℕ) :
    d * (720720 * a ^ 15 + d * (360360 * a ^ 14 + d * (240240 * a ^ 13 + d * (180180 * a ^ 12 + d * (144144 * a ^ 11 + d * (120120 * a ^ 10 + d * (102960 * a ^ 9 + d * (90090 * a ^ 8 + d * (80080 * a ^ 7 + d * (72072 * a ^ 6 + d * (65520 * a ^ 5 + d * (60060 * a ^ 4 + d * (55440 * a ^ 3 + d * (51480 * a ^ 2 + d * (48048 * a ^ 1 + d * 45045))))))))))))))) =
      ∑ j ∈ range 16, (720720 / (j + 1) : ℕ) * a ^ (16 - (j + 1)) * d ^ (j + 1) := by
  let lhs : ℕ := d * (720720 * a ^ 15 + d * (360360 * a ^ 14 + d * (240240 * a ^ 13 + d * (180180 * a ^ 12 + d * (144144 * a ^ 11 + d * (120120 * a ^ 10 + d * (102960 * a ^ 9 + d * (90090 * a ^ 8 + d * (80080 * a ^ 7 + d * (72072 * a ^ 6 + d * (65520 * a ^ 5 + d * (60060 * a ^ 4 + d * (55440 * a ^ 3 + d * (51480 * a ^ 2 + d * (48048 * a ^ 1 + d * 45045)))))))))))))))
  let f : ℕ → ℕ := fun j =>
    match j with
    | 0 => 720720 * a ^ 15 * d ^ 1
    | 1 => 360360 * a ^ 14 * d ^ 2
    | 2 => 240240 * a ^ 13 * d ^ 3
    | 3 => 180180 * a ^ 12 * d ^ 4
    | 4 => 144144 * a ^ 11 * d ^ 5
    | 5 => 120120 * a ^ 10 * d ^ 6
    | 6 => 102960 * a ^ 9 * d ^ 7
    | 7 => 90090 * a ^ 8 * d ^ 8
    | 8 => 80080 * a ^ 7 * d ^ 9
    | 9 => 72072 * a ^ 6 * d ^ 10
    | 10 => 65520 * a ^ 5 * d ^ 11
    | 11 => 60060 * a ^ 4 * d ^ 12
    | 12 => 55440 * a ^ 3 * d ^ 13
    | 13 => 51480 * a ^ 2 * d ^ 14
    | 14 => 48048 * a ^ 1 * d ^ 15
    | 15 => 45045 * d ^ 16
    | _ => 0
  change lhs = ∑ j ∈ Finset.range (15 + 1), f j
  rw [Finset.sum_range_succ]
  change lhs = ((∑ j ∈ Finset.range (14 + 1), f j) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((∑ j ∈ Finset.range (13 + 1), f j) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((∑ j ∈ Finset.range (12 + 1), f j) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((((∑ j ∈ Finset.range (11 + 1), f j) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((((∑ j ∈ Finset.range (10 + 1), f j) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((((((∑ j ∈ Finset.range (9 + 1), f j) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((((((∑ j ∈ Finset.range (8 + 1), f j) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((((((((∑ j ∈ Finset.range (7 + 1), f j) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((((((((∑ j ∈ Finset.range (6 + 1), f j) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((((((((((∑ j ∈ Finset.range (5 + 1), f j) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((((((((((∑ j ∈ Finset.range (4 + 1), f j) + f 5) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((((((((((((∑ j ∈ Finset.range (3 + 1), f j) + f 4) + f 5) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((((((((((((∑ j ∈ Finset.range (2 + 1), f j) + f 3) + f 4) + f 5) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = (((((((((((((((∑ j ∈ Finset.range (1 + 1), f j) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  change lhs = ((((((((((((((((∑ j ∈ Finset.range (0 + 1), f j) + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)
  rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  simp only [lhs, f]
  ring

/-- A window logarithm enclosure from an integer power-sum certificate. -/
theorem window_log_bound16_z3v8 (lo width a C K : ℕ)
    (hlo : 2 ≤ lo) (hle : lo + width ≤ a) (hlt : lo < a)
    (hC : ((Ico lo (lo + width)).filter Nat.Prime).card = C)
    (hK : (∑ p ∈ (Ico lo (lo + width)).filter Nat.Prime,
        ∑ j ∈ range 16,
          (720720 / (j + 1) : ℕ) * a ^ (16 - (j + 1)) *
            (a - p) ^ (j + 1)) = K) :
    |(∑ p ∈ (Ico lo (lo + width)).filter Nat.Prime, log (p : ℝ)) -
      ((C : ℝ) * log (a : ℝ) -
        (K : ℝ) / (720720 * (a : ℝ) ^ 16))| ≤
      (C : ℝ) * ((((a - lo : ℕ) : ℝ) / (a : ℝ)) ^ 17 /
        (1 - (((a - lo : ℕ) : ℝ) / (a : ℝ)))) := by
  let S : Finset ℕ := (Ico lo (lo + width)).filter Nat.Prime
  let poly : ℕ → ℝ := fun p =>
    (∑ j ∈ range 16,
      ((720720 / (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ (16 - (j + 1)) *
        ((a - p : ℕ) : ℝ) ^ (j + 1)) /
      (720720 * (a : ℝ) ^ 16)
  have hpolyK : (∑ p ∈ S, poly p) = (K : ℝ) / (720720 * (a : ℝ) ^ 16) := by
    have h1 : (∑ p ∈ S, poly p) =
        ((∑ p ∈ S, ∑ j ∈ range 16,
          (720720 / (j + 1) : ℕ) * a ^ (16 - (j + 1)) *
            (a - p) ^ (j + 1) : ℕ) : ℝ) / (720720 * (a : ℝ) ^ 16) := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [poly]
      push_cast
      rfl
    have h2 : (∑ p ∈ S, ∑ j ∈ range 16,
          (720720 / (j + 1) : ℕ) * a ^ (16 - (j + 1)) *
            (a - p) ^ (j + 1) : ℕ) = K := hK
    rw [h1, h2]
  have hsplit : (∑ p ∈ S, log (p : ℝ)) -
      ((C : ℝ) * log (a : ℝ) -
        (K : ℝ) / (720720 * (a : ℝ) ^ 16)) =
      ∑ p ∈ S, (log (p : ℝ) - (log (a : ℝ) - poly p)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hC, hpolyK, nsmul_eq_mul]
  rw [hsplit]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpoint : ∀ p ∈ S, |log (p : ℝ) - (log (a : ℝ) - poly p)| ≤
      (((a - lo : ℕ) : ℝ) / (a : ℝ)) ^ 17 /
        (1 - (((a - lo : ℕ) : ℝ) / (a : ℝ))) := by
    intro p hp
    obtain ⟨hI, hpprime⟩ := mem_filter.mp hp
    obtain ⟨hplo, hphi⟩ := mem_Ico.mp hI
    have hp_le : p ≤ a := le_trans (le_of_lt hphi) hle
    have hd : a - p ≤ a - lo := by omega
    have hw : a - lo < a := by omega
    have := log_weight_error16_z3v8 hpprime.pos hp_le hd hw
    dsimp [poly]
    exact this
  calc (∑ p ∈ S, |log (p : ℝ) - (log (a : ℝ) - poly p)|)
      ≤ ∑ p ∈ S, ((((a - lo : ℕ) : ℝ) / (a : ℝ)) ^ 17 /
          (1 - (((a - lo : ℕ) : ℝ) / (a : ℝ)))) :=
        Finset.sum_le_sum hpoint
    _ = (C : ℝ) * ((((a - lo : ℕ) : ℝ) / (a : ℝ)) ^ 17 /
          (1 - (((a - lo : ℕ) : ℝ) / (a : ℝ)))) := by
        rw [Finset.sum_const, hC, nsmul_eq_mul]

/-- Additivity of filtered interval sums. -/
theorem sum_filter_Ico_add_z3v8 (f : ℕ → ℝ) (q : ℕ → Prop) [DecidablePred q]
    {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    (∑ p ∈ (Ico a b).filter q, f p) + (∑ p ∈ (Ico b c).filter q, f p) =
      ∑ p ∈ (Ico a c).filter q, f p := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_Ico_consecutive _ h1 h2

/-- The initial interval [0,2) has no prime. -/
theorem sum_filter_Ico_two_z3v8 (U : ℕ) (h : 2 ≤ U) :
    (∑ p ∈ (Ico 0 U).filter Nat.Prime, log (p : ℝ)) =
      ∑ p ∈ (Ico 2 U).filter Nat.Prime, log (p : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_Ico_consecutive (fun p : ℕ => if Nat.Prime p then log (p : ℝ) else 0)
    (by decide : (0 : ℕ) ≤ 2) h]
  have hzero : (∑ x ∈ Ico 0 2,
      if Nat.Prime x then log (x : ℝ) else 0) = 0 := by
    have h0 : ¬ Nat.Prime 0 := fun hp => by have := hp.two_le; omega
    have h1 : ¬ Nat.Prime 1 := fun hp => by have := hp.two_le; omega
    rw [show Ico 0 2 = ({0, 1} : Finset ℕ) by decide]
    simp [h0, h1]
  rw [hzero, zero_add]

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

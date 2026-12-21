/- AI wrote this Lean code. Weighted prime bitmap for the Schoenfeld endpoint on
   p. 340. Binary Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldBitCount883
import LeanLab.LiuWang2002.P2M655Core

namespace LeanLab.BS2022GRH.SchoenfeldTheta887

open Finset Real SchoenfeldBitCount883
open LeanLab.Verifications.Top50.Bits
open LeanLab.LiuWang2002.P2M655.DusartCert

/-- Sum weights selected by a bitmap, halving the bitmap at each step. -/
private def bitmapSum (weight : ℕ → ℕ) (bits start : ℕ) : ℕ → ℕ
  | 0 => if bits.testBit 0 then weight start else 0
  | k + 1 =>
    bitmapSum weight (bits % 2 ^ (2 ^ k)) start k +
    bitmapSum weight (bits >>> (2 ^ k)) (start + 2 ^ k) k

private theorem bitmapSum_eq (weight : ℕ → ℕ) (bits start k : ℕ) :
    bitmapSum weight bits start k =
      ∑ i ∈ range (2 ^ k), if bits.testBit i then weight (start + i) else 0 := by
  induction k generalizing bits start with
  | zero => simp [bitmapSum]
  | succ k ih =>
    rw [bitmapSum, ih, ih, pow_succ, mul_two, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
    · apply sum_congr rfl
      intro i hi
      simp only [Nat.testBit_shiftRight, Nat.add_assoc]

private def logarithmWeight (a d : ℕ) : ℕ :=
  60 * a ^ 5 * d + 30 * a ^ 4 * d ^ 2 + 20 * a ^ 3 * d ^ 3 +
    15 * a ^ 2 * d ^ 4 + 12 * a * d ^ 5 + 10 * d ^ 6

def windowWeight (a lo width k : ℕ) : ℕ :=
  bitmapSum (fun i => logarithmWeight a (a - (lo + i))) (wpm lo width) 0 k

private theorem windowWeight_eq (a lo width k : ℕ) (hlo : 2 ≤ lo)
    (hhi : lo + width ≤ 10 ^ 8) (hwidth : width ≤ 2 ^ k) :
    windowWeight a lo width k =
      ∑ p ∈ (Ico lo (lo + width)).filter Nat.Prime, logarithmWeight a (a - p) := by
  rw [windowWeight, bitmapSum_eq]
  simp only [Nat.zero_add, ← sum_filter]
  apply sum_bij (fun i _ => lo + i)
  · intro i hi
    simp only [mem_filter, mem_range, windowBitmap_bit hlo hhi] at hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hi.2.2⟩
  · intro a _ b _ hab
    omega
  · intro p hp
    obtain ⟨⟨hp1, hp2⟩, hpprime⟩ := (mem_filter.mp hp).imp_left mem_Ico.mp
    refine ⟨p - lo, ?_, by omega⟩
    simp only [mem_filter, mem_range, windowBitmap_bit hlo hhi]
    exact ⟨by omega, by omega, by simpa only [Nat.add_sub_of_le hp1] using hpprime⟩
  · intro i _
    rfl

/-- Six terms of the logarithm series at the upper endpoint. -/
private theorem log_weight_error {a p width : ℕ} (hp : 0 < p) (hpa : p ≤ a)
    (hd : a - p ≤ width) (hw : width < a) :
    |log (p : ℝ) - (log (a : ℝ) -
      (logarithmWeight a (a - p) : ℝ) / (60 * (a : ℝ) ^ 6))| ≤
      ((width : ℝ) / a) ^ 7 / (1 - (width : ℝ) / a) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast hp.trans_le hpa
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  let x : ℝ := ((a - p : ℕ) : ℝ) / a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hwidth : (width : ℝ) / a < 1 := (div_lt_one ha).mpr (by exact_mod_cast hw)
  have hxw : x ≤ (width : ℝ) / a :=
    div_le_div_of_nonneg_right (by exact_mod_cast hd) ha.le
  have h := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_nonneg hx0]; exact hxw.trans_lt hwidth) 6
  rw [abs_of_nonneg hx0] at h
  have hquot : 1 - x = (p : ℝ) / a := by
    dsimp [x]
    rw [Nat.cast_sub hpa]
    field_simp
    ring
  rw [hquot, log_div hpR.ne' ha.ne'] at h
  have hwgt : (∑ i ∈ range 6, x ^ (i + 1) / (i + 1)) =
      (logarithmWeight a (a - p) : ℝ) / (60 * (a : ℝ) ^ 6) := by
    dsimp [x]
    norm_num [sum_range_succ, logarithmWeight, div_pow]
    field_simp
    ring
  rw [hwgt] at h
  rw [show log (p : ℝ) - (log (a : ℝ) -
      (logarithmWeight a (a - p) : ℝ) / (60 * (a : ℝ) ^ 6)) =
      (logarithmWeight a (a - p) : ℝ) / (60 * (a : ℝ) ^ 6) +
        (log (p : ℝ) - log (a : ℝ)) by ring]
  refine h.trans ?_
  gcongr
  linarith

private theorem window_log_error (lo width : ℕ) (hlo : 2 ≤ lo) :
    let a := lo + width
    let S := (Ico lo a).filter Nat.Prime
    |(∑ p ∈ S, log (p : ℝ)) -
      ((S.card : ℝ) * log (a : ℝ) -
        ((∑ p ∈ S, logarithmWeight a (a - p) : ℕ) : ℝ) / (60 * (a : ℝ) ^ 6))| ≤
      (S.card : ℝ) * (((width : ℝ) / a) ^ 7 / (1 - (width : ℝ) / a)) := by
  dsimp only
  rw [Nat.cast_sum, sum_div,
    ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨⟨hplo, hphi⟩, hpprime⟩ := (mem_filter.mp hp).imp_left mem_Ico.mp
  exact log_weight_error hpprime.pos hphi.le (by omega) (by omega)

private theorem log_1e8_bounds :
    (18.42068074395235 : ℝ) ≤ log (100000000 : ℝ) ∧
      log (100000000 : ℝ) ≤ 18.42068074395238 := by
  have h := log_bounds (10 ^ 18) 100000000 1 26 (by decide +kernel)
  have hL : 18420680743952350000 ≤ logLo (10 ^ 18) 100000000 1 26 := by decide +kernel
  have hU : logHi (10 ^ 18) 100000000 1 26 ≤ 18420680743952380000 := by decide +kernel
  have hLR : (18420680743952350000 : ℝ) ≤ (logLo (10 ^ 18) 100000000 1 26 : ℝ) := by
    exact_mod_cast hL
  have hUR : (logHi (10 ^ 18) 100000000 1 26 : ℝ) ≤ 18420680743952380000 := by
    exact_mod_cast hU
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one, Nat.cast_pow] at h hLR hUR
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem windowWeight_sum (a lo width k steps : ℕ) (hlo : 2 ≤ lo)
    (hhi : lo + steps * width ≤ 10 ^ 8) (hwidth : width ≤ 2 ^ k) :
    (∑ j ∈ range steps, windowWeight a (lo + j * width) width k) =
      ∑ p ∈ (Ico lo (lo + steps * width)).filter Nat.Prime, logarithmWeight a (a - p) := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hhi
    rw [sum_range_succ, Nat.succ_mul, ← Nat.add_assoc]
    rw [ih (by omega), windowWeight_eq _ _ _ _ (by omega) hhi hwidth]
    simp only [sum_filter]
    exact sum_Ico_consecutive _ (by omega) (by omega)

/-- The candidate integer weights for the final window, checked in sixteen subwindows. -/
def finalWindowUnits : ℕ → ℕ
  | 0 => 2023698328723738219731072051731789832716128611984160
  | 1 => 1836153244346448294330028512438184204076272790558400
  | 2 => 1730568554242088822550768342562255463573670995714030
  | 3 => 1580322612054699598792609684985907951978753383520070
  | 4 => 1436986474369997933294722201301179461372749569773280
  | 5 => 1353592185818993099461721348278280543302255421953610
  | 6 => 1203207408718263813856497612150337370260566087093410
  | 7 => 1099024112060921918225791234991693355402365930827350
  | 8 => 954327115018124190611814058903923600627415382506830
  | 9 => 856881762444543688411321786871960093120268806596090
  | 10 => 691082578520454860094950725443307339344658739730660
  | 11 => 566448523558522133167548351917689896832524201606790
  | 12 => 444155118813351897077703455409858817939865998618530
  | 13 => 318402885867594052178100177362040312159363168607170
  | 14 => 192173367117210379984182134786394525473310525345420
  | 15 => 63982739812371736291741816577592330167347943290880
  | _ => 0

/-- Schoenfeld 1976 p. 340, final million-term window of the theta sum. -/
theorem theta_window_99_of_data
    (hCount : ((Ico 99000000 100000000).filter Nat.Prime).card = 54332)
    (hWeight : (∑ j ∈ range 16, windowWeight 100000000 (99000000 + j * 62500) 62500 16) =
      16351007011487324638060573495712395098347517557726680) :
    (1000559.909396 : ℝ) ≤ ∑ p ∈ (Ico 99000000 100000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 99000000 100000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000559.909397 := by
  have hw := windowWeight_sum 100000000 99000000 62500 16 16 (by decide) (by decide) (by decide)
  have hw' := hw.symm.trans hWeight
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at hw'
  have h := window_log_error 99000000 1000000 (by decide)
  norm_num only [Nat.reduceAdd] at h
  rw [hw', hCount, abs_le] at h
  norm_num only [Nat.cast_ofNat] at h
  exact ⟨by linarith [h.1, log_1e8_bounds.1], by linarith [h.2, log_1e8_bounds.2]⟩

#print axioms bitmapSum_eq
#print axioms windowWeight_eq
#print axioms log_weight_error
#print axioms window_log_error
#print axioms log_1e8_bounds
#print axioms windowWeight_sum
#print axioms theta_window_99_of_data

end LeanLab.BS2022GRH.SchoenfeldTheta887

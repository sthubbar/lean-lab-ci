import LeanLab.DERZ1997.Kernel136
import LeanLab.Zhan1991.SPLIT_theorem2_1122
import LeanLab.Halupczok2012.V2Conditional1208
import LeanLab.PNTPort.BV.TypeI
import LeanLab.Linnik.Decomp1532b
import LeanLab.BHP1997.CriticalLine605
import LeanLab.Halupczok2012.Resplit398c
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Conductor estimates for PPS1984 page 531 displays 5 and 6.
Source: https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0/
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Resplit398c

open Finset MeasureTheory ArithmeticFunction
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- LEAF: PPS1984 page 531, the definition of E before display 4.
An interval error is the difference of the prefix errors. Class EASY. -/
theorem charE_eq_prefix_sub {q : ℕ} (χ : DirichletCharacter ℂ q) {u v : ℝ} (huv : u ≤ v) :
    charE u (v - u) χ = charE 0 v χ - charE 0 u χ := by
  have hsum := Finset.sum_Ioc_consecutive (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
    (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono huv)
  simp only [charE, zero_add, Nat.floor_zero, show u + (v - u) = v by ring]
  rw [← hsum]
  split_ifs <;> push_cast <;> ring

/-- LEAF: PPS1984 page 531, the definition of E before display 4.
A partition of the interval bounds its error by the sum of the errors. Class EASY. -/
theorem norm_charE_le_sum_cut {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℕ → ℝ) (m : ℕ) (hs : ∀ j ∈ range m, s j ≤ s (j + 1)) :
    ‖charE (s 0) (s m - s 0) χ‖ ≤
      ∑ j ∈ range m, ‖charE (s j) (s (j + 1) - s j) χ‖ := by
  have hends : s 0 ≤ s m := by
    have hn : 0 ≤ ∑ j ∈ range m, (s (j + 1) - s j) :=
      sum_nonneg fun j hj => sub_nonneg.mpr (hs j hj)
    rwa [sum_range_sub, sub_nonneg] at hn
  have hsum : (∑ j ∈ range m, charE (s j) (s (j + 1) - s j) χ) =
      charE (s 0) (s m - s 0) χ := by
    calc
      _ = ∑ j ∈ range m, (charE 0 (s (j + 1)) χ - charE 0 (s j) χ) :=
        sum_congr rfl fun j hj => charE_eq_prefix_sub χ (hs j hj)
      _ = charE 0 (s m) χ - charE 0 (s 0) χ :=
        sum_range_sub (fun j => charE 0 (s j) χ) m
      _ = _ := (charE_eq_prefix_sub χ hends).symm
  rw [← hsum]
  exact norm_sum_le _ _

/-- Huxley and Iwaniec 1975 page 190 display 2.9, the primitive character sum
on the half open conductor interval F at most q and q strictly below twice F. -/
noncomputable def hiDyadicSum (F : ℝ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ q ∈ (Ico 1 ⌈2 * F⌉₊).filter (fun q : ℕ => F ≤ (q : ℝ)),
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
      ‖charE (z q χ) (h q χ) χ‖

/-- LEAF: PPS1984 page 531 display 6 and Huxley and Iwaniec 1975 page 190 display 2.9.
For integer conductors the two dyadic conventions agree with F chosen from the floor of Q'.
Class EASY. -/
theorem primSum_eq_hiDyadicSum {Q' : ℝ} (hQ : 0 ≤ Q')
    (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    primSum Q' h z = hiDyadicSum ((⌊Q'⌋₊ + 1 : ℝ) / 2) h z := by
  unfold primSum hiDyadicSum
  have he : (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)) =
      (Ico 1 ⌈2 * ((⌊Q'⌋₊ + 1 : ℝ) / 2)⌉₊).filter
        (fun q : ℕ => (⌊Q'⌋₊ + 1 : ℝ) / 2 ≤ (q : ℝ)) := by
    ext q
    rw [show 2 * ((⌊Q'⌋₊ + 1 : ℝ) / 2) = ⌊Q'⌋₊ + 1 by ring]
    simp only [mem_filter, mem_Icc, mem_Ico, Nat.lt_ceil]
    have hupper : q ≤ ⌊Q'⌋₊ ↔ (q : ℝ) < ⌊Q'⌋₊ + 1 := by
      exact_mod_cast (Nat.lt_succ_iff.symm : q ≤ ⌊Q'⌋₊ ↔ q < ⌊Q'⌋₊ + 1)
    have hlower : Q' / 2 < (q : ℝ) ↔ (⌊Q'⌋₊ + 1 : ℝ) / 2 ≤ (q : ℝ) := by
      rw [div_lt_iff₀ (by norm_num), div_le_iff₀ (by norm_num), mul_comm (q : ℝ) 2,
        ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← Nat.floor_lt hQ,
        ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le]
      exact Nat.add_one_le_iff.symm
    rw [hupper, hlower]
  rw [he]

/-- LEAF: PPS1984 page 531 display 5 from Huxley and Iwaniec 1975 page 190 display 2.9.
Use theta equal to 3/5 and psi equal to 1/50 from page 189 display 1.6.
The full dyadic block up to twice F then fits for large X when F is at most X to the 1/100.
The named input is the printed primitive character estimate at these exponents.
Partition windows longer than x to the power 3/5 and apply the fixed length estimate at x
or at 2x according to each piece's starting point. Class MEDIUM. -/
theorem huxley_iwaniec_small_conductor_of_eq29
    (hEq29 : ∀ D : ℝ, 0 < D → ∃ K X₀ : ℝ, 0 ≤ K ∧ ∀ X F : ℝ,
      X₀ ≤ X → 1 ≤ F → F ≤ X ^ (1 / 100 : ℝ) →
      ∀ H Z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
      (∀ q χ, 0 ≤ H q χ ∧ H q χ ≤ X ^ (3 / 5 : ℝ)) →
      (∀ q χ, X / 2 ≤ Z q χ ∧ Z q χ ≤ X) →
      hiDyadicSum F H Z ≤ K * F * X ^ (3 / 5 : ℝ) * Real.log X ^ (-D - 3)) :
    type_of% huxley_iwaniec_small_conductor := by
  intro A c ε hA hc hε
  obtain ⟨K, X₀, hK, hFixed⟩ := hEq29 (A + c) (by linarith)
  refine ⟨6 * K, max X₀ 3, ?_⟩
  intro x y Q' hx hxy hyx hQ1 hQx h z hh hz
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_three_le hx3
  let b : ℝ := x ^ (3 / 5 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hxpos _
  have hby : b ≤ y := (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (show (3 / 5 : ℝ) ≤ 3 / 5 + ε by linarith)).trans hxy
  have hy : 0 < y := hb.trans_le hby
  let m := ⌈y / b⌉₊
  have hm_lower : y ≤ (m : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hm_upper : (m : ℝ) * b ≤ 2 * y := by
    calc (m : ℝ) * b ≤ (y / b + 1) * b :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hy.le hb.le)).le hb.le
      _ = y + b := by rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul]
      _ ≤ 2 * y := by linarith
  let s (j q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ := z q χ + min (h q χ) ((j : ℝ) * b)
  let w (j q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ := s (j + 1) q χ - s j q χ
  have hs_bounds (j q : ℕ) (χ : DirichletCharacter ℂ q) :
      x / 2 ≤ s j q χ ∧ s j q χ ≤ 2 * x := by
    have hnonneg : 0 ≤ min (h q χ) ((j : ℝ) * b) :=
      le_min (hh q χ).1.le (mul_nonneg (Nat.cast_nonneg _) hb.le)
    have htop := min_le_left (h q χ) ((j : ℝ) * b)
    exact ⟨by linarith [(hz q χ).1], by linarith [(hz q χ).2, (hh q χ).2]⟩
  have hw_bounds (j q : ℕ) (χ : DirichletCharacter ℂ q) :
      0 ≤ w j q χ ∧ w j q χ ≤ b := by
    have hstep : (j : ℝ) * b ≤ ((j + 1 : ℕ) : ℝ) * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hb.le
    have ht : min (h q χ) ((j : ℝ) * b) ≤ min (h q χ) (((j + 1 : ℕ) : ℝ) * b) :=
      min_le_min le_rfl hstep
    have hu : min (h q χ) (((j + 1 : ℕ) : ℝ) * b) ≤ min (h q χ) ((j : ℝ) * b) + b := by
      rw [← min_add_add_right, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact min_le_min (by linarith) le_rfl
    exact ⟨by dsimp [w, s]; linarith, by dsimp [w, s]; linarith⟩
  have hlocal (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖charE (z q χ) (h q χ) χ‖ ≤ ∑ j ∈ range m, ‖charE (s j q χ) (w j q χ) χ‖ := by
    have hzero : s 0 q χ = z q χ := by
      simp [s, min_eq_right (hh q χ).1.le]
    have hend : s m q χ = z q χ + h q χ := by
      simp [s, min_eq_left ((hh q χ).2.trans hm_lower)]
    have hs : ∀ j ∈ range m, s j q χ ≤ s (j + 1) q χ :=
      fun j _ => sub_nonneg.mp (hw_bounds j q χ).1
    have hcut := norm_charE_le_sum_cut χ (fun j => s j q χ) m hs
    simpa only [hzero, hend, add_sub_cancel_left] using hcut
  let F : ℝ := (⌊Q'⌋₊ + 1 : ℝ) / 2
  have hQ0 : 0 ≤ Q' := by linarith
  have hF1 : 1 ≤ F := by
    have hfloor : 1 ≤ ⌊Q'⌋₊ := Nat.le_floor (by simpa using hQ1)
    have : (1 : ℝ) ≤ ⌊Q'⌋₊ := by exact_mod_cast hfloor
    dsimp [F]
    linarith
  have hFQ : F ≤ Q' := by
    dsimp [F]
    linarith [Nat.floor_le hQ0]
  have hF2 : F ≤ (2 * x) ^ (1 / 100 : ℝ) :=
    (hFQ.trans hQx).trans (Real.rpow_le_rpow hxpos.le (by linarith) (by norm_num))
  have hb2_ge : b ≤ (2 * x) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hxpos.le (by linarith) (by norm_num)
  have hb2_le : (2 * x) ^ (3 / 5 : ℝ) ≤ 2 * b := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hxpos.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 5 : ℝ) ≤ 1))) hb.le
  have hlog : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hxpos (by linarith)
  have hlog_exp : Real.log x ^ (-(A + c) - 3) ≤ Real.log x ^ (-A - c) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hlog_double : Real.log (2 * x) ^ (-(A + c) - 3) ≤ Real.log x ^ (-A - c) :=
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < Real.log x) hlog (by linarith)).trans hlog_exp
  have hpiece (j : ℕ) : primSum Q' (w j) (s j) ≤ 3 * K * b * F * Real.log x ^ (-A - c) := by
    let wl (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then w j q χ else 0
    let zl (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then s j q χ else x
    let wr (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then 0 else w j q χ
    let zr (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then 2 * x else s j q χ
    have hlh (q : ℕ) (χ : DirichletCharacter ℂ q) : 0 ≤ wl q χ ∧ wl q χ ≤ b := by
      dsimp [wl]
      split_ifs
      · exact hw_bounds j q χ
      · exact ⟨le_rfl, hb.le⟩
    have hlz (q : ℕ) (χ : DirichletCharacter ℂ q) : x / 2 ≤ zl q χ ∧ zl q χ ≤ x := by
      dsimp [zl]
      split_ifs with he
      · exact ⟨(hs_bounds j q χ).1, he⟩
      · constructor <;> linarith
    have hrh (q : ℕ) (χ : DirichletCharacter ℂ q) :
        0 ≤ wr q χ ∧ wr q χ ≤ (2 * x) ^ (3 / 5 : ℝ) := by
      dsimp [wr]
      split_ifs
      · exact ⟨le_rfl, hb.le.trans hb2_ge⟩
      · exact ⟨(hw_bounds j q χ).1, (hw_bounds j q χ).2.trans hb2_ge⟩
    have hrz (q : ℕ) (χ : DirichletCharacter ℂ q) : 2 * x / 2 ≤ zr q χ ∧ zr q χ ≤ 2 * x := by
      dsimp [zr]
      split_ifs with he
      · constructor <;> linarith
      · exact ⟨by linarith [lt_of_not_ge he], (hs_bounds j q χ).2⟩
    have hsplit : primSum Q' (w j) (s j) = primSum Q' wl zl + primSum Q' wr zr := by
      unfold primSum
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro q _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro χ _
      by_cases he : s j q χ ≤ x
      all_goals
        have hzero (v : ℝ) : charE v 0 χ = 0 := by simp [charE]
        simp [wl, zl, wr, zr, he, hzero]
    rw [hsplit, primSum_eq_hiDyadicSum hQ0, primSum_eq_hiDyadicSum hQ0]
    change hiDyadicSum F wl zl + hiDyadicSum F wr zr ≤ _
    calc
      _ ≤ K * F * b * Real.log x ^ (-(A + c) - 3) +
          K * F * (2 * x) ^ (3 / 5 : ℝ) * Real.log (2 * x) ^ (-(A + c) - 3) :=
        add_le_add (hFixed x F hx₀ hF1 (hFQ.trans hQx) wl zl hlh hlz)
          (hFixed (2 * x) F (by linarith) hF1 hF2 wr zr hrh hrz)
      _ ≤ K * F * b * Real.log x ^ (-A - c) +
          K * F * (2 * b) * Real.log x ^ (-A - c) := by
        have hF0 : 0 ≤ F := by linarith
        have hlog2 : 0 ≤ Real.log (2 * x) := by linarith
        gcongr
      _ = _ := by ring
  have hsum : primSum Q' h z ≤ ∑ j ∈ range m, primSum Q' (w j) (s j) := by
    unfold primSum
    refine (sum_le_sum fun q _ => sum_le_sum fun χ _ => hlocal q χ).trans (le_of_eq ?_)
    simp_rw [sum_comm (t := range m)]
  calc
    _ ≤ ∑ j ∈ range m, primSum Q' (w j) (s j) := hsum
    _ ≤ ∑ _j ∈ range m, 3 * K * b * F * Real.log x ^ (-A - c) :=
      sum_le_sum fun j _ => hpiece j
    _ = 3 * K * ((m : ℝ) * b) * F * Real.log x ^ (-A - c) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ 3 * K * (2 * y) * Q' * Real.log x ^ (-A - c) := by
      have hF0 : 0 ≤ F := by linarith
      gcongr
    _ = _ := by ring

/-- PPS1984 page 531 display 5 allows an eventual constant.
The trial values C equal to 1 and x0 equal to 3 in the sealed proof do not suffice.
Class EASY. -/
theorem small_conductor_trial_constant_fails :
    (3 : ℝ) * Real.log 3 ^ (-(29 : ℝ) - 1) <
      primSum 1 (fun _ _ => 1 / 2) (fun _ _ => 5 / 2) := by
  have hlog : (109 / 100 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hp : (6 : ℝ) < Real.log 3 ^ (30 : ℕ) :=
    (by norm_num : (6 : ℝ) < (109 / 100 : ℝ) ^ (30 : ℕ)).trans
      (pow_lt_pow_left₀ hlog (by norm_num) (by decide))
  have hsmall : (3 : ℝ) * Real.log 3 ^ (-(29 : ℝ) - 1) < 1 / 2 := by
    have h30 : Real.log 3 ^ (30 : ℝ) = Real.log 3 ^ (30 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log 3) 30
    rw [show -(29 : ℝ) - 1 = -(30 : ℝ) by norm_num,
      Real.rpow_neg (by linarith), h30, ← div_eq_mul_inv,
      div_lt_iff₀ (by positivity)]
    linarith
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    refine (Nat.floor_eq_iff (by norm_num : 0 ≤ (5 / 2 : ℝ))).mpr ?_
    norm_num
  have hIoc : Ioc (2 : ℕ) 3 = {3} := by
    ext n
    simp only [mem_Ioc, mem_singleton]
    omega
  have hchar : charE (5 / 2) (1 / 2) (1 : DirichletCharacter ℂ 1) =
      ((Real.log 3 - 1 / 2 : ℝ) : ℂ) := by
    unfold charE
    rw [hfloor, show (5 / 2 : ℝ) + 1 / 2 = 3 by norm_num]
    norm_num [hIoc, ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3),
      MulChar.one_apply (show IsUnit (3 : ZMod 1) from isUnit_of_subsingleton _)]
  have hterm : (1 / 2 : ℝ) < ‖charE (5 / 2) (1 / 2) (1 : DirichletCharacter ℂ 1)‖ := by
    rw [hchar, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine hsmall.trans (hterm.trans_le ?_)
  unfold primSum
  have hq : 1 ∈ (Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun q : ℕ => 1 / 2 < (q : ℝ)) := by
    norm_num
  have hχ : (1 : DirichletCharacter ℂ 1) ∈
      (univ : Finset (DirichletCharacter ℂ 1)).filter (fun χ => χ.IsPrimitive) := by
    rw [mem_filter]
    exact ⟨mem_univ _, DirichletCharacter.isPrimitive_one_level_one⟩
  exact (single_le_sum (fun χ _ => norm_nonneg (charE (5 / 2) (1 / 2) χ)) hχ).trans
    (single_le_sum (f := fun q => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive), ‖charE (5 / 2) (1 / 2) χ‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hq)

/-- LEAF: PPS1984 page 533 display 11.
The power saving in the long factor case absorbs the logarithmic loss.
Class MEDIUM. -/
theorem typeI_display11_absorbed (A c : ℝ) :
    ∃ x₀ : ℝ, ∀ x y Q' : ℝ, x₀ ≤ x → x ^ (3 / 5 : ℝ) ≤ y →
      0 ≤ Q' → Q' ≤ y * x ^ (-(1 / 2) : ℝ) →
      x / y * Q' ^ (5 / 2 : ℝ) * Real.log x ^ (3 * A + c) ≤
        Q' * y * Real.log x ^ (-A - c) := by
  obtain ⟨X, hX⟩ := eventually_log_rpow_le (4 * A + 2 * c) (by norm_num : (0 : ℝ) < 1 / 20)
  refine ⟨max X 3, ?_⟩
  intro x y Q' hx hxy hQ hQbound
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hy : 0 < y := (Real.rpow_pos_of_pos hxpos _).trans_le hxy
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hQpow : Q' ^ (3 / 2 : ℝ) ≤ (y * x ^ (-(1 / 2) : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hQ hQbound (by norm_num)
  have hY : x ^ (3 / 10 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
    calc
      _ = (x ^ (3 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hxpos.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hxy (by norm_num)
  have hExp : x * (x ^ (-(1 / 2) : ℝ)) ^ (3 / 2 : ℝ) = x ^ (1 / 4 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (-(3 / 4) : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_mul hxpos.le]
        norm_num
      _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
  have hyPower : y ^ (3 / 2 : ℝ) = y * y ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one]
  have hself : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
    rw [← Real.rpow_add hy, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hPower :
      x / y * Q' ^ (3 / 2 : ℝ) ≤ y * x ^ (-(1 / 20) : ℝ) := calc
    _ ≤ x / y * (y * x ^ (-(1 / 2) : ℝ)) ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hQpow (by positivity)
    _ = x ^ (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hy.le (by positivity), hyPower, ← hExp]
      field_simp
    _ = x ^ (3 / 10 : ℝ) * x ^ (-(1 / 20) : ℝ) * y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      norm_num
    _ ≤ y ^ (1 / 2 : ℝ) * x ^ (-(1 / 20) : ℝ) * y ^ (1 / 2 : ℝ) := by gcongr
    _ = y * x ^ (-(1 / 20) : ℝ) := by rw [mul_right_comm, hself]
  have hexp : x ^ (-(1 / 20) : ℝ) * x ^ (1 / 20 : ℝ) = 1 := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hsplit :
      Real.log x ^ (3 * A + c) = Real.log x ^ (4 * A + 2 * c) * Real.log x ^ (-A - c) := by
    rw [← Real.rpow_add hL]
    ring_nf
  have hLog :
      x ^ (-(1 / 20) : ℝ) * Real.log x ^ (3 * A + c) ≤ Real.log x ^ (-A - c) := calc
    _ = x ^ (-(1 / 20) : ℝ) * Real.log x ^ (4 * A + 2 * c) * Real.log x ^ (-A - c) := by
      rw [hsplit, mul_assoc]
    _ ≤ x ^ (-(1 / 20) : ℝ) * x ^ (1 / 20 : ℝ) * Real.log x ^ (-A - c) := by
      have := hX x ((le_max_left _ _).trans hx)
      gcongr
    _ = _ := by rw [hexp, one_mul]
  have hQsplit : Q' ^ (5 / 2 : ℝ) = Q' * Q' ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
      Real.rpow_add_of_nonneg hQ (by norm_num) (by norm_num), Real.rpow_one]
  calc
    _ = Q' * (x / y * Q' ^ (3 / 2 : ℝ)) * Real.log x ^ (3 * A + c) := by rw [hQsplit]; ring
    _ ≤ Q' * (y * x ^ (-(1 / 20) : ℝ)) * Real.log x ^ (3 * A + c) := by gcongr
    _ = Q' * y * (x ^ (-(1 / 20) : ℝ) * Real.log x ^ (3 * A + c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLog (mul_nonneg hQ hy.le)

/-- LEAF: PPS1984 page 534 display 16.
The Perron weight on the critical line is controlled by the window length
at all heights, and by the reciprocal height away from zero. Class EASY. -/
theorem perron_weight_display16 {x y z h : ℝ} {s : ℂ}
    (hx : 0 < x) (hh : 0 ≤ h) (hhy : h ≤ y) (hyx : y ≤ x)
    (hz : x / 2 ≤ z) (hzx : z ≤ x) (hs : s.re = 1 / 2) :
    ‖(((z + h : ℝ) : ℂ) ^ s - (z : ℂ) ^ s) / s‖ ≤ 2 * y / Real.sqrt x ∧
      (s.im ≠ 0 →
        ‖(((z + h : ℝ) : ℂ) ^ s - (z : ℂ) ^ s) / s‖ ≤ 3 * Real.sqrt x / |s.im|) := by
  have hzpos : 0 < z := by linarith
  have hend : z ≤ z + h := by linarith
  have hendpos : 0 < z + h := hzpos.trans_le hend
  have hs₁ : (s - 1).re = -(1 / 2) := by simp [Complex.sub_re, hs]; norm_num
  have hrepr :
      (∫ u : ℝ in z..(z + h), (u : ℂ) ^ (s - 1)) =
        (((z + h : ℝ) : ℂ) ^ s - (z : ℂ) ^ s) / s := by
    simpa only [sub_add_cancel] using
      (integral_cpow (a := z) (b := z + h) (r := s - 1) (Or.inl (by rw [hs₁]; norm_num)))
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  constructor
  · rw [← hrepr]
    have hpoint (u : ℝ) (hu : u ∈ Set.uIoc z (z + h)) :
        ‖(u : ℂ) ^ (s - 1)‖ ≤ 2 / Real.sqrt x := by
      rw [Set.uIoc_of_le hend] at hu
      have hu0 : 0 < u := hzpos.trans hu.1
      have hu2 : x / 2 ≤ u := hz.trans hu.1.le
      have husqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, hs₁,
        Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
        div_le_div_iff₀ husqrt hsqrt]
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hu0.le]
    calc
      _ ≤ (2 / Real.sqrt x) * |z + h - z| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      _ = (2 / Real.sqrt x) * h := by rw [show z + h - z = h by ring, abs_of_nonneg hh]
      _ ≤ (2 / Real.sqrt x) * y := mul_le_mul_of_nonneg_left hhy (by positivity)
      _ = _ := by ring
  · intro ht
    have hznorm : ‖(z : ℂ) ^ s‖ = Real.sqrt z := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hzpos, hs, Real.sqrt_eq_rpow]
    have hendnorm : ‖((z + h : ℝ) : ℂ) ^ s‖ = Real.sqrt (z + h) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hendpos, hs, Real.sqrt_eq_rpow]
    have hzroot : Real.sqrt z ≤ Real.sqrt x := Real.sqrt_le_sqrt hzx
    have hendroot : Real.sqrt (z + h) ≤ 2 * Real.sqrt x :=
      (Real.sqrt_le_sqrt (by linarith : z + h ≤ 4 * x)).trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num])
    have htpos : 0 < |s.im| := abs_pos.mpr ht
    have htbound := Complex.abs_im_le_norm s
    rw [norm_div]
    calc
      _ ≤ (‖((z + h : ℝ) : ℂ) ^ s‖ + ‖(z : ℂ) ^ s‖) / ‖s‖ :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (3 * Real.sqrt x) / |s.im| := by
        rw [hznorm, hendnorm]
        exact div_le_div₀ (by positivity) (by linarith) htpos htbound

/-- LEAF: PPS1984 pages 534 and 535, the two block Cauchy Schwarz step
leading to display 18. Apply Cauchy Schwarz in the height variable and
then over the finite character family. Class EASY. -/
theorem sum_integral_two_block_cauchy {ι α : Type*} [MeasurableSpace α]
    (S : Finset ι) (measure : Measure α) (f g w : ι → α → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hf : ∀ i ∈ S, MemLp (f i) 2 measure) (hg : ∀ i ∈ S, MemLp (g i) 2 measure)
    (hw : ∀ i ∈ S, ∀ᵐ t ∂measure, ‖w i t‖ ≤ W) :
    (∑ i ∈ S, ∫ t, ‖f i t * g i t * w i t‖ ∂measure) ≤
      W * Real.sqrt (∑ i ∈ S, ∫ t, ‖f i t‖ ^ 2 ∂measure) *
        Real.sqrt (∑ i ∈ S, ∫ t, ‖g i t‖ ^ 2 ∂measure) := by
  let F (i : ι) := ∫ t, ‖f i t‖ ^ 2 ∂measure
  let G (i : ι) := ∫ t, ‖g i t‖ ^ 2 ∂measure
  have hF (i : ι) : 0 ≤ F i := integral_nonneg fun _ => sq_nonneg _
  have hG (i : ι) : 0 ≤ G i := integral_nonneg fun _ => sq_nonneg _
  have hpoint (i : ι) (hi : i ∈ S) :
      (∫ t, ‖f i t * g i t * w i t‖ ∂measure) ≤ W * (Real.sqrt (F i) * Real.sqrt (G i)) := by
    have hin : Integrable (fun t => ‖f i t‖ * ‖g i t‖) measure := by
      exact (hf i hi).norm.integrable_mul (hg i hi).norm
    have hbound : (∫ t, ‖f i t * g i t * w i t‖ ∂measure) ≤
        ∫ t, W * (‖f i t‖ * ‖g i t‖) ∂measure := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hin.const_mul W)
      filter_upwards [hw i hi] with t ht
      rw [norm_mul, norm_mul, mul_comm W]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (show MemLp (f i) (ENNReal.ofReal 2) measure by simpa using hf i hi)
      (show MemLp (g i) (ENNReal.ofReal 2) measure by simpa using hg i hi)
    rw [integral_const_mul] at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hW)
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two, F, G] using hcs
  calc
    _ ≤ ∑ i ∈ S, W * (Real.sqrt (F i) * Real.sqrt (G i)) := sum_le_sum hpoint
    _ = W * ∑ i ∈ S, Real.sqrt (F i) * Real.sqrt (G i) := (mul_sum ..).symm
    _ ≤ W * (Real.sqrt (∑ i ∈ S, F i) * Real.sqrt (∑ i ∈ S, G i)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le S hF hG) hW
    _ = _ := by rw [mul_assoc]

/-- LEAF: PPS1984 page 535, the numerical inequality in the proof of display 18.
Expand the two large sieve square roots and use the length cutoff on the mixed terms.
The logarithmic lower bound on Q' follows eventually from the cutoff on page 531.
Class MEDIUM. -/
theorem two_block_display18_budget {A c B x y Q' T₁ M N : ℝ}
    (hAc : 4 * c ≤ A) (hB : A + 2 * c ≤ B)
    (hx : 3 ≤ x) (hy : 0 < y) (hQ : 0 ≤ Q') (hT : 0 < T₁)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMN : M * N ≤ x)
    (hlevel : Q' ≤ y / Real.sqrt x * Real.log x ^ (-B))
    (hlower : Real.log x ^ (A + 2 * c) ≤ Q')
    (hsize : max M N ≤ x / T₁ * (max (T₁ / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A)) :
    min (y / Real.sqrt x) (Real.sqrt x / T₁) *
      Real.sqrt (Q' ^ 2 * T₁ + M) * Real.sqrt (Q' ^ 2 * T₁ + N) * Real.log x ^ c ≤
        4 * Q' * y * Real.log x ^ (-A - c) := by
  let L := Real.log x
  let S := Real.sqrt x
  let Y := max (T₁ / (x / y)) 1
  let W := min (y / S) (S / T₁)
  have hx0 : 0 < x := by linarith
  have hS : 0 < S := Real.sqrt_pos.2 hx0
  have hSsq : S ^ 2 = x := Real.sq_sqrt hx0.le
  have hL1 : 1 ≤ L := one_le_log_of_three_le hx
  have hL : 0 < L := by linarith
  have hY : 0 ≤ Y := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hW : 0 ≤ W := le_min (div_nonneg hy.le hS.le) (div_nonneg hS.le hT.le)
  have hWleft : W ≤ y / S := min_le_left _ _
  have hWright : W * T₁ ≤ S := (le_div_iff₀ hT).mp (min_le_right _ _)
  have hWY : W * Y ≤ y / S := by
    change W * max (T₁ / (x / y)) 1 ≤ y / S
    rw [mul_max_of_nonneg _ _ hW, mul_one, max_le_iff]
    refine ⟨?_, hWleft⟩
    rw [← mul_div_assoc, div_le_iff₀ (div_pos hx0 hy)]
    calc
      W * T₁ ≤ S := hWright
      _ = y / S * (x / y) := by field_simp; linarith
  have hroot (R : ℝ) (hR : 0 ≤ R) :
      Real.sqrt (Q' ^ 2 * T₁ + R) ≤ Q' * Real.sqrt T₁ + Real.sqrt R := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hRT : 0 ≤ Q' * Real.sqrt T₁ * Real.sqrt R := by positivity
    nlinarith [Real.sq_sqrt hT.le, Real.sq_sqrt hR]
  have hmax0 : 0 ≤ max M N := hM.trans (le_max_left _ _)
  have hrootLength : Real.sqrt T₁ * Real.sqrt (max M N) ≤ S * Y * L ^ (-3 * A / 2) := by
    rw [← Real.sqrt_mul hT.le]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hp : (L ^ (-3 * A / 2)) ^ (2 : ℕ) = L ^ (-3 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      norm_num
    calc
      T₁ * max M N ≤ T₁ * (x / T₁ * Y ^ 2 * L ^ (-3 * A)) :=
        mul_le_mul_of_nonneg_left hsize hT.le
      _ = (S * Y * L ^ (-3 * A / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, hSsq, hp]
        field_simp
  have hmain : W * (Q' ^ 2 * T₁) ≤ Q' * y * L ^ (-B) := by
    calc
      _ = Q' ^ 2 * (W * T₁) := by ring
      _ ≤ Q' ^ 2 * S := mul_le_mul_of_nonneg_left hWright (sq_nonneg _)
      _ = Q' * S * Q' := by ring
      _ ≤ Q' * S * (y / S * L ^ (-B)) :=
        mul_le_mul_of_nonneg_left hlevel (by positivity)
      _ = _ := by field_simp
  have hcross (R : ℝ) (hR : 0 ≤ R) (hRmax : R ≤ max M N) :
      W * (Q' * Real.sqrt T₁ * Real.sqrt R) ≤ Q' * y * L ^ (-3 * A / 2) := by
    have hr := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRmax) (Real.sqrt_nonneg T₁))
      |>.trans hrootLength
    calc
      _ = W * Q' * (Real.sqrt T₁ * Real.sqrt R) := by ring
      _ ≤ W * Q' * (S * Y * L ^ (-3 * A / 2)) :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg hW hQ)
      _ = Q' * S * L ^ (-3 * A / 2) * (W * Y) := by ring
      _ ≤ Q' * S * L ^ (-3 * A / 2) * (y / S) :=
        mul_le_mul_of_nonneg_left hWY (by positivity)
      _ = _ := by field_simp
  have htail : W * (Real.sqrt M * Real.sqrt N) ≤ y := by
    have hroots : Real.sqrt M * Real.sqrt N ≤ S := by
      rw [← Real.sqrt_mul hM]
      exact Real.sqrt_le_sqrt hMN
    calc
      _ ≤ W * S := mul_le_mul_of_nonneg_left hroots hW
      _ ≤ y / S * S := mul_le_mul_of_nonneg_right hWleft hS.le
      _ = y := div_mul_cancel₀ _ hS.ne'
  have hbounded :
      W * Real.sqrt (Q' ^ 2 * T₁ + M) * Real.sqrt (Q' ^ 2 * T₁ + N) ≤
        Q' * y * L ^ (-B) + Q' * y * L ^ (-3 * A / 2) +
          Q' * y * L ^ (-3 * A / 2) + y := by
    calc
      _ ≤ W * (Q' * Real.sqrt T₁ + Real.sqrt M) * (Q' * Real.sqrt T₁ + Real.sqrt N) := by
        gcongr
        · exact hroot M hM
        · exact hroot N hN
      _ = W * (Q' ^ 2 * T₁) + W * (Q' * Real.sqrt T₁ * Real.sqrt M) +
          W * (Q' * Real.sqrt T₁ * Real.sqrt N) + W * (Real.sqrt M * Real.sqrt N) := by
        have e : Q' ^ 2 * T₁ = (Q' * Real.sqrt T₁) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hT.le]
        rw [e]
        ring
      _ ≤ _ :=
        add_le_add (add_le_add (add_le_add hmain (hcross M hM (le_max_left _ _)))
          (hcross N hN (le_max_right _ _))) htail
  have hlog (p : ℝ) (hp : A + 2 * c ≤ p) : L ^ (-p) * L ^ c ≤ L ^ (-A - c) := by
    rw [← Real.rpow_add hL]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he : L ^ (-3 * A / 2) * L ^ c ≤ L ^ (-A - c) := by
    rw [show -3 * A / 2 = -(3 * A / 2) by ring]
    exact hlog (3 * A / 2) (by linarith)
  have hr : y * L ^ c ≤ Q' * y * L ^ (-A - c) := by
    calc
      _ = y * (L ^ (A + 2 * c) * L ^ (-A - c)) := by
        rw [← Real.rpow_add hL, show A + 2 * c + (-A - c) = c by ring]
      _ ≤ y * (Q' * L ^ (-A - c)) := by gcongr
      _ = _ := by ring
  change W * Real.sqrt (Q' ^ 2 * T₁ + M) * Real.sqrt (Q' ^ 2 * T₁ + N) * L ^ c ≤ _
  calc
    _ ≤ (Q' * y * L ^ (-B) + Q' * y * L ^ (-3 * A / 2) +
        Q' * y * L ^ (-3 * A / 2) + y) * L ^ c :=
      mul_le_mul_of_nonneg_right hbounded (Real.rpow_nonneg hL.le _)
    _ = Q' * y * (L ^ (-B) * L ^ c) + Q' * y * (L ^ (-3 * A / 2) * L ^ c) +
        Q' * y * (L ^ (-3 * A / 2) * L ^ c) + y * L ^ c := by ring
    _ ≤ Q' * y * L ^ (-A - c) + Q' * y * L ^ (-A - c) +
        Q' * y * L ^ (-A - c) + Q' * y * L ^ (-A - c) := by
      have hQy : 0 ≤ Q' * y := mul_nonneg hQ hy.le
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hlog B hB) hQy)
        (mul_le_mul_of_nonneg_left he hQy)) (mul_le_mul_of_nonneg_left he hQy)) hr
    _ = _ := by ring

/-! The two finite convolution helpers come from the private proofs in
`LeanLab.Zhan1991.HBTuple1124`. The number of positions is arbitrary. -/

private lemma sum_piFinset_succ_const {β : Type*} [AddCommMonoid β] (d M : ℕ)
    (h : (Fin (d + 1) → ℕ) → β) :
    (∑ g ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc 1 M), h g)
      = ∑ a ∈ Finset.Icc 1 M,
          ∑ g' ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M), h (Fin.cons a g') := by
  rw [← Finset.sum_product (s := Finset.Icc 1 M)
    (t := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M))
    (f := fun p : ℕ × (Fin d → ℕ) => h (Fin.cons p.1 p.2))]
  refine Finset.sum_bij (fun g _ => (g 0, Fin.tail g)) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_product]
    exact ⟨(Fintype.mem_piFinset.mp hg) 0,
      Fintype.mem_piFinset.mpr (fun i => (Fintype.mem_piFinset.mp hg) i.succ)⟩
  · intro g1 _ g2 _ heq
    simp only [Prod.mk.injEq] at heq
    rw [← Fin.cons_self_tail g1, ← Fin.cons_self_tail g2, heq.1, heq.2]
  · intro p hp
    obtain ⟨a, g'⟩ := p
    simp only [Finset.mem_product] at hp
    refine ⟨Fin.cons a g', ?_, rfl⟩
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa using hp.1
    | succ j => simpa using Fintype.mem_piFinset.mp hp.2 j
  · intro g _
    exact (congrArg h (Fin.cons_self_tail g)).symm

private lemma convolution_prod_coeff (d M : ℕ) (F : Fin d → ArithmeticFunction ℝ) :
    ∀ n ∈ Finset.Icc 1 M,
      (∏ i, F i) n
        = ∑ g ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
            (fun g => ∏ i, g i = n), ∏ i, F i (g i) := by
  induction d with
  | zero =>
    intro n hn
    have h1 : (∏ i : Fin 0, F i) = (1 : ArithmeticFunction ℝ) := by simp
    rw [h1, ArithmeticFunction.one_apply,
      Fintype.piFinset_of_isEmpty (s := fun _ : Fin 0 => Finset.Icc 1 M), Finset.sum_filter]
    by_cases hc : n = 1 <;> simp [hc, eq_comm]
  | succ d ih =>
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply, Finset.sum_filter,
      sum_piFinset_succ_const d M
        (fun g => if (∏ i : Fin (d + 1), g i) = n then ∏ i : Fin (d + 1), F i (g i) else 0)]
    have hcons : ∀ (a : ℕ) (g' : Fin d → ℕ),
        (∏ i : Fin (d + 1), (Fin.cons a g' : Fin (d + 1) → ℕ) i) = a * ∏ i, g' i := by
      intro a g'
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 1) => (Fin.cons a g' : Fin (d + 1) → ℕ) i)]
      simp
    have hconsF : ∀ (a : ℕ) (g' : Fin d → ℕ),
        (∏ i : Fin (d + 1), F i ((Fin.cons a g' : Fin (d + 1) → ℕ) i))
          = F 0 a * ∏ i : Fin d, F i.succ (g' i) := by
      intro a g'
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 1) =>
        F i ((Fin.cons a g' : Fin (d + 1) → ℕ) i))]
      simp
    simp only [hcons, hconsF]
    have hIH : ∀ x ∈ n.divisorsAntidiagonal,
        ((∏ i : Fin d, F i.succ) : ArithmeticFunction ℝ) x.2
          = ∑ g' ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
              (fun g' => ∏ i, g' i = x.2), ∏ i : Fin d, F i.succ (g' i) := by
      intro x hx
      obtain ⟨hxa, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : 1 ≤ x.2 := by
        rcases Nat.eq_zero_or_pos x.2 with h | h
        · rw [h, Nat.mul_zero] at hxa; omega
        · exact h
      have hx2M : x.2 ≤ M := by
        have hx1 : 1 ≤ x.1 := by
          rcases Nat.eq_zero_or_pos x.1 with h | h
          · rw [h, Nat.zero_mul] at hxa; omega
          · exact h
        have : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ hx1
        omega
      exact ih (fun i => F i.succ) x.2 (Finset.mem_Icc.mpr ⟨hx2, hx2M⟩)
    set P := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M) with hP
    have hLHS : (∑ x ∈ n.divisorsAntidiagonal, F 0 x.1 * (∏ i : Fin d, F i.succ) x.2)
        = ∑ p ∈ (n.divisorsAntidiagonal ×ˢ P).filter (fun p => ∏ i, p.2 i = p.1.2),
            F 0 p.1.1 * ∏ i : Fin d, F i.succ (p.2 i) := by
      rw [Finset.sum_filter]
      rw [Finset.sum_product (s := n.divisorsAntidiagonal) (t := P)
        (f := fun p : (ℕ × ℕ) × (Fin d → ℕ) =>
          if ∏ i, p.2 i = p.1.2 then F 0 p.1.1 * ∏ i : Fin d, F i.succ (p.2 i) else 0)]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [hIH x hx, Finset.mul_sum, Finset.sum_filter]
    have hRHS : (∑ a ∈ Finset.Icc 1 M,
          ∑ g' ∈ P, if a * ∏ i, g' i = n then F 0 a * ∏ i : Fin d, F i.succ (g' i) else 0)
        = ∑ q ∈ (Finset.Icc 1 M ×ˢ P).filter (fun q => q.1 * ∏ i, q.2 i = n),
            F 0 q.1 * ∏ i : Fin d, F i.succ (q.2 i) := by
      rw [Finset.sum_filter]
      rw [← Finset.sum_product (s := Finset.Icc 1 M) (t := P)
        (f := fun q : ℕ × (Fin d → ℕ) =>
          if q.1 * ∏ i, q.2 i = n then F 0 q.1 * ∏ i : Fin d, F i.succ (q.2 i) else 0)]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun p _ => (p.1.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpp, hpf⟩ := hp
      rw [Finset.mem_product] at hpp
      obtain ⟨hpd, hpg⟩ := hpp
      obtain ⟨hp1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hpd
      have hnpos : 0 < n := by omega
      have hdvd : p.1.1 ∣ n := ⟨p.1.2, hp1.symm⟩
      have hpos : 0 < p.1.1 := Nat.pos_of_dvd_of_pos hdvd hnpos
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.succ_le_of_lt hpos, (Nat.le_of_dvd hnpos hdvd).trans hnM⟩, hpg⟩, ?_⟩
      rw [hpf]; exact hp1
    · intro p1 h1p p2 h2p heq
      obtain ⟨⟨a1, b1⟩, g1⟩ := p1
      obtain ⟨⟨a2, b2⟩, g2⟩ := p2
      simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h1p h2p heq
      obtain ⟨-, hf1⟩ := h1p
      obtain ⟨-, hf2⟩ := h2p
      obtain ⟨h1, h2⟩ := heq
      rw [h2] at hf1
      have hb : b1 = b2 := by rw [← hf1, hf2]
      rw [h1, hb, h2]
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqp, hqf⟩ := hq
      rw [Finset.mem_product] at hqp
      obtain ⟨hqa, hqg⟩ := hqp
      refine ⟨((q.1, ∏ i, q.2 i), q.2), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hqg⟩, rfl⟩
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨hqf, by omega⟩
    · intro p _
      rfl


#print axioms sum_piFinset_succ_const
#print axioms convolution_prod_coeff

/-- PPS1984 page 533 after display 12. The coefficient is log in position one,
one in positions two through four, and Möbius in positions five through eight. -/
noncomputable def ppsBlockCoefficient (i : Fin 8) (n : ℕ) : ℝ :=
  if i.val = 0 then Real.log n else if i.val < 4 then 1 else (μ n : ℝ)

/-- PPS1984 page 532 display 7 with k equal to four. Place the factors of
one signed convolution in eight positions, with units in the unused positions. -/
noncomputable def ppsConvolutionFactor (M : ArithmeticFunction ℝ) (j : ℕ) (i : Fin 8) :
    ArithmeticFunction ℝ :=
  if i.val = 0 then ArithmeticFunction.log
  else if i.val < j then (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  else if 4 ≤ i.val ∧ i.val < 4 + j then M else 1

/-- LEAF: PPS1984 page 532 displays 7 and 8. The eight factors reproduce the
convolution with j active factors of each kind. Class EASY. -/
theorem pps_convolution_factors (M : ArithmeticFunction ℝ) {j : ℕ} (hj : j ∈ Icc 1 4) :
    (∏ i : Fin 8, ppsConvolutionFactor M j i) =
      ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        M ^ j := by
  obtain ⟨hj1, hj4⟩ := mem_Icc.mp hj
  interval_cases j <;> simp [Fin.prod_univ_succ, ppsConvolutionFactor, pow_succ] <;> ring

/-- LEAF: PPS1984 page 532 displays 7 and 8. A used position carries its
coefficient up to the Möbius cutoff, and an unused position forces n to be one.
Class EASY. -/
theorem pps_convolution_factor_apply (M : ArithmeticFunction ℝ) {X : ℝ} (hX : 1 ≤ X)
    (hM : ∀ n : ℕ, M n = if (n : ℝ) ≤ X then (μ n : ℝ) else 0)
    {j : ℕ} (hj : j ∈ Icc 1 4) (i : Fin 8) {n : ℕ} (hn : 1 ≤ n) :
    ppsConvolutionFactor M j i n =
      if (i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) ∨ n = 1) ∧
          (4 ≤ i.val → (n : ℝ) ≤ X) then ppsBlockCoefficient i n else 0 := by
  obtain ⟨hj1, hj4⟩ := mem_Icc.mp hj
  have hn0 : n ≠ 0 := by omega
  by_cases hi0 : i.val = 0
  · have hj0 : j ≠ 0 := by omega
    simp [ppsConvolutionFactor, ppsBlockCoefficient, hi0, hj0]
  by_cases hij : i.val < j
  · have hi4 : i.val < 4 := by omega
    have hni4 : ¬ 4 ≤ i.val := by omega
    simp [ppsConvolutionFactor, ppsBlockCoefficient, hi0, hij, hi4, hni4,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn0]
  by_cases hib : 4 ≤ i.val ∧ i.val < 4 + j
  · have hi4 : ¬ i.val < 4 := by omega
    simp [ppsConvolutionFactor, ppsBlockCoefficient, hi0, hij, hib, hi4, hM]
  · by_cases h1 : n = 1
    · subst n
      by_cases hi4 : i.val < 4 <;>
        simp [ppsConvolutionFactor, ppsBlockCoefficient, hi0, hij, hib, hX, hi4]
    · simp [ppsConvolutionFactor, hi0, hij, hib, h1]

/-- LEAF: PPS1984 page 532 displays 7 and 8. The coefficient at n of the
product of the eight arithmetic functions is the sum over factorizations
of n, with the source cutoffs on the positions. Class MEDIUM. -/
theorem pps_convolution_coeff_eq_tuple
    (M : ArithmeticFunction ℝ) {X : ℝ} (hX : 1 ≤ X)
    (hM : ∀ n : ℕ, M n = if (n : ℝ) ≤ X then (μ n : ℝ) else 0)
    {j n U : ℕ} (hj : j ∈ Icc 1 4) (hn : n ∈ Icc 1 U) :
    (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        M ^ j) n =
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin 8 => Icc 1 U)).filter (fun t =>
          (∏ i, t i) = n ∧ ∀ i : Fin 8,
            (i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) ∨ t i = 1) ∧
            (4 ≤ i.val → (t i : ℝ) ≤ X)),
        ∏ i : Fin 8, ppsBlockCoefficient i (t i) := by
  rw [← pps_convolution_factors M hj, convolution_prod_coeff 8 U _ n hn]
  let box := Fintype.piFinset (fun _ : Fin 8 => Icc 1 U)
  let good (t : Fin 8 → ℕ) := ∀ i : Fin 8,
    (i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) ∨ t i = 1) ∧
    (4 ≤ i.val → (t i : ℝ) ≤ X)
  have hbox : box.filter (fun t => (∏ i, t i) = n ∧ good t) =
      (box.filter (fun t => (∏ i, t i) = n)).filter good := by
    rw [filter_filter]
  change _ = ∑ t ∈ box.filter (fun t => (∏ i, t i) = n ∧ good t), _
  conv_rhs => rw [hbox, sum_filter]
  apply sum_congr rfl
  intro t ht
  have htBox : t ∈ box := (mem_filter.mp ht).1
  have htpos (i : Fin 8) : 1 ≤ t i :=
    (mem_Icc.mp (Fintype.mem_piFinset.mp htBox i)).1
  by_cases hgood : good t
  · rw [ite_eq_left hgood]
    apply prod_congr rfl
    intro i _
    rw [pps_convolution_factor_apply M hX hM hj i (htpos i), ite_eq_left (hgood i)]
  · rw [ite_eq_right hgood]
    obtain ⟨i, hi⟩ := not_forall.mp hgood
    apply prod_eq_zero (mem_univ i)
    rw [pps_convolution_factor_apply M hX hM hj i (htpos i), ite_eq_right hi]

/-- PPS1984 page 532 display 8. Factorizations in the window before making
the dyadic cuts. Unused positions equal one. -/
noncomputable def ppsProductWindow (x z h : ℝ) (j : ℕ) : Finset (Fin 8 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 8 => Icc 1 ⌊2 * x⌋₊)).filter (fun t =>
    z < (∏ i, t i : ℕ) ∧ (∏ i, t i : ℕ) ≤ z + h ∧
      ∀ i : Fin 8, (i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) ∨ t i = 1) ∧
        (4 ≤ i.val → (t i : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ)))

/-- PPS1984 page 532 display 8. The summand attached to one factorization. -/
noncomputable def ppsTupleWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (t : Fin 8 → ℕ) : ℂ :=
  ∏ i : Fin 8, χ (t i) * (ppsBlockCoefficient i (t i) : ℂ)

/-- LEAF: PPS1984 page 532 displays 7 and 8. Twisting a convolution by a
Dirichlet character distributes the character over the factors. Class MEDIUM. -/
theorem pps_convolution_window_eq_tuple
    (M : ArithmeticFunction ℝ) {x z h : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (hzh : z + h ≤ 2 * x)
    (hM : ∀ n : ℕ, M n = if (n : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) then (μ n : ℝ) else 0)
    {j q : ℕ} (hj : j ∈ Icc 1 4) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Ioc ⌊z⌋₊ ⌊z + h⌋₊,
      ((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        M ^ j) n : ℂ) * χ n) =
      ∑ t ∈ ppsProductWindow x z h j, ppsTupleWeight χ t := by
  let U := ⌊2 * x⌋₊
  let box := Fintype.piFinset (fun _ : Fin 8 => Icc 1 U)
  let I := Ioc ⌊z⌋₊ ⌊z + h⌋₊
  let P (t : Fin 8 → ℕ) := ∏ i, t i
  let hit (t : Fin 8 → ℕ) := ∀ i : Fin 8,
    (i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) ∨ t i = 1) ∧
    (4 ≤ i.val → (t i : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ))
  let keep := box.filter hit
  have hX : 1 ≤ (2 * x) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hterm (n : ℕ) (hn : n ∈ I) :
      ((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        M ^ j) n : ℂ) * χ n =
        ∑ t ∈ keep.filter (fun t => P t = n), ppsTupleWeight χ t := by
    have hnU : n ∈ Icc 1 U := by
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, hn2.trans (Nat.floor_mono hzh)⟩
    rw [pps_convolution_coeff_eq_tuple M hX hM hj hnU, Complex.ofReal_sum, sum_mul]
    have hfilter : box.filter (fun t => P t = n ∧ hit t) = keep.filter (fun t => P t = n) := by
      dsimp only [keep]
      rw [filter_filter]
      exact filter_congr fun _ _ => and_comm
    change (∑ t ∈ box.filter (fun t => P t = n ∧ hit t),
      ((∏ i, ppsBlockCoefficient i (t i) : ℝ) : ℂ) * χ n) = _
    rw [hfilter]
    apply sum_congr rfl
    intro t ht
    have htn : P t = n := (mem_filter.mp ht).2
    rw [← htn]
    unfold ppsTupleWeight P
    rw [Nat.cast_prod, map_prod, Complex.ofReal_prod, prod_mul_distrib]
    ring
  have hWindow : ppsProductWindow x z h j = keep.filter (fun t => P t ∈ I) := by
    ext t
    simp only [ppsProductWindow, keep, box, I, P, U, mem_filter, mem_Ioc,
      Nat.floor_lt hz, Nat.le_floor_iff (show 0 ≤ z + h by linarith)]
    dsimp only [hit]
    tauto
  calc
    _ = ∑ n ∈ I, ∑ t ∈ keep.filter (fun t => P t = n), ppsTupleWeight χ t :=
      sum_congr rfl hterm
    _ = ∑ t ∈ keep, ∑ n ∈ I, if P t = n then ppsTupleWeight χ t else 0 := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ = ∑ t ∈ keep.filter (fun t => P t ∈ I), ppsTupleWeight χ t := by
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl
      intro t _
      simp
    _ = _ := by rw [← hWindow]

/-- PPS1984 page 532 display 9. The lower endpoint of a dyadic coordinate interval. -/
noncomputable def ppsDyadicLength (k : ℕ) : ℝ := (2 : ℝ) ^ k / 2

/-- LEAF: PPS1984 page 532 display 9. Every positive integer up to M lies in
exactly one dyadic interval indexed below log base two of M plus two. Class EASY. -/
theorem pps_dyadic_grid_unique {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∃! k : ℕ, k ∈ range (Nat.log 2 M + 2) ∧
      ppsDyadicLength k < (m : ℝ) ∧ (m : ℝ) ≤ 2 * ppsDyadicLength k := by
  have hsep {k l : ℕ} (hkl : k < l) : 2 * ppsDyadicLength k ≤ ppsDyadicLength l := by
    unfold ppsDyadicLength
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ l :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hpow
    linarith
  have hex : ∃ k : ℕ, k ∈ range (Nat.log 2 M + 2) ∧
      ppsDyadicLength k < (m : ℝ) ∧ (m : ℝ) ≤ 2 * ppsDyadicLength k := by
    by_cases he : m = 1
    · subst m
      exact ⟨0, by norm_num [ppsDyadicLength]⟩
    · let k := Nat.log 2 (m - 1)
      have hm' : m - 1 ≠ 0 := by omega
      have hk : k ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
      have hlo : 2 ^ k ≤ m - 1 := Nat.pow_log_le_self 2 hm'
      have hhi : m - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hlo' : (2 : ℝ) ^ k < (m : ℝ) := by
        exact_mod_cast (show 2 ^ k < m by omega)
      have hhi' : (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (show m ≤ 2 ^ (k + 1) by omega)
      refine ⟨k + 1, mem_range.mpr (by omega), ?_, ?_⟩
      · unfold ppsDyadicLength
        rw [pow_succ]
        linarith
      · unfold ppsDyadicLength
        linarith
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, ?_⟩
  intro l hl
  rcases lt_trichotomy l k with hlt | heq | hgt
  · linarith [hsep hlt, hk.2.1, hl.2.2]
  · exact heq
  · linarith [hsep hgt, hl.2.1, hk.2.2]

/-- PPS1984 page 532 displays 7 and 9. The integer interval for one coordinate,
clipped at the upper bound in the Möbius positions. -/
noncomputable def ppsBlockInterval (x : ℝ) (N : Fin 8 → ℝ) (i : Fin 8) : Finset ℕ :=
  Ioc ⌊N i⌋₊ ⌊if 4 ≤ i.val then min (2 * N i) ((2 * x) ^ (1 / 4 : ℝ)) else 2 * N i⌋₊

/-- LEAF: PPS1984 page 532 display 9. Read both dyadic cutoffs and the Möbius
cutoff as real inequalities for a member of an integer interval. Class EASY. -/
theorem mem_ppsBlockInterval {x : ℝ} (hx : 0 ≤ x) {N : Fin 8 → ℝ} (i : Fin 8)
    (hN : 0 ≤ N i) (n : ℕ) :
    n ∈ ppsBlockInterval x N i ↔
      N i < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N i ∧
        (4 ≤ i.val → (n : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ)) := by
  rw [ppsBlockInterval, mem_Ioc, Nat.floor_lt hN]
  have hroot : 0 ≤ (2 * x) ^ (1 / 4 : ℝ) := by positivity
  split_ifs with hi
  · rw [Nat.le_floor_iff (le_min (by positivity) hroot), le_min_iff]
    simp only [hi, true_implies]
  · rw [Nat.le_floor_iff (by positivity)]
    simp [hi]


/-- PPS1984 page 532 display 9. Select dyadic length vectors whose product
is on the scale of x, with the cutoff on the four Möbius positions. -/
noncomputable def ppsBoxGrid (x : ℝ) (j : ℕ) : Finset (Fin 8 → ℝ) :=
  (Fintype.piFinset (fun i : Fin 8 =>
    if i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) then
      (range (Nat.log 2 ⌊2 * x⌋₊ + 2)).image ppsDyadicLength
    else {ppsDyadicLength 0})).filter (fun N =>
      x / 512 ≤ (∏ i, N i) ∧ (∏ i, N i) ≤ 2 * x ∧
        ∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ))

/-- LEAF: PPS1984 page 532 display 9. The lengths in a box are positive and
obey the two product inequalities and the Möbius length limit. Class EASY. -/
theorem pps_box_grid_bounds {x : ℝ} {j : ℕ} {N : Fin 8 → ℝ}
    (hN : N ∈ ppsBoxGrid x j) :
    (∀ i, 0 < N i) ∧ x / 512 ≤ (∏ i, N i) ∧ (∏ i, N i) ≤ 2 * x ∧
      ∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ) := by
  obtain ⟨hmem, hlo, hhi, hcut⟩ := mem_filter.mp hN
  refine ⟨fun i => ?_, hlo, hhi, hcut⟩
  have hi := Fintype.mem_piFinset.mp hmem i
  split_ifs at hi
  · obtain ⟨k, _, hk⟩ := mem_image.mp hi
    rw [← hk, ppsDyadicLength]
    positivity
  · rw [mem_singleton.mp hi, ppsDyadicLength]
    positivity

/-- LEAF: PPS1984 page 532 displays 8 and 9. Each factorization in the
window lies in a unique box of the finite grid. Class MEDIUM. -/
theorem pps_box_grid_unique {x z h : ℝ} (hx : 1 ≤ x) (hz : x / 2 < z)
    (hzh : z + h ≤ 2 * x) {j : ℕ} {t : Fin 8 → ℕ}
    (ht : t ∈ ppsProductWindow x z h j) :
    ∃! N : Fin 8 → ℝ, N ∈ ppsBoxGrid x j ∧
      ∀ i, t i ∈ ppsBlockInterval x N i := by
  obtain ⟨htBox, htlo, hthi, htSupport⟩ := mem_filter.mp ht
  let U := ⌊2 * x⌋₊
  let G := range (Nat.log 2 U + 2)
  let active (i : Fin 8) := i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j)
  have hUnique (i : Fin 8) : ∃! k : ℕ, k ∈ G ∧
      ppsDyadicLength k < (t i : ℝ) ∧ (t i : ℝ) ≤ 2 * ppsDyadicLength k := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp htBox i)
    exact pps_dyadic_grid_unique hlo hhi
  choose k hk using fun i => (hUnique i).exists
  let N (i : Fin 8) := ppsDyadicLength (if active i then k i else 0)
  have hNpos (i : Fin 8) : 0 < N i := by dsimp [N, ppsDyadicLength]; positivity
  have hlen (i : Fin 8) : N i < (t i : ℝ) ∧ (t i : ℝ) ≤ 2 * N i := by
    dsimp only [N]
    split_ifs with ha
    · exact (hk i).2
    · have hti : t i = 1 := by
        have := (htSupport i).1
        exact this.resolve_left (fun h => ha (Or.inl h)) |>.resolve_left
          (fun h => ha (Or.inr h))
      simp [hti, ppsDyadicLength]
      norm_num
  have hNcut (i : Fin 8) (hi : 4 ≤ i.val) : N i ≤ (2 * x) ^ (1 / 4 : ℝ) :=
    (hlen i).1.le.trans ((htSupport i).2 hi)
  have hprod_le : (∏ i : Fin 8, (t i : ℝ)) ≤ 256 * ∏ i : Fin 8, N i := by
    calc
      _ ≤ ∏ i : Fin 8, 2 * N i :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hlen i).2)
      _ = _ := by rw [prod_mul_distrib]; norm_num
  have hprod_ge : (∏ i : Fin 8, N i) ≤ ∏ i : Fin 8, (t i : ℝ) :=
    prod_le_prod₀ (fun i _ => (hNpos i).le) (fun i _ => (hlen i).1.le)
  push_cast at htlo hthi
  have hbox : N ∈ ppsBoxGrid x j := by
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), by linarith, by linarith, hNcut⟩
    change N i ∈ (if active i then G.image ppsDyadicLength else {ppsDyadicLength 0})
    by_cases ha : active i
    · rw [ite_eq_left ha]
      exact mem_image.mpr ⟨k i, (hk i).1, by simp [N, ha]⟩
    · simp [N, ha]
  refine ⟨N, ⟨hbox, fun i => (mem_ppsBlockInterval (by linarith) i (hNpos i).le _).mpr
    ⟨(hlen i).1, (hlen i).2, (htSupport i).2⟩⟩, ?_⟩
  intro N' hN'
  obtain ⟨hNmem, _, _, _⟩ := mem_filter.mp hN'.1
  have hN'pos := (pps_box_grid_bounds hN'.1).1
  funext i
  have hi := Fintype.mem_piFinset.mp hNmem i
  change N' i ∈ (if active i then G.image ppsDyadicLength else {ppsDyadicLength 0}) at hi
  by_cases ha : active i
  · rw [ite_eq_left ha] at hi
    obtain ⟨l, hl, hlN⟩ := mem_image.mp hi
    have ⟨hlow, hhigh, _⟩ :=
      (mem_ppsBlockInterval (by linarith) i (hN'pos i).le _).mp (hN'.2 i)
    rw [← hlN] at hlow hhigh
    have hkl : l = k i := (hUnique i).unique ⟨hl, hlow, hhigh⟩ (hk i)
    simpa [N, ha, hkl] using hlN.symm
  · rw [ite_eq_right ha] at hi
    simpa [N, ha] using mem_singleton.mp hi

/-- PPS1984 page 532 display 8, the factorization sum on one dyadic box. -/
noncomputable def ppsBlock {q : ℕ} (x : ℝ) (N : Fin 8 → ℝ) (z h : ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ (Fintype.piFinset (ppsBlockInterval x N)).filter (fun t =>
    z < (∏ i, t i : ℕ) ∧ (∏ i, t i : ℕ) ≤ z + h), ppsTupleWeight χ t

/-- LEAF: PPS1984 page 532 displays 8 and 9. The boxes partition the
factorizations in the window and preserve the coefficient sum. Class MEDIUM. -/
theorem pps_box_sum_eq_tuple {x z h : ℝ} (hx : 1 ≤ x) (hz : x / 2 < z)
    (hzh : z + h ≤ 2 * x) (j : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ N ∈ ppsBoxGrid x j, ppsBlock x N z h χ) =
      ∑ t ∈ ppsProductWindow x z h j, ppsTupleWeight χ t := by
  let G := ppsBoxGrid x j
  let T := ppsProductWindow x z h j
  let active (i : Fin 8) := i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j)
  have hx0 : 0 ≤ x := by linarith
  have htupper : 0 ≤ 2 * x := by positivity
  have hB (N : Fin 8 → ℝ) (hN : N ∈ G) :
      ppsBlock x N z h χ =
        ∑ t ∈ T, if ∀ i, t i ∈ ppsBlockInterval x N i then ppsTupleWeight χ t else 0 := by
    unfold ppsBlock
    conv_rhs => rw [← sum_filter]
    apply sum_congr ?_ (fun _ _ => rfl)
    ext t
    constructor
    · intro ht
      obtain ⟨htin, htlo, hthi⟩ := mem_filter.mp ht
      have hpos := (pps_box_grid_bounds hN).1
      have hcoord (i : Fin 8) : N i < (t i : ℝ) ∧ (t i : ℝ) ≤ 2 * N i ∧
          (4 ≤ i.val → (t i : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ)) :=
        (mem_ppsBlockInterval hx0 i (hpos i).le _).mp (Fintype.mem_piFinset.mp htin i)
      have hnpos (i : Fin 8) : 0 < t i :=
        Nat.cast_pos.mp ((hpos i).trans (hcoord i).1)
      have hprodpos : 0 < ∏ i, t i := prod_pos (fun i _ => hnpos i)
      have htn (i : Fin 8) : t i ∈ Icc 1 ⌊2 * x⌋₊ := by
        refine mem_Icc.mpr ⟨hnpos i, (Nat.le_floor_iff htupper).2 ?_⟩
        have hle : t i ≤ ∏ i, t i := Nat.le_of_dvd hprodpos (dvd_prod_of_mem _ (mem_univ i))
        exact (Nat.cast_le.mpr hle).trans (hthi.trans hzh)
      have hs (i : Fin 8) : active i ∨ t i = 1 := by
        by_cases ha : active i
        · exact Or.inl ha
        · have hi := Fintype.mem_piFinset.mp (mem_filter.mp hN).1 i
          have hNi : N i = ppsDyadicLength 0 := by
            change N i ∈ (if active i then _ else {ppsDyadicLength 0}) at hi
            simpa [ha] using hi
          have hn1 := (hcoord i).2.1
          rw [hNi] at hn1
          norm_num [ppsDyadicLength] at hn1
          exact Or.inr (by exact le_antisymm (by exact_mod_cast hn1) (hnpos i))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr htn, htlo, hthi,
        fun i => ⟨by simpa only [active, or_assoc] using hs i, (hcoord i).2.2⟩⟩, Fintype.mem_piFinset.mp htin⟩
    · intro ht
      obtain ⟨htT, htI⟩ := mem_filter.mp ht
      obtain ⟨_, htlo, hthi, _⟩ := mem_filter.mp htT
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr htI, htlo, hthi⟩
  calc
    _ = ∑ N ∈ G, ∑ t ∈ T, if ∀ i, t i ∈ ppsBlockInterval x N i then
        ppsTupleWeight χ t else 0 := sum_congr rfl hB
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      obtain ⟨N, hN, hUn⟩ := pps_box_grid_unique hx hz hzh ht
      rw [sum_eq_single_of_mem N hN.1]
      · simp [hN.2]
      · intro N' hN' hne
        apply ite_eq_right
        intro hI'
        exact hne (hUn N' ⟨hN', hI'⟩)

/-- LEAF: PPS1984 page 532 display 8, the count of dyadic boxes.
For each position there are at most six times log x possible lengths.
Class EASY. -/
theorem pps_box_grid_card_le {x : ℝ} (hx : 3 ≤ x) (j : ℕ) :
    ((ppsBoxGrid x j).card : ℝ) ≤ (6 * Real.log x) ^ (8 : ℕ) := by
  let U := ⌊2 * x⌋₊
  let m := Nat.log 2 U + 2
  let choices (i : Fin 8) : Finset ℝ :=
    if i.val < j ∨ (4 ≤ i.val ∧ i.val < 4 + j) then
      (range m).image ppsDyadicLength else {ppsDyadicLength 0}
  have hcard_i (i : Fin 8) : (choices i).card ≤ m := by
    dsimp [choices]
    split_ifs
    · exact card_image_le.trans_eq (card_range m)
    · simp [m]
  have hcard : (ppsBoxGrid x j).card ≤ m ^ (8 : ℕ) := calc
    _ ≤ (Fintype.piFinset choices).card := card_filter_le _ _
    _ = ∏ i : Fin 8, (choices i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin 8, m := Finset.prod_le_prod (fun i _ => hcard_i i)
    _ = _ := by simp
  have hx0 : 0 < x := by linarith
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith)
  have hpow : (2 : ℝ) ^ Nat.log 2 U ≤ 2 * x := by
    have hnat : (2 : ℕ) ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
    have hcast : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ 2 * x :=
      (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
    exact_mod_cast hcast
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 U) hpow
  rw [Real.log_pow, Real.log_mul two_ne_zero hx0.ne'] at hlog
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hJ0 : 0 ≤ (Nat.log 2 U : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ 6 * Real.log x := by
    dsimp only [m]
    push_cast
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
      mul_nonneg hJ0 (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  have hc : ((ppsBoxGrid x j).card : ℝ) ≤ (m : ℝ) ^ (8 : ℕ) := by exact_mod_cast hcard
  exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _)


/-- PPS1984 page 532 display 10.
The sum of the norms of one eight factor block over dyadic primitive characters. -/
noncomputable def primBlockSum (x Q' : ℝ) (N : Fin 8 → ℝ)
    (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
      ‖ppsBlock x N (z q χ) (h q χ) χ‖

/-- LEAF: PPS1984 page 532 displays 8 to 10 supply display 6 on page 531.
The named expansion hypothesis is the finite decomposition in display 8 with
the lengths of display 9. The named estimate is display 10. Class MEDIUM. -/
theorem primitive_dyadic_of_blocks
    (hExpansion : ∃ K X₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ (J : Finset (Fin 8 → ℝ)) (d : (Fin 8 → ℝ) → ℝ),
        (∀ N ∈ J, (∀ i, 0 < N i) ∧
          x / 512 ≤ (∏ i, N i) ∧ (∏ i, N i) ≤ 2 * x ∧
          (∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ))) ∧
        (∑ N ∈ J, |d N|) ≤ K * Real.log x ^ (8 : ℝ) ∧
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (z h : ℝ),
          1 < q → χ.IsPrimitive → x / 2 < z → 0 ≤ h → z + h ≤ 2 * x →
          charE z h χ = ∑ N ∈ J, (d N : ℂ) * ppsBlock x N z h χ)
    (hEq10 : ∀ D ε : ℝ, 0 < D → 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x y Q' : ℝ, X₀ ≤ x →
        x ^ (3 / 5 + ε) ≤ y → y ≤ x → x ^ (1 / 100 : ℝ) ≤ Q' →
        Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
        ∀ (N : Fin 8 → ℝ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
          (∀ i, 0 < N i) → x / 512 ≤ (∏ i, N i) → (∏ i, N i) ≤ 2 * x →
          (∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ)) →
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          primBlockSum x Q' N h z ≤ C * y * Q' * Real.log x ^ (-D)) :
    type_of% primitive_dyadic := by
  intro A c ε hA hc hε
  obtain ⟨K, X₀, hK, hexpand⟩ := hExpansion
  obtain ⟨B, hB, C, X₁, hC, hestimate⟩ := hEq10 (A + c + 8) ε (by linarith) hε
  refine ⟨B, hB, K * C, max (max X₀ X₁) ((3 : ℝ) ^ (100 : ℝ)), ?_⟩
  intro x y Q' hx hxy hyx hQmin hQmax h z hh hz
  have hx0 : X₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx1 : X₁ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxlarge : (3 : ℝ) ^ (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx3 : 3 ≤ x := calc
    3 ≤ (3 : ℝ) ^ (100 : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (by norm_num : (1 : ℝ) ≤ 100))
    _ ≤ x := hxlarge
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ3 : 3 ≤ Q' := by
    calc
      3 = ((3 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      _ ≤ x ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hxlarge (by norm_num)
      _ ≤ Q' := hQmin
  obtain ⟨J, d, hJ, hd, he⟩ := hexpand x hx0
  have hterm (N : Fin 8 → ℝ) (hN : N ∈ J) :
      primBlockSum x Q' N h z ≤ C * y * Q' * Real.log x ^ (-(A + c + 8)) := by
    obtain ⟨hpos, hlo, hhi, hcut⟩ := hJ N hN
    exact hestimate x y Q' hx1 hxy hyx hQmin hQmax N h z hpos hlo hhi hcut hh hz
  have hstep :
      primSum Q' h z ≤ ∑ N ∈ J, |d N| * primBlockSum x Q' N h z := by
    unfold primSum primBlockSum
    calc
      _ ≤ ∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ∑ N ∈ J, |d N| * ‖ppsBlock x N (z q χ) (h q χ) χ‖ := by
        apply sum_le_sum
        intro q hq
        have hq' : Q' / 2 < (q : ℝ) := (mem_filter.mp hq).2
        have hq1 : 1 < q := by
          exact_mod_cast (show (1 : ℝ) < q by linarith)
        apply sum_le_sum
        intro χ hχ
        have hχ' := (mem_filter.mp hχ).2
        have hzh : z q χ + h q χ ≤ 2 * x := by linarith [(hz q χ).2, (hh q χ).2]
        rw [he q χ (z q χ) (h q χ) hq1 hχ' (hz q χ).1 (hh q χ).1.le hzh]
        refine (norm_sum_le _ _).trans (sum_le_sum fun N _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = _ := by
        simp_rw [mul_sum]
        simp_rw [sum_comm (t := J)]
  have hy0 : 0 ≤ y := (Real.rpow_nonneg (by linarith) _).trans hxy
  have hQ0 : 0 ≤ Q' := by linarith
  have hcap : 0 ≤ C * y * Q' * Real.log x ^ (-(A + c + 8)) := by positivity
  calc
    _ ≤ ∑ N ∈ J, |d N| * primBlockSum x Q' N h z := hstep
    _ ≤ ∑ N ∈ J, |d N| * (C * y * Q' * Real.log x ^ (-(A + c + 8))) :=
      sum_le_sum fun N hN => mul_le_mul_of_nonneg_left (hterm N hN) (abs_nonneg _)
    _ ≤ K * Real.log x ^ (8 : ℝ) * (C * y * Q' * Real.log x ^ (-(A + c + 8))) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hd hcap
    _ = K * C * y * Q' * Real.log x ^ (-A - c) := by
      rw [show K * Real.log x ^ (8 : ℝ) * (C * y * Q' * Real.log x ^ (-(A + c + 8))) =
          K * C * y * Q' * (Real.log x ^ (8 : ℝ) * Real.log x ^ (-(A + c + 8))) by ring,
        ← Real.rpow_add hL]
      ring_nf

/-- LEAF: PPS1984 page 531 display 6, a nonempty range for the large conductor estimate.
Take y equal to x and Q' equal to x to the power 1/50. Class EASY. -/
theorem primitive_dyadic_domain (B : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ (3 / 5 + 1 / 10 : ℝ) ≤ x ∧
      x ^ (1 / 100 : ℝ) ≤ x ^ (1 / 50 : ℝ) ∧
      x ^ (1 / 50 : ℝ) ≤ x * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) ∧
      ((Icc 1 ⌊x ^ (1 / 50 : ℝ)⌋₊).filter
        (fun q : ℕ => x ^ (1 / 50 : ℝ) / 2 < (q : ℝ))).Nonempty := by
  obtain ⟨X, hX⟩ := eventually_log_rpow_le B (by norm_num : (0 : ℝ) < 12 / 25)
  refine ⟨max X ((3 : ℝ) ^ (50 : ℝ)), ?_⟩
  intro x hx
  have hx50 : (3 : ℝ) ^ (50 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx3 : 3 ≤ x := calc
    3 ≤ (3 : ℝ) ^ (50 : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (by norm_num : (1 : ℝ) ≤ 50))
    _ ≤ x := hx50
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hy : x ^ (3 / 5 + 1 / 10 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 / 5 + 1 / 10 : ℝ) ≤ 1))
  refine ⟨hy, Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num), ?_, ?_⟩
  · have hbase : x * x ^ (-(1 / 2) : ℝ) = x ^ (1 / 2 : ℝ) := by
      calc
        _ = x ^ (1 : ℝ) * x ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
    rw [hbase, Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ x ^ (1 / 50 : ℝ) * x ^ (12 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left (hX x ((le_max_left _ _).trans hx)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
  · have hQ : (3 : ℝ) ≤ x ^ (1 / 50 : ℝ) := calc
      3 = ((3 : ℝ) ^ (50 : ℝ)) ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx50 (by norm_num)
    let Q := x ^ (1 / 50 : ℝ)
    have hq1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_num; linarith [show 3 ≤ Q from hQ])
    refine ⟨⌊Q⌋₊, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, le_rfl⟩, ?_⟩⟩
    change Q / 2 < (⌊Q⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one Q, show 3 ≤ Q from hQ]

/-- Montgomery 1971 page 58 Theorem 7.1. The hybrid second moment
restricts to any subinterval of the symmetric height interval. -/
theorem montgomery_critical_line_subinterval
    {Q' : ℝ} (hQ : 1 ≤ Q') (M : ℕ) (a : ℕ → ℂ) {T u v : ℝ} (hT : 1 ≤ T)
    (hu : -T ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    (∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ∫ t in u..v,
          ‖∑ n ∈ Icc 1 M, a n * χ n / (n : ℂ) ^ LeanLab.BHP1997.Thm4.half t‖ ^ 2) ≤
      (2 * Real.pi ^ 3) * (Q' ^ 2 * T + M) * ∑ n ∈ Icc 1 M, ‖a n‖ ^ 2 / (n : ℝ) := by
  let b (n : ℕ) : ℂ := a n / (n : ℂ) ^ (1 / 2 : ℂ)
  let Q := ⌊Q'⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using hQ)
  have hQ0 : 0 ≤ Q' := by linarith
  have hQle : (Q : ℝ) ≤ Q' := Nat.floor_le hQ0
  have hpoly {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
      LeanLab.Linnik.Decomp1532b.characterPolynomial χ b M t =
        ∑ n ∈ Icc 1 M, a n * χ n / (n : ℂ) ^ LeanLab.BHP1997.Thm4.half t := by
    unfold LeanLab.Linnik.Decomp1532b.characterPolynomial
    apply sum_congr rfl
    intro n hn
    exact LeanLab.BHP1997.Decomp513a.critical_line_term n
      (by exact_mod_cast (mem_Icc.mp hn).1) (a n) (χ n) t
  have hnorm {q : ℕ} (χ : DirichletCharacter ℂ q) :
      Continuous (fun t => ‖LeanLab.Linnik.Decomp1532b.characterPolynomial χ b M t‖ ^ 2) := by
    unfold LeanLab.Linnik.Decomp1532b.characterPolynomial
    fun_prop
  have hinter {q : ℕ} (χ : DirichletCharacter ℂ q) :
      (∫ t in u..v,
        ‖LeanLab.Linnik.Decomp1532b.characterPolynomial χ b M t‖ ^ 2) ≤
        ∫ t in (-T)..T, ‖LeanLab.Linnik.Decomp1532b.characterPolynomial χ b M t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hu huv hv
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hnorm χ).intervalIntegrable _ _)
  have hsum :
      (∑ q ∈ (Icc 1 Q).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ∫ t in u..v, ‖LeanLab.Linnik.Decomp1532b.characterPolynomial χ b M t‖ ^ 2) ≤
        LeanLab.Linnik.Decomp1532b.hybridEnergy Q M b T := by
    unfold LeanLab.Linnik.Decomp1532b.hybridEnergy
    refine (sum_le_sum fun q _ => sum_le_sum fun χ _ => hinter χ).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => sum_nonneg fun χ _ => intervalIntegral.integral_nonneg
        (by linarith) (fun _ _ => sq_nonneg _))
  simp_rw [← hpoly]
  refine hsum.trans ((LeanLab.Linnik.Decomp1532b.hybrid_mean_value_bound Q M hQ1 b hT).trans ?_)
  conv_rhs => rw [mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro n hn
  rw [LeanLab.BHP1997.Decomp513a.critical_line_coefficient_norm_sq n
    (by exact_mod_cast (mem_Icc.mp hn).1) (a n)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hQT : (Q : ℝ) ^ 2 * T ≤ Q' ^ 2 * T := by gcongr
  have hN : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
  linarith

/-- LEAF: PPS1984 page 534, the application of Montgomery 1971 page 58
Theorem 7.1 to the critical line. The established Gallagher mean value bound gives
the square norm of the polynomial on the positive height block. Class MEDIUM. -/
theorem montgomery_critical_line_block
    {Q' : ℝ} (hQ : 1 ≤ Q') (M : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    (∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ∫ t in (T / 2)..T,
          ‖∑ n ∈ Icc 1 M, a n * χ n / (n : ℂ) ^ LeanLab.BHP1997.Thm4.half t‖ ^ 2) ≤
      (2 * Real.pi ^ 3) * (Q' ^ 2 * T + M) * ∑ n ∈ Icc 1 M, ‖a n‖ ^ 2 / (n : ℝ) :=
  montgomery_critical_line_subinterval hQ M a hT (by linarith) (by linarith) le_rfl

/-- PPS1984 page 534, the finite Dirichlet polynomial evaluated on the critical line. -/
noncomputable def ppsCriticalPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q)
    (M : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 M, a n * χ n / (n : ℂ) ^ LeanLab.BHP1997.Thm4.half t

private theorem pps_weighted_two_polynomial_window {Q' T u v W L : ℝ} {M N : ℕ}
    (hQ : 1 ≤ Q') (hT : 1 ≤ T)
    (hu : -T ≤ u) (hinterval : u ≤ v) (hv₁ : v ≤ T) (hW : 0 ≤ W)
    (a b : ℕ → ℂ)
    (ha : (∑ n ∈ Icc 1 M, ‖a n‖ ^ 2 / (n : ℝ)) ≤ L)
    (hb : (∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 / (n : ℝ)) ≤ L)
    (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hweight : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ), t ∈ Set.Ioc u v →
      ‖((((z q χ + h q χ : ℝ) : ℂ) ^ LeanLab.BHP1997.Thm4.half t -
        (z q χ : ℂ) ^ LeanLab.BHP1997.Thm4.half t) / LeanLab.BHP1997.Thm4.half t)‖ ≤ W)
    (hL : 0 ≤ L) :
    (∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ∫ t in u..v,
          ‖ppsCriticalPolynomial χ M a t * ppsCriticalPolynomial χ N b t *
            ((((z q χ + h q χ : ℝ) : ℂ) ^ LeanLab.BHP1997.Thm4.half t -
              (z q χ : ℂ) ^ LeanLab.BHP1997.Thm4.half t) / LeanLab.BHP1997.Thm4.half t)‖) ≤
      (2 * Real.pi ^ 3) * (W * Real.sqrt (Q' ^ 2 * T + M) * Real.sqrt (Q' ^ 2 * T + N) * L) := by
  let qs := (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ))
  let cs (q : ℕ) := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)
  let S := qs.sigma cs
  let I := Set.Ioc u v
  let measure := volume.restrict I
  let C : ℝ := 2 * Real.pi ^ 3
  let weight (i : (q : ℕ) × DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
    let s := LeanLab.BHP1997.Thm4.half t
    ((((z i.1 i.2 + h i.1 i.2 : ℝ) : ℂ) ^ s - (z i.1 i.2 : ℂ) ^ s) / s)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoly {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℕ) (k : ℕ → ℂ) :
      Continuous (ppsCriticalPolynomial χ K k) := by
    unfold ppsCriticalPolynomial
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hn).1)
    have hs : Continuous LeanLab.BHP1997.Thm4.half := by
      unfold LeanLab.BHP1997.Thm4.half
      fun_prop
    exact continuous_const.div (hs.const_cpow (Or.inl hn0)) (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
  have hmeas : MeasurableSet I := measurableSet_Ioc
  have : IsFiniteMeasure measure := by dsimp [measure, I]; infer_instance
  have hLp (K : ℕ) (k : ℕ → ℂ) (i : (q : ℕ) × DirichletCharacter ℂ q) :
      MemLp (ppsCriticalPolynomial i.2 K k) 2 measure := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc u v) (hpoly i.2 K k).continuousOn
    refine MemLp.of_bound (hpoly i.2 K k).aestronglyMeasurable D ?_
    filter_upwards [ae_restrict_mem hmeas] with t ht
    exact hD t (Set.Ioc_subset_Icc_self ht)
  have hv (i : (q : ℕ) × DirichletCharacter ℂ q) :
      ∀ᵐ t ∂measure, ‖weight i t‖ ≤ W := by
    filter_upwards [ae_restrict_mem hmeas] with t ht
    exact hweight i.1 i.2 t ht
  have henergy (K : ℕ) (k : ℕ → ℂ)
      (hk : (∑ n ∈ Icc 1 K, ‖k n‖ ^ 2 / (n : ℝ)) ≤ L) :
      (∑ i ∈ S, ∫ t, ‖ppsCriticalPolynomial i.2 K k t‖ ^ 2 ∂measure) ≤
        C * (Q' ^ 2 * T + K) * L := by
    dsimp only [S, measure, I]
    rw [sum_sigma qs cs (fun i => ∫ t in Set.Ioc u v, ‖ppsCriticalPolynomial i.2 K k t‖ ^ 2)]
    simp_rw [← intervalIntegral.integral_of_le hinterval]
    apply (montgomery_critical_line_subinterval hQ K k hT hu hinterval hv₁).trans
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have hcs := sum_integral_two_block_cauchy S measure
    (fun i => ppsCriticalPolynomial i.2 M a) (fun i => ppsCriticalPolynomial i.2 N b)
    weight hW (fun i _ => hLp M a i) (fun i _ => hLp N b i)
    (fun i _ => hv i)
  calc
    _ = ∑ i ∈ S, ∫ t, ‖ppsCriticalPolynomial i.2 M a t * ppsCriticalPolynomial i.2 N b t *
      weight i t‖ ∂measure := by
      dsimp only [S, measure, I]
      rw [sum_sigma']
      simp_rw [← intervalIntegral.integral_of_le hinterval]
      rfl
    _ ≤ _ := hcs
    _ ≤ W * Real.sqrt (C * (Q' ^ 2 * T + M) * L) *
        Real.sqrt (C * (Q' ^ 2 * T + N) * L) := by
      gcongr
      · exact henergy M a ha
      · exact henergy N b hb
    _ = C * (W * Real.sqrt (Q' ^ 2 * T + M) * Real.sqrt (Q' ^ 2 * T + N) * L) := by
      rw [Real.sqrt_mul (mul_nonneg hC (by positivity)), Real.sqrt_mul hC,
        Real.sqrt_mul (mul_nonneg hC (by positivity)), Real.sqrt_mul hC]
      calc
        _ = (Real.sqrt C ^ 2) * (W * Real.sqrt (Q' ^ 2 * T + M) *
          Real.sqrt (Q' ^ 2 * T + N) * Real.sqrt L ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hC, Real.sq_sqrt hL]

#print axioms pps_weighted_two_polynomial_window

/-- LEAF: PPS1984 page 535 display 18. For two finite polynomials
with the displayed coefficient and length bounds, the weighted sum of their
products is small on the positive height block. Class MEDIUM. -/
theorem pps_display18_positive {A c B x y Q' T : ℝ} {M N : ℕ}
    (hAc : 4 * c ≤ A) (hB : A + 2 * c ≤ B)
    (hx : 3 ≤ x) (hy : 0 < y) (hyx : y ≤ x) (hQ : 1 ≤ Q') (hT : 1 ≤ T)
    (hMN : (M : ℝ) * N ≤ x)
    (hlevel : Q' ≤ y / Real.sqrt x * Real.log x ^ (-B))
    (hlower : Real.log x ^ (A + 2 * c) ≤ Q')
    (hsize : max (M : ℝ) N ≤ x / T * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A))
    (a b : ℕ → ℂ)
    (ha : (∑ n ∈ Icc 1 M, ‖a n‖ ^ 2 / (n : ℝ)) ≤ Real.log x ^ c)
    (hb : (∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 / (n : ℝ)) ≤ Real.log x ^ c)
    (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hh : ∀ q χ, 0 ≤ h q χ ∧ h q χ ≤ y)
    (hz : ∀ q χ, x / 2 ≤ z q χ ∧ z q χ ≤ x) :
    (∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ∫ t in (T / 2)..T,
          ‖ppsCriticalPolynomial χ M a t * ppsCriticalPolynomial χ N b t *
            ((((z q χ + h q χ : ℝ) : ℂ) ^ LeanLab.BHP1997.Thm4.half t -
              (z q χ : ℂ) ^ LeanLab.BHP1997.Thm4.half t) / LeanLab.BHP1997.Thm4.half t)‖) ≤
      (48 * Real.pi ^ 3) * Q' * y * Real.log x ^ (-A - c) := by
  let W := min (y / Real.sqrt x) (Real.sqrt x / T)
  let L := Real.log x ^ c
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hW : 0 ≤ W := le_min (by positivity) (by positivity)
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hv (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ Set.Ioc (T / 2) T) :
      ‖((((z q χ + h q χ : ℝ) : ℂ) ^ LeanLab.BHP1997.Thm4.half t -
        (z q χ : ℂ) ^ LeanLab.BHP1997.Thm4.half t) / LeanLab.BHP1997.Thm4.half t)‖ ≤ 6 * W := by
    have htpos : 0 < t := (by linarith : 0 ≤ T / 2).trans_lt ht.1
    have htv : LeanLab.BHP1997.Thm4.half t = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := rfl
    have hsre : (LeanLab.BHP1997.Thm4.half t).re = 1 / 2 := by
      rw [htv]
      simp [Complex.add_re, Complex.mul_re]
    have hsim : (LeanLab.BHP1997.Thm4.half t).im = t := by
      rw [htv]
      simp [Complex.add_im, Complex.mul_im]
    obtain ⟨h1, h2⟩ := perron_weight_display16 hx0 (hh q χ).1
      (hh q χ).2 hyx (hz q χ).1 (hz q χ).2 hsre
    have hb := h2 (by simpa [hsim] using htpos.ne')
    rw [hsim, abs_of_pos htpos] at hb
    dsimp only [W]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min (h1.trans ?_) (hb.trans ?_)
    · have : 0 ≤ y / Real.sqrt x := by positivity
      linarith [show 2 * y / Real.sqrt x = 2 * (y / Real.sqrt x) by ring]
    · rw [← mul_div_assoc]
      apply (div_le_div_iff₀ htpos hT0).2
      have htT : T ≤ 2 * t := by linarith [ht.1]
      nlinarith [mul_le_mul_of_nonneg_left htT (Real.sqrt_nonneg x)]
  refine (pps_weighted_two_polynomial_window
    hQ hT (by linarith) (by linarith) le_rfl (mul_nonneg (by norm_num) hW) a b ha hb h z hv hL).trans ?_
  have hcalc := two_block_display18_budget hAc hB hx hy (by linarith : 0 ≤ Q') hT0
    (Nat.cast_nonneg M) (Nat.cast_nonneg N) hMN hlevel hlower hsize
  change W * Real.sqrt (Q' ^ 2 * T + M) * Real.sqrt (Q' ^ 2 * T + N) * L ≤ _ at hcalc
  convert mul_le_mul_of_nonneg_left hcalc (show 0 ≤ 12 * Real.pi ^ 3 by positivity) using 1 <;> ring

/-- LEAF: PPS1984 page 534, the bounded height block before display 17.
The kernel is bounded by twice the window length over the square root
of the ambient scale on the entire interval from minus ten to ten.
The same hybrid mean value bound controls the two polynomials.
Class MEDIUM. -/
theorem pps_central_height_block {A c B x y Q' : ℝ} {M N : ℕ}
    (hAc : 4 * c ≤ A) (hB : A + 2 * c ≤ B)
    (hx : 3 ≤ x) (hy : 0 < y) (hyx : y ≤ x) (hQ : 1 ≤ Q')
    (hMN : (M : ℝ) * N ≤ x)
    (hlevel : Q' ≤ y / Real.sqrt x * Real.log x ^ (-B))
    (hlower : Real.log x ^ (A + 2 * c) ≤ Q')
    (hsize : max (M : ℝ) N ≤ x * Real.log x ^ (-3 * A))
    (a b : ℕ → ℂ)
    (ha : (∑ n ∈ Icc 1 M, ‖a n‖ ^ 2 / (n : ℝ)) ≤ Real.log x ^ c)
    (hb : (∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 / (n : ℝ)) ≤ Real.log x ^ c)
    (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hh : ∀ q χ, 0 ≤ h q χ ∧ h q χ ≤ y)
    (hz : ∀ q χ, x / 2 ≤ z q χ ∧ z q χ ≤ x) :
    (∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ∫ t in (-10 : ℝ)..10,
          ‖ppsCriticalPolynomial χ M a t * ppsCriticalPolynomial χ N b t *
            ((((z q χ + h q χ : ℝ) : ℂ) ^ LeanLab.BHP1997.Thm4.half t -
              (z q χ : ℂ) ^ LeanLab.BHP1997.Thm4.half t) / LeanLab.BHP1997.Thm4.half t)‖) ≤
      (160 * Real.pi ^ 3) * Q' * y * Real.log x ^ (-A - c) := by
  let W := y / Real.sqrt x
  let L := Real.log x ^ c
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hv (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (_ht : t ∈ Set.Ioc (-10 : ℝ) 10) :
      ‖((((z q χ + h q χ : ℝ) : ℂ) ^ LeanLab.BHP1997.Thm4.half t -
        (z q χ : ℂ) ^ LeanLab.BHP1997.Thm4.half t) / LeanLab.BHP1997.Thm4.half t)‖ ≤ 2 * W := by
    have hsre : (LeanLab.BHP1997.Thm4.half t).re = 1 / 2 := by
      change (((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re = 1 / 2
      simp [Complex.add_re, Complex.mul_re]
    simpa only [W, mul_div_assoc] using (perron_weight_display16 hx0 (hh q χ).1
      (hh q χ).2 hyx (hz q χ).1 (hz q χ).2 hsre).1
  have htime : 1 / (x / y) ≤ 1 := by
    apply (div_le_one (div_pos hx0 hy)).2
    exact (le_div_iff₀ hy).2 (by simpa using hyx)
  have hsize' : max (M : ℝ) N ≤ x / 1 * (max (1 / (x / y)) 1) ^ 2 *
      Real.log x ^ (-3 * A) := by rw [max_eq_right htime]; simpa using hsize
  have hWmin : min W (Real.sqrt x / 1) = W := by
    rw [div_one, min_eq_left]
    refine (div_le_iff₀ hsx).2 ?_
    rw [← sq, Real.sq_sqrt hx0.le]
    exact hyx
  have hcalc := two_block_display18_budget hAc hB hx hy (by linarith : 0 ≤ Q') (by norm_num : 0 < (1 : ℝ))
    (Nat.cast_nonneg M) (Nat.cast_nonneg N) hMN hlevel hlower hsize'
  change min W (Real.sqrt x / 1) * Real.sqrt (Q' ^ 2 * 1 + M) *
    Real.sqrt (Q' ^ 2 * 1 + N) * L ≤ _ at hcalc
  rw [hWmin, mul_one] at hcalc
  have hroot (K : ℕ) : Real.sqrt (Q' ^ 2 * 10 + K) ≤ Real.sqrt 10 * Real.sqrt (Q' ^ 2 + K) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (10 : ℝ))]
    apply Real.sqrt_le_sqrt
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  refine (pps_weighted_two_polynomial_window (T := 10)
    hQ (by norm_num) le_rfl (by norm_num) le_rfl
    (mul_nonneg (by norm_num) hW) a b ha hb h z hv hL).trans ?_
  calc
    _ ≤ (2 * Real.pi ^ 3) * ((2 * W) * (Real.sqrt 10 * Real.sqrt (Q' ^ 2 + M)) *
        (Real.sqrt 10 * Real.sqrt (Q' ^ 2 + N)) * L) := by
      gcongr
      · exact hroot M
      · exact hroot N
    _ = (40 * Real.pi ^ 3) * (W * Real.sqrt (Q' ^ 2 + M) * Real.sqrt (Q' ^ 2 + N) * L) := by
      calc
        _ = (4 * Real.pi ^ 3) * Real.sqrt 10 ^ 2 *
            (W * Real.sqrt (Q' ^ 2 + M) * Real.sqrt (Q' ^ 2 + N) * L) := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (10 : ℝ))]; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hcalc (show 0 ≤ 40 * Real.pi ^ 3 by positivity) using 1 <;> ring

/-- LEAF: PPS1984 page 532 after display 10. The inner Pólya Vinogradov
bound holds on any integer subinterval, with the logarithmic weight
bounded by Abel summation. Class EASY. -/
theorem polya_vinogradov_log_Ioc {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hχ : χ.IsPrimitive) {a b : ℕ} (hab : a ≤ b) :
    ‖∑ n ∈ Ioc a b, (Real.log n : ℂ) * χ n‖ ≤
      4 * Real.log b * (Real.sqrt q * (1 + Real.log q)) := by
  let P := Real.sqrt q * (1 + Real.log q)
  have hP : 0 ≤ P := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
    dsimp only [P]
    positivity
  have hprefix (Y : ℕ) :
      ‖∑ n ∈ Ioc 0 Y, (Real.log n : ℂ) * χ n‖ ≤ 2 * Real.log Y * P := by
    have he : Ioc 0 Y = Icc 1 Y := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [he]
    exact LeanLab.PNTPort.BV.norm_sum_log_le χ P
      (LeanLab.PNTPort.BV.polya_vinogradov_Icc hq hχ) Y
  have hsum := Finset.sum_Ioc_consecutive (fun n => (Real.log n : ℂ) * χ n)
    (Nat.zero_le a) hab
  have hadd : ∑ n ∈ Ioc a b, (Real.log n : ℂ) * χ n =
      (∑ n ∈ Ioc 0 b, (Real.log n : ℂ) * χ n) -
        ∑ n ∈ Ioc 0 a, (Real.log n : ℂ) * χ n := by
    rw [← hsum, add_sub_cancel_left]
  have hlog : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    (monotone_nat_of_le_succ LeanLab.PNTPort.BV.log_nat_mono) hab
  rw [hadd]
  calc
    _ ≤ ‖∑ n ∈ Ioc 0 b, (Real.log n : ℂ) * χ n‖ +
        ‖∑ n ∈ Ioc 0 a, (Real.log n : ℂ) * χ n‖ := norm_sub_le _ _
    _ ≤ 2 * Real.log b * P + 2 * Real.log a * P := add_le_add (hprefix b) (hprefix a)
    _ ≤ 4 * Real.log b * P := by
      have := mul_le_mul_of_nonneg_right hlog hP
      linarith


/-- LEAF: PPS1984 page 535 Case I. When one factor lies above the
single factor cutoff, it and the remaining product each satisfy the
two block length limit for display 18. Class EASY. -/
theorem pps_case_one_lengths {A x y T M N : ℝ}
    (hx : 1 < x) (hy : 0 < y) (hT : 0 < T) (hN : 0 < N)
    (hprod : M * N ≤ x)
    (hshort : N ≤ y * Real.log x ^ (-3 * A))
    (hlong : T / (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (3 * A) ≤ N) :
    max M N ≤ x / T * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A) := by
  let Y := max (T / (x / y)) 1
  let L := Real.log x
  have hx0 : 0 < x := by linarith
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hYpos : 0 < Y := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hpow : L ^ (-3 * A) * L ^ (3 * A) = 1 := by
    rw [← Real.rpow_add hL, show -3 * A + 3 * A = 0 by ring, Real.rpow_zero]
  have hbase : y ≤ x / T * Y := calc
    y = x / T * (T / (x / y)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hYsq : Y ≤ Y ^ 2 := by nlinarith [mul_nonneg hYpos.le (sub_nonneg.mpr hY1)]
  have hshort' : y * L ^ (-3 * A) ≤ x / T * Y ^ 2 * L ^ (-3 * A) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
    exact hbase.trans (mul_le_mul_of_nonneg_left hYsq (by positivity))
  apply max_le _ (hshort.trans hshort')
  have hc : 0 ≤ x / T * Y ^ 2 * L ^ (-3 * A) := by positivity
  have hprod' : M * N ≤ (x / T * Y ^ 2 * L ^ (-3 * A)) * N := by
    refine hprod.trans ?_
    have he : (x / T * Y ^ 2 * L ^ (-3 * A)) * (T / Y ^ 2 * L ^ (3 * A)) = x := calc
      _ = x * (L ^ (-3 * A) * L ^ (3 * A)) := by field_simp
      _ = _ := by rw [hpow, mul_one]
    exact he.symm.trans_le (mul_le_mul_of_nonneg_left hlong hc)
  exact le_of_mul_le_mul_right hprod' hN

/-- LEAF: PPS1984 page 537 display 24. After applying the approximate
functional equation, the length parameter Q prime times T over N
is bounded by the stated shorter length. Class EASY. -/
theorem pps_reflected_length_display24 {A B x y Q' T N : ℝ}
    (hx : 1 < x) (hy : 0 < y) (hT : 0 < T)
    (hlevel : Q' ≤ y / Real.sqrt x * Real.log x ^ (-B))
    (hlong : x ^ (3 / 10 : ℝ) * (max (T / (x / y)) 1) ^ (1 / 2 : ℝ) *
      Real.log x ^ (-2 * A) ≤ N) :
    Q' * T / N ≤ x ^ (1 / 5 : ℝ) * (max (T / (x / y)) 1) ^ (1 / 2 : ℝ) *
      Real.log x ^ (2 * A - B) := by
  let Y := max (T / (x / y)) 1
  let L := Real.log x
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hY : 0 < Y := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hN : 0 < N := lt_of_lt_of_le (by positivity :
    0 < x ^ (3 / 10 : ℝ) * Y ^ (1 / 2 : ℝ) * L ^ (-2 * A)) hlong
  have hTY : T ≤ x / y * Y := by
    rw [mul_comm]
    exact (div_le_iff₀ (div_pos hx0 hy)).mp (le_max_left _ _)
  have hlog : L ^ (2 * A - B) * L ^ (-2 * A) = L ^ (-B) := by
    rw [← Real.rpow_add hL]
    ring_nf
  have hYpow : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hY, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hxpow : x ^ (1 / 5 : ℝ) * x ^ (3 / 10 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hxs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  apply (div_le_iff₀ hN).2
  calc
    Q' * T ≤ (y / Real.sqrt x * L ^ (-B)) * (x / y * Y) :=
      mul_le_mul hlevel hTY hT.le (by positivity)
    _ = Real.sqrt x * Y * L ^ (-B) := by
      have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
      field_simp
      exact hxs.symm
    _ = (x ^ (1 / 5 : ℝ) * Y ^ (1 / 2 : ℝ) * L ^ (2 * A - B)) *
        (x ^ (3 / 10 : ℝ) * Y ^ (1 / 2 : ℝ) * L ^ (-2 * A)) := by
      conv_lhs => rw [← hxpow, ← hYpow, ← hlog]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlong (by positivity)


/-- LEAF: PPS1984 page 538 Case II/2/b. Starting from an anchor
factor, a bounded sequence of further factors has a first product
above the target. The crossing costs at most one further factor.
Class EASY. -/
theorem pps_group_first_crossing {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) {z L K : ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (haK : ∀ i ∈ s, a i ≤ K)
    (hz : 0 ≤ z) (hLK : L ≤ z * (∏ i ∈ s, a i)) :
    ∃ t ⊆ s, L ≤ z * (∏ i ∈ t, a i) ∧ z * (∏ i ∈ t, a i) ≤ max z (L * K) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, hLK, by simp⟩
  | @insert i s hi ih =>
    by_cases hsmall : L ≤ z * (∏ j ∈ s, a j)
    · obtain ⟨t, hts, ht⟩ := ih
        (fun j hj => ha0 j (mem_insert_of_mem hj)) (fun j hj => haK j (mem_insert_of_mem hj)) hsmall
      exact ⟨t, hts.trans (subset_insert _ _), ht⟩
    · have hp : 0 ≤ z * (∏ j ∈ s, a j) :=
        mul_nonneg hz (prod_nonneg fun j hj => ha0 j (mem_insert_of_mem hj))
      have ha := ha0 i (mem_insert_self _ _)
      have hbound := haK i (mem_insert_self _ _)
      refine ⟨insert i s, Subset.rfl, hLK, ?_⟩
      rw [prod_insert hi, ← mul_left_comm]
      calc
        _ ≤ (z * (∏ j ∈ s, a j)) * K := by
          rw [mul_comm (a i)]
          exact mul_le_mul_of_nonneg_left hbound hp
        _ ≤ L * K := mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) (ha.trans hbound)
        _ ≤ _ := le_max_right _ _

/-- LEAF: PPS1984 page 538 Case II/2/a. Two of the intermediate
factors can be grouped together. Both blocks satisfy the length
bound needed by display 18. Class EASY. -/
theorem pps_case_two_a_lengths {x y U A m n r : ℝ}
    (hx : 0 < x) (hL : 1 ≤ Real.log x) (hA : 0 ≤ A) (hU : 1 ≤ U)
    (hy : x ^ (3 / 5 : ℝ) ≤ y) (hr : 0 ≤ r)
    (hmlo : x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A) ≤ m)
    (hnlo : x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A) ≤ n)
    (hmhi : m ≤ x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A))
    (hnhi : n ≤ x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A))
    (hprod : m * n * r ≤ x) :
    max (m * n) r ≤ y * U * Real.log x ^ (-3 * A) := by
  have hL0 : 0 < Real.log x := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hy0 : 0 ≤ y := (by positivity : 0 ≤ x ^ (3 / 5 : ℝ)).trans hy
  have hm : 0 ≤ m := (by positivity : 0 ≤ x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A)).trans hmlo
  have hn : 0 ≤ n := (by positivity : 0 ≤ x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A)).trans hnlo
  have hlog : Real.log x ^ (-4 * A) ≤ Real.log x ^ (-3 * A) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hxlog : x ^ (3 / 5 : ℝ) * Real.log x ^ (-4 * A) ≤
      y * Real.log x ^ (-3 * A) := by gcongr
  rw [max_le_iff]
  constructor
  · calc
      _ ≤ (x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A)) *
          (x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A)) :=
        mul_le_mul hmhi hnhi hn (by positivity)
      _ = x ^ (3 / 5 : ℝ) * U * Real.log x ^ (-4 * A) := by
        rw [show (-4 * A : ℝ) = -2 * A + -2 * A by ring,
          Real.rpow_add hL0, show (3 / 5 : ℝ) = 3 / 10 + 3 / 10 by norm_num, Real.rpow_add hx]
        nlinarith [Real.sq_sqrt hU0]
      _ ≤ _ := by
        rw [mul_right_comm, mul_right_comm y]
        exact mul_le_mul_of_nonneg_right hxlog hU0
  · have hmn :
        x ^ (2 / 5 : ℝ) * Real.log x ^ (4 * A) ≤ m * n := by
      calc
        _ = (x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A)) *
            (x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A)) := by
          rw [show (4 * A : ℝ) = 2 * A + 2 * A by ring, Real.rpow_add hL0,
            show (2 / 5 : ℝ) = 1 / 5 + 1 / 5 by norm_num, Real.rpow_add hx]
          ring
        _ ≤ _ := mul_le_mul hmlo hnlo (by positivity) hm
    have hr' : r ≤ x ^ (3 / 5 : ℝ) * Real.log x ^ (-4 * A) := by
      calc
        r ≤ x / (x ^ (2 / 5 : ℝ) * Real.log x ^ (4 * A)) := by
          apply (le_div_iff₀ (by positivity)).mpr
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right hmn hr).trans hprod
        _ = _ := by
          rw [div_mul_eq_div_div, show x / x ^ (2 / 5 : ℝ) = x ^ (3 / 5 : ℝ) by
            rw [show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num,
              Real.rpow_sub hx, Real.rpow_one]]
          rw [show (-4 * A : ℝ) = -(4 * A) by ring, Real.rpow_neg hL0.le, div_eq_mul_inv]
    calc
      _ ≤ y * Real.log x ^ (-3 * A) := hr'.trans hxlog
      _ ≤ _ := by
        rw [mul_right_comm y]
        exact le_mul_of_one_le_right (by positivity : 0 ≤ y * Real.log x ^ (-3 * A)) hU

/-- LEAF: PPS1984 page 538 Case II/2/b. Keep the possible long
factor in the first block and add small factors until the first
block crosses the target. Both blocks fit the cutoff. Class EASY. -/
theorem pps_case_two_b_lengths {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) {x y U A z : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hA : 0 ≤ A) (hU : 1 ≤ U)
    (hy : x ^ (3 / 5 : ℝ) * Real.log x ^ (4 * A) ≤ y)
    (hz : 0 < z)
    (hzhi : z ≤ x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A))
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A))
    (hlo : x ^ (2 / 5 : ℝ) * Real.log x ^ (-A) ≤ z * (∏ i ∈ s, a i))
    (hhi : z * (∏ i ∈ s, a i) ≤ x) :
    ∃ t ⊆ s, max (z * (∏ i ∈ t, a i)) (∏ i ∈ s \ t, a i) ≤
      y * U * Real.log x ^ (-3 * A) := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hD : 0 ≤ Real.log x ^ (-3 * A) := by positivity
  have hR : 0 ≤ x ^ (3 / 5 : ℝ) * Real.log x ^ A := by positivity
  have hby : x ^ (3 / 5 : ℝ) * Real.log x ^ A ≤ y * Real.log x ^ (-3 * A) := by
    calc
      _ = (x ^ (3 / 5 : ℝ) * Real.log x ^ (4 * A)) * Real.log x ^ (-3 * A) := by
        rw [mul_assoc, ← Real.rpow_add hL0, show (4 * A + -3 * A : ℝ) = A by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hy hD
  have hbyU : x ^ (3 / 5 : ℝ) * Real.log x ^ A ≤ y * U * Real.log x ^ (-3 * A) := by
    rw [mul_right_comm y U]
    exact hby.trans (le_mul_of_one_le_right (hR.trans hby) hU)
  have hlead : z ≤ y * U * Real.log x ^ (-3 * A) := by
    have hsq : Real.sqrt U ≤ U := Real.sqrt_le_self_iff.mpr (Or.inr hU)
    have hx' : x ^ (3 / 10 : ℝ) ≤ x ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hlog : Real.log x ^ (-2 * A) ≤ Real.log x ^ A :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    calc
      _ ≤ _ := hzhi
      _ ≤ x ^ (3 / 5 : ℝ) * U * Real.log x ^ A := by gcongr
      _ = (x ^ (3 / 5 : ℝ) * Real.log x ^ A) * U := by ring
      _ ≤ _ := by rw [mul_right_comm y U]; exact mul_le_mul_of_nonneg_right hby hU0
  obtain ⟨t, hts, htl, htu⟩ := pps_group_first_crossing s a
    (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2) hz.le hlo
  have hcut :
      (x ^ (2 / 5 : ℝ) * Real.log x ^ (-A)) * (x ^ (1 / 5 : ℝ) * Real.log x ^ (2 * A)) =
        x ^ (3 / 5 : ℝ) * Real.log x ^ A := by
    calc
      _ = (x ^ (2 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) *
          (Real.log x ^ (-A) * Real.log x ^ (2 * A)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hL0, show -A + 2 * A = A by ring]
        norm_num
  have hright : (∏ i ∈ s \ t, a i) ≤ x ^ (3 / 5 : ℝ) * Real.log x ^ A := by
    let P := ∏ i ∈ s \ t, a i
    have hP : 0 ≤ P := prod_nonneg (fun i hi => (ha i (mem_sdiff.mp hi).1).1)
    have hprod : (z * (∏ i ∈ t, a i)) * P ≤ x := by
      rw [mul_assoc, mul_comm _ P]
      dsimp [P]
      rwa [prod_sdiff hts]
    have hmin : 0 < x ^ (2 / 5 : ℝ) * Real.log x ^ (-A) := by positivity
    calc
      P ≤ x / (x ^ (2 / 5 : ℝ) * Real.log x ^ (-A)) := by
        rw [le_div_iff₀ hmin, mul_comm]
        exact (mul_le_mul_of_nonneg_right htl hP).trans hprod
      _ = _ := by
        rw [div_mul_eq_div_div, show x / x ^ (2 / 5 : ℝ) = x ^ (3 / 5 : ℝ) by
          rw [show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num, Real.rpow_sub hx0, Real.rpow_one],
          Real.rpow_neg hL0.le, div_inv_eq_mul]
  refine ⟨t, hts, max_le ?_ (hright.trans hbyU)⟩
  exact htu.trans (max_le hlead (hcut.trans_le hbyU))

/-- LEAF: PPS1984 page 537 Case II/1/a. Reflect one of two
long factors. Its new length times the second length and the
product of all remaining lengths satisfy the block cutoff.
Class EASY. -/
theorem pps_case_reflected_two_lengths {x y U A B m n r m' : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hU : 1 ≤ U) (hB : 5 * A ≤ B)
    (hy : x ^ (3 / 5 : ℝ) ≤ y)
    (hpower : x ^ (2 / 5 : ℝ) * Real.log x ^ (7 * A) ≤ y)
    (hm : x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A) ≤ m)
    (hn : x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A) ≤ n)
    (hnhi : n ≤ x / y) (hr : 0 ≤ r)
    (hm' : m' ≤ x ^ (1 / 5 : ℝ) * Real.sqrt U * Real.log x ^ (2 * A - B))
    (hprod : m * n * r ≤ x) :
    max (m' * n) r ≤ y * U * Real.log x ^ (-3 * A) := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < y := (by positivity : 0 < x ^ (3 / 5 : ℝ)).trans_le hy
  have hU0 : 0 ≤ U := by linarith
  have hn0 : 0 ≤ n := (by positivity : 0 ≤ x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A)).trans hn
  have hD : 0 ≤ Real.log x ^ (-3 * A) := by positivity
  have hU' : Real.sqrt U ≤ U := Real.sqrt_le_self_iff.mpr (Or.inr hU)
  have hpow : Real.log x ^ (2 * A - B) ≤ Real.log x ^ (-3 * A) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hmhi : m' ≤ x ^ (1 / 5 : ℝ) * U * Real.log x ^ (-3 * A) :=
    hm'.trans (by gcongr)
  have hy2 : x ^ (6 / 5 : ℝ) ≤ y ^ 2 := by
    rw [show (6 / 5 : ℝ) = 3 / 5 + 3 / 5 by norm_num, Real.rpow_add hx0, ← pow_two]
    exact pow_le_pow_left₀ (by positivity) hy 2
  rw [max_le_iff]
  constructor
  · calc
      _ ≤ (x ^ (1 / 5 : ℝ) * U * Real.log x ^ (-3 * A)) * (x / y) :=
        mul_le_mul hmhi hnhi hn0 (by positivity)
      _ = (x ^ (6 / 5 : ℝ) / y) * U * Real.log x ^ (-3 * A) := by
        rw [show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
        ring
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hy0).mpr (by simpa [pow_two] using hy2)
  · have hlow : x ^ (3 / 5 : ℝ) * Real.log x ^ (-4 * A) ≤ m * n := by
      have hq : 1 ≤ Real.sqrt U := by simpa using Real.sqrt_le_sqrt hU
      have hbase : x ^ (3 / 10 : ℝ) * Real.log x ^ (-2 * A) ≤
          x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A) := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (by positivity) hq
      calc
        _ = (x ^ (3 / 10 : ℝ) * Real.log x ^ (-2 * A)) ^ 2 := by
          rw [show (3 / 5 : ℝ) = 3 / 10 + 3 / 10 by norm_num, Real.rpow_add hx0,
            show (-4 * A : ℝ) = -2 * A + -2 * A by ring, Real.rpow_add hL0]
          ring
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_mul (hbase.trans hm) (hbase.trans hn) (by positivity)
            ((by positivity : 0 ≤ x ^ (3 / 10 : ℝ) * Real.log x ^ (-2 * A)).trans (hbase.trans hm))
    have hw : r ≤ x ^ (2 / 5 : ℝ) * Real.log x ^ (4 * A) := by
      calc
        _ ≤ x / (x ^ (3 / 5 : ℝ) * Real.log x ^ (-4 * A)) := by
          apply (le_div_iff₀ (by positivity)).mpr
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right hlow hr).trans hprod
        _ = _ := by
          rw [div_mul_eq_div_div, show x / x ^ (3 / 5 : ℝ) = x ^ (2 / 5 : ℝ) by
            rw [show (2 / 5 : ℝ) = 1 - 3 / 5 by norm_num, Real.rpow_sub hx0, Real.rpow_one],
            show (-4 * A : ℝ) = -(4 * A) by ring, Real.rpow_neg hL0.le, div_inv_eq_mul]
    calc
      _ ≤ (x ^ (2 / 5 : ℝ) * Real.log x ^ (7 * A)) * Real.log x ^ (-3 * A) := by
        rw [mul_assoc, ← Real.rpow_add hL0, show (7 * A + -3 * A : ℝ) = 4 * A by ring]
        exact hw
      _ ≤ y * Real.log x ^ (-3 * A) := mul_le_mul_of_nonneg_right hpower hD
      _ ≤ _ := by rw [mul_right_comm y]; exact le_mul_of_one_le_right (by positivity) hU

/-- PPS1984 pages 537 and 538 Case II/1/b. The single reflected
factor lies below the intermediate cutoff used in Case II/2. -/
theorem pps_single_reflected_below_cutoff {x U A B m' : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hU : 0 ≤ U) (hB : 4 * A ≤ B)
    (hm' : m' ≤ x ^ (1 / 5 : ℝ) * Real.sqrt U * Real.log x ^ (2 * A - B)) :
    m' ≤ x ^ (3 / 10 : ℝ) * Real.sqrt U * Real.log x ^ (-2 * A) := by
  have hxx : x ^ (1 / 5 : ℝ) ≤ x ^ (3 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hlog : Real.log x ^ (2 * A - B) ≤ Real.log x ^ (-2 * A) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  exact hm'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hxx (Real.sqrt_nonneg _))
    hlog (by positivity) (by positivity))

/-- LEAF: Halupczok page 338 Theorem 2.1 and PPS1984 page 531 displays 4 to 6.
The proved conductor reduction, the small and large conductor bounds,
and removal of higher prime powers give the uniform prime estimate.
Class EASY. -/
theorem theorem3_of_conductor_bounds
    (hHI : type_of% huxley_iwaniec_small_conductor)
    (hPD : type_of% primitive_dyadic) : Theorem3 :=
  theorem3_of_uniform (V2Conditional1208.pps_uniform_v2 hHI hPD)

/-- PPS1984 page 532 display 7.
The jth Dirichlet convolution in the Heath Brown expansion with k equal to four. -/
noncomputable def ppsHBConvolution (X : ℝ) (j : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
    LeanLab.Zhan1991.muTrunc X ^ j

/-- LEAF: PPS1984 page 532 display 7, with the support cutoff X to the fourth
power equal to twice x. Apply the proved Heath Brown identity coefficientwise
and sum against the character in the window. Class EASY. -/
theorem charE_eq_heath_brown_four {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {x z h : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) (hh : 0 ≤ h) (hzh : z + h ≤ 2 * x) :
    charE z h χ = ∑ j ∈ Icc 1 4,
      ((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ)) *
        ∑ n ∈ Ioc ⌊z⌋₊ ⌊z + h⌋₊,
          (ppsHBConvolution ((2 * x) ^ (1 / 4 : ℝ)) j n : ℂ) * χ n := by
  let X := (2 * x) ^ (1 / 4 : ℝ)
  have hx2 : 1 ≤ 2 * x := by linarith
  have hX : 1 ≤ X := Real.one_le_rpow hx2 (by norm_num)
  have hX4 : X ^ (4 : ℕ) = 2 * x := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [charE, if_neg hχ, sub_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by
    have := (mem_Ioc.mp hn).1
    omega
  have hnX : (n : ℝ) ≤ X ^ (4 : ℕ) := by
    rw [hX4]
    exact (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans
      ((Nat.floor_le (by linarith : 0 ≤ z + h)).trans hzh)
  rw [LeanLab.Zhan1991.heathBrown_identity 4 X hX n hn1 hnX]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  unfold ppsHBConvolution
  ring


/-- LEAF: PPS1984 page 532 displays 7 to 9. The eight coefficient positions
give a common dyadic expansion with total absolute weight of order log to
the eighth power. The conductor and character only enter the terms. Class MEDIUM. -/
theorem pps_heath_brown_expansion :
    ∃ K X₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ (J : Finset (Fin 8 → ℝ)) (d : (Fin 8 → ℝ) → ℝ),
        (∀ N ∈ J, (∀ i, 0 < N i) ∧
          x / 512 ≤ (∏ i, N i) ∧ (∏ i, N i) ≤ 2 * x ∧
          (∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ))) ∧
        (∑ N ∈ J, |d N|) ≤ K * Real.log x ^ (8 : ℝ) ∧
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (z h : ℝ),
          1 < q → χ.IsPrimitive → x / 2 < z → 0 ≤ h → z + h ≤ 2 * x →
          charE z h χ = ∑ N ∈ J, (d N : ℂ) * ppsBlock x N z h χ := by
  refine ⟨24 * 6 ^ (8 : ℕ), 3, by positivity, ?_⟩
  intro x hx
  let I := Icc (1 : ℕ) 4
  let boxes := ppsBoxGrid x
  let J := I.biUnion boxes
  let b (j : ℕ) := (-1 : ℝ) ^ (j - 1) * (Nat.choose 4 j : ℝ)
  let d (N : Fin 8 → ℝ) := ∑ j ∈ I, if N ∈ boxes j then b j else 0
  have hsub (j : ℕ) (hj : j ∈ I) : J.filter (fun N => N ∈ boxes j) = boxes j := by
    ext N
    exact mem_filter.trans (and_iff_right_of_imp fun h => mem_biUnion.mpr ⟨j, hj, h⟩)
  refine ⟨J, d, ?_, ?_, ?_⟩
  · intro N hN
    obtain ⟨j, _, hjN⟩ := mem_biUnion.mp hN
    exact pps_box_grid_bounds hjN
  · have hb (j : ℕ) (hj : j ∈ I) : |b j| ≤ 6 := by
      obtain ⟨hj1, hj4⟩ := mem_Icc.mp hj
      interval_cases j <;> norm_num [b, Nat.choose]
    have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hL8 : Real.log x ^ (8 : ℝ) = Real.log x ^ (8 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 8
    rw [hL8]
    calc
      _ ≤ ∑ N ∈ J, ∑ j ∈ I, if N ∈ boxes j then |b j| else 0 := by
        apply sum_le_sum
        intro N _
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
        intro j _
        split_ifs <;> simp
      _ = ∑ j ∈ I, ∑ N ∈ J, if N ∈ boxes j then |b j| else 0 := sum_comm
      _ = ∑ j ∈ I, ((boxes j).card : ℝ) * |b j| := by
        apply sum_congr rfl
        intro j hj
        rw [← sum_filter, hsub j hj, sum_const, nsmul_eq_mul]
      _ ≤ ∑ _j ∈ I, (6 * Real.log x) ^ (8 : ℕ) * 6 := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul (pps_box_grid_card_le hx j) (hb j hj) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        norm_num [I, Nat.card_Icc]
        ring
  · intro q χ z h hq hχ hz hh hzh
    have : NeZero q := ⟨by omega⟩
    have hχ1 : χ ≠ 1 := by
      intro h
      rw [h, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
      omega
    have hx1 : 1 ≤ x := by linarith
    have hz0 : 0 ≤ z := by linarith
    let M := LeanLab.Zhan1991.muTrunc ((2 * x) ^ (1 / 4 : ℝ))
    have hM (n : ℕ) : M n = if (n : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) then (μ n : ℝ) else 0 := rfl
    have hconv (j : ℕ) (hj : j ∈ I) :
        (∑ n ∈ Ioc ⌊z⌋₊ ⌊z + h⌋₊,
          (ppsHBConvolution ((2 * x) ^ (1 / 4 : ℝ)) j n : ℂ) * χ n) =
          ∑ N ∈ boxes j, ppsBlock x N z h χ :=
      (pps_convolution_window_eq_tuple M hx1 hz0 hh hzh hM hj χ).trans
        (pps_box_sum_eq_tuple hx1 hz hzh j χ).symm
    calc
      _ = ∑ j ∈ I, (b j : ℂ) * ∑ N ∈ boxes j, ppsBlock x N z h χ := by
        rw [charE_eq_heath_brown_four χ hχ1 hx1 hz0 hh hzh]
        refine sum_congr rfl (fun j hj => ?_)
        rw [hconv j hj]
        simp [b]
      _ = ∑ j ∈ I, ∑ N ∈ J, if N ∈ boxes j then (b j : ℂ) * ppsBlock x N z h χ else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [mul_sum, ← sum_filter, hsub j hj]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro N _
        simp only [d, Complex.ofReal_sum, sum_mul]
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp

/-- LEAF: PPS1984 page 531 display 6. The proved Heath Brown expansion
and the named estimate in page 532 display 10 give the sealed conclusion.
Class MEDIUM. -/
theorem primitive_dyadic_of_eq10
    (hEq10 : ∀ D ε : ℝ, 0 < D → 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x y Q' : ℝ, X₀ ≤ x →
        x ^ (3 / 5 + ε) ≤ y → y ≤ x → x ^ (1 / 100 : ℝ) ≤ Q' →
        Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
        ∀ (N : Fin 8 → ℝ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
          (∀ i, 0 < N i) → x / 512 ≤ (∏ i, N i) → (∏ i, N i) ≤ 2 * x →
          (∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ)) →
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          primBlockSum x Q' N h z ≤ C * y * Q' * Real.log x ^ (-D)) :
    type_of% primitive_dyadic :=
  primitive_dyadic_of_blocks pps_heath_brown_expansion hEq10


/-- LEAF: PPS1984 page 533, the truncated Perron step before display 13.
For endpoints away from the positive integers the finite coefficient sum is
the vertical integral up to the two explicit Perron remainders.
The named input is the single term bound from Davenport Chapter 17 pages 105 and 106.
Class MEDIUM. -/
theorem pps_finite_perron_window_of_kernel
    (hKernel : ∀ y c T : ℝ, 0 < y → y ≠ 1 → 0 < c → 0 < T →
      ‖LeanLab.DERZ1997.Decomp1529b.perronI y c T - (if 1 < y then 1 else 0)‖ ≤
        y ^ c / (Real.pi * T * |Real.log y|))
    (S : Finset ℕ) (a : ℕ → ℂ) {z u c T : ℝ}
    (hz : 0 < z) (hzu : z ≤ u) (hc : 0 < c) (hT : 0 < T)
    (hn : ∀ n ∈ S, 0 < n)
    (hzN : ∀ n ∈ S, z ≠ (n : ℝ)) (huN : ∀ n ∈ S, u ≠ (n : ℝ)) :
    ‖(∑ n ∈ S.filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ u), a n) -
      (1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T,
        (∑ n ∈ S, a n / (n : ℂ) ^ ((c : ℂ) + t * Complex.I)) *
          (((u : ℂ) ^ ((c : ℂ) + t * Complex.I) -
            (z : ℂ) ^ ((c : ℂ) + t * Complex.I)) / ((c : ℂ) + t * Complex.I))‖ ≤
      ∑ n ∈ S, ‖a n‖ *
        ((u / n) ^ c / (Real.pi * T * |Real.log (u / n)|) +
          (z / n) ^ c / (Real.pi * T * |Real.log (z / n)|)) := by
  let s (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
  let K := LeanLab.DERZ1997.Decomp1529b.perronI
  let v (b : ℝ) (n : ℕ) (t : ℝ) : ℂ := ((b / n : ℝ) : ℂ) ^ s t / s t
  have hu : 0 < u := hz.trans_le hzu
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hsn (t : ℝ) : s t ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [s, Complex.add_re, Complex.mul_re, hc.ne'] at hr
  have hv (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : 0 < n) :
      Continuous (v b n) := by
    have hr : ((b / n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hb (by positivity)).ne'
    exact (hs.const_cpow (Or.inl hr)).div hs hsn
  have hcomp (n : ℕ) (t : ℝ) :
      a n / (n : ℂ) ^ s t * (((u : ℂ) ^ s t - (z : ℂ) ^ s t) / s t) =
        a n * (v u n t - v z n t) := by
    simp only [v, Complex.ofReal_div, Complex.ofReal_natCast]
    have hpow (b : ℝ) (hb : 0 ≤ b) :
        ((b : ℂ) / (n : ℂ)) ^ s t = (b : ℂ) ^ s t / (n : ℂ) ^ s t := by
      simpa only [Complex.ofReal_natCast] using
        Complex.div_cpow_ofReal_nonneg hb (Nat.cast_nonneg n) (s t)
    rw [hpow u hu.le, hpow z hz.le]
    ring
  have hint :
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        (∑ n ∈ S, a n / (n : ℂ) ^ s t) * (((u : ℂ) ^ s t - (z : ℂ) ^ s t) / s t)) =
      ∑ n ∈ S, a n * (K (u / n) c T - K (z / n) c T) := by
    simp_rw [sum_mul, hcomp]
    rw [intervalIntegral.integral_finsetSum (f := fun n t => a n * (v u n t - v z n t))
      (fun n hn₀ => (continuous_const.mul
        ((hv u hu n (hn n hn₀)).sub (hv z hz n (hn n hn₀)))).intervalIntegrable _ _), mul_sum]
    apply sum_congr rfl
    intro n hn₀
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((hv u hu n (hn n hn₀)).intervalIntegrable _ _) ((hv z hz n (hn n hn₀)).intervalIntegrable _ _)]
    dsimp [K, LeanLab.DERZ1997.Decomp1529b.perronI, v, s]
    ring
  change ‖_ - (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
    (∑ n ∈ S, a n / (n : ℂ) ^ s t) * (((u : ℂ) ^ s t - (z : ℂ) ^ s t) / s t))‖ ≤ _
  rw [hint, sum_filter, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn₀ => ?_)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn n hn₀
  have hstep :
      (if z < (n : ℝ) ∧ (n : ℝ) ≤ u then a n else 0) =
        a n * ((if 1 < u / n then (1 : ℂ) else 0) - (if 1 < z / n then (1 : ℂ) else 0)) := by
    have hleft : 1 < z / n ↔ (n : ℝ) < z := by rw [lt_div_iff₀ hnR, one_mul]
    have hright : 1 < u / n ↔ (n : ℝ) < u := by rw [lt_div_iff₀ hnR, one_mul]
    simp only [hleft, hright]
    rcases lt_or_gt_of_ne (hzN n hn₀) with hzlt | hzgt <;>
      rcases lt_or_gt_of_ne (huN n hn₀) with hult | hugt
    · simp [hzlt, hult.not_ge, hult.not_gt, hzlt.not_gt]
    · simp [hzlt, hugt, hugt.le, hzlt.not_gt]
    · exact (lt_irrefl _ ((hzgt.trans_le hzu).trans hult)).elim
    · simp [hzgt, hugt, hzgt.not_gt]
  have hz1 : z / n ≠ 1 := by
    intro he
    exact hzN n hn₀ (by (field_simp at he); simpa using he)
  have hu1 : u / n ≠ 1 := by
    intro he
    exact huN n hn₀ (by (field_simp at he); simpa using he)
  have h1 := hKernel (u / n) c T (div_pos hu hnR) hu1 hc hT
  have h2 := hKernel (z / n) c T (div_pos hz hnR) hz1 hc hT
  rw [hstep, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show ((if 1 < u / (n : ℝ) then (1 : ℂ) else 0) - (if 1 < z / (n : ℝ) then (1 : ℂ) else 0)) -
      (K (u / n) c T - K (z / n) c T) =
      (K (z / n) c T - (if 1 < z / (n : ℝ) then (1 : ℂ) else 0)) -
        (K (u / n) c T - (if 1 < u / (n : ℝ) then (1 : ℂ) else 0)) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

/-- LEAF: Halupczok page 338 Theorem 2.1 and PPS1984 page 531.
The printed Huxley Iwaniec dyadic bound and PPS display 10 give
the progression estimate through the two conductor reductions.
Class MEDIUM. -/
theorem theorem3_of_eq29_eq10
    (hEq29 : ∀ D : ℝ, 0 < D → ∃ K X₀ : ℝ, 0 ≤ K ∧ ∀ X F : ℝ,
      X₀ ≤ X → 1 ≤ F → F ≤ X ^ (1 / 100 : ℝ) →
      ∀ H Z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
      (∀ q χ, 0 ≤ H q χ ∧ H q χ ≤ X ^ (3 / 5 : ℝ)) →
      (∀ q χ, X / 2 ≤ Z q χ ∧ Z q χ ≤ X) →
      hiDyadicSum F H Z ≤ K * F * X ^ (3 / 5 : ℝ) * Real.log X ^ (-D - 3))
    (hEq10 : ∀ D ε : ℝ, 0 < D → 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x y Q' : ℝ, X₀ ≤ x →
        x ^ (3 / 5 + ε) ≤ y → y ≤ x → x ^ (1 / 100 : ℝ) ≤ Q' →
        Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
        ∀ (N : Fin 8 → ℝ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
          (∀ i, 0 < N i) → x / 512 ≤ (∏ i, N i) → (∏ i, N i) ≤ 2 * x →
          (∀ i : Fin 8, 4 ≤ i.val → N i ≤ (2 * x) ^ (1 / 4 : ℝ)) →
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          primBlockSum x Q' N h z ≤ C * y * Q' * Real.log x ^ (-D)) : Theorem3 :=
  theorem3_of_conductor_bounds (huxley_iwaniec_small_conductor_of_eq29 hEq29)
    (primitive_dyadic_of_eq10 hEq10)

end LeanLab.Halupczok2012.Resplit398c

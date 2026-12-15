/-
P0045 page 5 and Pintz 2018 pages 30 and 31, display 9.12.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LeanLab.LPZ2007

/-- A count bounded by `exp (4 * h)` does not by itself force a decaying
bound for the weight of a layer whose individual weights are `exp (-h)`. -/
theorem eq25_jutila_count_weight_barrier839 (A c : ℝ) (hc : 0 < c) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ k : ℕ,
      (∀ h : ℝ, (if H ≤ h then (k : ℝ) else 0) ≤ Real.exp (4 * h)) ∧
      A * Real.exp (-c * H) < (k : ℝ) * Real.exp (-H) := by
  let H := max 1 (max A 0 + 1)
  have hH : 1 ≤ H := le_max_left _ _
  have hH_A : max A 0 + 1 ≤ H := le_max_right _ _
  have hH0 : 0 ≤ H := by linarith
  let k := ⌈Real.exp (2 * H)⌉₊
  have hk_lower : Real.exp (2 * H) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_upper : (k : ℝ) ≤ Real.exp (2 * H) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hexp : 2 ≤ Real.exp (2 * H) := by linarith [Real.add_one_le_exp (2 * H)]
  refine ⟨H, hH, k, ?_, ?_⟩
  · intro h
    split_ifs with hh
    · calc
        _ ≤ Real.exp (2 * H) + 1 := hk_upper
        _ ≤ Real.exp (2 * H) ^ 2 := by nlinarith only [hexp, sq_nonneg (Real.exp (2 * H) - 2)]
        _ = Real.exp (4 * H) := by rw [pow_two, ← Real.exp_add]; congr 1; linarith
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · exact (Real.exp_pos _).le
  · have hA : A * Real.exp (-c * H) ≤ max A 0 := by
      calc
        _ ≤ max A 0 * Real.exp (-c * H) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ _ := mul_le_of_le_one_right (le_max_right A 0)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hH0))
    calc
      _ ≤ max A 0 := hA
      _ < H + 1 := by linarith
      _ ≤ Real.exp H := Real.add_one_le_exp H
      _ = Real.exp (2 * H) * Real.exp (-H) := by rw [← Real.exp_add]; congr 1; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hk_lower (Real.exp_pos _).le


open Finset Set MeasureTheory

/-- Integrating a weighted count whose exponential growth rate is below one
bounds the exponentially weighted tail. The losses are in log-scale units. -/
theorem eq25_weighted_zero_tail839 {ι : Type*} (S : Finset ι) (d w : ι → ℝ)
    {H A c : ℝ} (hc : 0 < c) (hd : ∀ i ∈ S, H ≤ d i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hcount : ∀ t : ℝ, H ≤ t →
      (∑ i ∈ S, if d i ≤ t then w i else 0) ≤ A * Real.exp ((1 - c) * t)) :
    (∑ i ∈ S, w i * Real.exp (-d i)) ≤ A * (Real.exp (-c * H) / c) := by
  let F (i : ι) : ℝ → ℝ := (Ioi (d i)).indicator (fun t => w i * Real.exp (-t))
  have hF (i : ι) : IntegrableOn (F i) (Ioi H) :=
    ((integrableOn_exp_neg_Ioi H).const_mul (w i)).indicator measurableSet_Ioi
  have hrepr (i : ι) (hi : i ∈ S) :
      (∫ t in Ioi H, F i t) = w i * Real.exp (-d i) := by
    unfold F
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (hd i hi)), integral_const_mul, integral_exp_neg_Ioi]
  calc
    _ = ∑ i ∈ S, ∫ t in Ioi H, F i t := sum_congr rfl fun i hi => (hrepr i hi).symm
    _ = ∫ t in Ioi H, ∑ i ∈ S, F i t := (integral_finsetSum _ fun i _ => hF i).symm
    _ ≤ ∫ t in Ioi H, A * Real.exp (-c * t) := by
      apply setIntegral_mono_on (integrable_finsetSum _ fun i _ => hF i)
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) H).const_mul A) measurableSet_Ioi
      intro t ht
      have htH : H ≤ t := (mem_Ioi.mp ht).le
      calc
        _ ≤ ∑ i ∈ S, (if d i ≤ t then w i else 0) * Real.exp (-t) := by
          apply sum_le_sum
          intro i hi
          by_cases hti : d i < t
          · simp [F, hti, hti.le]
          · rw [show F i t = 0 by simp [F, hti]]
            apply mul_nonneg _ (Real.exp_pos _).le
            split_ifs
            · exact hw i hi
            · exact le_rfl
        _ = (∑ i ∈ S, if d i ≤ t then w i else 0) * Real.exp (-t) := by rw [sum_mul]
        _ ≤ (A * Real.exp ((1 - c) * t)) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (hcount t htH) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]; simp


/-- At the upper major arc exponent 0.41 the near-line conductor and
height exponents leave a positive margin in the weighted density bound. -/
theorem eq25_near_line_density_margin839 {X P R M h ε : ℝ}
    (hX : 1 ≤ X) (hR : 1 ≤ R) (hRP : R ≤ P) (hP : P ≤ X ^ (41 / 100 : ℝ))
    (hM : 1 ≤ M) (hh : 0 ≤ h) (hh' : h ≤ 1 / 1000)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1000) :
    let a := (3 + ε) * (3 - 4 * h) / (4 * (1 - 4 * h) * (1 - 2 * h))
    let b := (3 + ε) / (2 * (1 - 4 * h))
    M ^ (h * b - 1) * (R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε)) ^ h ≤
      X ^ (-(1 / 20 : ℝ) * h) := by
  intro a b
  have hX0 := zero_lt_one.trans_le hX
  have hR0 := zero_lt_one.trans_le hR
  have hP0 := hR0.trans_le hRP
  have h4 : (996 / 1000 : ℝ) ≤ 1 - 4 * h := by linarith
  have h2 : (998 / 1000 : ℝ) ≤ 1 - 2 * h := by linarith
  have h4pos : 0 < 1 - 4 * h := by linarith
  have h2pos : 0 < 1 - 2 * h := by linarith
  have hb : 0 ≤ b := div_nonneg (by positivity) (by positivity)
  have hba : b ≤ a := by
    dsimp [a, b]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (3 + ε) * (2 * (1 - 4 * h)) := by positivity
    nlinarith only [h]
  have ha : a ≤ 23 / 10 := by
    dsimp [a]
    have hnum : (3 + ε) * (3 - 4 * h) ≤ (3001 / 1000 : ℝ) * 3 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hden : 4 * (996 / 1000 : ℝ) * (998 / 1000) ≤ 4 * (1 - 4 * h) * (1 - 2 * h) := by
      gcongr
    apply (div_le_iff₀ (by positivity)).mpr
    exact hnum.trans ((by norm_num : (3001 / 1000 : ℝ) * 3 ≤
      23 / 10 * (4 * (996 / 1000) * (998 / 1000))).trans
        (mul_le_mul_of_nonneg_left hden (by norm_num)))
  have hbweight : h * b ≤ 1 :=
    (mul_le_mul hh' (hba.trans ha) hb (by norm_num)).trans (by norm_num)
  have hMpow := Real.rpow_le_one_of_one_le_of_nonpos hM (sub_nonpos.mpr hbweight)
  have hpow : R ^ a * (P / R) ^ b ≤ P ^ a := by
    rw [Real.div_rpow hP0.le hR0.le]
    have hdec : R ^ a = R ^ (a - b) * R ^ b := by
      rw [← Real.rpow_add hR0, sub_add_cancel]
    rw [hdec]
    calc
      _ = R ^ (a - b) * P ^ b := by
        rw [mul_assoc, ← mul_div_assoc (R ^ b), mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hR0 _).ne']
      _ ≤ P ^ (a - b) * P ^ b :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR0.le hRP (sub_nonneg.mpr hba))
          (by positivity)
      _ = _ := by rw [← Real.rpow_add hP0, sub_add_cancel]
  have hbound : R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε) ≤ X ^ (-(1 / 20 : ℝ)) := by
    calc
      _ ≤ P ^ a * X ^ (-1 + 3 * ε) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ (X ^ (41 / 100 : ℝ)) ^ a * X ^ (-1 + 3 * ε) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hP0.le hP (hb.trans hba))
          (by positivity)
      _ = X ^ ((41 / 100 : ℝ) * a + (-1 + 3 * ε)) := by
        rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hbase : 0 ≤ R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε) := by positivity
  calc
    _ ≤ (R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε)) ^ h :=
      mul_le_of_le_one_left (Real.rpow_nonneg hbase _) hMpow
    _ ≤ (X ^ (-(1 / 20 : ℝ))) ^ h := Real.rpow_le_rpow hbase hbound hh
    _ = _ := (Real.rpow_mul hX0.le _ _).symm

end LeanLab.LPZ2007

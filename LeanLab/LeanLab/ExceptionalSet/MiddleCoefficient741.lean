/-
Pintz and Althöfer page 8, displays 4.14 through 4.16. Middle frequency reconstruction.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.MiddleWeights741
import LeanLab.ExceptionalSet.RamanujanResidual741
import LeanLab.ExceptionalSet.ArcDecay741

namespace LeanLab.ExceptionalSet.MiddleCoefficient741

open Finset Real AddCircle BG2026.Decomp522a PintzAlthofer2026Model PintzAlthofer2026Beta LeanLab.Routes.R5060

set_option maxHeartbeats 650000 in
/-- A square root size bound for the cut integral and inverse frequency decay meet at X to the
three halves. The second term is the damped singular series tail. -/
theorem middle_coefficient (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 4 ≤ X → 1 ≤ n → n ≤ X ^ 2 →
      let R := (X : ℝ) ^ (1 / 4 : ℝ)
      ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) (n : ℤ) -
        ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ)‖ ≤
        C * (X : ℝ) ^ η * (min (R ^ 2) (R ^ 8 / n) + R ^ 7 / n) := by
  classical
  obtain ⟨A, hA, hw⟩ := MiddleWeights741.weights η hη
  let J := 60 + 4 * π ^ 2
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J * A, mul_pos hJ hA, ?_⟩
  intro X n hX hn hnX
  let P := Nat.sqrt X
  let R := (X : ℝ) ^ (1 / 4 : ℝ)
  let Z := A * (X : ℝ) ^ η
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hp, hpX, h2p, hfour⟩ := sqrt_cutoff_bounds X hX
  have hp1 : 1 ≤ P := by dsimp [P]; omega
  have hpR : (0 : ℝ) < P := by exact_mod_cast hp1
  have h2P : 2 * (P : ℝ) ≤ X := by exact_mod_cast h2p
  have hR4 : R ^ 4 = X := by
    dsimp [R]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hR8 : R ^ 8 = (X : ℝ) ^ 2 := by rw [← hR4]; ring
  have hRP : R ^ 2 ≤ 2 * P := by nlinarith [sq_nonneg (R ^ 2 - 2 * P), hfour]
  have hRP' : R ≤ 2 * Real.sqrt P := by
    nlinarith [Real.sq_sqrt hpR.le, Real.sqrt_nonneg (P : ℝ), sq_nonneg (R - 2 * Real.sqrt P)]
  have hquot : (X : ℝ) / P ≤ 2 * R ^ 2 := (div_le_iff₀ hpR).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hRP (sq_nonneg R)])
  have hq' : (X : ℝ) / (2 * π ^ 2 * P) ≤ 2 * R ^ 2 := by
    apply le_trans _ hquot
    apply div_le_div_of_nonneg_left hx.le hpR
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2 * π ^ 2 by nlinarith [pi_gt_three]) hpR.le]
  let S := ∑ q ∈ Icc 1 P, (q : ℝ) * |bS n q|
  have hS : 0 ≤ S := sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hall := hw X n P (by omega) hn hnX hp1 hpX
  have ht : (n.divisors.card : ℝ) ^ 2 ≤ Z := by
    change _ + _ + S ≤ Z at hall; linarith [abs_nonneg (∑' q : ℕ, bS n q)]
  have hs : S ≤ Z := by
    change _ + _ + S ≤ Z at hall; linarith [abs_nonneg (∑' q : ℕ, bS n q), sq_nonneg (n.divisors.card : ℝ)]
  have ha : |∑' q : ℕ, bS n q| ≤ Z := by
    change _ + _ + S ≤ Z at hall; linarith [sq_nonneg (n.divisors.card : ℝ)]
  let m := (n : ℝ) * Real.exp (-(n : ℝ) / X)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hdec : m ≤ 2 * (R ^ 8 / n) := by
    have hh := Real.pow_div_factorial_le_exp _ (div_nonneg hn'.le hx.le) 2
    norm_num at hh
    rw [hR8]; dsimp [m]; rw [neg_div, Real.exp_neg]
    field_simp [hx.ne', hn'.ne', (Real.exp_pos _).ne'] at hh ⊢
    nlinarith only [hh]
  let v := fourierCoeff (Vfun X P P) (n : ℤ)
  let M : ℂ := ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ)
  have hnear : ‖v - M‖ ≤ Z * (2 * R ^ 2 + 48 * (R ^ 7 / n)) := by
    have hb := RamanujanResidual741.model_error_series n P X hn hp1 hx h2P
    have hfirst : (∑ q ∈ Icc 1 P, |bS n q| * ((q : ℝ) * X / (2 * π ^ 2 * P))) ≤
        (2 * R ^ 2) * Z := by
      calc _ = ((X : ℝ) / (2 * π ^ 2 * P)) * S := by dsimp [S]; rw [mul_sum]; apply sum_congr rfl; intros; ring
        _ ≤ _ := mul_le_mul hq' hs hS (by positivity)
    have htail : m * (12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt P) ≤ 48 * Z * (R ^ 7 / n) := by
      have hcut : 1 / Real.sqrt P ≤ 2 / R := (div_le_div_iff₀ (Real.sqrt_pos.mpr hpR) hR).mpr (by simpa using hRP')
      have he := mul_le_mul (mul_le_mul hdec ht (sq_nonneg _) (by positivity)) hcut
        (by positivity) (by positivity)
      calc _ = 12 * ((m * (n.divisors.card : ℝ) ^ 2) * (1 / Real.sqrt P)) := by ring
        _ ≤ 12 * ((2 * (R ^ 8 / n) * Z) * (2 / R)) := mul_le_mul_of_nonneg_left he (by norm_num)
        _ = _ := by field_simp; ring
    exact hb.trans ((add_le_add hfirst htail).trans_eq (by ring))
  have hfar : ‖v - M‖ ≤ Z * ((4 + 4 * π ^ 2) * (R ^ 8 / n)) := by
    have hv : ‖v‖ ≤ ((2 + 4 * π ^ 2) * (R ^ 8 / n)) * Z := by
      dsimp only [v]; rw [fourierCoeff_Vfun hx hpR.le h2P, vTrunc]
      apply (norm_sum_le _ _).trans
      calc _ ≤ ∑ q ∈ Icc 1 P, ((2 + 4 * π ^ 2) * (R ^ 8 / n)) * ((q : ℝ) * |bS n q|) := by
              apply sum_le_sum
              intro q hq
              have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
              apply mul_le_mul _ (le_mul_of_one_le_left (abs_nonneg _) hq1) (abs_nonneg _) (by positivity)
              exact (ArcDecay741.arc_integral_decay hx hn' (by positivity)).trans_eq (by rw [hR8]; ring)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    have hM : ‖M‖ ≤ (2 * (R ^ 8 / n)) * Z := by
      refine le_trans ?_ (mul_le_mul hdec ha (abs_nonneg _) (by positivity))
      dsimp [M, m]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-(n : ℝ) / X) * n)]
      rw [mul_comm (Real.exp _)]
    exact (norm_sub_le _ _).trans ((add_le_add hv hM).trans_eq (by ring))
  change ‖v - M‖ ≤ J * A * (X : ℝ) ^ η * _
  rw [mul_assoc J A]
  change ‖v - M‖ ≤ J * Z * (min (R ^ 2) (R ^ 8 / n) + R ^ 7 / n)
  have h7 : 0 ≤ R ^ 7 / n := by positivity
  have h8 : 0 ≤ R ^ 8 / n := by positivity
  by_cases hc : R ^ 2 ≤ R ^ 8 / n
  · rw [min_eq_left hc]; apply hnear.trans
    have ha1 : 2 * R ^ 2 ≤ J * R ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [J]; nlinarith [sq_nonneg π]) (sq_nonneg R)
    have ha2 : 48 * (R ^ 7 / n) ≤ J * (R ^ 7 / n) := mul_le_mul_of_nonneg_right (by dsimp [J]; nlinarith [sq_nonneg π]) h7
    exact (mul_le_mul_of_nonneg_left (add_le_add ha1 ha2) hZ).trans_eq (by ring)
  · rw [min_eq_right (le_of_not_ge hc)]; apply hfar.trans
    have ha1 := mul_le_mul_of_nonneg_right (show 4 + 4 * π ^ 2 ≤ J by dsimp [J]; linarith) h8
    calc _ ≤ Z * (J * (R ^ 8 / n)) := mul_le_mul_of_nonneg_left ha1 hZ
      _ = (J * Z) * (R ^ 8 / n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h7) (mul_nonneg hJ.le hZ)

#print axioms middle_coefficient

end LeanLab.ExceptionalSet.MiddleCoefficient741

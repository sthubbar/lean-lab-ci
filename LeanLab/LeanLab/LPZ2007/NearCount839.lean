/-
Pintz 2018 pages 30 and 31, display 9.12.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.NearBins839

namespace LeanLab.LPZ2007

open Finset Real

open Classical in
/-- The sharp count in each height bin gives the log-free weighted
near-line tail at one conductor scale. -/
theorem eq25_near_line_weight_of_bin_count839 {ι : Type*} (J : Finset ℕ)
    (Z : ℕ → Finset ι) (δ : ι → ℝ) {X P R H D ε A : ℝ}
    (hX : 1 < X) (hR : 1 ≤ R) (hRP : R ≤ P) (hP : P ≤ X ^ (41 / 100 : ℝ))
    (hH : 0 ≤ H) (hD0 : 0 ≤ D) (hD : D ≤ 1 / 1000) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1000)
    (hA : 0 ≤ A)
    (hz : ∀ j ∈ J, ∀ i ∈ Z j, H ≤ δ i * log X ∧ δ i ≤ D)
    (hCount : ∀ j ∈ J, ∀ d : ℝ, 0 ≤ d → d ≤ D →
      let a := (3 + ε) * (3 - 4 * d) / (4 * (1 - 4 * d) * (1 - 2 * d))
      let b := (3 + ε) / (2 * (1 - 4 * d))
      let M := (2 : ℝ) ^ (j + 1) - 1
      (((Z j).filter (fun i => δ i ≤ d)).card : ℝ) ≤
        A * M ^ (d * b) * (R ^ a * (P / R) ^ b * X ^ (3 * ε)) ^ d) :
    (∑ j ∈ J, ∑ i ∈ Z j, (((2 : ℝ) ^ (j + 1) - 1)⁻¹ * X ^ (-δ i))) ≤
      (20 * A * (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹) * exp (-H / 20) := by
  have hlog : 0 < log X := log_pos hX
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hP0 : 0 < P := hR0.trans_le hRP
  let K := (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))⁻¹
  have hK : 0 ≤ K := by
    dsimp [K]
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  let M (j : ℕ) := (2 : ℝ) ^ (j + 1) - 1
  have hM j : 0 < M j := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  let S := J.sigma Z
  let loss (i : Σ _ : ℕ, ι) := δ i.2 * log X
  let weight (i : Σ _ : ℕ, ι) := (M i.1)⁻¹
  have hlo : ∀ i ∈ S, H ≤ loss i := fun i hi =>
    (hz i.1 (mem_sigma.mp hi).1 i.2 (mem_sigma.mp hi).2).1
  have hw : ∀ i ∈ S, 0 ≤ weight i := fun i _ => (inv_pos.mpr (hM i.1)).le
  have hcum (t : ℝ) (ht : H ≤ t) :
      (∑ i ∈ S, if loss i ≤ t then weight i else 0) ≤ (A * K) * exp ((1 - 1 / 20) * t) := by
    let d := min D (t / log X)
    have hd0 : 0 ≤ d := le_min hD0 (div_nonneg (hH.trans ht) hlog.le)
    have hdD : d ≤ D := min_le_left _ _
    have hdt : d * log X ≤ t := (le_div_iff₀ hlog).mp (min_le_right _ _)
    let a := (3 + ε) * (3 - 4 * d) / (4 * (1 - 4 * d) * (1 - 2 * d))
    let b := (3 + ε) / (2 * (1 - 4 * d))
    let U := R ^ a * (P / R) ^ b * X ^ (-1 + 3 * ε)
    have hU : 0 ≤ U := by positivity
    have hpow : (R ^ a * (P / R) ^ b * X ^ (3 * ε)) ^ d = U ^ d * X ^ d := by
      rw [← mul_rpow hU hX0.le]
      have : U * X = R ^ a * (P / R) ^ b * X ^ (3 * ε) := by
        dsimp [U]
        have hx : X ^ (-1 + 3 * ε) * X = X ^ (3 * ε) := by
          calc
            _ = X ^ (-1 + 3 * ε) * X ^ (1 : ℝ) := by rw [rpow_one]
            _ = _ := by rw [← rpow_add hX0]; congr 1; ring
        rw [mul_assoc, hx]
      rw [this]
    have hscalar := eq25_near_line_density_height_sum839 J hX.le hR hRP hP
      hd0 (hdD.trans hD) hε hε'
    have hpart (j : ℕ) (hj : j ∈ J) :
        (∑ i ∈ Z j, if δ i * log X ≤ t then (M j)⁻¹ else 0) ≤
          (A * X ^ d) * (M j ^ (d * b - 1) * U ^ d) := by
      have hiff (i : ι) (hi : i ∈ Z j) : δ i * log X ≤ t ↔ δ i ≤ d := by
        rw [← le_div_iff₀ hlog]
        exact ⟨fun hi' => le_min (hz j hj i hi).2 hi', fun hi' => hi'.trans (min_le_right _ _)⟩
      have hpowM : (M j)⁻¹ * M j ^ (d * b) = M j ^ (d * b - 1) := by
        rw [← rpow_neg_one (M j), ← rpow_add (hM j)]
        congr 1
        ring
      have hlocal := hCount j hj d hd0 hdD
      change (((Z j).filter (fun i => δ i ≤ d)).card : ℝ) ≤
        A * M j ^ (d * b) * (R ^ a * (P / R) ^ b * X ^ (3 * ε)) ^ d at hlocal
      calc
        _ = ∑ i ∈ Z j, if δ i ≤ d then (M j)⁻¹ else 0 :=
          sum_congr rfl fun i hi => by simp only [hiff i hi]
        _ = (((Z j).filter (fun i => δ i ≤ d)).card : ℝ) * (M j)⁻¹ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ (A * M j ^ (d * b) * (R ^ a * (P / R) ^ b * X ^ (3 * ε)) ^ d) * (M j)⁻¹ :=
          mul_le_mul_of_nonneg_right hlocal (inv_pos.mpr (hM j)).le
        _ = (A * X ^ d) * ((M j)⁻¹ * M j ^ (d * b) * U ^ d) := by rw [hpow]; ring
        _ = _ := by rw [hpowM]
    calc
      _ = ∑ j ∈ J, ∑ i ∈ Z j, if δ i * log X ≤ t then (M j)⁻¹ else 0 := by
        exact sum_sigma J Z (fun i => if loss i ≤ t then weight i else 0)
      _ ≤ ∑ j ∈ J, (A * X ^ d) * (M j ^ (d * b - 1) * U ^ d) := sum_le_sum hpart
      _ ≤ (A * X ^ d) * (K * X ^ (-(1 / 20 : ℝ) * d)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hscalar (by positivity)
      _ = (A * K) * exp ((1 - 1 / 20) * (d * log X)) := by
        rw [show (A * X ^ d) * (K * X ^ (-(1 / 20 : ℝ) * d)) =
          (A * K) * (X ^ d * X ^ (-(1 / 20 : ℝ) * d)) by ring,
          ← rpow_add hX0, rpow_def_of_pos hX0]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt (by norm_num))) (mul_nonneg hA hK)
  have htail := eq25_weighted_zero_tail839 S loss weight (by norm_num : (0 : ℝ) < 1 / 20)
    hlo hw hcum
  calc
    _ = ∑ i ∈ S, weight i * exp (-loss i) := by
      rw [show S = J.sigma Z from rfl, sum_sigma J Z (fun i => weight i * exp (-loss i))]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      rw [rpow_def_of_pos hX0]
      simp only [loss, weight, M, mul_neg]
      rw [mul_comm (log X)]
    _ ≤ (A * K) * (exp (-(1 / 20 : ℝ) * H) / (1 / 20)) := htail
    _ = _ := by
      change _ = (20 * A * K) * exp (-H / 20)
      rw [show -(1 / 20 : ℝ) * H = -H / 20 by ring]
      ring

end LeanLab.LPZ2007

/-
P0069 pages 43 and 45. Weighted second moment for a coefficient on the right interval.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04WeightedMeanValue
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.CriticalLine605
import LeanLab.BHP1997.SieveConditionsC165

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset MeasureTheory Set DecompC165b
open LeanLab.BHP1997.Gallagher605 LeanLab.BHP1997.Decomp513a

/-- Auxiliary to P0069 page 43, display 5.1, and the G2 estimate on page 45.
The checked hybrid second moment bounds the weighted energy of a coefficient on J. -/
theorem p04_right_interval_weighted_energy (b : ℕ → ℝ) {ε x T : ℝ} {q : ℕ} [NeZero q]
    (hY : 1 ≤ x ^ (11 / 20 + ε)) (hT : 0 < T)
    (hq : (q : ℝ) ≤ x ^ (11 / 20 + ε)) (hqT : (q : ℝ) * T ≤ x ^ (11 / 20 + ε)) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖∑ n ∈ rightInterval ε x, (b n : ℂ) * χ (n : ZMod q) /
          (n : ℂ) ^ Thm4.half t‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      (2 * Real.pi ^ 3) * (Real.pi / 2 + 3) * (x ^ (11 / 20 + ε) / T ^ 2) *
        ∑ n ∈ rightInterval ε x, b n ^ 2 / (n : ℝ) := by
  let Y := x ^ (11 / 20 + ε)
  let J := rightInterval ε x
  let N := ⌊2 * Y⌋₊
  let a (n : ℕ) : ℂ := if n ∈ J then (b n : ℂ) / (n : ℂ) ^ (1 / 2 : ℂ) else 0
  let e := ∑ n ∈ J, b n ^ 2 / (n : ℝ)
  let K : ℝ := (2 * Real.pi ^ 3) * e
  let G (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ J, (b n : ℂ) * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hJ : J ⊆ Finset.Icc 1 N := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, hn'.2⟩
  have hN : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have he : 0 ≤ e := sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoly (χ : DirichletCharacter ℂ q) (t : ℝ) : characterPolynomial χ a N t = G χ t := by
    unfold characterPolynomial G
    rw [← Finset.sum_subset hJ (by intro n _ hn; simp [a, hn])]
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hJ hn)).1
    simpa only [a, ite_eq_left hn] using critical_line_term n hnpos (b n : ℂ) (χ (n : ZMod q)) t
  have hG (χ : DirichletCharacter ℂ q) : Continuous (fun t => ‖G χ t‖ ^ 2) := by
    simp_rw [← hpoly]
    apply Continuous.pow
    apply Continuous.norm
    unfold characterPolynomial
    apply continuous_finsetSum
    intro n _
    fun_prop
  have hmean (U : ℝ) (hU : 1 ≤ U) :
      (∑ χ : DirichletCharacter ℂ q, ∫ t in (-U)..U, ‖G χ t‖ ^ 2) ≤ K * ((q : ℝ) * U + 2 * Y) := by
    have h := fixed_modulus_hybrid_mean_value q N a hU
    simp_rw [hpoly] at h
    apply h.trans
    rw [← Finset.sum_subset hJ (by intro n _ hn; simp [a, hn])]
    dsimp only [K]
    calc
      _ ≤ (2 * Real.pi ^ 3) * ∑ n ∈ J, ((q : ℝ) * U + 2 * Y) * (b n ^ 2 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro n hn
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hJ hn)).1
        have hnup : (n : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr (Finset.mem_Icc.mp (hJ hn)).2).trans hN
        simp only [a, ite_eq_left hn, critical_line_coefficient_norm_sq n hnpos, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hnup) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [e]; ring
  let f (t : ℝ) := ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2
  have hf : Continuous f := continuous_finsetSum _ fun χ _ => hG χ
  have hcum (u : ℝ) (hu : u ∈ Set.Icc 0 Y) :
      (∫ t in (-u)..u, f t) ≤ (K * (q : ℝ)) * u + 3 * K * Y := by
    let U := max u 1
    have huU : u ≤ U := le_max_left _ _
    have hU : 1 ≤ U := le_max_right _ _
    have hu0 : 0 ≤ u := hu.1
    have hUup : U ≤ u + 1 := max_le (by linarith) (by linarith)
    have hfactor : (q : ℝ) * U + 2 * Y ≤ (q : ℝ) * u + 3 * Y := by
      have h := mul_le_mul_of_nonneg_left hUup (Nat.cast_nonneg q)
      change (q : ℝ) ≤ Y at hq
      linarith
    calc
      _ ≤ ∫ t in (-U)..U, f t :=
        intervalIntegral.integral_mono_interval (neg_le_neg huU) (by linarith) huU
          (Filter.Eventually.of_forall (fun t => sum_nonneg fun χ _ => sq_nonneg _))
          (hf.intervalIntegrable _ _)
      _ = ∑ χ : DirichletCharacter ℂ q, ∫ t in (-U)..U, ‖G χ t‖ ^ 2 := by
        exact intervalIntegral.integral_finsetSum fun χ _ => (hG χ).intervalIntegrable _ _
      _ ≤ K * ((q : ℝ) * U + 2 * Y) := hmean U hU
      _ ≤ K * ((q : ℝ) * u + 3 * Y) := mul_le_mul_of_nonneg_left hfactor hK
      _ = _ := by ring
  have hw := p04_weighted_integral_of_symmetric_cumulative f hf hYpos.le hT
    (mul_nonneg hK (Nat.cast_nonneg q)) hcum
  have hden (t : ℝ) : 0 < T ^ 2 + t ^ 2 := by positivity
  have hsum : (∫ t in (-Y)..Y, f t / (T ^ 2 + t ^ 2)) =
      ∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, ‖G χ t‖ ^ 2 / (T ^ 2 + t ^ 2) := by
    simp_rw [f, Finset.sum_div]
    apply intervalIntegral.integral_finsetSum
    intro χ _
    exact ((hG χ).div (continuous_const.add (continuous_id.pow 2)) (fun t => (hden t).ne')).intervalIntegrable _ _
  change (∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, ‖G χ t‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤ _
  rw [← hsum]
  apply hw.trans
  have hscale : (q : ℝ) / T ≤ Y / T ^ 2 := by
    rw [div_le_div_iff₀ hT (sq_pos_of_pos hT)]
    have h := mul_le_mul_of_nonneg_right hqT hT.le
    nlinarith only [h]
  calc
    _ = (K * (Real.pi / 2)) * ((q : ℝ) / T) + (3 * K) * (Y / T ^ 2) := by ring
    _ ≤ (K * (Real.pi / 2)) * (Y / T ^ 2) + (3 * K) * (Y / T ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hscale (by positivity)) le_rfl
    _ = _ := by dsimp [K, e, Y, J]; ring

end LeanLab.BHP1997.DecompC165d

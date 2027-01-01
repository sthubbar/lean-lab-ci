/-
P0069 pages 43 and 53. Transfer of the principal weighted moment through the upper normalization.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129ConditionIvSpecific
import LeanLab.BHP1997.Lemma29PerronCore
import LeanLab.BHP1997.Task670WeightedMeanSquare
import LeanLab.BHP1997.Decomp386c

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b MeasureTheory

/-- P0069 pages 43 and 53. The bounded Lipschitz normalization for the upper weight
transfers a uniform prefix moment on a frequency interval with a constant loss.
CONDITIONAL on the raw prefix moments. -/
theorem p04_principal_range52_of_raw_prefix_task976
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {x T u w R : ℝ} (hY : 2 ≤ x ^ (11 / 20 + ε))
    (hT : 0 < T) (huw : u ≤ w) (hR : 0 ≤ R)
    (hPrefix : ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in u..w,
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤ R) :
    (∫ t in u..w,
      ‖route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x 1
        ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      (|v| / c + 2 * |v| * |K| / c ^ 2) ^ 2 * R := by
  let Y := x ^ (11 / 20 + ε)
  let L := ⌊Y⌋₊ + 1
  let U := ⌊2 * Y⌋₊
  let J := rightInterval ε x
  let F := fun m : ℕ => ((v / D x m : ℝ) : ℂ)
  let a := fun (m : ℕ) (t : ℝ) =>
    (upperRawWeight ε Y m : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let k := fun t : ℝ => (T ^ 2 + t ^ 2)⁻¹
  have hL : (L : ℝ) ≤ 2 * Y := by
    change 2 ≤ Y at hY
    change ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y
    push_cast
    have := Nat.floor_le (show 0 ≤ Y by linarith)
    linarith
  have hLU : L ≤ U := (Nat.le_floor_iff (by positivity)).2 hL
  have hJ (m : ℕ) : m ∈ J ↔ L ≤ m ∧ m ≤ U := by
    change m ∈ Finset.Ioc ⌊Y⌋₊ U ↔ _
    rw [Finset.mem_Ioc]
    rfl
  have ha (m : ℕ) (_ : m ∈ J) : Continuous (a m) := by
    simpa [a] using DQLeaf518Split.dirichlet_poly_continuous
      {m} (fun n => (upperRawWeight ε Y n : ℂ))
  have hk : Continuous k := Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  have hv := Task670WeightedMeanSquare.abel_weighted_mean_square J hLU
    (fun m hm => (hJ m).1 hm) F a k huw ha hk (fun t _ => by positivity) (fun i hi => by
      obtain ⟨hiL, hiU⟩ := Finset.mem_Icc.mp hi
      have hLi : ⌊Y⌋₊ ≤ i := (Nat.le_succ _).trans hiL
      simpa only [a, k, J, Y, div_eq_mul_inv] using hPrefix i (Finset.mem_Icc.mpr ⟨hLi, hiU⟩))
  have hEnd : ‖F U‖ ≤ |v| / c := by
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hc.trans_le (hDc x U))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc (hDc x U)
  have hstep (i : ℕ) (hi : i ∈ Finset.Ico L U) :
      ‖F (i + 1) - F i‖ ≤ |v| * |K| / (Y * c ^ 2) := by
    obtain ⟨hiL, hiU⟩ := Finset.mem_Ico.mp hi
    have hmi : i ∈ J := (hJ i).2 ⟨hiL, hiU.le⟩
    have hmi1 : i + 1 ∈ J := (hJ (i + 1)).2 ⟨hiL.trans (Nat.le_succ i), hiU⟩
    have hd := hDLip x i hmi (i + 1) hmi1
    push_cast at hd
    have hd' : |D x i - D x (i + 1)| ≤ |K| / Y := by
      have hone : |(i : ℝ) - ((i : ℝ) + 1)| = 1 := by
        rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring]
        norm_num
      rw [hone, mul_one] at hd
      exact hd.trans (div_le_div_of_nonneg_right (le_abs_self K) (by linarith))
    have hdi : 0 < D x i := hc.trans_le (hDc x i)
    have hdj : 0 < D x (i + 1) := hc.trans_le (hDc x (i + 1))
    have hprod : c ^ 2 ≤ D x (i + 1) * D x i := by
      rw [pow_two]
      exact mul_le_mul (hDc _ _) (hDc _ _) hc.le hdj.le
    have heq : v / D x (i + 1) - v / D x i =
        v * (D x i - D x (i + 1)) / (D x (i + 1) * D x i) := by
      field_simp
    dsimp only [F]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, heq,
      abs_div, abs_mul, abs_of_pos (mul_pos hdj hdi)]
    calc
      _ ≤ (|v| * (|K| / Y)) / c ^ 2 := by
        apply div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hd' (abs_nonneg _)) (by positivity) hprod
      _ = _ := by ring
  have hCard : ((Finset.Ico L U).card : ℝ) ≤ 2 * Y := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le U L)).trans (Nat.floor_le (by positivity))
  have hVar : ∑ i ∈ Finset.Ico L U, ‖F (i + 1) - F i‖ ≤ 2 * |v| * |K| / c ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.Ico L U, |v| * |K| / (Y * c ^ 2) := Finset.sum_le_sum hstep
      _ = ((Finset.Ico L U).card : ℝ) * (|v| * |K| / (Y * c ^ 2)) := by simp
      _ ≤ 2 * Y * (|v| * |K| / (Y * c ^ 2)) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by
        field_simp [show Y ≠ 0 by linarith]
  have hCost : (‖F U‖ + ∑ i ∈ Finset.Ico L U, ‖F (i + 1) - F i‖) ^ 2 ≤
      (|v| / c + 2 * |v| * |K| / c ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add hEnd hVar) 2
  have hEq (t : ℝ) : route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x 1
      ((1 / 2 : ℂ) + (t : ℂ) * I) = ∑ m ∈ J, F m * a m t := by
    unfold route1129G
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [upperNormCoeff, ite_eq_left ⟨hY, hm⟩]
    have hChar : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
      rw [Subsingleton.elim (m : ZMod 1) 1]
      exact map_one _
    rw [hChar, mul_one]
    dsimp [F, a, Y]
    push_cast
    ring
  simp_rw [hEq, div_eq_mul_inv]
  exact hv.trans (mul_le_mul_of_nonneg_right hCost hR)

/-- P0069 page 43 display 5.2 and page 53. The raw moment uniformly over all
prefix cuts at modulus one supplies the modulus one estimate for the normalized upper weight.
CONDITIONAL on the uniform raw prefix estimate. -/
theorem p04_principal_display52_of_raw_prefix_task976
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hRaw : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / (sieveQ ε x : ℝ)
      ∀ i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        let P := fun t : ℝ => ∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
          (upperRawWeight ε Y m : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        (∫ t in (-Y)..(-T₀), ‖P t‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
          (∫ t in T₀..Y, ‖P t‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
          C * (Y / T₂ ^ 2) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / (sieveQ ε x : ℝ)
      let G := route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x 1
      (∫ t in (-Y)..(-T₀), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
        (∫ t in T₀..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
        C * (Y / T₂ ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := hRaw A hA
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Decomp386c.eventually_low_height_le_power (α := 11 / 20 + ε) (by linarith))
  let B := (|v| / c + 2 * |v| * |K| / c ^ 2) ^ 2
  refine ⟨max (max C (max M 4)) (2 * B * max C 0), ?_⟩
  intro x hx hQ
  have hxC : C ≤ x := (le_max_left C _).trans ((le_max_left _ _).trans hx)
  have hx4 : 4 ≤ x := (le_max_right M 4).trans ((le_max_right C _).trans ((le_max_left _ _).trans hx))
  let Y := x ^ (11 / 20 + ε)
  let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let T₂ := Y / (sieveQ ε x : ℝ)
  let G := route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x 1
  let P := fun i (t : ℝ) => ∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
    (upperRawWeight ε Y m : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let p := fun i t => ‖P i t‖ ^ 2 / (T₂ ^ 2 + t ^ 2)
  let R := max C 0 * (Y / T₂ ^ 2) * Real.log x ^ (-A)
  have hY : 2 ≤ Y := upper_Y_ge_two hε hx4
  have hT : 0 < T₂ := by
    apply div_pos (show 0 < Y by linarith)
    exact_mod_cast (show 0 < sieveQ ε x by omega)
  have hLog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hCoef : 0 ≤ Y / T₂ ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (le_max_right C 0) hCoef) hLog
  have hHeight : T₀ ≤ Y := hM x ((le_max_left M 4).trans
    ((le_max_right C _).trans ((le_max_left _ _).trans hx)))
  have hBoth i (hi : i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊) :
      (∫ t in (-Y)..(-T₀), p i t) + (∫ t in T₀..Y, p i t) ≤ R :=
    (hC x hxC hQ i hi).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hCoef) hLog)
  have hNeg := p04_principal_range52_of_raw_prefix_task976 v hc hDc hDLip hY hT
    (neg_le_neg hHeight) hR (fun i hi =>
      (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hHeight
        (fun t _ => show 0 ≤ p i t by dsimp [p]; positivity))).trans (hBoth i hi))
  have hPos := p04_principal_range52_of_raw_prefix_task976 v hc hDc hDLip hY hT hHeight hR
    (fun i hi =>
      (le_add_of_nonneg_left (intervalIntegral.integral_nonneg (neg_le_neg hHeight)
        (fun t _ => show 0 ≤ p i t by dsimp [p]; positivity))).trans (hBoth i hi))
  change (∫ t in (-Y)..(-T₀), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
    (∫ t in T₀..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤ _
  calc
    _ ≤ B * R + B * R := add_le_add hNeg hPos
    _ = (2 * B * max C 0) * (Y / T₂ ^ 2) * Real.log x ^ (-A) := by dsimp [R]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hCoef) hLog

end LeanLab.BHP1997.DecompC165d

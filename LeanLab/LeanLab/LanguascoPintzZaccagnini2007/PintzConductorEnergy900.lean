import LeanLab.LanguascoPintzZaccagnini2007.PintzAbsoluteSeries758
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Pintz 2018 pages 28 and 29, display 9.2, and page 31, display 9.15.
The arithmetic loss is uniform in the number and levels of the characters.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory

/-- Cauchy Schwarz on a smaller centered interval uses each mode's energy on its
own larger centered interval. This is the integration step in Pintz display 9.2. -/
theorem pintz_pair_energy900 {δ ρ σ : ℝ} (hδ : 0 ≤ δ) (hρ : δ ≤ ρ) (hσ : δ ≤ σ)
    (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    ‖∫ η in -δ..δ, u η * v η * phase131 (-(n * η))‖ ≤
      Real.sqrt (∫ η in -ρ..ρ, ‖u η‖ ^ 2) * Real.sqrt (∫ η in -σ..σ, ‖v η‖ ^ 2) := by
  let μ := volume.restrict (Set.Icc (-δ) δ)
  have hLp (f : ℝ → ℂ) (hf : Continuous f) : MemLp (fun x => ‖f x‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2 ?_
    exact (hf.norm.pow 2).integrableOn_Icc
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun η => norm_nonneg (u η))
    (Filter.Eventually.of_forall fun η => norm_nonneg (v η))
    (by simpa only [htwo] using hLp u hu) (by simpa only [htwo] using hLp v hv)
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  have hl {d e : ℝ} (hd : 0 ≤ d) (he : d ≤ e) (f : ℝ → ℂ) (hf : Continuous f) :
      (∫ x in -d..d, ‖f x‖ ^ 2) ≤ ∫ x in -e..e, ‖f x‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (neg_le_neg he) (by linarith) he
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hf.norm.pow 2).intervalIntegrable _ _)
  have hunit (x : ℝ) : ‖phase131 x‖ = 1 := by
    unfold phase131
    rw [show (2 * (Real.pi : ℂ) * Complex.I * x) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast
      ring, Complex.norm_exp_ofReal_mul_I]
  calc
    _ ≤ ∫ η in -δ..δ, ‖u η * v η * phase131 (-(n * η))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = ∫ η, ‖u η‖ * ‖v η‖ ∂μ := by
      simp only [norm_mul, hunit, mul_one, intervalIntegral.integral_of_le (show -δ ≤ δ by linarith)]
      exact integral_Icc_eq_integral_Ioc.symm
    _ ≤ Real.sqrt (∫ η, ‖u η‖ ^ 2 ∂μ) * Real.sqrt (∫ η, ‖v η‖ ^ 2 ∂μ) := hh
    _ ≤ _ := by
      simp only [μ, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -δ ≤ δ by linarith)]
      exact mul_le_mul (Real.sqrt_le_sqrt (hl hδ hρ u hu)) (Real.sqrt_le_sqrt (hl hδ hσ v hv))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Pintz displays 9.2 and 9.15. The model integral of two families is controlled
by the product of their sums of conductor-window energies. -/
theorem pintz_conductor_energy900 {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (z : ι → Σ r : ℕ, DirichletCharacter ℂ r) (w : κ → Σ r : ℕ, DirichletCharacter ℂ r)
    (hz : ∀ i ∈ A, 0 < (z i).1 ∧ (z i).2.IsPrimitive)
    (hw : ∀ j ∈ B, 0 < (w j).1 ∧ (w j).2.IsPrimitive)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (hu : ∀ i ∈ A, Continuous (u i))
    (hv : ∀ j ∈ B, Continuous (v j)) (D : Finset ℕ) (hD : ∀ q ∈ D, 0 < q)
    {Q : ℝ} (hQ : 0 < Q) (n : ℕ) (hn : 1 ≤ n) (hev : Even n) :
    let δ (r : ℕ) := 1 / ((r : ℝ) * Q)
    let U (i : ι) := Real.sqrt (∫ η in -δ (z i).1..δ (z i).1, ‖u i η‖ ^ 2)
    let V (j : κ) := Real.sqrt (∫ η in -δ (w j).1..δ (w j).1, ‖v j η‖ ^ 2)
    ‖∑ i ∈ A, ∑ j ∈ B, ∑ q ∈ D, pintzCterm1129 (z i).2 (w j).2 q (n : ℤ) *
      ∫ η in -δ q..δ q, u i η * v j η * phase131 (-(n * η))‖ ≤
      4 * Sing n * (∑ i ∈ A, U i) * (∑ j ∈ B, V j) := by
  intro δ U V
  let c (i : ι) (j : κ) (q : ℕ) := pintzCterm1129 (z i).2 (w j).2 q (n : ℤ)
  let J (i : ι) (j : κ) (q : ℕ) := ∫ η in -δ q..δ q, u i η * v j η * phase131 (-(n * η))
  have hrow (i : ι) (hi : i ∈ A) (j : κ) (hj : j ∈ B) :
      ‖∑ q ∈ D, c i j q * J i j q‖ ≤ 4 * Sing n * (U i * V j) := by
    have hlocal (q : ℕ) (hq : q ∈ D) :
        ‖c i j q * J i j q‖ ≤ ‖c i j q‖ * (U i * V j) := by
      rw [norm_mul]
      by_cases h : (z i).1 ∣ q ∧ (w j).1 ∣ q
      · have hδ : 0 ≤ δ q := by dsimp [δ]; positivity
        have hwidth {r : ℕ} (hr : 0 < r) (hrq : r ∣ q) : δ q ≤ δ r := by
          have hrle : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (hD q hq) hrq
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hrle hQ.le)
        exact mul_le_mul_of_nonneg_left
          (pintz_pair_energy900 hδ (hwidth (hz i hi).1 h.1) (hwidth (hw j hj).1 h.2)
            (u i) (v j) (hu i hi) (hv j hj) n) (norm_nonneg _)
      · simp [c, pintzCterm1129, h]
    have habs : (∑ q ∈ D, ‖c i j q‖) ≤ 4 * Sing n := by
      calc
        _ ≤ ∑' q : ℕ, ‖c i j q‖ :=
          (pintz_cTerm_absolutely_summable758 (hz i hi).1 (hw j hj).1 (z i).2 (w j).2 hn).sum_le_tsum
            D (fun _ _ => norm_nonneg _)
        _ ≤ 4 * ‖pintzSing1129 (z i).2 (w j).2 n‖ :=
          pintz_absolute_series758 (hz i hi).1 (hw j hj).1 (z i).2 (w j).2 n hev hn
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pintz_sing_bound758 _ _ (z i).2 (w j).2 (hz i hi).1 (hw j hj).1
            (hz i hi).2 (hw j hj).2 n hev hn) (by norm_num)
    calc
      _ ≤ ∑ q ∈ D, ‖c i j q‖ * (U i * V j) :=
        (norm_sum_le _ _).trans (sum_le_sum hlocal)
      _ = (∑ q ∈ D, ‖c i j q‖) * (U i * V j) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right habs
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change ‖∑ i ∈ A, ∑ j ∈ B, ∑ q ∈ D, c i j q * J i j q‖ ≤ _
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, ‖∑ q ∈ D, c i j q * J i j q‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, 4 * Sing n * (U i * V j) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hrow i hi j hj
    _ = ∑ i ∈ A, (4 * Sing n * U i) * (∑ j ∈ B, V j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [← sum_mul, ← mul_sum]

/-- The two conductor-energy bounds combine to control the change in the squared model.
Pintz pages 28, 31 and 32, displays 9.2, 9.15 and 9.16. -/
theorem pintz_squared_model_energy900 {ι : Type*} (A : Finset ι)
    (z : ι → Σ r : ℕ, DirichletCharacter ℂ r)
    (hz : ∀ i ∈ A, 0 < (z i).1 ∧ (z i).2.IsPrimitive)
    (u v : ι → ℝ → ℂ) (hu : ∀ i ∈ A, Continuous (u i)) (hv : ∀ i ∈ A, Continuous (v i))
    (D : Finset ℕ) (hD : ∀ q ∈ D, 0 < q) {Q : ℝ} (hQ : 0 < Q)
    (n : ℕ) (hn : 1 ≤ n) (hev : Even n) :
    let δ (r : ℕ) := 1 / ((r : ℝ) * Q)
    let W (f : ι → ℝ → ℂ) := ∑ i ∈ A, Real.sqrt (∫ η in -δ (z i).1..δ (z i).1, ‖f i η‖ ^ 2)
    let R (f g : ι → ℝ → ℂ) := ∑ i ∈ A, ∑ j ∈ A, ∑ q ∈ D,
      pintzCterm1129 (z i).2 (z j).2 q (n : ℤ) *
        ∫ η in -δ q..δ q, f i η * g j η * phase131 (-(n * η))
    ‖R (u + v) (u + v) - R u u‖ ≤ 4 * Sing n * (2 * W u * W v + W v ^ 2) := by
  intro δ W R
  have hphase : Continuous (fun η : ℝ => phase131 (-(n * η))) := by
    unfold phase131
    fun_prop
  have hJ (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) (q : ℕ) :
      (∫ η in -δ q..δ q, (u i η + v i η) * (u j η + v j η) * phase131 (-(n * η))) =
        (∫ η in -δ q..δ q, u i η * u j η * phase131 (-(n * η))) +
        (∫ η in -δ q..δ q, u i η * v j η * phase131 (-(n * η))) +
        (∫ η in -δ q..δ q, v i η * u j η * phase131 (-(n * η))) +
        ∫ η in -δ q..δ q, v i η * v j η * phase131 (-(n * η)) := by
    have hint (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
        IntervalIntegrable (fun η => f η * g η * phase131 (-(n * η))) volume (-δ q) (δ q) :=
      ((hf.mul hg).mul hphase).intervalIntegrable _ _
    have h₁ := hint (u i) (u j) (hu i hi) (hu j hj)
    have h₂ := hint (u i) (v j) (hu i hi) (hv j hj)
    have h₃ := hint (v i) (u j) (hv i hi) (hu j hj)
    have h₄ := hint (v i) (v j) (hv i hi) (hv j hj)
    simp only [mul_add, add_mul, add_assoc]
    rw [intervalIntegral.integral_add h₁ (h₃.add (h₂.add h₄)),
      intervalIntegral.integral_add h₃ (h₂.add h₄), intervalIntegral.integral_add h₂ h₄]
    ring
  have hexpand : R (u + v) (u + v) = R u u + R u v + R v u + R v v := by
    dsimp only [R, Pi.add_apply]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [hJ i hi j hj q]
    ring
  have hbound (f g : ι → ℝ → ℂ) (hf : ∀ i ∈ A, Continuous (f i))
      (hg : ∀ i ∈ A, Continuous (g i)) : ‖R f g‖ ≤ 4 * Sing n * W f * W g :=
    pintz_conductor_energy900 A A z z hz hz f g hf hg D hD hQ n hn hev
  rw [hexpand, show R u u + R u v + R v u + R v v - R u u = (R u v + R v u) + R v v by ring]
  calc
    _ ≤ ‖R u v‖ + ‖R v u‖ + ‖R v v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (4 * Sing n * W u * W v + 4 * Sing n * W v * W u) + 4 * Sing n * W v * W v :=
      add_le_add (add_le_add (hbound u v hu hv) (hbound v u hv hu)) (hbound v v hv hv)
    _ = _ := by ring

#print axioms pintz_pair_energy900
#print axioms pintz_conductor_energy900
#print axioms pintz_squared_model_energy900

end LeanLab.LPZ2007

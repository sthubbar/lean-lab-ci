/-
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open MeasureTheory Set
namespace LeanLab.Teravainen2016

/-- Lower bound for the first integral in Teräväinen display 6.1 on
page 21, obtained by replacing the factor t to the power minus one half
by its endpoint value. -/
theorem sieve_left_integral_lower {u : ℝ} (hu : 1 < u) :
    2*Real.sqrt (u-1)/Real.sqrt u ≤ ∫ t in (1:ℝ)..u, 1/Real.sqrt (t*(t-1)) := by
  let v := fun t : ℝ => (t-1)^(-(1/2:ℝ))
  have hvi : IntervalIntegrable v volume 1 u := by
    simpa [v] using (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=u-1)
      (by norm_num : (-1:ℝ) < -(1/2:ℝ))).comp_sub_right 1
  have hve : (∫ t in (1:ℝ)..u, v t) = 2*Real.sqrt (u-1) := by
    rw [show v = (fun t : ℝ => (t-1)^(-(1/2:ℝ))) from rfl,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^(-(1/2:ℝ))) 1,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ)))]
    norm_num [← Real.sqrt_eq_rpow];ring
  let g := fun t : ℝ => (Real.sqrt t)⁻¹
  have hg : ContinuousOn g (uIcc 1 u) := by
    rw [uIcc_of_le hu.le]
    exact Real.continuous_sqrt.continuousOn.inv₀ (fun t ht => (Real.sqrt_pos.mpr (by linarith [ht.1])).ne')
  have heq (t) (ht : t ∈ uIcc 1 u) : g t*v t = 1/Real.sqrt (t*(t-1)) := by
    rw [uIcc_of_le hu.le] at ht
    dsimp [g,v]
    rw [Real.rpow_neg (by linarith [ht.1]),← Real.sqrt_eq_rpow,Real.sqrt_mul (by linarith [ht.1])]
    simp [one_div,mul_comm]
  rw [← intervalIntegral.integral_congr heq]
  calc
    _ = ∫ t in (1:ℝ)..u, (Real.sqrt u)⁻¹*v t := by rw [intervalIntegral.integral_const_mul,hve];ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hu.le (hvi.const_mul _) (hvi.continuousOn_mul hg)
      intro t ht
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith [ht.1]) _)
      exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [ht.1])) (Real.sqrt_le_sqrt ht.2)

/-- Upper bound for the second integral in Teräväinen display 6.1. A
linear upper bound for log of t minus one gives explicit endpoint terms
and controls the integrable singularity. Page 21. -/
theorem sieve_right_integral_upper {σ : ℝ} (hσ : 2 < σ) :
    (∫ t in (2:ℝ)..σ, Real.log (t-1)/(t*Real.sqrt (1-t/σ))) ≤
    Real.sqrt σ*((7/30+(4/45)*(σ-3))*(2*Real.sqrt (σ-2))-
      (4/45)*((2/3)*(σ-2)*Real.sqrt (σ-2))) := by
  let v := fun t : ℝ => (σ-t)^(-(1/2:ℝ))
  let z := fun t : ℝ => (σ-t)^(1/2:ℝ)
  let B := 7/30+(4/45)*(σ-3)
  have hσp : 0 < σ := by linarith
  have hpow (r : ℝ) (hr : -1<r) : IntervalIntegrable (fun t : ℝ => (σ-t)^r) volume 2 σ := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a:=σ-2) (b:=0) hr).comp_sub_left σ
  have hvi := hpow (-(1/2)) (by norm_num)
  have hzi := hpow (1/2) (by norm_num)
  have he (r : ℝ) (hr : -1<r) :
      (∫ t in (2:ℝ)..σ, (σ-t)^r) = (σ-2)^(r+1)/(r+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^r) σ,
      integral_rpow (Or.inl hr)]
    simp [Real.zero_rpow (by linarith : r+1 ≠ 0)]
  have hev : (∫ t in (2:ℝ)..σ, v t) = 2*Real.sqrt (σ-2) := by
    rw [show v=(fun t : ℝ => (σ-t)^(-(1/2:ℝ))) from rfl,he _ (by norm_num)]
    norm_num [← Real.sqrt_eq_rpow];ring
  have hez : (∫ t in (2:ℝ)..σ, z t) = (2/3)*(σ-2)*Real.sqrt (σ-2) := by
    rw [show z=(fun t : ℝ => (σ-t)^(1/2:ℝ)) from rfl,he _ (by norm_num),
      Real.rpow_add_one (by linarith : σ-2 ≠ 0),← Real.sqrt_eq_rpow]
    ring
  let g := fun t : ℝ => Real.log (t-1)/t
  have hg : ContinuousOn g (uIcc 2 σ) := by
    rw [uIcc_of_le hσ.le]
    exact ((continuous_id.sub continuous_const).continuousOn.log (fun t ht => by dsimp;linarith [ht.1])).div
      continuous_id.continuousOn (fun t ht => by dsimp;linarith [ht.1])
  have hform (t) (ht : t ∈ uIcc 2 σ) :
      Real.sqrt σ*(g t*v t) = Real.log (t-1)/(t*Real.sqrt (1-t/σ)) := by
    rw [uIcc_of_le hσ.le] at ht
    dsimp [g,v]
    rw [show 1-t/σ=(σ-t)/σ by field_simp,Real.sqrt_div (by linarith [ht.2]),
      Real.rpow_neg (by linarith [ht.2]),← Real.sqrt_eq_rpow]
    by_cases h : t=σ
    · subst t;simp
    have hs : Real.sqrt (σ-t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne ht.2 h])).ne'
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp [Real.sqrt_ne_zero'.mpr hσp,hs]
  have hline (t) (ht : 2 ≤ t) : g t ≤ 7/30-(4/45)*(3-t) := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0<(t-1)/2)
    rw [Real.log_div (by linarith) (by norm_num)] at hh
    have h2 : Real.log 2 < 7/10 := by linarith [Real.log_two_lt_d9]
    apply (div_le_iff₀ (by linarith : 0<t)).mpr
    nlinarith [sq_nonneg (t-3)]
  rw [← intervalIntegral.integral_congr hform,intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫ t in (2:ℝ)..σ, B*v t-(4/45)*z t := by
      apply intervalIntegral.integral_mono_on hσ.le (hvi.continuousOn_mul hg) ((hvi.const_mul B).sub (hzi.const_mul _))
      intro t ht
      have hv : 0 ≤ v t := Real.rpow_nonneg (by linarith [ht.2]) _
      have hproduct : (σ-t)*v t = z t := by
        dsimp [v,z]
        rw [← Real.rpow_one_add' (by linarith [ht.2]) (by norm_num : (1:ℝ)+ -(1/2) ≠ 0)]
        norm_num
      have h := mul_le_mul_of_nonneg_right (hline t ht.1) hv
      dsimp [B];nlinarith
    _ = _ := by
      rw [intervalIntegral.integral_sub (hvi.const_mul B) (hzi.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hev,hez]

/-- The parameters used in Theorem 1.1 satisfy the integral inequality
of Definition 6.3 with a margin greater than one thousandth, uniformly
for perturbations of size at most one ten-thousandth. Pages 21 and 22. -/
theorem sieve_parameter_margin {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1/10000) :
    let ρ₁ := 1/2-ε
    let ρ₂ := 3/7-ε
    let σ := 3+ε
    (1/(2*ρ₁))*(∫ t in (2:ℝ)..σ, Real.log (t-1)/(t*Real.sqrt (1-t/σ))) + 1/1000 <
      (1/(2*Real.sqrt ρ₂))*(∫ t in (1:ℝ)..ρ₂*σ, 1/Real.sqrt (t*(t-1))) := by
  dsimp only
  let r := 3/7-ε
  let s := 3+ε
  let u := r*s
  have hr : 0 < r := by dsimp [r];linarith
  have hs : 2 < s := by dsimp [s];linarith
  have hlow : (1285/1000:ℝ) ≤ u := by
    dsimp [u,r,s];nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he₁)]
  have hhi : u ≤ (1287/1000:ℝ) := by dsimp [u,r,s];nlinarith [sq_nonneg ε]
  have hu : 1 < u := by linarith
  have hrs : Real.sqrt r ≤ 655/1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by dsimp [r];linarith⟩
  have hus : Real.sqrt u ≤ 1135/1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have husl : (533/1000:ℝ) ≤ Real.sqrt (u-1) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hboundL : (715/1000:ℝ) ≤ (1/(2*Real.sqrt r))*(∫ t in (1:ℝ)..u, 1/Real.sqrt (t*(t-1))) := by
    rw [one_div,← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (sieve_left_integral_lower hu)
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
    calc
      _ ≤ (715/1000:ℝ)*(2*(655/1000))*(1135/1000) := by gcongr
      _ ≤ _ := by linarith
  have hs1 : 1 ≤ s-2 := by dsimp [s];linarith
  have hsup : s ≤ 3001/1000 := by dsimp [s];linarith
  have hss : Real.sqrt s ≤ 1733/1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have hsq : Real.sqrt (s-2) ≤ 1001/1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have hslo : 1 ≤ Real.sqrt (s-2) := by simpa using Real.sqrt_le_sqrt hs1
  have hb : 7/30+(4/45)*(s-3) ≤ (234/1000:ℝ) := by linarith
  have hpos : 0 ≤ 7/30+(4/45)*(s-3) := by linarith
  have hfirst : (7/30+(4/45)*(s-3))*(2*Real.sqrt (s-2)) ≤ (234/1000:ℝ)*(2*(1001/1000)) := by gcongr
  have hsecond : (1:ℝ) ≤ (s-2)*Real.sqrt (s-2) := by simpa using mul_le_mul hs1 hslo zero_le_one (by linarith : 0 ≤ s-2)
  have hmid : (7/30+(4/45)*(s-3))*(2*Real.sqrt (s-2))-(4/45)*((2/3)*(s-2)*Real.sqrt (s-2)) ≤ 4093/10000 := by linarith
  have hboundR : (1/(2*(1/2-ε)))*(∫ t in (2:ℝ)..s, Real.log (t-1)/(t*Real.sqrt (1-t/s))) ≤ 71/100 := by
    rw [one_div,← div_eq_inv_mul]
    apply (div_le_iff₀ (by linarith)).mpr
    apply (sieve_right_integral_upper hs).trans
    calc
      _ ≤ Real.sqrt s*(4093/10000) := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
      _ ≤ (1733/1000:ℝ)*(4093/10000) := by gcongr
      _ ≤ _ := by linarith
  change (1/(2*(1/2-ε)))*(∫ t in (2:ℝ)..s, Real.log (t-1)/(t*Real.sqrt (1-t/s)))+1/1000 <
    (1/(2*Real.sqrt r))*(∫ t in (1:ℝ)..u, 1/Real.sqrt (t*(t-1)))
  linarith

/-- At the one third distribution endpoint and sigma three the left side
of display 6.1 vanishes. The positive margin is impossible. Teräväinen
page 22, Remark 6.6. -/
theorem sieve_one_third_endpoint :
    ¬ ((1/(2*(1/2:ℝ)))*(∫ t in (2:ℝ)..3, Real.log (t-1)/(t*Real.sqrt (1-t/3))) + 10^(-(10:ℤ)) <
      (1/(2*Real.sqrt (1/3:ℝ)))*(∫ t in (1:ℝ)..(1/3:ℝ)*3, 1/Real.sqrt (t*(t-1)))) := by
  have hnon : 0 ≤ ∫ t in (2:ℝ)..3, Real.log (t-1)/(t*Real.sqrt (1-t/3)) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact div_nonneg (Real.log_nonneg (by linarith [ht.1])) (mul_nonneg (by linarith [ht.1]) (Real.sqrt_nonneg _))
  norm_num
  linarith

end LeanLab.Teravainen2016

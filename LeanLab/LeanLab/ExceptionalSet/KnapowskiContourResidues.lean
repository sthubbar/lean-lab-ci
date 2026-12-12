import LeanLab.ExceptionalSet.KnapowskiSquareCount
import LeanLab.ExceptionalSet.KnapowskiLeftLogDeriv
import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129
import LeanLab.Linnik.ExplicitFormula.Residues
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
Knapowski 1962, pages 172 and 173, display 4.1 and the definition of the
residue coefficients. https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiContourResidues

open Complex Filter Set
open scoped Topology
open KnapowskiSec36Split1129
open LeanLab.Linnik.ExplicitFormula

/-- Knapowski 1962, page 173. The assigned value one extends the kernel at its center. -/
private theorem knapowski_kernel_tendsto (α : ℝ) (hα : 0 < α) (ρ z : ℂ) (hρ : ρ.re < 1) :
    Tendsto (fun s : ℂ => kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (s - ρ))
      (𝓝[≠] z) (𝓝 (aKnap1129 α ρ z)) := by
  let A : ℂ := ((2 * α / (1 - ρ.re) : ℝ) : ℂ)
  let B : ℂ := ((α / (1 - ρ.re) : ℝ) : ℂ)
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hα (sub_pos.mpr hρ)).ne'
  let g : ℂ → ℂ := fun s => Complex.exp (A * (s - ρ)) * dslope Complex.sinh 0 (B * (s - ρ))
  have he (s : ℂ) (hs : s ≠ ρ) :
      g s = kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (s - ρ) := by
    have hw : B * (s - ρ) ≠ 0 := mul_ne_zero hB (sub_ne_zero.mpr hs)
    simp only [g, kerKnap1129, dslope_of_ne _ hw, slope, sub_zero, vsub_eq_sub,
      smul_eq_mul, Complex.sinh, ← div_eq_inv_mul, A, B]
    congr 1
    simp only [neg_zero, exp_zero, sub_self, zero_div, sub_zero, div_div, mul_assoc]
  have hd : Differentiable ℂ (dslope Complex.sinh (0 : ℂ)) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ)),
      differentiableOn_univ]
    exact Complex.differentiable_sinh
  have hg : Continuous g := by
    apply (show Continuous (fun s : ℂ => Complex.exp (A * (s - ρ))) by fun_prop).mul
    exact hd.continuous.comp (by fun_prop)
  have hz : g z = aKnap1129 α ρ z := by
    by_cases h : z = ρ
    · subst z
      simp [g, aKnap1129, dslope_same, (Complex.hasDerivAt_sinh (0 : ℂ)).deriv]
    · simpa [aKnap1129, h] using he z h
  have havoid : ∀ᶠ s in 𝓝[≠] z, s ≠ ρ := by
    rcases eq_or_ne z ρ with rfl | h
    · exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  rw [← hz]
  refine ((hg.tendsto z).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [havoid] with s hs
  exact he s hs

/-- LEAF. Class EASY. Knapowski 1962, page 172 display 4.1 and page 173
for the value at the center. An analytic product contributes its order
times the power of its kernel value to this residue. -/
theorem knapowski_kernel_logDeriv_residue (α : ℝ) (hα : 0 < α) (ρ z : ℂ)
    (hρ : ρ.re < 1) (r : ℕ) {f : ℂ → ℂ} {n : ℤ}
    (hf : MeromorphicAt f z) (hn : meromorphicOrderAt f z = n) :
    residue (fun s => kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (s - ρ) ^ r *
      logDeriv f s) z = (n : ℂ) * aKnap1129 α ρ z ^ r := by
  apply residue_eq_of_tendsto
  have hK := (knapowski_kernel_tendsto α hα ρ z hρ).pow r
  have hL := LeanLab.PNTPort.ExplicitPsi1.tendsto_mul_logDeriv_mero hf hn
  refine (hL.mul hK).congr fun s => ?_
  simp only [logDeriv_apply]
  ring

/-- LEAF. Class EASY. Knapowski 1962, page 172 display 4.1. Away from the
excluded point, the product from section 2 contributes its analytic order. -/
theorem knapowski_product_residue {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β α : ℝ) (hα : 0 < α) (ρ z : ℂ) (hρ : ρ.re < 1) (hz : z ≠ (β : ℂ))
    (r : ℕ) :
    let f := fKnap1129 χ₁ χ (1 - β)
    residue (fun s => kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (s - ρ) ^ r *
      logDeriv f s) z =
      (analyticOrderNatAt f z : ℂ) * aKnap1129 α ρ z ^ r := by
  intro f
  have hz₂ : z + ((1 - β : ℝ) : ℂ) ≠ 1 := by
    intro h
    apply hz
    push_cast at h
    linear_combination h
  have h₁ := analyticAt_LFunction χ (s := z) (Or.inr hχ)
  have h₂ := (analyticAt_LFunction (χ * χ₁) (Or.inl hz₂)).comp
    (f := fun s : ℂ => s + ((1 - β : ℝ) : ℂ)) (by fun_prop)
  have hf : AnalyticAt ℂ f z := h₁.mul h₂
  have hnot : analyticOrderAt f z ≠ ⊤ := by
    change analyticOrderAt (χ.LFunction * ((χ * χ₁).LFunction ∘
      fun s => s + ((1 - β : ℝ) : ℂ))) z ≠ ⊤
    rw [analyticOrderAt_mul h₁ h₂]
    have hL₁ : analyticOrderAt χ.LFunction z ≠ ⊤ := by
      rcases eq_or_ne z 1 with rfl | hz₁
      · rw [analyticOrderAt_eq_zero.mpr (Or.inr (DirichletCharacter.LFunction_apply_one_ne_zero hχ))]
        simp
      · exact analyticOrderAt_LFunction_ne_top χ hz₁
    have hL₂ : analyticOrderAt ((χ * χ₁).LFunction ∘ fun s => s + ((1 - β : ℝ) : ℂ)) z ≠ ⊤ := by
      rw [analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)]
      exact analyticOrderAt_LFunction_ne_top (χ * χ₁) hz₂
    rw [ne_eq, ENat.add_eq_top, not_or]
    exact ⟨hL₁, hL₂⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnot
  have horder : meromorphicOrderAt f z = (n : ℤ) := by
    rw [hf.meromorphicOrderAt_eq, ← hn]
    simp
  simpa [analyticOrderNatAt, ← hn] using
    knapowski_kernel_logDeriv_residue α hα ρ z hρ r hf.meromorphicAt horder

/-- Knapowski 1962, page 172 display 4.1. The shifted principal factor
has a simple pole. -/
private theorem principal_character_order_one {m : ℕ} [NeZero m] :
    meromorphicOrderAt (DirichletCharacter.LFunctionTrivChar m) (1 : ℂ) = (-1 : ℤ) := by
  let E : ℂ → ℂ := fun s => ∏ p ∈ m.primeFactors, (1 - (p : ℂ) ^ (-s))
  have hE : AnalyticAt ℂ E (1 : ℂ) := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    exact analyticAt_const.sub (analyticAt_const.cpow analyticAt_id.neg
      (Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hEne : E 1 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    rw [cpow_neg_one]
    have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpc : (p : ℂ) ≠ 1 := by exact_mod_cast hp1.ne'
    intro h
    have he := sub_eq_zero.mp h
    apply hpc
    calc (p : ℂ) = 1 * (p : ℂ) := (one_mul _).symm
        _ = (p : ℂ)⁻¹ * (p : ℂ) := by rw [← he]
        _ = 1 := inv_mul_cancel₀ hp0
  have hEq : DirichletCharacter.LFunctionTrivChar m =ᶠ[𝓝[≠] (1 : ℂ)] E * riemannZeta := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs
  rw [meromorphicOrderAt_congr hEq, meromorphicOrderAt_mul_of_ne_zero hE hEne]
  exact LeanLab.PNTPort.ExplicitPsi1.order_zeta_one

/-- LEAF. Class EASY. Knapowski 1962, page 172 display 4.1. A simple
exceptional zero of a real nonprincipal character cancels the pole of its
shifted principal factor. The omitted point contributes residue zero. -/
theorem knapowski_exceptional_residue_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (hreal : χ * χ = 1)
    (β α : ℝ) (hβ : β < 1) (hα : 0 < α) (ρ : ℂ) (hρ : ρ.re < 1) (r : ℕ)
    (hsimple : analyticOrderNatAt χ.LFunction (β : ℂ) = 1) :
    residue (fun s => kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (s - ρ) ^ r *
      logDeriv (fKnap1129 χ χ (1 - β)) s) (β : ℂ) = 0 := by
  have hβ₁ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hA := analyticAt_LFunction χ (s := (β : ℂ)) (Or.inr hχ)
  have hshift : (β : ℂ) + ((1 - β : ℝ) : ℂ) = 1 := by push_cast; ring
  have hshiftA : AnalyticAt ℂ (fun s : ℂ => s + ((1 - β : ℝ) : ℂ)) (β : ℂ) := by fun_prop
  let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar m ∘ fun s => s + ((1 - β : ℝ) : ℂ)
  have hG : MeromorphicAt G (β : ℂ) := ((meromorphicAt_LFunction (1 : DirichletCharacter ℂ m)
    ((β : ℂ) + ((1 - β : ℝ) : ℂ))).comp_analyticAt
      (g := fun s : ℂ => s + ((1 - β : ℝ) : ℂ)) hshiftA)
  have hGo : meromorphicOrderAt G (β : ℂ) = (-1 : ℤ) := by
    dsimp only [G]
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero hshiftA (by simp), hshift]
    exact principal_character_order_one
  have hLo : meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) := by
    simpa [mult, hsimple] using order_LFunction_of_ne_one χ hβ₁
  have heq : fKnap1129 χ χ (1 - β) = χ.LFunction * G := by
    funext s
    simp [fKnap1129, hreal, G, DirichletCharacter.LFunctionTrivChar]
  have horder : meromorphicOrderAt (fKnap1129 χ χ (1 - β)) (β : ℂ) = (0 : ℤ) := by
    rw [heq, meromorphicOrderAt_mul hA.meromorphicAt hG, hLo, hGo]
    norm_num
  simpa using knapowski_kernel_logDeriv_residue α hα ρ (β : ℂ) hρ r
    (heq ▸ hA.meromorphicAt.mul hG) horder


/-- LEAF. Class EASY. Knapowski 1962, pages 172 and 173, displays 4.1 and 4.2.
The lower bound follows from the signed residue expansion and the proved
left-line integral estimate. CONDITIONAL ON the convergent residue expansion. -/
theorem knapowski_display42_of_residue_expansion
    (hExpansion : ∀ c₁₂ α : ℝ, 12 ≤ c₁₂ → 1 < α → ∃ c₀ K : ℝ, 0 < c₀ ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β : ℝ),
        K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β → β < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ : ℂ, ρ ≠ (β : ℂ) → fKnap1129 χ₁ χ (1 - β) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r →
          let g : ℝ → ℂ := fun t =>
            let w : ℂ := ((-1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
            kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) w ^ r *
              logDeriv (fKnap1129 χ₁ χ (1 - β)) (ρ + w)
          Summable (fun z : ℂ => (zerosKnap1129 χ₁ χ β).indicator
            (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) *
              ‖aKnap1129 α ρ z‖ ^ r) z) ∧
          JrKnap1129 χ₁ χ (1 - β) α ρ r =
            -zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r -
              ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, g t) :
    type_of% @leaf_knapowski_display41_42_1129 := by
  intro c₁₂ α hc hα
  obtain ⟨c₀, K, hc₀, h⟩ := hExpansion c₁₂ α hc hα
  obtain ⟨K₁, hK₁, hLeft⟩ := KnapowskiLeftLogDeriv.knapowski_left_integral_error
  let c' := min c₀ (Real.log 2 / 4)
  refine ⟨c', max K K₁, lt_min hc₀ (div_pos (Real.log_pos (by norm_num)) (by norm_num)), ?_⟩
  intro m hm χ₁ χ β hK hβlo hβ hχ₁ hquad hz hχ ρ hne hρzero hρlo hρ r hr hrl
  let : NeZero m := hm
  have hK₀ : K ≤ (m : ℝ) := (le_max_left _ _).trans hK
  have hK' : K₁ ≤ (m : ℝ) := (le_max_right _ _).trans hK
  have hm₂ : (2 : ℝ) ≤ m := hK₁.trans hK'
  have hlog : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm₂
  have hpos : 0 < Real.log m := (Real.log_pos (by norm_num)).trans_le hlog
  have hbeta : 1 - c₀ / Real.log m < β := by
    have hd := div_le_div_of_nonneg_right (min_le_left c₀ (Real.log 2 / 4)) hpos.le
    change 1 - min c₀ (Real.log 2 / 4) / Real.log m < β at hβlo
    linarith
  have hgap : 1 - β ≤ 1 / 4 := by
    have hd : c' / Real.log m ≤ 1 / 4 := by
      rw [div_le_iff₀ hpos]
      have hsmall : c' ≤ Real.log 2 / 4 := min_le_right _ _
      linarith
    linarith
  obtain ⟨hsum, he⟩ := h m hm χ₁ χ β hK₀ hbeta hβ hχ₁ hquad hz hχ ρ hne hρzero hρlo hρ r hr hrl
  have hI := (hLeft m hK' χ₁ χ (1 - β) α c₁₂ ρ r (sub_nonneg.mpr hβ.le) hgap hα hc
    hρlo hρ (by omega) hrl).2
  let E : ℂ := ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) w ^ r *
      logDeriv (fKnap1129 χ₁ χ (1 - β)) (ρ + w)
  let J := JrKnap1129 χ₁ χ (1 - β) α ρ r
  let Z := zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r
  change J = -Z - E at he
  have hzEq : Z = -J - E := by linear_combination he
  change ‖E‖ ≤ (1 / α) ^ r at hI
  rw [div_pow, one_pow] at hI
  refine ⟨hsum, ?_⟩
  change ‖Z‖ - 1 / α ^ r ≤ ‖J‖
  have hb : ‖Z‖ ≤ ‖J‖ + ‖E‖ := by
    rw [hzEq]
    simpa using norm_sub_le (-J) E
  linarith

/-- Knapowski 1962, page 173. The residue coefficient is continuous at the
center and decays inversely with height in the zero strip. -/
private theorem knapowski_coefficient_height_decay (α : ℝ) (hα : 0 < α) (ρ : ℂ) (hρ : ρ.re < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 1 →
      ‖aKnap1129 α ρ z‖ ≤ C / (1 + |z.im|) := by
  classical
  let B := α / (1 - ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ)
  have hA : 2 * α / (1 - ρ.re) = 2 * B := by dsimp [B]; ring
  have hCont : Continuous (aKnap1129 α ρ) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rw [continuousAt_iff_punctured_nhds]
    refine (knapowski_kernel_tendsto α hα ρ z hρ).congr' ?_
    have havoid : ∀ᶠ s in 𝓝[≠] z, s ≠ ρ := by
      rcases eq_or_ne z ρ with rfl | h
      · exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
    filter_upwards [havoid] with s hs
    simp [aKnap1129, hs]
  let T := 1 + |ρ.im|
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hball : IsCompact (Metric.closedBall (0 : ℂ) (3 * T)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hball.exists_bound_of_continuousOn hCont.continuousOn
  let D := max 1 M * (1 + 2 * T) + 4 * Real.exp (3 * α) / B
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro z hz₀ hz₁
  have hden : 0 < 1 + |z.im| := by positivity
  by_cases hshort : |z.im| ≤ 2 * T
  · have hnorm : ‖z‖ ≤ 3 * T := by
      have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, hz₁⟩
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hMb := hM z (Metric.mem_closedBall.mpr (by simpa using hnorm))
    rw [le_div_iff₀ hden]
    calc _ ≤ max 1 M * (1 + 2 * T) :=
          mul_le_mul (hMb.trans (le_max_right _ _)) (by linarith) hden.le (by positivity)
      _ ≤ D := le_add_of_nonneg_right (by positivity)
  · have hlong : 2 * T < |z.im| := lt_of_not_ge hshort
    let w := z - ρ
    have him : |z.im| ≤ |w.im| + |ρ.im| := by
      have h := abs_add_le (z.im - ρ.im) ρ.im
      simpa [w] using h
    have hw₁ : 1 ≤ |w.im| := by dsimp [T] at hlong; linarith
    have hw₂ : 1 + |z.im| ≤ 4 * |w.im| := by dsimp [T] at hlong; linarith
    have hwne : w ≠ 0 := fun h => by rw [h] at hw₁; norm_num at hw₁
    have hzρ : z ≠ ρ := fun h => hwne (sub_eq_zero.mpr h)
    have hx := hz₁
    have hxr : w.re ≤ 1 - ρ.re := by simp only [w, sub_re]; linarith
    have href : 2 * B * w.re + B * |w.re| ≤ 3 * α := by
      by_cases hp : 0 ≤ w.re
      · rw [abs_of_nonneg hp]
        have h := mul_le_mul_of_nonneg_left hxr hB.le
        have heq : B * (1 - ρ.re) = α := by dsimp [B]; field_simp
        linarith
      · rw [abs_of_nonpos (le_of_not_ge hp)]
        have h := mul_nonpos_of_nonneg_of_nonpos hB.le (le_of_not_ge hp)
        linarith
    have hN : ‖Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))‖ ≤
        2 * Real.exp (B * |w.re|) := by
      calc _ ≤ ‖Complex.exp ((B : ℂ) * w)‖ + ‖Complex.exp (-((B : ℂ) * w))‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, two_mul]
          apply add_le_add <;> apply Real.exp_le_exp.mpr
          · exact mul_le_mul_of_nonneg_left (le_abs_self _) hB.le
          · rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_le_abs _) hB.le
    have hwNorm : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hRaw : ‖aKnap1129 α ρ z‖ ≤ Real.exp (3 * α) / (B * |w.im|) := by
      rw [aKnap1129, if_neg hzρ, hA]
      change ‖Complex.exp (((2 * B : ℝ) : ℂ) * w) *
          ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) / (2 * (B : ℂ) * w))‖ ≤ _
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hB.le, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      calc _ ≤ Real.exp (2 * B * w.re) * (2 * Real.exp (B * |w.re|) / (2 * B * |w.im|)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div₀ (by positivity) hN (by positivity)
              (mul_le_mul_of_nonneg_left hwNorm (by positivity))
        _ = Real.exp (2 * B * w.re + B * |w.re|) / (B * |w.im|) := by rw [Real.exp_add]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr href) (by positivity)
    rw [le_div_iff₀ hden]
    calc _ ≤ (Real.exp (3 * α) / (B * |w.im|)) * (4 * |w.im|) :=
      mul_le_mul hRaw hw₂ hden.le (by positivity)
      _ = 4 * Real.exp (3 * α) / B := by
        have hne : |w.im| ≠ 0 := by linarith
        field_simp
      _ ≤ D := le_add_of_nonneg_left (by positivity)

/-- Knapowski 1962, page 172 display 4.1. The unit-height count and
inverse-square decay give a summable numerical majorant. -/
private theorem log_height_square_summable (m : ℕ) [NeZero m] :
    Summable fun n : ℕ => Real.log ((m : ℝ) * ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left (2 * (3 * (m : ℝ)) ^ (1 / 2 : ℝ)))
  · intro n
    exact div_nonneg (Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  · intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hR : (m : ℝ) * ((n : ℝ) + 3) ≤ (3 * (m : ℝ)) * ((n : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hlog : Real.log ((m : ℝ) * ((n : ℝ) + 3)) ≤
        2 * (3 * (m : ℝ)) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      refine (Real.log_le_rpow_div (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
      have hh := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by positivity) hn.le] at hh
      linarith
    refine (div_le_div_of_nonneg_right hlog (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 1 / 2 + 3 / 2 by norm_num,
      Real.rpow_add hn]
    have hn' : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    field_simp

/-- LEAF. Class MEDIUM. Knapowski 1962, pages 172 and 173, displays 4.1
and 4.2. The residue series is absolutely summable in the full zero strip. -/
theorem knapowski_residue_series_summable {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β α : ℝ) (hβ : β < 1) (hα : 0 < α)
    (ρ : ℂ) (hρ : ρ.re < 1) (r : ℕ) (hr : 2 ≤ r) :
    Summable (fun z : ℂ => (zerosKnap1129 χ₁ χ β).indicator
      (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z) := by
  classical
  obtain ⟨A, hA, hCnt⟩ := KnapowskiSquareCount.knapowski_product_unit_height_order_bound
  obtain ⟨B, hB, hDecay⟩ := knapowski_coefficient_height_decay α hα ρ hρ
  let Z := zerosKnap1129 χ₁ χ β
  let w : ℂ → ℝ := fun z => analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z
  let f : ℂ → ℝ := Z.indicator (fun z => w z * ‖aKnap1129 α ρ z‖ ^ r)
  let g : ℕ → ℝ := fun n => 2 * A * B ^ r *
    (Real.log ((m : ℝ) * ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ 2)
  have hg : Summable g := (log_height_square_summable m).mul_left _
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hgpos (n : ℕ) : 0 ≤ g n := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) * ((n : ℝ) + 3) by
      nlinarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [g]; positivity
  have hf (z : ℂ) : 0 ≤ f z := Set.indicator_nonneg (fun _ _ => by dsimp [w]; positivity) _
  refine summable_of_sum_le (c := ∑' n, g n) hf ?_
  intro S
  let j : ℂ → ℕ := fun z => ⌊|z.im|⌋₊
  let N := S.sup j + 1
  have hmaps : ∀ z ∈ S, j z ∈ Finset.range N := by
    intro z hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := j) hz))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum ?_).trans (hg.sum_le_tsum _ (fun n _ => hgpos n))
  intro n _
  let R := S.filter (fun z => j z = n)
  let F := R.filter (fun z => z ∈ Z)
  have hfilter : (∑ z ∈ R, f z) = ∑ z ∈ F, w z * ‖aKnap1129 α ρ z‖ ^ r := by
    simp [F, Finset.sum_filter, f, Set.indicator]
  change (∑ z ∈ R, f z) ≤ g n
  rw [hfilter]
  have hF (z : ℂ) (hz : z ∈ F) : z ∈ Z ∧ (n : ℝ) ≤ |z.im| ∧ |z.im| ≤ (n : ℝ) + 1 := by
    obtain ⟨hzR, hzZ⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hj⟩ := Finset.mem_filter.mp hzR
    change ⌊|z.im|⌋₊ = n at hj
    exact ⟨hzZ, by simpa [hj] using Nat.floor_le (abs_nonneg z.im),
      by simpa [hj] using (Nat.lt_floor_add_one |z.im|).le⟩
  have hlog (t : ℝ) (ht : |t| ≤ (n : ℝ) + 1) :
      Real.log ((m : ℝ) * (|t| + 2)) ≤ Real.log ((m : ℝ) * ((n : ℝ) + 3)) := by
    apply Real.log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  have hplus : ∑ z ∈ F.filter (fun z => 0 ≤ z.im), w z ≤
      A * Real.log ((m : ℝ) * ((n : ℝ) + 3)) := by
    have h := hCnt m χ₁ χ hχ β hβ ((n : ℝ) + 1 / 2) (F.filter (fun z => 0 ≤ z.im)) (by
      intro z hz
      obtain ⟨hzF, hzI⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzZ, hlo, hhi⟩ := hF z hzF
      rw [abs_of_nonneg hzI] at hlo hhi
      exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    apply h.trans
    apply mul_le_mul_of_nonneg_left (hlog _ _) hA.le
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hminus : ∑ z ∈ F.filter (fun z => ¬ 0 ≤ z.im), w z ≤
      A * Real.log ((m : ℝ) * ((n : ℝ) + 3)) := by
    have h := hCnt m χ₁ χ hχ β hβ (-((n : ℝ) + 1 / 2)) (F.filter (fun z => ¬ 0 ≤ z.im)) (by
      intro z hz
      obtain ⟨hzF, hzI⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzZ, hlo, hhi⟩ := hF z hzF
      rw [abs_of_nonpos (le_of_not_ge hzI)] at hlo hhi
      exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    apply h.trans
    apply mul_le_mul_of_nonneg_left (hlog _ _) hA.le
    rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have hmass : ∑ z ∈ F, w z ≤ 2 * A * Real.log ((m : ℝ) * ((n : ℝ) + 3)) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => 0 ≤ z.im), two_mul, add_mul]
    exact add_le_add hplus hminus
  have hterm (z : ℂ) (hz : z ∈ F) : ‖aKnap1129 α ρ z‖ ^ r ≤ B ^ r / ((n : ℝ) + 1) ^ 2 := by
    obtain ⟨⟨hzβ, hRe, hz₀⟩, hheight, _⟩ := hF z hz
    have hRe' : z.re ≤ 1 := by
      by_contra h
      have h₁ := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (le_of_not_ge h)
      have hs : 1 < (z + ((1 - β : ℝ) : ℂ)).re := by simp only [add_re, ofReal_re]; linarith [lt_of_not_ge h]
      have hne : z + ((1 - β : ℝ) : ℂ) ≠ 1 := by
        intro he
        have hRe := congrArg Complex.re he
        simp only [add_re, ofReal_re, one_re] at hRe
        simp only [add_re, ofReal_re] at hs
        linarith
      have h₂ := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ * χ₁) (Or.inr hne) hs.le
      exact mul_ne_zero h₁ h₂ hz₀
    have h := pow_le_pow_left₀ (norm_nonneg _) (hDecay z hRe.le hRe') r
    rw [div_pow] at h
    refine h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    calc
      ((n : ℝ) + 1) ^ 2 ≤ (1 + |z.im|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ (1 + |z.im|) ^ r := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hr
  calc
    _ ≤ ∑ z ∈ F, w z * (B ^ r / ((n : ℝ) + 1) ^ 2) := by
      exact Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hterm z hz) (by dsimp [w]; positivity))
    _ ≤ (2 * A * Real.log ((m : ℝ) * ((n : ℝ) + 3))) * (B ^ r / ((n : ℝ) + 1) ^ 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by dsimp [g]; ring

/-- LEAF. Class MEDIUM. Knapowski 1962, pages 172 and 173, displays 4.1
and 4.2. The residue series and left-line error have proofs.
CONDITIONAL ON the signed contour identity. -/
theorem knapowski_display42_of_signed_identity
    (hIdentity : ∀ c₁₂ α : ℝ, 12 ≤ c₁₂ → 1 < α → ∃ c₀ K : ℝ, 0 < c₀ ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β : ℝ),
        K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β → β < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ : ℂ, ρ ≠ (β : ℂ) → fKnap1129 χ₁ χ (1 - β) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r →
          let g : ℝ → ℂ := fun t =>
            let w : ℂ := ((-1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
            kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) w ^ r *
              logDeriv (fKnap1129 χ₁ χ (1 - β)) (ρ + w)
          JrKnap1129 χ₁ χ (1 - β) α ρ r =
            -zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r -
              ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, g t) :
    type_of% @leaf_knapowski_display41_42_1129 := by
  apply knapowski_display42_of_residue_expansion
  intro c₁₂ α hc hα
  obtain ⟨c₀, K, h₀, h⟩ := hIdentity c₁₂ α hc hα
  refine ⟨c₀, K, h₀, ?_⟩
  intro m hm χ₁ χ β hK hβlo hβ hχ₁ hq hz hχ ρ hne hρzero hρlo hρ r hr hrl
  let : NeZero m := hm
  exact ⟨knapowski_residue_series_summable χ₁ χ hχ β α hβ (by linarith) ρ hρ r (by omega),
    h m hm χ₁ χ β hK hβlo hβ hχ₁ hq hz hχ ρ hne hρzero hρlo hρ r hr hrl⟩

end LeanLab.ExceptionalSet.UpJ200.KnapowskiContourResidues

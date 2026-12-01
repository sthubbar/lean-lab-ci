import LeanLab.HelfgottMajor.SPLIT_S1_backlund_K1_rect
import LeanLab.HelfgottMajor.ZetaRealSegment1123

/-!
The xi factorization used to count zeta zeros in Helfgott Part I pages 72 and 73.
Mathlib supplies the divisor factorization. The finished theorem uses the sealed rectangle type.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund746
open Complex Filter Set Topology
open ZeroCount1623

/-- Extract the finitely many analytic zeros using the Mathlib divisor. -/
private theorem analytic_factor_finset {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hfiniteOrder : ∀ z, analyticOrderAt F z ≠ ⊤) (Z : Finset ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hZU : (Z : Set ℂ) ⊆ U) (hzeros : ∀ z ∈ U, F z = 0 ↔ z ∈ Z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, F z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt F ρ) * g z := by
  classical
  have hFU : AnalyticOnNhd ℂ F U := fun z _ => hF z
  let D := MeromorphicOn.divisor F U
  have hD z (hz : z ∈ U) : D z = (analyticOrderNatAt F z : ℤ) := by
    rw [show D z = MeromorphicOn.divisor F U z by rfl, MeromorphicOn.AnalyticOnNhd.divisor_apply hFU hz,
      ← Nat.cast_analyticOrderNatAt (hfiniteOrder z)]
    rfl
  have hDout z (hz : z ∉ Z) : D z = 0 := by
    by_cases hzU : z ∈ U
    · have hne : F z ≠ 0 := fun h => hz ((hzeros z hzU).mp h)
      have ho := (hF z).analyticOrderAt_eq_zero.mpr hne
      rw [hD z hzU, analyticOrderNatAt, ho]
      rfl
    · simp [D, hzU]
  have hDs : D.support ⊆ (Z : Set ℂ) := by
    intro z hz
    by_contra hn
    exact hz (hDout z hn)
  obtain ⟨g, hg, hgn, heq⟩ := hFU.meromorphicOn.extract_zeros_poles
    (fun z => by
      rw [(hF z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hfiniteOrder z)]
      simp)
    (Z.finite_toSet.subset hDs)
  let P (z : ℂ) := ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt F ρ
  have hP : AnalyticOnNhd ℂ P U :=
    Z.analyticOnNhd_fun_prod (fun ρ _ => fun z _ => ((analyticAt_id.sub analyticAt_const).pow _))
  have hrewrite : (∏ᶠ ρ, (· - ρ) ^ D ρ : ℂ → ℂ) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := Z) (by
      intro z hz
      by_contra hn
      exact hz (by simp [hDout z hn]))]
    ext z
    rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun ρ hρ => ?_
    simp [hD ρ (hZU hρ)]
  change F =ᶠ[codiscreteWithin U] (∏ᶠ ρ, (· - ρ) ^ D ρ) • g at heq
  rw [hrewrite] at heq
  refine ⟨g, hg.differentiableOn, fun z hz => hgn ⟨z, hz⟩, fun z hz => ?_⟩
  have H := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq z hz
  have hnear : F =ᶠ[𝓝[≠] z] P • g := by
    filter_upwards [H, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw hwU
    exact hw hwU
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hF z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hP.mul hg) z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hnear

/-- The entire xi function obtained by canceling the poles of the completed zeta function. -/
private noncomputable abbrev entireXi : ℂ → ℂ :=
  fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- The completed xi function extends to an entire function. -/
private theorem xi_analytic (s : ℂ) : AnalyticAt ℂ entireXi s := by
  have : AnalyticAt ℂ completedRiemannZeta₀ s := (differentiable_completedZeta₀.analyticAt s)
  unfold entireXi
  fun_prop

/-- The entire extension agrees with the displayed formula away from its two punctures in the rectangle neighborhood. -/
private theorem xi_eq_inline {s : ℂ} (hre : -2 < s.re) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    entireXi s = (s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) := by
  have hΓ : Gamma (s / 2) ≠ 0 := by
    refine Gamma_ne_zero fun n hn => ?_
    cases n with
    | zero =>
      have hh : s / 2 = 0 := by simpa using hn
      exact h0 ((div_eq_zero_iff.mp hh).resolve_right (by norm_num))
    | succ n =>
      have hh := congrArg Complex.re hn
      simp only [div_ofNat_re, neg_re, add_re, natCast_re, Nat.cast_succ, one_re] at hh
      have hn0 := Nat.cast_nonneg (α := ℝ) n
      linarith
  have hπ : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  dsimp only [entireXi]
  rw [riemannZeta_eq_completedRiemannZeta₀ h0]
  have h' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

/-- The entire extension satisfies the xi reflection symmetry. -/
private theorem xi_reflection (s : ℂ) : entireXi (1 - s) = entireXi s := by
  simp only [entireXi, completedRiemannZeta₀_one_sub]
  ring

/-- The zeros of the entire extension are exactly the nontrivial zeta zeros. -/
private theorem xi_zero_iff (s : ℂ) : entireXi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have nonzeroRight (w : ℂ) (hw : 1 ≤ w.re) : entireXi w ≠ 0 := by
    by_cases h1 : w = 1
    · subst w
      norm_num [entireXi]
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
    rw [xi_eq_inline (by linarith) hw0 h1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hw0 (sub_ne_zero.mpr h1)) (by norm_num))
        (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))))
        (Gamma_ne_zero_of_re_pos (by simp only [div_ofNat_re]; linarith)))
      (riemannZeta_ne_zero_of_one_le_re hw)
  by_cases hs0 : 0 < s.re
  · by_cases hs1 : s.re < 1
    · have h0 : s ≠ 0 := by intro h; simp [h] at hs0
      have h1 : s ≠ 1 := by intro h; simp [h] at hs1
      rw [xi_eq_inline (by linarith) h0 h1]
      have hfac : s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
          (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))))
          (Gamma_ne_zero_of_re_pos (by simp only [div_ofNat_re]; linarith))
      simp [hfac, hs0, hs1]
    · simp [hs1, nonzeroRight s (le_of_not_gt hs1)]
  · have hs' : 1 ≤ (1 - s).re := by simp; linarith
    have hh : entireXi s ≠ 0 := by rw [← xi_reflection]; exact nonzeroRight (1 - s) hs'
    simp [hs0, hh]

/-- The entire extension and zeta have equal analytic orders in the open strip. -/
private theorem xi_order_eq {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderNatAt entireXi s = analyticOrderNatAt riemannZeta s := by
  let A (w : ℂ) := w * (w - 1) / 2 * (Real.pi : ℂ) ^ (-w / 2) * Gamma (w / 2)
  have h0 : s ≠ 0 := by intro h; simp [h] at hs0
  have h1 : s ≠ 1 := by intro h; simp [h] at hs1
  have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hga : AnalyticAt ℂ (fun w : ℂ => Gamma (w / 2)) s := by
    have hdiff : DifferentiableOn ℂ Gamma {w | 0 < w.re} := by
      intro w hw
      apply (differentiableAt_Gamma w _).differentiableWithinAt
      intro n hn
      have hwr := congrArg Complex.re hn
      simp only [neg_re, natCast_re] at hwr
      have hn0 := Nat.cast_nonneg (α := ℝ) n
      change 0 < w.re at hw
      linarith
    exact ((hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re)) _
      (by simp only [Set.mem_ofPred_eq, div_ofNat_re]; positivity)).comp (by fun_prop)
  have hpow : AnalyticAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
    have hpow' : (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) =
        fun w => Complex.exp (Complex.log (Real.pi : ℂ) * (-w / 2)) := by
      funext w
      rw [cpow_def_of_ne_zero hpio]
    rw [hpow']
    fun_prop
  have hA : AnalyticAt ℂ A s := by dsimp [A]; fun_prop
  have hA0 : A s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
      (cpow_ne_zero_iff.mpr (Or.inl hpio)))
      (Gamma_ne_zero_of_re_pos (by simp only [div_ofNat_re]; linarith))
  have heq : entireXi =ᶠ[𝓝 s] A * riemannZeta := by
    have hh : ∀ᶠ w : ℂ in 𝓝 s, -2 < w.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (show -2 < s.re by linarith)
    filter_upwards [hh, eventually_ne_nhds h0, eventually_ne_nhds h1] with w hw hw0 hw1
    exact xi_eq_inline hw hw0 hw1
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hA (analyticOn_riemannZeta s h1),
    hA.analyticOrderAt_eq_zero.mpr hA0, zero_add]

/-- Zeta is nonzero on the open real segment of the critical strip.
This supplies the bottom edge condition in Helfgott Part I pages 72 and 73. -/
theorem zeta_ne_zero_of_real_wired {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 :=
  ZetaRealSegment1123.zeta_ne_zero_of_real h0 h1

/-- The entire xi function factors near the counting rectangle into its finite zero factors
and a nonvanishing holomorphic factor. See Helfgott Part I pages 72 and 73. -/
theorem xi_rect_factor_wired {T : ℝ} (_hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            (s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  classical
  let S : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T}
  have hS : S.Finite := (stripZeros_finite (1 : DirichletCharacter ℂ 1) T).subset (by
    intro ρ hρ
    obtain ⟨hz, h0, h1, hi, ht⟩ := hρ
    exact ⟨by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz,
      h0, h1, by rw [abs_of_pos hi]; exact ht.le⟩)
  let Z := hS.toFinset
  have hZ ρ : ρ ∈ Z ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T := hS.mem_toFinset
  have hXi0 : entireXi 0 ≠ 0 := by norm_num [entireXi]
  have hfiniteOrder (s : ℂ) : analyticOrderAt entireXi s ≠ ⊤ :=
    (show AnalyticOnNhd ℂ entireXi univ from fun z _ => xi_analytic z).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ 0) (mem_univ s)
      (by rw [(xi_analytic 0).analyticOrderAt_eq_zero.mpr hXi0]; simp)
  let V : Set ℂ := {s | entireXi s ≠ 0 ∨ s ∈ Z}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    rcases hs with hn | hz
    · have hnear := (xi_analytic s).continuousAt.tendsto.eventually_ne hn
      filter_upwards [hnear] with w hw using Or.inl hw
    · have hnear := (xi_analytic s).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun he => hfiniteOrder s (analyticOrderAt_eq_top.mpr he))
      filter_upwards [eventually_nhdsWithin_iff.mp hnear] with w hw
      by_cases he : w = s
      · exact Or.inr (he ▸ hz)
      · exact Or.inl (hw he)
  let U := V ∩ {s : ℂ | -2 < s.re}
  have hU : IsOpen U := hV.inter (isOpen_lt continuous_const continuous_re)
  have hZU : (Z : Set ℂ) ⊆ U := by
    intro s hs
    exact ⟨Or.inr hs, by have := ((hZ s).mp hs).2.1; change -2 < s.re; linarith⟩
  have hzeros (s : ℂ) (hs : s ∈ U) : entireXi s = 0 ↔ s ∈ Z := by
    constructor
    · intro h
      exact hs.1.resolve_left (not_not_intro h)
    · intro h
      obtain ⟨hz, h0, h1, _, _⟩ := (hZ s).mp h
      exact (xi_zero_iff s).mpr ⟨hz, h0, h1⟩
  obtain ⟨g, hg, hg0, hfac⟩ := analytic_factor_finset xi_analytic hfiniteOrder Z U hU hZU hzeros
  refine ⟨Z, hZ, U, hU, ?_, g, hg, hg0, ?_⟩
  · intro s hs0 _ hs2 hs3
    refine ⟨?_, by change -2 < s.re; linarith⟩
    by_cases hn : entireXi s ≠ 0
    · exact Or.inl hn
    · obtain ⟨hz, h0, h1⟩ := (xi_zero_iff s).mp (not_ne_iff.mp hn)
      have him : 0 < s.im := by
        apply lt_of_le_of_ne hs2
        intro he
        have hall : s = (s.re : ℂ) := Complex.ext (by simp) (by simpa using he.symm)
        exact zeta_ne_zero_of_real_wired h0 h1 (hall ▸ hz)
      exact Or.inr ((hZ s).mpr ⟨hz, h0, h1, him, lt_of_le_of_ne hs3 (hord s hz h0 h1)⟩)
  · intro s hs hs0 hs1
    rw [← xi_eq_inline hs.2 hs0 hs1]
    rw [hfac s hs]
    congr 1
    exact Finset.prod_congr rfl fun ρ hρ => by
      obtain ⟨_, h0, h1, _, _⟩ := (hZ ρ).mp hρ
      rw [xi_order_eq h0 h1]

example : type_of% @zeta_ne_zero_of_real_wired =
    type_of% @SplitS1BacklundK1Rect.zeta_ne_zero_of_real := rfl

example : type_of% @xi_rect_factor_wired = type_of% @SplitS1BacklundK1Rect.xi_rect_factor := rfl

/-- Reflection in the functional equation preserves the order of zeta inside the strip.
Helfgott Part I page 72, the zero symmetry used in the count. -/
theorem zeta_order_one_sub {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderNatAt riemannZeta (1 - s) = analyticOrderNatAt riemannZeta s := by
  have href : entireXi ∘ (fun z : ℂ => 1 - z) = entireXi := funext xi_reflection
  have horder := analyticOrderAt_comp_of_deriv_ne_zero (f := entireXi)
    (g := fun z : ℂ => 1 - z) (z₀ := s) (by fun_prop) (by simp)
  rw [href] at horder
  have hleft : 0 < (1 - s).re := by simp; linarith
  have hright : (1 - s).re < 1 := by simp; linarith
  rw [← xi_order_eq hleft hright, ← xi_order_eq h0 h1]
  exact congrArg ENat.toNat horder.symm

#print axioms analytic_factor_finset
#print axioms xi_analytic
#print axioms xi_eq_inline
#print axioms xi_reflection
#print axioms xi_zero_iff
#print axioms xi_order_eq

end LeanLab.HelfgottMajor.Backlund746

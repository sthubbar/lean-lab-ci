import LeanLab.Linnik.ExplicitFormula.Residues
import LeanLab.Linnik.Decomp1532b2
import LeanLab.PNTPort.ExplicitPsi1.Merom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Knapowski 1962 pages 171 to 175, the near square and the local residue weights.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.KnapowskiKernel798

open Complex Set
open LeanLab.Linnik.ExplicitFormula (zeros_compact_finite_of_ne_one)

private theorem LFunction_zeros_in_compact {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {S : Set ℂ} (hS : IsCompact S) :
    {z | z ∈ S ∧ z ≠ 1 ∧ χ.LFunction z = 0}.Finite := by
  by_cases hχ : χ = 1
  · subst χ
    let L := DirichletCharacter.LFunctionTrivChar₁ m
    have hA : AnalyticOnNhd ℂ L univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ m)
    have hc := hA.preimage_zero_mem_codiscrete
      (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero m)
    refine (hS.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ S) hc)).subset ?_
    rintro z ⟨hz, hne, hzero⟩
    refine ⟨hz, ?_⟩
    change ¬ L z ∈ ({0}ᶜ : Set ℂ)
    rw [mem_compl_iff, not_not, mem_singleton_iff]
    dsimp [L]
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne]
    change (z - 1) * (1 : DirichletCharacter ℂ m).LFunction z = 0
    rw [hzero, mul_zero]
  · exact (zeros_compact_finite_of_ne_one hχ hS).subset fun z hz => ⟨hz.1, hz.2.2⟩

/-- LEAF. Class MEDIUM. Knapowski 1962 page 171 lemma iii and page 175
display 6.1. The near square contains finitely many zeros of the product,
and its centre zero is counted with positive multiplicity. -/
theorem near_square_finite_and_positive {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β : ℝ) (hβ : β < 1) (ρ : ℂ) (hρ : ρ ≠ (β : ℂ)) :
    let f : ℂ → ℂ := fun z => χ.LFunction z * (χ * χ₁).LFunction (z + ((1 - β : ℝ) : ℂ))
    let Z := {z : ℂ | z ≠ (β : ℂ) ∧ -1 / 2 < z.re ∧ f z = 0}
    let S := {z : ℂ | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1}
    f ρ = 0 → (Z ∩ S).Finite ∧ 1 ≤ analyticOrderNatAt f ρ := by
  dsimp only
  intro hz
  let S : Set ℂ :=
    {z : ℂ | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1}
  let d : ℝ := 1 - β
  let g : ℂ → ℂ := fun z => z + (d : ℂ)
  let f : ℂ → ℂ := fun z => χ.LFunction z * (χ * χ₁).LFunction (g z)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : 0 < d := by dsimp [d]; linarith
  have hne (z : ℂ) (h : z ≠ (β : ℂ)) : g z ≠ 1 := by
    intro he
    apply h
    dsimp [g, d] at he
    push_cast at he
    linear_combination he
  have hS : IsCompact S := by
    have hEq : S = Icc (1 - 2 * (1 - ρ.re)) 1 ×ℂ
        Icc (ρ.im - (1 - ρ.re)) (ρ.im + (1 - ρ.re)) := by
      ext z
      simp only [S, mem_ofPred_eq, mem_reProdIm, mem_Icc, abs_le]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc, hd⟩
        exact ⟨⟨hc, hd⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨ha, hb⟩, hc, hd⟩
        exact ⟨⟨by linarith, by linarith⟩, ha, hb⟩
    rw [hEq]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hFirst := LFunction_zeros_in_compact χ hS
  have hSecond := LFunction_zeros_in_compact (χ * χ₁) (hS.image hg)
  have hInj : Function.Injective g := fun x y h => add_right_cancel h
  have hBoth := hFirst.union (hSecond.preimage hInj.injOn)
  refine ⟨hBoth.subset ?_, ?_⟩
  · rintro z ⟨⟨hne', _, hzero⟩, hzS⟩
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl ⟨hzS, fun he => DirichletCharacter.LFunction_apply_one_ne_zero hχ (he ▸ h), h⟩
    · exact Or.inr ⟨⟨z, hzS, rfl⟩, hne z hne', h⟩
  have hdiff : DifferentiableOn ℂ f ({(β : ℂ)}ᶜ : Set ℂ) := by
    intro z hz'
    have hf := χ.differentiableAt_LFunction z (Or.inr hχ)
    have hG := (χ * χ₁).differentiableAt_LFunction (g z) (Or.inl (hne z hz'))
    have hg' : DifferentiableAt ℂ g z := by dsimp [g]; fun_prop
    exact (hf.mul (hG.comp z hg')).differentiableWithinAt
  have hA := hdiff.analyticOnNhd isOpen_compl_singleton
  have h2 : (2 : ℂ) ≠ (β : ℂ) := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
    linarith
  have h2ne : f 2 ≠ 0 := by
    change χ.LFunction 2 * (χ * χ₁).LFunction (g 2) ≠ 0
    refine mul_ne_zero
      (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
      ((χ * χ₁).LFunction_ne_zero_of_one_le_re (Or.inr (hne 2 h2)) ?_)
    change 1 ≤ (2 + d : ℝ)
    linarith
  have hconn : IsPreconnected ({(β : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) _).isPreconnected
  have h2ord : analyticOrderAt f 2 ≠ ⊤ := by
    rw [(hA 2 h2).analyticOrderAt_eq_zero.mpr h2ne]
    exact ENat.zero_ne_top
  have htop := hA.analyticOrderAt_ne_top_of_isPreconnected hconn h2 hρ h2ord
  have hzero := (hA ρ hρ).analyticOrderAt_ne_zero.mpr hz
  rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
  exact ⟨hzero, htop⟩

open Filter
open scoped Topology

/-- LEAF. Class EASY. Knapowski 1962 page 169, the shifted product, and
page 172 display 4.1. A simple zero in the first factor cancels the shifted
principal pole. The analytic extension is nonzero at the cancelled point. -/
theorem simple_zero_cancels_shifted_principal_pole (m : ℕ) [NeZero m]
    (f : ℂ → ℂ) (β : ℂ) (hf : AnalyticAt ℂ f β)
    (horder : analyticOrderAt f β = 1) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G β ∧ G β ≠ 0 ∧
      G =ᶠ[𝓝[≠] β] fun z => f z * (1 : DirichletCharacter ℂ m).LFunction (z + (1 - β)) := by
  obtain ⟨g, hg, hg₀, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp horder
  let L := DirichletCharacter.LFunctionTrivChar₁ m
  let T : ℂ → ℂ := fun z => z + (1 - β)
  have hT : T β = 1 := by dsimp [T]; ring
  have hGa : AnalyticAt ℂ (fun z => g z * L (T z)) β := by
    apply hg.mul
    apply ((DirichletCharacter.differentiable_LFunctionTrivChar₁ m).analyticAt (T β)).comp
    dsimp [T]
    fun_prop
  refine ⟨fun z => g z * L (T z), hGa, ?_, ?_⟩
  · change g β * L (T β) ≠ 0
    rw [hT]
    exact mul_ne_zero hg₀ (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero m)
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
  have hTne : T z ≠ 1 := by
    intro he
    apply (show z ≠ β from hne)
    dsimp [T] at he
    linear_combination he
  simp only [L, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hTne]
  change g z * ((T z - 1) * (1 : DirichletCharacter ℂ m).LFunction (T z)) =
    f z * (1 : DirichletCharacter ℂ m).LFunction (T z)
  rw [hz, pow_one, smul_eq_mul]
  dsimp [T]
  ring

private theorem continuous_filled_interval_factor (B : ℝ) (hB : 0 < B) :
    Continuous (fun w : ℂ => if w = 0 then 1 else
      (Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)) := by
  let N : ℂ → ℂ := fun w => Complex.exp (B * w) - Complex.exp (-(B * w))
  let Q : ℂ → ℂ := fun w => N w / (2 * B * w)
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have h₂B : (2 : ℂ) * B ≠ 0 := mul_ne_zero (by norm_num) hB'
  have hd : HasDerivAt (fun w : ℂ => (B : ℂ) * w) (B : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (B : ℂ)
  have hdN : HasDerivAt N (2 * (B : ℂ)) 0 := by
    convert hd.cexp.sub hd.neg.cexp using 1
    simp
    ring
  have hT : Tendsto Q (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have ht := hdN.tendsto_slope.div_const (2 * (B : ℂ))
    rw [div_self h₂B] at ht
    refine ht.congr' (Filter.Eventually.of_forall fun w => ?_)
    simp only [slope_def_field, N, Q, mul_zero, neg_zero, Complex.exp_zero, sub_self,
      sub_zero]
    rw [div_div, mul_comm w]
  have hAt0 : ContinuousAt (Function.update Q 0 1) 0 := continuousAt_update_same.mpr hT
  have hEq : (fun w : ℂ => if w = 0 then 1 else N w / (2 * B * w)) =
      Function.update Q 0 1 := by ext w; by_cases hw : w = 0 <;> simp [hw, Q]
  change Continuous (fun w : ℂ => if w = 0 then 1 else N w / (2 * B * w))
  rw [hEq]
  refine continuous_iff_continuousAt.mpr fun w => ?_
  by_cases hw : w = 0
  · simpa [hw] using hAt0
  · apply ContinuousAt.congr_of_eventuallyEq (f := Q)
    · dsimp [Q, N]
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact mul_ne_zero h₂B hw
    · filter_upwards [eventually_ne_nhds hw] with u hu
      rw [Function.update_of_ne hu]

/-- LEAF. Class MEDIUM. Knapowski 1962 pages 172 and 173, displays 4.1 and 4.2.
The residue limit is the zero multiplicity times the rth power of the
printed weight. The kernel factor at the central zero has value one. -/
theorem weighted_logDeriv_residue (f : ℂ → ℂ) (p ρ : ℂ) (hf : AnalyticAt ℂ f p)
    (n : ℕ) (horder : analyticOrderAt f p = n) (A B : ℝ) (hB : 0 < B) (r : ℕ) :
    let K : ℂ → ℂ := fun w => if w = 0 then 1 else
      Complex.exp (A * w) *
        ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))
    Tendsto (fun s : ℂ => (s - p) * (K (s - ρ) ^ r * logDeriv f s))
      (𝓝[≠] p) (𝓝 ((n : ℂ) * K (p - ρ) ^ r)) := by
  dsimp only
  let Q : ℂ → ℂ := fun w => if w = 0 then 1 else
    (Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)
  let K : ℂ → ℂ := fun w => if w = 0 then 1 else Complex.exp (A * w) *
    ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))
  have hK : K = fun w : ℂ => Complex.exp (A * w) * Q w := by
    ext w
    by_cases hw : w = 0 <;> simp [K, Q, hw]
  have hc : Continuous K := by
    rw [hK]
    exact (by fun_prop : Continuous (fun w : ℂ => Complex.exp (A * w))).mul
      (continuous_filled_interval_factor B hB)
  have hk : ContinuousAt (fun s : ℂ => K (s - ρ) ^ r) p :=
    ((hc.comp (by fun_prop : Continuous (fun s : ℂ => s - ρ))).pow r).continuousAt
  have hOrd : meromorphicOrderAt f p = ((n : ℕ) : ℤ) := by
    rw [hf.meromorphicOrderAt_eq, horder]
    simp
  have hRes := LeanLab.PNTPort.ExplicitPsi1.tendsto_mul_logDeriv_mero hf.meromorphicAt hOrd
  have ht := hRes.mul (hk.tendsto.mono_left nhdsWithin_le_nhds)
  change Tendsto (fun s : ℂ => (s - p) * (K (s - ρ) ^ r * logDeriv f s))
    (𝓝[≠] p) (𝓝 ((n : ℂ) * K (p - ρ) ^ r))
  have hl : (fun s : ℂ => (s - p) * (K (s - ρ) ^ r * logDeriv f s)) =
      (fun s : ℂ => ((s - p) * (deriv f s / f s)) * K (s - ρ) ^ r) := by
    funext s
    simp only [logDeriv_apply]
    ring
  rw [hl]
  simpa only [Int.cast_natCast] using ht

section RightHalfPlane

open ArithmeticFunction LeanLab.PNTPort.DirichletZF
open scoped ComplexOrder

private theorem logDeriv_L_le_zeta_real {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (s : ℂ) (x : ℝ) (hx : 1 < x) (hs : x ≤ s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv riemannZeta (x : ℂ)‖ := by
  have hsr := hx.trans_le hs
  have hxr : 1 < (x : ℂ).re := by simpa
  let a : ℕ → ℂ := fun n => χ n * (vonMangoldt n : ℂ)
  let b : ℕ → ℂ := fun n => (vonMangoldt n : ℂ)
  have ha : LSeriesSummable a s := χ.LSeriesSummable_twist_vonMangoldt hsr
  have hb : LSeriesSummable b (x : ℂ) := LSeriesSummable_vonMangoldt hxr
  have hterm (n : ℕ) : ‖LSeries.term a s n‖ ≤ (LSeries.term b (x : ℂ) n).re := by
    have h₁ : ‖a n‖ ≤ ‖b n‖ := by
      dsimp [a, b]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    have h₂ : ‖LSeries.term b (x : ℂ) n‖ = (LSeries.term b (x : ℂ) n).re :=
      (Complex.re_eq_norm.mpr (LSeries.term_nonneg (by
        change 0 ≤ (↑(vonMangoldt n) : ℂ)
        exact_mod_cast (vonMangoldt_nonneg (n := n))) x)).symm
    rw [← h₂]
    refine (LSeries.norm_term_le s h₁).trans (LSeries.norm_term_le_of_re_le_re b ?_ n)
    simpa
  have hsum : ‖LSeries a s‖ ≤ (LSeries b (x : ℂ)).re := by
    rw [LSeries, LSeries, Complex.re_tsum hb]
    exact (norm_tsum_le_tsum_norm ha.norm).trans (ha.norm.tsum_le_tsum hterm (Complex.reCLM.summable hb))
  have he : -logDeriv χ.LFunction s = LSeries a s := by
    rw [logDeriv_apply, ← neg_div]
    exact neg_logDeriv_eq_LSeries χ hsr
  have he' : LSeries b (x : ℂ) = -logDeriv riemannZeta (x : ℂ) := by
    rw [logDeriv_apply, ← neg_div]
    exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div hxr
  rw [he', ← he, norm_neg] at hsum
  exact hsum.trans ((Complex.re_le_norm _).trans_eq (norm_neg _))

/-- LEAF. Class MEDIUM. Knapowski 1962 page 171, lemma iii after display 2.6.
At real part one plus the half width, the product logarithmic derivative
has norm bounded by an absolute constant divided by the half width. -/
theorem shifted_product_logDeriv_right_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
      (d ω t : ℝ), 0 ≤ d → 0 < ω → ω ≤ 1 →
      ‖logDeriv (fun z => χ.LFunction z * (χ * χ₁).LFunction (z + (d : ℂ)))
        (((1 + ω : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / ω := by
  obtain ⟨A, hA, hnorm⟩ := LeanLab.Linnik.Decomp1532b2.norm_logDeriv_right_halfplane
  refine ⟨4 + 2 * A, by linarith, ?_⟩
  intro m _ χ₁ χ d ω t hd hω hω₁
  let u := min ω (1 / 2)
  let s : ℂ := ((1 + ω : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let g : ℂ → ℂ := fun z => z + (d : ℂ)
  have hu : 0 < u := lt_min hω (by norm_num)
  have huω : u ≤ ω := min_le_left _ _
  have hu₁ : u < 1 := (min_le_right _ (1 / 2)).trans_lt (by norm_num)
  have hInv : 1 / u ≤ 2 / ω := by
    apply (div_le_div_iff₀ hu hω).mpr
    rw [one_mul]
    dsimp [u]
    by_cases h : ω ≤ 1 / 2
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith
  have hζ : ‖logDeriv riemannZeta ((1 + u : ℝ) : ℂ)‖ ≤ 1 / u + A := by
    simpa only [logDeriv_apply, DirichletCharacter.LFunction_modOne_eq,
      ofReal_add, ofReal_one, ofReal_zero, mul_zero, add_zero] using
      hnorm 1 (1 : DirichletCharacter ℂ 1) 0 u ⟨hu, hu₁⟩
  have hs : s.re = 1 + ω := by simp [s, Complex.mul_re]
  have hg : (g s).re = 1 + ω + d := by simp [g, hs]
  have hs1 : 1 < s.re := by linarith
  have hg1 : 1 < (g s).re := by linarith
  have hdiff : HasDerivAt g 1 s := (hasDerivAt_id s).add_const (d : ℂ)
  have hsne : s ≠ 1 := by intro h; simp [h] at hs1
  have hgne : g s ≠ 1 := by intro h; simp [h] at hg1
  have hχ := χ.differentiableAt_LFunction s (Or.inl hsne)
  have hχ' := (χ * χ₁).differentiableAt_LFunction (g s) (Or.inl hgne)
  have hne := χ.LFunction_ne_zero_of_one_le_re (Or.inr hsne) hs1.le
  have hne' := (χ * χ₁).LFunction_ne_zero_of_one_le_re (Or.inr hgne) hg1.le
  change ‖logDeriv (χ.LFunction * ((χ * χ₁).LFunction ∘ g)) s‖ ≤ _
  rw [logDeriv_mul (f := χ.LFunction) (g := ((χ * χ₁).LFunction ∘ g))
    s hne hne' hχ (hχ'.comp s hdiff.differentiableAt),
    logDeriv_comp (f := (χ * χ₁).LFunction) (g := g) hχ' hdiff.differentiableAt,
    hdiff.deriv, mul_one]
  have hu1 : 1 < 1 + u := by linarith
  have hL := (logDeriv_L_le_zeta_real χ s (1 + u) hu1 (by linarith)).trans hζ
  have hL' := (logDeriv_L_le_zeta_real (χ * χ₁) (g s) (1 + u) hu1 (by linarith)).trans hζ
  have hAA : A ≤ A / ω := le_div_self (by linarith) hω hω₁
  calc
    _ ≤ ‖logDeriv χ.LFunction s‖ + ‖logDeriv (χ * χ₁).LFunction (g s)‖ := norm_add_le _ _
    _ ≤ (1 / u + A) + (1 / u + A) := add_le_add hL hL'
    _ ≤ (4 + 2 * A) / ω := by
      rw [add_div, mul_div_assoc, show (4 : ℝ) / ω = 2 / ω + 2 / ω by ring]
      linarith

end RightHalfPlane

end LeanLab.ExceptionalSet.KnapowskiKernel798

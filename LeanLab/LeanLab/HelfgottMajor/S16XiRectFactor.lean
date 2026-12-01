import LeanLab.HelfgottMajor.SPLIT_S1_backlund_K1_rect
import LeanLab.HelfgottMajor.ZetaRealSegment1123

/-!
# Proof of `SplitS1BacklundK1Rect.xi_rect_factor`, the factorization of xi near the rectangle

FABLE RESET BURST fable-20261129, session S16, step xi-rect-factor-p5.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62, the
argument principle step; the classical proof is Ahlfors, Complex analysis, chapter 5, section
3.2, and Titchmarsh, The theory of the Riemann zeta function, sections 2.1 and 9.3.
WAITING COPY: neither classical source has a copy in papers/.

The LEAF `xi_rect_factor` of the parent file asks for a finite set `Z`, the zeta zeros with
`0 < Re < 1` and `0 < Im < T`, an open `U` containing the closed rectangle with vertices
`-1, 2, 2 + iT, -1 + iT`, and a holomorphic zero free `h` on `U` with
`ξ s = ∏ (s - ρ)^(order of zeta at ρ) * h s` on `U` off `s = 0, 1`, where `ξ` is the inline xi
`s (s - 1)/2 π^(-s/2) Γ(s/2) ζ(s)`. It is PROVED here, with no new LEAF:

* `xiE s = (s (s - 1) Λ₀(s) + 1)/2`, with Mathlib's entire `completedRiemannZeta₀`, is the true
  entire xi of Titchmarsh 2.1; it satisfies `xiE (1 - s) = xiE s` and `xiE 1 = 1/2`, and
  `ζ(s) = xiE s * 2/(s (s - 1)) * (Γ_ℝ s)⁻¹` off `s = 0, 1`, `zeta_eq_xiE`.
* `entire_peel` and `entire_factor`, Ahlfors chapter 4 section 3.2: an entire function that is
  not identically zero is, for any finite set `Z`, the product of `(s - ρ)^(order at ρ)` over
  `Z` times an entire function that does not vanish on `Z`.
* `order_xiE_eq`: off `0`, `1` and the zeros of `Γ_ℝ`, the order of `xiE` at `ρ` is the order of
  zeta at `ρ`.
* `xiE` has no zero with `Re ≥ 1`, from Mathlib's `riemannZeta_ne_zero_of_one_le_re`, hence
  none with `Re ≤ 0` by the functional equation; a zero in the strip is a zeta zero, it is not
  real by `ZetaRealSegment1123.zeta_ne_zero_of_real`, PROVED on main, and it is not at height
  `T` by the hypothesis of the leaf.
* The open set is `U = {s | h s ≠ 0 ∧ -2 < Re s}`.

NOTE for the reviewer, a junk value point the parent file did not list: Mathlib has
`Gamma (-n) = 0`, so the inline `ξ` vanishes at `s = -2, -4, ...` while the true xi does not.
The leaf is still true as stated, because `U` only has to contain the rectangle, where
`Re s ≥ -1`; the open set chosen here stays to the right of `Re s = -2` for that reason.

The second LEAF of the parent file, `zeta_ne_zero_of_real`, is the statement PROVED on main as
`ZetaRealSegment1123.zeta_ne_zero_of_real`; the twin with an rfl check is at the end.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16XiRectFactor
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Filter Topology

/-- The integral of g counterclockwise around the rectangle with vertices -1, 2, 2 + iT,
-1 + iT, edge by edge as in the parent statement. A notation, not a definition. -/
local notation "rectInt[" g ", " T "]" =>
  ((∫ σ in (-1 : ℝ)..2, g (σ : ℂ)) + (∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
    (∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)) - ∫ t in (0 : ℝ)..T, g (-1 + (t : ℂ) * I) * I)

/-- The inline xi of the parent statement. A notation, not a definition. -/
local notation "ξ" => (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)

/-! ### Factoring finitely many zeros out of an entire function -/

/-- An entire function with a value different from zero has finite order at every point, by the
identity theorem. -/
theorem order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0) (ρ : ℂ) :
    analyticOrderAt f ρ ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ρ) htop
  exact hw (h0 (Set.mem_univ w))

/-- Ahlfors chapter 4 section 3.2: an entire `f` of finite order `n` at `ρ` is `(s - ρ)^n g s`
with `g` entire and `g ρ ≠ 0`. -/
theorem entire_peel {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ)
    (hfin : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      ∀ s, f s = (s - ρ) ^ analyticOrderNatAt f ρ * g s := by
  have hfa : AnalyticAt ℂ f ρ := hf.analyticAt ρ
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.analyticOrderAt_ne_top.mp hfin
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = analyticOrderNatAt f ρ := ⟨_, rfl⟩
  rw [← hn] at hfg ⊢
  refine ⟨Function.update (fun s => f s / (s - ρ) ^ n) ρ (g ρ), ?_, ?_, ?_⟩
  · intro s
    by_cases hs : s = ρ
    · rw [hs]
      have hev : Function.update (fun s => f s / (s - ρ) ^ n) ρ (g ρ) =ᶠ[𝓝 ρ] g := by
        filter_upwards [hfg] with z hz
        by_cases hzρ : z = ρ
        · rw [hzρ, Function.update_self]
        · have hz' : f z = (z - ρ) ^ n * g z := by simpa only [smul_eq_mul] using hz
          have hp : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzρ)
          rw [Function.update_of_ne hzρ, hz']
          exact mul_div_cancel_left₀ _ hp
      exact hg.differentiableAt.congr_of_eventuallyEq hev
    · have hev : Function.update (fun s => f s / (s - ρ) ^ n) ρ (g ρ) =ᶠ[𝓝 s]
          fun s => f s / (s - ρ) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hs] with z hz
        exact Function.update_of_ne hz _ _
      have hd : DifferentiableAt ℂ (fun s => f s / (s - ρ) ^ n) s :=
        (hf s).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hs))
      exact hd.congr_of_eventuallyEq hev
  · rw [Function.update_self]
    exact hg0
  · intro s
    by_cases hs : s = ρ
    · rw [hs, Function.update_self]
      have h := hfg.eq_of_nhds
      simp only [smul_eq_mul] at h
      exact h
    · rw [Function.update_of_ne hs]
      have hp : (s - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
      field_simp

/-- Ahlfors chapter 4 section 3.2, finitely many points: an entire `f` that is not identically
zero is the product of `(s - ρ)^(order of f at ρ)` over a finite set `Z` times an entire `h`
that does not vanish on `Z`. -/
theorem entire_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0)
    (Z : Finset ℂ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ ρ ∈ Z, h ρ ≠ 0) ∧
      ∀ s, f s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt f ρ) * h s := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert a Z ha ih =>
    obtain ⟨h, hd, hne, hfac⟩ := ih
    have hw' : h w ≠ 0 := by
      intro h0
      apply hw
      rw [hfac w, h0, mul_zero]
    have hfin : analyticOrderAt h a ≠ ⊤ := order_ne_top hd hw' a
    obtain ⟨g, hgd, hga, hg⟩ := entire_peel hd a hfin
    have hord : analyticOrderNatAt h a = analyticOrderNatAt f a := by
      obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt f ρ :=
        ⟨_, rfl⟩
      have hPa : AnalyticAt ℂ P a := by
        rw [hP]
        exact Finset.analyticAt_fun_prod Z fun ρ _ => by fun_prop
      have hP0 : P a ≠ 0 := by
        rw [hP]
        exact Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
          pow_ne_zero _ (sub_ne_zero.mpr fun e => ha (e ▸ hρ))
      have hPo : analyticOrderAt P a = 0 := hPa.analyticOrderAt_eq_zero.mpr hP0
      have hfe : f = P * h := by
        rw [hP]
        exact funext fun s => hfac s
      have hmul := analyticOrderNatAt_mul hPa (hd.analyticAt a) (by rw [hPo]; simp) hfin
      rw [← hfe] at hmul
      have hPn : analyticOrderNatAt P a = 0 := by simp [analyticOrderNatAt, hPo]
      omega
    refine ⟨g, hgd, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with hρa | hρZ
      · rw [hρa]
        exact hga
      · intro h0
        exact hne ρ hρZ (by rw [hg ρ, h0, mul_zero])
    · intro s
      rw [Finset.prod_insert ha, hfac s, hg s, hord]
      ring

/-! ### The entire xi -/

/-- The entire xi function of Titchmarsh 2.1, `xi s = s (s - 1)/2 π^(-s/2) Γ(s/2) ζ(s)`, written
with Mathlib's entire `completedRiemannZeta₀`, `Λ₀ s = Λ s + 1/s + 1/(1 - s)`:
`xiE s = (s (s - 1) Λ₀ s + 1)/2`. Book Part I page 73 uses it in the derivation of display
3.62. -/
noncomputable def xiE (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem differentiable_xiE : Differentiable ℂ xiE := by
  unfold xiE
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1).div_const 2

theorem xiE_one : xiE 1 = 1 / 2 := by
  simp [xiE]

/-- The functional equation, Titchmarsh 2.1. -/
theorem xiE_one_sub (s : ℂ) : xiE (1 - s) = xiE s := by
  unfold xiE
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- Zeta from the entire xi, off `s = 0, 1`. -/
theorem zeta_eq_xiE {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannZeta s = xiE s * (2 / (s * (s - 1))) * (Gammaℝ s)⁻¹ := by
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, div_eq_mul_inv]
  congr 1
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1'' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold xiE
  field_simp
  ring

/-- The inline xi is the entire xi off `s = 0, 1` and the zeros of `Γ_ℝ`. -/
theorem xi_eq_xiE {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hG : Gammaℝ s ≠ 0) :
    s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s = xiE s := by
  rw [zeta_eq_xiE h0 h1, mul_assoc (s * (s - 1) / 2), ← Gammaℝ_def]
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

theorem zeta_zero_of_xiE_zero {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hE : xiE s = 0) :
    riemannZeta s = 0 := by
  rw [zeta_eq_xiE h0 h1, hE, zero_mul, zero_mul]

/-- The entire xi has no zero with real part at least 1. -/
theorem xiE_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xiE s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, xiE_one]
    norm_num
  · intro hE
    have h0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hs (zeta_zero_of_xiE_zero h0 h1 hE)

/-- The entire xi has no zero with real part at most 0, by the functional equation. -/
theorem xiE_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) : xiE s ≠ 0 := by
  rw [← xiE_one_sub]
  exact xiE_ne_zero_of_one_le_re (by rw [Complex.sub_re, Complex.one_re]; linarith)

/-- Off `0`, `1` and the zeros of `Γ_ℝ`, the order of the entire xi is the order of zeta. -/
theorem order_xiE_eq {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) (hG : Gammaℝ ρ ≠ 0) :
    analyticOrderNatAt xiE ρ = analyticOrderNatAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | s ≠ 0 ∧ s ≠ 1} := isOpen_ne.inter isOpen_ne
  have hK : AnalyticAt ℂ (fun s : ℂ => 2 / (s * (s - 1)) * (Gammaℝ s)⁻¹) ρ := by
    have hdiff : DifferentiableOn ℂ (fun s : ℂ => 2 / (s * (s - 1)) * (Gammaℝ s)⁻¹)
        {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.mul ?_ (differentiable_Gammaℝ_inv s)
      exact (differentiableAt_const _).div (by fun_prop)
        (mul_ne_zero hs.1 (sub_ne_zero.mpr hs.2))
    exact hdiff.analyticAt (hopen.mem_nhds ⟨h0, h1⟩)
  have hK0 : (fun s : ℂ => 2 / (s * (s - 1)) * (Gammaℝ s)⁻¹) ρ ≠ 0 :=
    mul_ne_zero (div_ne_zero two_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))) (inv_ne_zero hG)
  have hev : riemannZeta =ᶠ[𝓝 ρ] xiE * (fun s : ℂ => 2 / (s * (s - 1)) * (Gammaℝ s)⁻¹) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with s hs
    show riemannZeta s = xiE s * (2 / (s * (s - 1)) * (Gammaℝ s)⁻¹)
    rw [zeta_eq_xiE hs.1 hs.2]
    ring
  have hEa : AnalyticAt ℂ xiE ρ := differentiable_xiE.analyticAt ρ
  have hEq : analyticOrderAt riemannZeta ρ = analyticOrderAt xiE ρ := by
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul hEa hK,
      hK.analyticOrderAt_eq_zero.mpr hK0, add_zero]
  rw [analyticOrderNatAt, analyticOrderNatAt, hEq]

/-! ### The leaf -/

/-- PROVED, same statement as the LEAF `SplitS1BacklundK1Rect.xi_rect_factor`: Helfgott book
Part I, page 73, display 3.62, the argument principle step, Ahlfors chapter 5 section 3.2 and
Titchmarsh section 9.3, the factorization of xi near the rectangle. -/
theorem xi_rect_factor_of {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            ξ s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  classical
  have hfin : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T}.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) (T + 1)).inter_riemannZetaZeros_finite).subset ?_
    rintro ρ ⟨hz, h0, h1, hi0, hiT⟩
    refine ⟨?_, hz⟩
    rw [mem_closedBall_zero_iff]
    have hn := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos h0, abs_of_pos hi0] at hn
    linarith
  have hmem : ∀ ρ : ℂ, ρ ∈ hfin.toFinset ↔
      (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T) := fun ρ => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨hfin.toFinset, hmem, ?_⟩
  obtain ⟨h, hd, hne, hfac⟩ := entire_factor differentiable_xiE (w := 1)
    (by rw [xiE_one]; norm_num) hfin.toFinset
  refine ⟨{s | h s ≠ 0 ∧ -2 < s.re}, ?_, ?_, h, hd.differentiableOn, fun s hs => hs.1, ?_⟩
  · exact (isOpen_ne_fun hd.continuous continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  · intro s hre1 hre2 him0 himT
    refine ⟨?_, by linarith⟩
    by_cases hsZ : s ∈ hfin.toFinset
    · exact hne s hsZ
    · intro h0
      have hE : xiE s = 0 := by rw [hfac s, h0, mul_zero]
      rcases le_or_gt 1 s.re with h1 | h1
      · exact xiE_ne_zero_of_one_le_re h1 hE
      rcases le_or_gt s.re 0 with h0' | h0'
      · exact xiE_ne_zero_of_re_le_zero h0' hE
      have hs0 : s ≠ 0 := by
        intro e
        rw [e, Complex.zero_re] at h0'
        exact lt_irrefl _ h0'
      have hs1 : s ≠ 1 := by
        intro e
        rw [e, Complex.one_re] at h1
        exact lt_irrefl _ h1
      have hz : riemannZeta s = 0 := zeta_zero_of_xiE_zero hs0 hs1 hE
      apply hsZ
      rw [hmem]
      refine ⟨hz, h0', h1, ?_, lt_of_le_of_ne himT (hord s hz h0' h1)⟩
      rcases him0.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hreal : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← heq])
        rw [hreal] at hz
        exact ZetaRealSegment1123.zeta_ne_zero_of_real h0' h1 hz
  · intro s hs hs0 hs1
    have hG : Gammaℝ s ≠ 0 := by
      intro hG0
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hG0
      have hre : s.re = -(2 * (n : ℝ)) := by
        rw [hn]
        simp
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · apply hs0
        rw [hn, hn0]
        simp
      · have h2 := hs.2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
        linarith
    have hprod : (∏ ρ ∈ hfin.toFinset, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) =
        ∏ ρ ∈ hfin.toFinset, (s - ρ) ^ analyticOrderNatAt xiE ρ := by
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      obtain ⟨_, hρ0, hρ1, _, _⟩ := (hmem ρ).mp hρ
      have hρne0 : ρ ≠ 0 := by
        intro e
        rw [e, Complex.zero_re] at hρ0
        exact lt_irrefl _ hρ0
      have hρne1 : ρ ≠ 1 := by
        intro e
        rw [e, Complex.one_re] at hρ1
        exact lt_irrefl _ hρ1
      rw [order_xiE_eq hρne0 hρne1 (Gammaℝ_ne_zero_of_re_pos hρ0)]
    rw [hprod, ← hfac s]
    exact xi_eq_xiE hs0 hs1 hG

example : type_of% @xi_rect_factor_of =
    type_of% @SplitS1BacklundK1Rect.xi_rect_factor := rfl

/-- Same statement as the LEAF `SplitS1BacklundK1Rect.zeta_ne_zero_of_real`, PROVED on main in
`ZetaRealSegment1123`: zeta has no zero on the real segment `0 < σ < 1`, Titchmarsh chapter 2,
the alternating series. -/
theorem zeta_ne_zero_of_real_of {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta (σ : ℂ) ≠ 0 :=
  ZetaRealSegment1123.zeta_ne_zero_of_real h0 h1

example : type_of% @zeta_ne_zero_of_real_of =
    type_of% @SplitS1BacklundK1Rect.zeta_ne_zero_of_real := rfl

/-! ### Wiring: the argument principle for xi on the rectangle, with no open input

`SplitS1BacklundK1Rect.backlund_K1_rect_of` proves the statement of the HARD LEAF
`SplitS1BacklundK1.backlund_K1_rect` from the two LEAFs of its file. Those LEAFs cannot be closed
in place, so the two proofs that call them, `rect_count` and `backlund_K1_rect_of`, are repeated
here word for word with the proved twins in place of the LEAFs, as session S1 did in
`SPLIT_S1_theta_limit_wired`. The proved steps `xi_rect_logDeriv_split`, `rect_cauchy_logDeriv`
and `rect_inv_sub` of the parent file are used as they are. -/

/-- Same statement and proof as `SplitS1BacklundK1Rect.rect_count`, with
`ZetaRealSegment1123.zeta_ne_zero_of_real` in place of the LEAF: book Part I page 73, display
3.62, Titchmarsh section 9.3, bookCount is the sum of the orders of zeta over the zeros with
`0 < Im ρ < T`. -/
theorem rect_count_wired (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) (Z : Finset ℂ)
    (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) :
    ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) = bookCount χ T := by
  have hreal : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 := by
    intro ρ hz h0 h1 him
    apply zeta_ne_zero_of_real_of h0 h1
    have : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [← this]
    exact hz
  have hset : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = Z := by
    ext ρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, hZ]
    simp only [stripZeros, Set.mem_setOf_eq, DirichletCharacter.LFunction_modOne_eq]
    constructor
    · rintro ⟨⟨hz, h0, h1, habs⟩, him⟩
      have hne := hreal ρ hz h0 h1
      have hneT := hord ρ hz h0 h1
      have hle : ρ.im ≤ T := (le_abs_self _).trans habs
      exact ⟨hz, h0, h1, lt_of_le_of_ne him (Ne.symm hne), lt_of_le_of_ne hle hneT⟩
    · rintro ⟨hz, h0, h1, him, hTl⟩
      exact ⟨⟨hz, h0, h1, by rw [abs_of_pos him]; exact hTl.le⟩, him.le⟩
  unfold bookCount
  rw [hset]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, h0, h1, him, hTl⟩ := (hZ ρ).1 hρ
  have hw : halfWeight T ρ.im = 1 := by
    unfold halfWeight
    rw [if_neg]
    rintro (h | h) <;> linarith
  rw [hw, one_mul]
  simp only [mult, DirichletCharacter.LFunction_modOne_eq]

/-- PROVED, no open input: the statement of the HARD LEAF `SplitS1BacklundK1.backlund_K1_rect`,
Helfgott book Part I, page 73, display 3.62, the argument principle for xi on the rectangle with
vertices -1, 2, 2 + iT, -1 + iT: 2 pi times the count is the imaginary part of the integral of
the logarithmic derivative of xi around the rectangle. Same proof as
`SplitS1BacklundK1Rect.backlund_K1_rect_of` with `xi_rect_factor_of` and `rect_count_wired` in
place of the LEAFs. -/
theorem backlund_K1_rect_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    2 * Real.pi * bookCount χ T =
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im := by
  obtain ⟨Z, hZ, U, hU, hRU, h, hh, hh0, hfac⟩ := xi_rect_factor_of hT hord
  have hZ' : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    obtain ⟨-, a, b, c, d⟩ := (hZ ρ).1 hρ
    exact ⟨by linarith, by linarith, c, d⟩
  rw [SplitS1BacklundK1Rect.xi_rect_logDeriv_split hT Z
    (fun ρ => analyticOrderNatAt riemannZeta ρ) hZ' U hU hRU h hh hh0 hfac,
    SplitS1BacklundK1Rect.rect_cauchy_logDeriv T (by linarith) U hU hRU h hh hh0, add_zero]
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      rectInt[(fun s : ℂ => 1 / (s - ρ)), T] =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (2 * Real.pi * I) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨a, b, c, d⟩ := hZ' ρ hρ
    rw [SplitS1BacklundK1Rect.rect_inv_sub T ρ a b c d]
  rw [hsum, ← Finset.sum_mul, ← rect_count_wired χ hord Z hZ, ← Nat.cast_sum, ← Nat.cast_sum]
  simp [Complex.mul_im]
  ring

example : type_of% @backlund_K1_rect_wired =
    type_of% @LeanLab.HelfgottMajor.SplitS1BacklundK1.backlund_K1_rect := rfl

end LeanLab.HelfgottMajor.S16XiRectFactor

#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.order_ne_top
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.entire_peel
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.entire_factor
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.differentiable_xiE
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.xiE_one_sub
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.zeta_eq_xiE
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.xi_eq_xiE
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.xiE_ne_zero_of_one_le_re
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.xiE_ne_zero_of_re_le_zero
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.order_xiE_eq
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.xi_rect_factor_of
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.zeta_ne_zero_of_real_of
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.rect_count_wired
#print axioms LeanLab.HelfgottMajor.S16XiRectFactor.backlund_K1_rect_wired

/-
KEEP GOING split of `SplitS5LuZerosFinite.leaf_mass39_sum`, CLOUD S5 burst-20261127, unit S5-01c.

P0095 W. C. Lu, Exceptional set of Goldbach number, J. Number Theory 130 (2010) 2359-2392,
p. 2369 display (39), from the density estimate (38), which Lu states for `1/2 ≤ α ≤ 1` only.

The usual method behind (39) treats the zeros with `β ≥ 1/2` by (38) and partial summation, and
the zeros with `β < 1/2` trivially, since then `N^(β-1) ≤ N^(-1/2)` and there are `≪ N^(1/2)` of
them.  This file states those two pieces as LEAFs and proves the assembly.

AI wrote this Lean code.  Binary Goldbach is OPEN; this is the almost-all bound.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_01b_finite
import LeanLab.ExceptionalSet.LuDensity741
import LeanLab.PNTPort.DirichletZF.U1482Jensen

namespace LeanLab.ExceptionalSet.SplitS5LuZerosHalves
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet.SplitS5LuZerosFinite

attribute [local instance] Classical.propDecidable

/-! ### The Gamma factor and the reflection of strip zeros through the functional equation -/

/-- The Gamma factor of the functional equation has no zero in the right half plane
(`Complex.Gammaℝ_ne_zero_of_re_pos`; the statement of `gamma_factor_ne_zero541` of
`BhowmikGrimmelt2026/Decomp541a`, re-proved here). -/
private theorem gammaFactor_ne_zero_01c {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

/-- The Gamma factor of the functional equation is analytic in the right half plane
(the statement of `gamma_factor_analyticAt508` of `BhowmikGrimmelt2026/RouteReflect508`,
re-proved here). -/
private theorem gammaFactor_analyticAt_01c {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ χ.gammaFactor s := by
  classical
  have hinv : AnalyticAt ℂ (fun z => (χ.gammaFactor z)⁻¹) s := by
    apply Differentiable.analyticAt
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.differentiable_Gammaℝ_inv
    · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have h := hinv.inv (inv_ne_zero (gammaFactor_ne_zero_01c χ hs))
  have he : (fun z => (χ.gammaFactor z)⁻¹)⁻¹ = χ.gammaFactor := by
    funext z
    simp only [Pi.inv_apply, inv_inv]
  rwa [he] at h

/-- The functional equation of a primitive character, read as an inequality of analytic orders:
at a strip point `ρ` the order of `L(s, χ)` is at most the order of `L(s, χ⁻¹)` at `1 - ρ`
(the statement of `primitive_order_reflection_le508` of `BhowmikGrimmelt2026/RouteReflect508`,
re-proved here). -/
private theorem order_reflection_le_01c {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≤
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let H : ℂ → ℂ := fun s => (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹ *
    χ.gammaFactor s * (χ⁻¹.gammaFactor (1 - s))⁻¹
  have hρ1 : ρ ≠ 1 := by intro h; simp [h] at h1
  have hH : AnalyticAt ℂ H ρ := by
    have hpow : AnalyticAt ℂ (fun s : ℂ => (q : ℂ) ^ (s - 1 / 2)) ρ := by
      apply Differentiable.analyticAt
      intro s
      exact (differentiableAt_id.sub_const _).const_cpow (Or.inl hq)
    have hg2 : AnalyticAt ℂ (fun s : ℂ => (χ⁻¹.gammaFactor (1 - s))⁻¹) ρ := by
      classical
      apply Differentiable.analyticAt
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.const_sub 1)
      · exact Complex.differentiable_Gammaℝ_inv.comp
          ((differentiable_id.const_sub 1).add_const 1)
    exact ((hpow.mul analyticAt_const).mul (gammaFactor_analyticAt_01c χ h0)).mul hg2
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
    have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {(1 : ℂ)}ᶜ := fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) =ᶠ[nhds ρ]
      H * DirichletCharacter.LFunction χ := by
    filter_upwards [hopen.mem_nhds (show ρ ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} from ⟨h0, h1⟩)]
      with s hs
    have hs0 : s ≠ 0 := by
      intro h
      have := hs.1
      simp [h] at this
    have hr : 1 - s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      linarith [hs.2]
    have hg := gammaFactor_ne_zero_01c χ hs.1
    have hc : DirichletCharacter.completedLFunction χ s =
        DirichletCharacter.LFunction χ s * χ.gammaFactor s := by
      rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0), div_mul_cancel₀ _ hg]
    have he := hi.completedLFunction_one_sub s
    rw [inv_inv] at he
    simp only [Function.comp_apply, Pi.mul_apply, H]
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hr), he, hc,
      div_eq_mul_inv]
    ring
  have hcomp : analyticOrderAt (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) ρ =
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
    have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ :=
      (differentiable_id.const_sub (1 : ℂ)).analyticAt ρ
    have hd : deriv (fun s : ℂ => 1 - s) ρ ≠ 0 := by
      rw [deriv_const_sub, deriv_id'']
      norm_num
    exact analyticOrderAt_comp_of_deriv_ne_zero hg hd
  rw [← hcomp, analyticOrderAt_congr hev, analyticOrderAt_mul hH hL]
  exact le_add_self

/-! ### The Jensen window count of `U1482Jensen`, absorbed into `log (q (|t| + 2))` -/

/-- Absorbing the Jensen bound `log (24 Z q (|τ| + 4)²) / log (7/6)` into a constant multiple of
`log (q (|t| + 2))` for `|τ - t| ≤ 1/2` (the statement of `right_window_absorb508` of
`BhowmikGrimmelt2026/RouteRight508`, re-proved here). -/
private theorem window_absorb_01c {q : ℕ} [NeZero q] {t τ : ℝ} (hτ : |τ| ≤ |t| + 1 / 2) :
    Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) ≤
      ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) / Real.log (7 / 6)) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
  have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht := abs_nonneg t
  have hτ0 := abs_nonneg τ
  have hl : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set x : ℝ := (q : ℝ) * (|t| + 2) with hx
  have hx2 : 2 ≤ x := by nlinarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlZ : 0 ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by linarith)
  have hle : 24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2 ≤
      216 * LeanLab.PNTPort.DirichletZF.Z * x ^ 2 := by
    have hZ0 : (0 : ℝ) ≤ LeanLab.PNTPort.DirichletZF.Z := by linarith
    have h1 : (|τ| + 4) ^ 2 ≤ (3 * (|t| + 2)) ^ 2 := by nlinarith
    have h3 : 24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2 ≤
        24 * LeanLab.PNTPort.DirichletZF.Z * q * (3 * (|t| + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left h1
        (mul_nonneg (mul_nonneg (by norm_num) hZ0) (by linarith))
    have h4 : 24 * LeanLab.PNTPort.DirichletZF.Z * q * (3 * (|t| + 2)) ^ 2 ≤
        216 * LeanLab.PNTPort.DirichletZF.Z * x ^ 2 := by
      have hs : (0 : ℝ) ≤ (|t| + 2) ^ 2 := sq_nonneg _
      have hq2 : (q : ℝ) ≤ (q : ℝ) * q := by nlinarith [hq1]
      have hkey : LeanLab.PNTPort.DirichletZF.Z * (|t| + 2) ^ 2 ≥ 0 := mul_nonneg hZ0 hs
      have key2 : LeanLab.PNTPort.DirichletZF.Z * q * (|t| + 2) ^ 2 ≤
          LeanLab.PNTPort.DirichletZF.Z * (q * q) * (|t| + 2) ^ 2 := by
        calc LeanLab.PNTPort.DirichletZF.Z * q * (|t| + 2) ^ 2 =
              q * (LeanLab.PNTPort.DirichletZF.Z * (|t| + 2) ^ 2) := by ring
          _ ≤ (q * q) * (LeanLab.PNTPort.DirichletZF.Z * (|t| + 2) ^ 2) :=
              mul_le_mul_of_nonneg_right hq2 hkey
          _ = LeanLab.PNTPort.DirichletZF.Z * (q * q) * (|t| + 2) ^ 2 := by ring
      rw [hx]
      nlinarith [key2]
    linarith
  have hlog : Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) ≤
      Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x + 2 * Real.log x := by
    refine le_trans (Real.log_le_log (by positivity) hle) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog216 : Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) = Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log 2 := by
      field_simp
    have h7 : Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log 2 ≤
        Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x :=
      mul_le_mul_of_nonneg_left hlx (by positivity)
    have h216 : Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) ≤
        Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x := by
      calc Real.log (216 * LeanLab.PNTPort.DirichletZF.Z)
          = Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log 2 := hlog216
        _ ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x := h7
    push_cast
    linarith
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
  calc Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2)
      ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x + 2 * Real.log x := hlog
    _ = (Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) * Real.log x := by ring

/-- One half window of width `1/2`: for a primitive character, the multiplicity sum of the
strip zeros with `1/2 ≤ β < 1` and `|γ - τ| ≤ 1/2` is at most `log (24 Z q (|τ|+4)²)/log (7/6)`.
This is `rw_count_L` for `q ≥ 2` (a primitive character of level `q ≥ 2` is not the principal
one) and `rw_count_zeta` for `q = 1`, where `L (·, χ)` is the Riemann zeta function. -/
private theorem half_window_le_01c {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (τ : ℝ) (Y : Finset ℂ)
    (hY : ∀ ρ ∈ Y, DirichletCharacter.LFunction ψ ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
      |ρ.im - τ| ≤ 1 / 2) :
    ∑ ρ ∈ Y, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) := by
  rcases eq_or_ne q 1 with hq1 | hq1
  · subst hq1
    have hψ1 : DirichletCharacter.LFunction ψ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq (χ := ψ)
    have hY' : ∀ ρ ∈ Y, ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW riemannZeta τ := by
      intro ρ hρ
      obtain ⟨hz, h0, h1, hi⟩ := hY ρ hρ
      refine ⟨?_, h0, h1, hi⟩
      rw [← hψ1]; exact hz
    have h := (LeanLab.PNTPort.DirichletZF.U1482.rw_count_zeta τ).2 Y hY'
    have hsum : ∑ ρ ∈ Y, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) =
        ∑ ρ ∈ Y, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      rw [hψ1]
    rw [hsum]
    simpa using h
  · have hne : ψ ≠ 1 := by
      intro h1
      rw [h1] at hψ
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hψ
      exact hq1 hψ.symm
    exact (LeanLab.PNTPort.DirichletZF.U1482.rw_count_L hne τ).2 Y hY

/-- The right half of the critical strip in a window of half width one, for a primitive
character: the multiplicity sum of the strip zeros with `1/2 ≤ β < 1` and `|γ - t| ≤ 1` is at
most `A log (q (|t| + 2))` for a constant `A` (the statement of `right_window_count508` of
`BhowmikGrimmelt2026/RouteRight508` at primitive characters). -/
private theorem high_count_01c :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ (t : ℝ) (Y : Finset ℂ),
      (∀ ρ ∈ Y, DirichletCharacter.LFunction ψ ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Y, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        A * Real.log ((q : ℝ) * (|t| + 2)) := by
  have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hl : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlZ : 0 ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by linarith)
  refine ⟨2 * ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
    Real.log (7 / 6)), ?_, ?_⟩
  · have h0 : 0 ≤ (Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
        Real.log (7 / 6) := by
      apply div_nonneg _ hl.le
      have : 0 ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 :=
        div_nonneg hlZ hl2.le
      linarith
    linarith
  intro q _ ψ hψ t Y hY
  have h1 : ∑ ρ ∈ Y with ρ.im ≤ t, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
        Real.log (7 / 6)) * Real.log ((q : ℝ) * (|t| + 2)) := by
    refine (half_window_le_01c ψ hψ (t - 1 / 2) _ ?_).trans (window_absorb_01c ?_)
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, h0, h1, hi⟩ := hY ρ hρ.1
      refine ⟨hz, h0, h1, ?_⟩
      have := abs_le.mp hi
      rw [abs_le]; constructor <;> linarith [hρ.2]
    · have := abs_sub t (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      exact this
  have h2 : ∑ ρ ∈ Y with ¬ ρ.im ≤ t, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
        Real.log (7 / 6)) * Real.log ((q : ℝ) * (|t| + 2)) := by
    refine (half_window_le_01c ψ hψ (t + 1 / 2) _ ?_).trans (window_absorb_01c ?_)
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, h0, h1, hi⟩ := hY ρ hρ.1
      refine ⟨hz, h0, h1, ?_⟩
      have := abs_le.mp hi
      have h3 := not_le.mp hρ.2
      rw [abs_le]; constructor <;> linarith
    · have := abs_add_le t (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      exact this
  have hsplit := Finset.sum_filter_add_sum_filter_not Y (fun ρ : ℂ => ρ.im ≤ t)
    (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ))
  linarith

/-- The full strip in a window of half width one, for a primitive character: the multiplicity
sum of the zeros of `L(s, χ)` with `0 < β < 1` and `|γ - t| ≤ 1` is at most `A log (q (|t| + 2))`
for a constant `A`.  The right half `1/2 ≤ β < 1` is the Jensen count `high_count_01c`; the left
half `0 < β < 1/2` is reflected to the right half of `χ⁻¹` at `1 - ρ`, whose ordinate lies in the
window about `-t`, and the analytic order only increases under that reflection. -/
private theorem strip_count_01c :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        A * Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨A, hA0, hA⟩ := high_count_01c
  refine ⟨2 * A, by linarith, ?_⟩
  intro q _ ψ hψ t Z hZ
  have hinv : ψ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hψ
  -- the two halves
  have hhigh : ∑ ρ ∈ Z.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re),
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|t| + 2)) := by
    refine hA q ψ hψ t _ (fun ρ hρ => ?_)
    rw [Finset.mem_filter] at hρ
    exact ⟨(hZ ρ hρ.1).1, hρ.2, (hZ ρ hρ.1).2.2.1, (hZ ρ hρ.1).2.2.2⟩
  set Z2 := Z.filter (fun ρ => ¬ (1 / 2 : ℝ) ≤ ρ.re) with hZ2
  set Z2' := Z2.image (fun ρ => 1 - ρ) with hZ2'
  have hZ2mem : ∀ ρ ∈ Z2, 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ |ρ.im - t| ≤ 1 ∧
      DirichletCharacter.LFunction ψ ρ = 0 := by
    intro ρ hρ
    rw [hZ2, Finset.mem_filter] at hρ
    obtain ⟨hz, h0, h1, hi⟩ := hZ ρ hρ.1
    exact ⟨h0, lt_of_not_ge hρ.2, hi, hz⟩
  -- the reflected set is a set of zeros of `ψ⁻¹` in the right half, about `-t`
  have hY' : ∀ ρ' ∈ Z2', DirichletCharacter.LFunction ψ⁻¹ ρ' = 0 ∧ 1 / 2 ≤ ρ'.re ∧
      ρ'.re < 1 ∧ |ρ'.im - (-t)| ≤ 1 := by
    intro ρ' hρ'
    rw [hZ2'] at hρ'
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hρ'
    obtain ⟨h0, hhalf, hi, hz⟩ := hZ2mem ρ hρ
    have hAnal : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ := by
      have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hhalf; norm_num at hhalf
      have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {(1 : ℂ)}ᶜ := fun s hs =>
        (DirichletCharacter.differentiableAt_LFunction ψ s (Or.inl hs)).differentiableWithinAt
      exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
    have hne0 : analyticOrderAt (DirichletCharacter.LFunction ψ) ρ ≠ 0 := by
      intro h0'
      rw [analyticOrderAt_eq_zero] at h0'
      rcases h0' with h | h
      · exact h hAnal
      · exact h hz
    have hle := order_reflection_le_01c ψ hψ h0 (by linarith)
    have hpos : (0 : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) :=
      lt_of_lt_of_le (zero_lt_iff.mpr hne0) hle
    have hAnal' : AnalyticAt ℂ (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) := by
      have hne1 : (1 : ℂ) - ρ ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re] at this
        linarith
      have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ⁻¹) {(1 : ℂ)}ᶜ := fun s hs =>
        (DirichletCharacter.differentiableAt_LFunction ψ⁻¹ s (Or.inl hs)).differentiableWithinAt
      exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hne1)
    have hz' : DirichletCharacter.LFunction ψ⁻¹ (1 - ρ) = 0 := by
      by_contra hc
      exact (ne_of_gt hpos) (analyticOrderAt_eq_zero.mpr (Or.inr hc))
    refine ⟨hz', ?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.one_re]; linarith
    · simp only [Complex.sub_re, Complex.one_re]; linarith
    · have him : (1 - ρ).im = -ρ.im := by simp
      rw [him]
      have := abs_le.mp hi
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
  have hlow : ∑ ρ ∈ Z2, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|t| + 2)) := by
    have hsum : ∑ ρ ∈ Z2, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        ∑ ρ ∈ Z2, (analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) : ℝ) := by
      refine Finset.sum_le_sum (fun ρ hρ => ?_)
      obtain ⟨h0, hhalf, hi, hz⟩ := hZ2mem ρ hρ
      have hAnal : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ := by
        have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hhalf; norm_num at hhalf
        have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {(1 : ℂ)}ᶜ := fun s hs =>
          (DirichletCharacter.differentiableAt_LFunction ψ s (Or.inl hs)).differentiableWithinAt
        exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
      have hne0 : analyticOrderAt (DirichletCharacter.LFunction ψ) ρ ≠ 0 := by
        intro h0'
        rw [analyticOrderAt_eq_zero] at h0'
        rcases h0' with h | h
        · exact h hAnal
        · exact h hz
      have hle := order_reflection_le_01c ψ hψ h0 (by linarith)
      have hne_top := LeanLab.ExceptionalSet.SplitS5LuZerosFinite.order_ne_top q ψ ρ
      have hcast : (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℕ∞) =
          analyticOrderAt (DirichletCharacter.LFunction ψ) ρ :=
        Nat.cast_analyticOrderNatAt hne_top
      have htop' : analyticOrderAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) ≠ ⊤ :=
        LeanLab.ExceptionalSet.SplitS5LuZerosFinite.order_ne_top q ψ⁻¹ (1 - ρ)
      have hcast' : (analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) : ℕ∞) =
          analyticOrderAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) :=
        Nat.cast_analyticOrderNatAt htop'
      have : (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℕ∞) ≤
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) : ℕ∞) := by
        rw [hcast, hcast']; exact hle
      exact_mod_cast this
    have himg : ∑ ρ ∈ Z2, (analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) (1 - ρ) : ℝ) =
        ∑ ρ' ∈ Z2', (analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) ρ' : ℝ) := by
      rw [hZ2']
      exact (Finset.sum_image (s := Z2) (g := fun ρ : ℂ => 1 - ρ)
        (f := fun ρ' => (analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) ρ' : ℝ))
        (fun x _ y _ (hxy : (1 : ℂ) - x = 1 - y) => sub_right_inj.mp hxy)).symm
    have hbound := hA q ψ⁻¹ hinv (-t) Z2' hY'
    have habs : |(-t : ℝ)| = |t| := abs_neg t
    rw [habs] at hbound
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Z (fun ρ : ℂ => (1 / 2 : ℝ) ≤ ρ.re)
    (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ))
  rw [← hZ2] at hsplit
  linarith

/-! ### The character fibres of the exponent family -/

/-- The moduli and characters of the exponents, as a `sigma` type: this is the index the family
is split by, since `Exponent.character` lives over the field `Exponent.modulus`. -/
private lemma sigma_fiber_inj {x y : Exponent} {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hx : (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩)
    (hy : (⟨y.modulus, y.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩)
    (hr : x.rho = y.rho) (hl : x.label = y.label) : x = y := by
  obtain ⟨lx, mx, hmx, chx, px, rx, b0x, b1x⟩ := x
  obtain ⟨ly, my, hmy, chy, py, ry, b0y, b1y⟩ := y
  simp only [Sigma.mk.inj_iff] at hx hy
  obtain ⟨rfl, hc⟩ := hx
  obtain ⟨rfl, hc2⟩ := hy
  have hchi : chx = chy := eq_of_heq (hc.trans hc2.symm)
  subst hr
  subst hl
  subst hchi
  rfl

/-- The `L` function of an exponent is the `L` function of the character of its fibre. -/
private lemma sigma_LFunction_eq {x : Exponent} {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q}
    (h : (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩) :
    DirichletCharacter.LFunction x.character = DirichletCharacter.LFunction ψ := by
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, hc⟩ := h
  cases hc
  rfl

/-- The character of a fibre of a family of primitive characters is primitive. -/
private lemma sigma_primitive {x : Exponent} {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (h : (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩) :
    ψ.IsPrimitive := by
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, hc⟩ := h
  cases hc
  exact x.primitive

/-- A positive analytic order at a point off `1` is a zero. -/
private lemma zero_of_order_pos {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hρ1 : ρ ≠ 1) (h : (0 : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction ψ) ρ) :
    DirichletCharacter.LFunction ψ ρ = 0 := by
  by_contra hc
  have hAnal : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ := by
    have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {(1 : ℂ)}ᶜ := fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction ψ s (Or.inl hs)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
  rw [analyticOrderAt_eq_zero.mpr (Or.inr hc)] at h
  exact absurd h (not_lt.mpr (le_refl _))

/-- The multiplicity of an exponent of a fibre, read in the character of that fibre. -/
private lemma label_lt_order {x : Exponent} {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (h : (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩)
    (hl : (x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction x.character) x.rho) :
    x.label < analyticOrderNatAt (DirichletCharacter.LFunction ψ) x.rho := by
  rw [sigma_LFunction_eq h] at hl
  have htop := LeanLab.ExceptionalSet.SplitS5LuZerosFinite.order_ne_top q ψ x.rho
  rw [← Nat.cast_analyticOrderNatAt htop] at hl
  exact_mod_cast hl

/-- A character fibre of the exponent family: if every exponent has the modulus `q` and the
character `ψ`, the strip condition `0 < β < 1`, `|γ| ≤ T` and a label below the multiplicity of
the zero, then there are at most `A (2T + 7) log (q (T + 4))` of them.  The ordinates
`|γ| ≤ T` are covered by the finitely many unit windows about the integers `⌈γ⌉`, each of which
the Jensen count `hA` bounds. -/
private theorem fiber_count_01c (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        A * Real.log ((q : ℝ) * (|t| + 2))) :
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive → ∀ (T : ℝ), 0 ≤ T →
      ∀ s : Finset Exponent,
      (∀ x ∈ s, (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩ ∧
        0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ T ∧
        x.label < analyticOrderNatAt (DirichletCharacter.LFunction ψ) x.rho) →
      (s.card : ℝ) ≤ A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4)) := by
  intro q _ ψ hψ T hT s hs
  set K : ℤ := ⌈T⌉ with hK
  set J : Finset ℤ := Finset.Icc (-(K + 1)) (K + 1) with hJ
  have hTK : T ≤ (K : ℝ) := Int.le_ceil T
  have hKlt : (K : ℝ) < T + 1 := Int.ceil_lt_add_one T
  have hmaps : ∀ x ∈ s, (⌈x.rho.im⌉ : ℤ) ∈ J := by
    intro x hx
    obtain ⟨-, h0, h1, him, -⟩ := hs x hx
    have him1 : (-T : ℝ) ≤ x.rho.im := by
      have h := abs_le.mp him; linarith [h.1]
    have him2 : x.rho.im ≤ T := by
      have h := abs_le.mp him; linarith [h.2]
    have hlow : ((-(K + 1) : ℤ) : ℝ) ≤ (⌈x.rho.im⌉ : ℝ) := by
      push_cast
      have := Int.le_ceil x.rho.im
      linarith
    have hupp : (⌈x.rho.im⌉ : ℝ) ≤ ((K + 1 : ℤ) : ℝ) := by
      push_cast
      have := Int.ceil_lt_add_one x.rho.im
      linarith
    rw [hJ, Finset.mem_Icc]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hupp⟩
  have hper : ∀ j ∈ J, ((s.filter (fun x => ⌈x.rho.im⌉ = j)).card : ℝ) ≤
      A * Real.log ((q : ℝ) * (T + 4)) := by
    intro j hj
    set sj : Finset Exponent := s.filter (fun x => ⌈x.rho.im⌉ = j) with hsj
    have hmem : ∀ x ∈ sj, (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩ ∧
        0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im - (j : ℝ)| ≤ 1 ∧
        x.label < analyticOrderNatAt (DirichletCharacter.LFunction ψ) x.rho := by
      intro x hx
      rw [hsj, Finset.mem_filter] at hx
      obtain ⟨hxs, hceil⟩ := hx
      obtain ⟨hsigma, h0, h1, him, hlab⟩ := hs x hxs
      refine ⟨hsigma, h0, h1, ?_, hlab⟩
      have hle1 : x.rho.im ≤ (j : ℝ) := by
        rw [← hceil]; exact Int.le_ceil x.rho.im
      have hle2 : (j : ℝ) < x.rho.im + 1 := by
        rw [← hceil]; exact Int.ceil_lt_add_one x.rho.im
      rw [abs_le]; constructor <;> linarith
    have hjK : |(j : ℝ)| + 2 ≤ T + 4 := by
      rw [hJ, Finset.mem_Icc] at hj
      have h1 : (j : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hj.2
      have h2 : ((K : ℝ) + 1) ≥ -(j : ℝ) := by
        have h2' : (-(K + 1) : ℤ) ≤ j := hj.1
        have h2'' : ((-(K + 1) : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2'
        push_cast at h2''
        linarith
      have habs : |(j : ℝ)| ≤ T + 2 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hcard_le : (sj.card : ℝ) ≤
        ∑ ρ ∈ sj.image (fun x => x.rho), (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x : Exponent => x.rho) (s := sj) (t := sj.image (fun x => x.rho))
        (fun x hx => Finset.mem_image_of_mem _ hx)
      rw [hfib]
      push_cast
      refine Finset.sum_le_sum (fun ρ hρ => ?_)
      have hsub : (sj.filter (fun x => x.rho = ρ)).card ≤
          analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ := by
        have hmaps2 : Set.MapsTo (fun x : Exponent => x.label)
            ↑(sj.filter (fun x => x.rho = ρ))
            ↑(Finset.range (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ)) := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          exact Finset.mem_range.mpr (by rw [← hx.2]; exact (hmem x hx.1).2.2.2.2)
        have hinj : Set.InjOn (fun x : Exponent => x.label)
            ↑(sj.filter (fun x => x.rho = ρ)) := by
          intro x hx y hy heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          exact sigma_fiber_inj (hmem x hx.1).1 (hmem y hy.1).1 (by rw [hx.2, hy.2]) heq
        have := Finset.card_le_card_of_injOn (fun x : Exponent => x.label) hmaps2 hinj
        simpa using this
      exact_mod_cast hsub
    have hZ : ∀ ρ ∈ sj.image (fun x => x.rho),
        DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (j : ℝ)| ≤ 1 := by
      intro ρ hρ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨-, h0, h1, hwin, hlab⟩ := hmem x hx
      refine ⟨?_, h0, h1, hwin⟩
      refine zero_of_order_pos ψ ?_ ?_
      · intro h1'; rw [h1'] at h1; norm_num at h1
      · have hlt : (x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction ψ) x.rho := by
          rw [← Nat.cast_analyticOrderNatAt
            (LeanLab.ExceptionalSet.SplitS5LuZerosFinite.order_ne_top q ψ x.rho)]
          exact_mod_cast hlab
        exact lt_of_le_of_lt bot_le hlt
    calc (sj.card : ℝ) ≤ ∑ ρ ∈ sj.image (fun x => x.rho),
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := hcard_le
      _ ≤ A * Real.log ((q : ℝ) * (|(j : ℝ)| + 2)) := hA q ψ hψ (j : ℝ) _ hZ
      _ ≤ A * Real.log ((q : ℝ) * (T + 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0
          have hj0 : (0 : ℝ) < |(j : ℝ)| + 2 := by positivity
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          refine Real.log_le_log (by nlinarith) ?_
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          nlinarith
  have hsplit : (s.card : ℝ) ≤
      ∑ j ∈ J, ((s.filter (fun x => ⌈x.rho.im⌉ = j)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun x : Exponent => ⌈x.rho.im⌉)
      (s := s) (t := J) hmaps
    rw [h]
    push_cast
    exact le_refl _
  have hJcard : (J.card : ℝ) ≤ 2 * T + 7 := by
    rw [hJ]
    have hK0 : (0 : ℤ) ≤ K := by rw [hK]; exact Int.ceil_nonneg hT
    have hc : ((Finset.Icc (-(K + 1)) (K + 1)).card : ℝ) = 2 * (K : ℝ) + 3 := by
      rw [Int.card_Icc]
      have h1 : (K + 1 + 1 - (-(K + 1))) = 2 * K + 3 := by ring
      rw [h1]
      have h2 : (0 : ℤ) ≤ 2 * K + 3 := by linarith
      have h3 : ((2 * K + 3).toNat : ℝ) = ((2 * K + 3 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h2
      rw [h3]
      push_cast
      ring
    rw [hc]
    have h3 : (K : ℝ) ≤ T + 1 := le_of_lt hKlt
    linarith
  calc (s.card : ℝ) ≤ ∑ j ∈ J, ((s.filter (fun x => ⌈x.rho.im⌉ = j)).card : ℝ) := hsplit
    _ ≤ ∑ j ∈ J, A * Real.log ((q : ℝ) * (T + 4)) := Finset.sum_le_sum hper
    _ = (J.card : ℝ) * (A * Real.log ((q : ℝ) * (T + 4))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * T + 7) * (A * Real.log ((q : ℝ) * (T + 4))) := by
        refine mul_le_mul_of_nonneg_right hJcard ?_
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have h1 : (1 : ℝ) ≤ (q : ℝ) * (T + 4) := by nlinarith
        exact mul_nonneg hA0 (Real.log_nonneg h1)
    _ = A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4)) := by ring

/-- **The full-strip zero count per modulus** (the statement of `leaf_zero_count_modulus` of unit
S5-01d): for a modulus `q ≥ 1`, a height `T ≥ 0`, and a finite set of exponents of modulus `q`
in the strip `0 < β < 1` with `|γ| ≤ T`, each labelled below the multiplicity of its zero, the
number of them is at most a constant times `q (T + 2) log (q (T + 2))`.  This is Davenport
chapter 16 through Jensen's formula, with the left half of the strip reflected by the functional
equation: `strip_count_01c` for each character, and at most `q.totient ≤ q` characters mod `q`. -/
private theorem zero_count_modulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (T : ℝ), 0 ≤ T → ∀ s : Finset Exponent,
      (∀ x ∈ s, x.modulus = q ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ T ∧
        ((x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction x.character) x.rho)) →
      (s.card : ℝ) ≤ C * q * (T + 2) * Real.log (q * (T + 2)) := by
  classical
  obtain ⟨A, hA0, hA⟩ := strip_count_01c
  refine ⟨14 * A, by linarith, ?_⟩
  intro q hq T hT s hs
  haveI : NeZero q := ⟨by omega⟩
  set D : Finset (Σ n, DirichletCharacter ℂ n) :=
    (Finset.univ : Finset (DirichletCharacter ℂ q)).image
      (fun ψ => (⟨q, ψ⟩ : Σ n, DirichletCharacter ℂ n)) with hD
  have hmaps : ∀ x ∈ s, (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) ∈ D := by
    intro x hx
    obtain ⟨hmod, h0, h1, him, hlab⟩ := hs x hx
    refine Finset.mem_image.mpr ⟨hmod ▸ x.character, Finset.mem_univ _, ?_⟩
    cases hmod
    rfl
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hAll : (0 : ℝ) ≤ A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4)) := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (T + 4) := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * T + 7 := by linarith
    exact mul_nonneg (mul_nonneg hA0 h2) (Real.log_nonneg h1)
  have hper : ∀ σ ∈ D, ((s.filter (fun x =>
      (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = σ)).card : ℝ) ≤
      A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4)) := by
    intro σ hσ
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp hσ
    by_cases hψ : ψ.IsPrimitive
    · refine fiber_count_01c A hA0 hA q ψ hψ T hT _ (fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      obtain ⟨hmod, h0, h1, him, hlab⟩ := hs x hx.1
      exact ⟨hx.2, h0, h1, him, label_lt_order hx.2 hlab⟩
    · have hempty : s.filter (fun x =>
          (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = ⟨q, ψ⟩) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
        rw [Finset.mem_filter] at hx
        exact hψ (sigma_primitive hx.2)
      rw [hempty]
      simpa using hAll
  have hDcard : (D.card : ℝ) ≤ (q : ℝ) := by
    have h1 : D.card ≤ Fintype.card (DirichletCharacter ℂ q) := by
      rw [hD]
      exact Finset.card_image_le
    have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h3 : q.totient ≤ q := Nat.totient_le q
    calc (D.card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) := by exact_mod_cast h1
      _ = (q.totient : ℝ) := by rw [h2]
      _ ≤ (q : ℝ) := by exact_mod_cast h3
  have hlog2 : (0 : ℝ) < Real.log ((q : ℝ) * (T + 2)) := by
    refine Real.log_pos ?_
    nlinarith
  have hlog4 : Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.log ((q : ℝ) * (T + 2)) := by
    have hpos : (0 : ℝ) < (q : ℝ) * (T + 2) := by nlinarith
    have hle : (q : ℝ) * (T + 4) ≤ ((q : ℝ) * (T + 2)) ^ 2 := by
      have h1 : (q : ℝ) * (T + 4) ≤ (q : ℝ) * (2 * (T + 2)) := by nlinarith
      have h2 : (q : ℝ) * (2 * (T + 2)) ≤ ((q : ℝ) * (T + 2)) ^ 2 := by nlinarith
      linarith
    calc Real.log ((q : ℝ) * (T + 4)) ≤ Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
          Real.log_le_log (by nlinarith) hle
      _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
          rw [Real.log_pow]; push_cast; ring
  have hsplit : (s.card : ℝ) ≤ ∑ σ ∈ D, ((s.filter (fun x =>
      (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = σ)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun x : Exponent =>
      (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n)) (s := s) (t := D) hmaps
    rw [h]
    push_cast
    exact le_refl _
  calc (s.card : ℝ) ≤ ∑ σ ∈ D, ((s.filter (fun x =>
        (⟨x.modulus, x.character⟩ : Σ n, DirichletCharacter ℂ n) = σ)).card : ℝ) := hsplit
    _ ≤ ∑ σ ∈ D, A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4)) := Finset.sum_le_sum hper
    _ = (D.card : ℝ) * (A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (A * (2 * T + 7) * Real.log ((q : ℝ) * (T + 4))) := by
        exact mul_le_mul_of_nonneg_right hDcard hAll
    _ ≤ (q : ℝ) * (A * (2 * T + 7) * (2 * Real.log ((q : ℝ) * (T + 2)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h2 : (0 : ℝ) ≤ 2 * T + 7 := by linarith
        have key : A * Real.log ((q : ℝ) * (T + 4)) ≤
            A * (2 * Real.log ((q : ℝ) * (T + 2))) := mul_le_mul_of_nonneg_left hlog4 hA0
        nlinarith [mul_le_mul_of_nonneg_left key h2]
    _ ≤ 14 * A * (q : ℝ) * (T + 2) * Real.log ((q : ℝ) * (T + 2)) := by
        have hL : (0 : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := hlog2.le
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
        have hTA : (0 : ℝ) ≤ A * (q : ℝ) := mul_nonneg hA0 hq0
        have hkey : A * (2 * T + 7) * (2 * Real.log ((q : ℝ) * (T + 2))) ≤
            14 * A * (T + 2) * Real.log ((q : ℝ) * (T + 2)) := by
          nlinarith [mul_nonneg hTA hL, mul_nonneg hA0 hL, hT]
        calc (q : ℝ) * (A * (2 * T + 7) * (2 * Real.log ((q : ℝ) * (T + 2))))
            ≤ (q : ℝ) * (14 * A * (T + 2) * Real.log ((q : ℝ) * (T + 2))) :=
              mul_le_mul_of_nonneg_left hkey hq0
          _ = 14 * A * (q : ℝ) * (T + 2) * Real.log ((q : ℝ) * (T + 2)) := by ring

/-! ### The two leaves of display (39) -/

/-- The per modulus bound at Lu's heights `T_q = 4πN^(1/4)/q`: `q (T_q + 2) log (q (T_q + 2))`
is at most `A · 2 A^(1/2)` with `A = 16 N^(1/4)` (the statement of `term_le` of unit S5-01d,
for the shape `T + 2`). -/
private theorem term_le_01c {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ PP N) :
    (q : ℝ) * (height39 N q + 2) * Real.log (q * (height39 N q + 2)) ≤
      (16 * (N : ℝ) ^ (1 / 4 : ℝ)) * (2 * (16 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have h14 : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hqT : (q : ℝ) * height39 N q = 4 * Real.pi * (N : ℝ) ^ (1 / 4 : ℝ) := by
    unfold height39
    have h34 : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    field_simp
    rw [mul_comm]; exact hsplit
  have hqle : (q : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_trans hqP ?_
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hA2 : (q : ℝ) * (height39 N q + 2) ≤ 16 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_add, hqT]; nlinarith
  have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
  have hpos2 : 0 ≤ (q : ℝ) * (height39 N q + 2) := by positivity
  have hlog : Real.log (q * (height39 N q + 2)) ≤
      2 * (16 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hpos2 (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) ≤
        (16 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hpos2 hA2 (by norm_num)
    have h3 : ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) / (1 / 2) =
        2 * ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hlog0 : 0 ≤ Real.log (q * (height39 N q + 2)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ q * 2 := by linarith
    nlinarith
  calc (q : ℝ) * (height39 N q + 2) * Real.log (q * (height39 N q + 2))
      ≤ (16 * (N : ℝ) ^ (1 / 4 : ℝ)) * Real.log (q * (height39 N q + 2)) :=
        mul_le_mul_of_nonneg_right hA2 hlog0
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- `leaf_zero_count_sqrt`, proved from `zero_count_modulus` and the summation over `q ≤ P`. -/
private theorem card_bound_01c :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ((luFamilyH height39 N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hcount⟩ := zero_count_modulus
  have hK : (0 : ℝ) ≤ C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) := by
    have : (0 : ℝ) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)), hK, 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set F := luFamilyH height39 N with hF
  have hFmem : ∀ x ∈ F, x ∈ luZeroSet (height39 N) N := by
    intro x hx
    have hfin := luZeroSet_finite (height39 N) N
    rw [hF] at hx
    unfold luFamilyH at hx
    rw [dite_cond_eq_true (eq_true hfin)] at hx
    exact hfin.mem_toFinset.mp hx
  set B := ⌊PP N⌋₊ with hB
  have hmaps : ∀ x ∈ F, x.modulus ∈ Finset.Icc 1 B := by
    intro x hx
    have h := hFmem x hx
    refine Finset.mem_Icc.mpr ⟨x.modulus_pos, ?_⟩
    exact Nat.le_floor h.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  set A := 16 * (N : ℝ) ^ (1 / 4 : ℝ) with hA
  have hterm : ∀ q ∈ Finset.Icc 1 B,
      ((F.filter (fun x => x.modulus = q)).card : ℝ) ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqB⟩ := Finset.mem_Icc.mp hq
    have hqP : (q : ℝ) ≤ PP N := by
      have h0 : 0 ≤ PP N := by unfold PP; positivity
      exact le_trans (by exact_mod_cast hqB) (Nat.floor_le h0)
    have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
    have h := hcount q hq1 (height39 N q) hT0 (F.filter (fun x => x.modulus = q)) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hm := hFmem x hx.1
      rw [← hx.2]
      exact ⟨rfl, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩)
    refine le_trans h ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← mul_assoc]
    exact term_le_01c (by exact_mod_cast hN) hq1 hqP
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hBle : (B : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h0 : 0 ≤ PP N := by unfold PP; positivity
    refine le_trans (Nat.floor_le h0) ?_
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hA12 : A ^ (1 / 2 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hA, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
    norm_num
  have hprod : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have hC' : 0 ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by
    have : (0 : ℝ) ≤ A := by rw [hA]; positivity
    have : (0 : ℝ) ≤ A ^ (1 / 2 : ℝ) := Real.rpow_nonneg this _
    positivity
  calc (B : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ))))
      ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hBle hC'
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [hA12, hA]; ring
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hprod]

/-- The upper-half mass follows from the density estimate (38), using the proved assembly
`LuMass741.mass39_display_of_density38` and nonnegativity of the weights. -/
private theorem upper_mass_of_density38_01c
    (h38 : ∃ A : ℝ, 0 ≤ A ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      LeanLab.ExceptionalSet.Decomp1545a.Density38 (luFamilyH height39 N) Exponent.modulus
        (fun z => z.rho.re) (fun z => z.rho.im) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ x ∈ (luFamilyH height39 N).filter (fun x => (1 / 2 : ℝ) ≤ x.rho.re),
        weight N x.rho ≤ C := by
  obtain ⟨A, hA, N₁, hD⟩ := h38
  obtain ⟨N₃, hmass⟩ := LeanLab.ExceptionalSet.LuDensity741.upper_mass_of_density38 hA
  refine ⟨502 * A, by positivity, max (max N₁ 1) ⌈N₃⌉₊, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNr3 : N₃ ≤ (N : ℝ) :=
    (Nat.le_ceil N₃).trans (by exact_mod_cast (show ⌈N₃⌉₊ ≤ N by omega))
  let Z := luFamilyH height39 N
  have hgeom (z : Exponent) (hz : z ∈ Z) :
      1 ≤ z.modulus ∧ (z.modulus : ℝ) ≤ LeanLab.ExceptionalSet.Decomp1545a.PP N ∧
      (z.modulus : ℝ) * |z.rho.im| ≤ LeanLab.ExceptionalSet.Decomp1545a.KK N ∧ z.rho.re ≤ 1 := by
    have hm : z ∈ luZeroSet (height39 N) N := by simpa [Z, luFamilyH] using hz
    refine ⟨z.modulus_pos, hm.1, ?_, hm.2.2.1.le⟩
    have ht : height39 N z.modulus = LeanLab.ExceptionalSet.Decomp1545a.KK N / z.modulus :=
      LeanLab.ExceptionalSet.Decomp1545a.TT_eq hNpos z.modulus_pos
    have hq : (0 : ℝ) < z.modulus := by exact_mod_cast z.modulus_pos
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hq).mp (hm.2.2.2.1.trans_eq ht))
  have hu := hmass (N : ℝ) hNr3 Z Exponent.modulus (fun z => z.rho.re) (fun z => z.rho.im)
    hgeom (hD N hN1)
  change ∑ x ∈ (luFamilyH height39 N).filter (fun x => (1 / 2 : ℝ) ≤ x.rho.re),
    (N : ℝ) ^ (x.rho.re - 1) ≤ 502 * A
  simpa [Z] using hu

/-- LEAF: Lu 2010, p. 2369, the step from (38) to (39) for the zeros with `β ≥ 1/2`. HARD.
`Σ_{q ≤ P} Σ*_{χ mod q} Σ_{|γ| ≤ 4πN/(qQ), β ≥ 1/2} N^(β-1) ≪ 1`, by partial summation over `β`
from the density estimate (38), `Σ_{q ≤ x} N*(α, T, q) ≪ (x²T)^((12/5+ε)(1-α))`, of Huxley and
Jutila, applied dyadically in `q`; for `q ~ x` one has `x² · 4πN/(xQ) ≪ P N^(1/4) = N^0.3715`. -/
theorem leaf_mass39_upper_half :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ x ∈ (luFamilyH height39 N).filter (fun x => (1 / 2 : ℝ) ≤ x.rho.re),
        weight N x.rho ≤ C := by
  exact upper_mass_of_density38_01c (by
    exact ?_)

/-- LEAF: the zero count behind the trivial part of (39). MEDIUM.
The number of zeros, with multiplicity, of `L(s, χ)`, `χ` primitive of modulus `q ≤ P`,
`0 < β < 1`, `|γ| ≤ 4πN/(qQ)`, is `≪ N^(1/2)`.  By the classical bound
`N(T, χ) ≪ T log(q(T + 2))` for `T ≥ 1`, see [12] or Davenport Ch. 16, the count is
`≪ Σ_{q ≤ P} q · N^(1/4)/q · log N ≪ P N^(1/4) log N = N^(0.3715) log N`. -/
theorem leaf_zero_count_sqrt :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ((luFamilyH height39 N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) :=
  card_bound_01c

/-- `leaf_mass39_sum` of `SplitS5LuZerosFinite`, statement verbatim, from the two halves:
zeros with `β < 1/2` have weight at most `N^(-1/2)`. -/
theorem leaf_mass39_sum_of_leaves :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ x ∈ luFamilyH height39 N, weight N x.rho ≤ C := by
  obtain ⟨C1, hC1, N1, h1⟩ := leaf_mass39_upper_half
  obtain ⟨C2, hC2, N2, h2⟩ := leaf_zero_count_sqrt
  refine ⟨C1 + C2, by linarith, max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (luFamilyH height39 N)
    (fun x => (1 / 2 : ℝ) ≤ x.rho.re)]
  have hlow : ∑ x ∈ (luFamilyH height39 N).filter (fun x => ¬ (1 / 2 : ℝ) ≤ x.rho.re),
      weight N x.rho ≤ C2 := by
    calc ∑ x ∈ (luFamilyH height39 N).filter (fun x => ¬ (1 / 2 : ℝ) ≤ x.rho.re), weight N x.rho
        ≤ ∑ x ∈ (luFamilyH height39 N).filter (fun x => ¬ (1 / 2 : ℝ) ≤ x.rho.re),
            (N : ℝ) ^ (-(1 / 2) : ℝ) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          rw [Finset.mem_filter] at hx
          unfold weight
          exact Real.rpow_le_rpow_of_exponent_le hNone (by linarith [not_le.mp hx.2])
      _ = (((luFamilyH height39 N).filter (fun x => ¬ (1 / 2 : ℝ) ≤ x.rho.re)).card : ℝ) *
            (N : ℝ) ^ (-(1 / 2) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((luFamilyH height39 N).card : ℝ) * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ C2 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right (h2 N hN2) (by positivity)
      _ = C2 := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
          norm_num
  linarith [h1 N hN1]

example : type_of% @LeanLab.ExceptionalSet.SplitS5LuZerosFinite.leaf_mass39_sum :=
  leaf_mass39_sum_of_leaves

end LeanLab.ExceptionalSet.SplitS5LuZerosHalves

#print axioms LeanLab.ExceptionalSet.SplitS5LuZerosHalves.leaf_mass39_sum_of_leaves

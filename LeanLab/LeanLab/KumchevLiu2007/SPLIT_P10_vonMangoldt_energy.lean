import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.KumchevLiu2007.SquareZeroWeighted870
import LeanLab.KumchevLiu2007.SquareZeroDensity870
import LeanLab.Cai2002.Split118WuHuxleyExpl
import LeanLab.KumchevLiu2007.HuxleyP15947

/-!
Job P10. Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15, the
von Mangoldt part of the fixed window prime energy for one primitive
character. This is Liu and Zhan 1997, Archiv der Mathematik 69, Lemma 5.1 on
pages 388 and 389, with the character sum replaced by one primitive term.

The target leaf_block_square_vonMangoldt_primitive_energy of
SPLIT_block_square_prime_vonMangoldt_energy is cut here into four cited
analytic inputs, each a textbook or journal theorem, and an assembly that is
proved. The assembly follows Saffari and Vaughan 1977 as quoted by Liu and Zhan:
a truncated explicit formula at the two real square roots, the Gallagher type
L2 bound on the zero increments already in SquareZeroWeighted870, a unit height
zero count, a Vinogradov Korobov zero free region with Siegel's theorem, for the
real zero, and Huxley's zero density bound at twelve fifths.

The four leaves carry sorry. Every other declaration is proved. AI wrote the
Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-! ## The zero set and its multiplicities -/

/-- The nontrivial zeros of `L(s, χ)` up to height `T`, as a membership
predicate for a finite set. -/
def IsZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T

/-- The multiplicity of a zero. -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction ρ

/-- The centered von Mangoldt coefficient of Liu and Zhan 1997 page 389, with
`Λ(m, χ0) = Λ(m) - 1` for the principal character. -/
noncomputable def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
  (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - (if χ = 1 then 1 else 0)) * χ m

/-! ## Helpers for the unit height count -/

private lemma gammaFactor_ne_zero_of_re_pos_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.one_re]
      linarith)

private lemma completed_eq_L_mul_gf_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : s ≠ 0 ∨ q ≠ 1) (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      χ.LFunction s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hΓ]

private lemma ne_one_of_primitive_k7q2 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro h
  apply hq
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

private lemma rootNumber_ne_zero_k7q2 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  rcases eq_or_ne q 1 with rfl | hN
  · rw [DirichletCharacter.rootNumber_modOne]; exact one_ne_zero
  have hne := ne_one_of_primitive_k7q2 hχ hN
  intro hRoot
  have h := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [hRoot, mul_zero, zero_mul] at h
  have h2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    convert h using 2; ring
  have hΓ := gammaFactor_ne_zero_of_re_pos_k7q2 χ (s := 2) (by norm_num)
  rw [completed_eq_L_mul_gf_k7q2 χ (Or.inr hN) hΓ] at h2
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
    (by norm_num)) hΓ h2

private lemma isPrimitive_inv_k7q2 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  rwa [DirichletCharacter.conductor_inv]

private lemma gammaFactor_differentiableAt_of_ne_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  rcases χ.even_or_odd with he | ho
  · have e : DirichletCharacter.gammaFactor χ = fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹ := by
      funext s; rw [he.gammaFactor_def, inv_inv]
    rw [he.gammaFactor_def] at h
    rw [e]
    exact (Complex.differentiable_Gammaℝ_inv s).inv (inv_ne_zero h)
  · have e : DirichletCharacter.gammaFactor χ = fun s => ((Complex.Gammaℝ (s + 1))⁻¹)⁻¹ := by
      funext s; rw [ho.gammaFactor_def, inv_inv]
    rw [ho.gammaFactor_def] at h
    rw [e]
    have hd : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹) s :=
      DifferentiableAt.comp (g := fun s : ℂ => (Complex.Gammaℝ s)⁻¹) s
        (Complex.differentiable_Gammaℝ_inv _) (differentiableAt_id.add_const 1)
    exact hd.inv (inv_ne_zero h)

private lemma LFunction_eq_zero_iff_inv_one_sub_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    χ.LFunction ρ = 0 ↔ (χ⁻¹).LFunction (1 - ρ) = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hρne0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have h1ρre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1ρne0 : 1 - ρ ≠ 0 := by intro h; rw [h] at h1ρre; simp at h1ρre
  have hΓ0 := gammaFactor_ne_zero_of_re_pos_k7q2 χ h0
  have hΓ1 := gammaFactor_ne_zero_of_re_pos_k7q2 χ⁻¹ h1ρre
  have hCne : (q : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) (rootNumber_ne_zero_k7q2 hχ)
  have hfe := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel] at hfe
  have hfe' : DirichletCharacter.completedLFunction χ ρ =
      ((q : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ) *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) := by
    simpa [mul_assoc] using hfe
  constructor
  · intro hz
    have hc0 : DirichletCharacter.completedLFunction χ ρ = 0 := by
      rw [completed_eq_L_mul_gf_k7q2 χ (Or.inl hρne0) hΓ0, hz, zero_mul]
    rw [hfe'] at hc0
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left hCne
    rw [completed_eq_L_mul_gf_k7q2 χ⁻¹ (Or.inl h1ρne0) hΓ1] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right hΓ1
  · intro hz
    have hχinv := isPrimitive_inv_k7q2 hχ
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      rw [completed_eq_L_mul_gf_k7q2 χ⁻¹ (Or.inl h1ρne0) hΓ1, hz, zero_mul]
    have hfei := hχinv.completedLFunction_one_sub ρ
    have hC'ne : (q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) (rootNumber_ne_zero_k7q2 hχinv)
    have hfei' : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) =
        ((q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹) *
          DirichletCharacter.completedLFunction χ ρ := by
      simpa [mul_assoc] using hfei
    rw [hfei'] at hc1
    have hc0 : DirichletCharacter.completedLFunction χ ρ = 0 :=
      (mul_eq_zero.mp hc1).resolve_left hC'ne
    rw [completed_eq_L_mul_gf_k7q2 χ (Or.inl hρne0) hΓ0] at hc0
    exact (mul_eq_zero.mp hc0).resolve_right hΓ0

private lemma analyticOrderAt_L_inv_one_sub_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt χ.LFunction ρ = analyticOrderAt (χ⁻¹).LFunction (1 - ρ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let A : ℂ → ℂ := fun s => (q : ℂ) ^ (1 / 2 - s) * DirichletCharacter.rootNumber χ
  let B : ℂ → ℂ := fun s => DirichletCharacter.gammaFactor χ⁻¹ (1 - s)
  let D : ℂ → ℂ := fun s => DirichletCharacter.gammaFactor χ s
  let F : ℂ → ℂ := fun s => A s * B s / D s
  let C : ℂ → ℂ := fun s => (χ⁻¹).LFunction (1 - s)
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hUopen : IsOpen U := by
    have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    exact h1.inter h2
  have hFdiff : DifferentiableOn ℂ F U := by
    intro s hs
    have hs0 : 0 < s.re := hs.1
    have hs1 : s.re < 1 := hs.2
    have h1sre : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hAd : DifferentiableAt ℂ A s := by
      have hlin : DifferentiableAt ℂ (fun s : ℂ => (1 / 2 : ℂ) - s) s :=
        (differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id
      exact (hlin.const_cpow (c := (q : ℂ)) (Or.inl hq0)).mul_const _
    have hBd : DifferentiableAt ℂ B s := by
      have hlin : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) - s) s :=
        (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
      exact (gammaFactor_differentiableAt_of_ne_k7q2 χ⁻¹
        (gammaFactor_ne_zero_of_re_pos_k7q2 χ⁻¹ h1sre)).comp s hlin
    have hDd : DifferentiableAt ℂ D s :=
      gammaFactor_differentiableAt_of_ne_k7q2 χ
        (gammaFactor_ne_zero_of_re_pos_k7q2 χ hs0)
    have hDne : D s ≠ 0 := gammaFactor_ne_zero_of_re_pos_k7q2 χ hs0
    exact ((hAd.mul hBd).div hDd hDne).differentiableWithinAt
  have hFan : AnalyticAt ℂ F ρ :=
    DifferentiableOn.analyticAt hFdiff (hUopen.mem_nhds ⟨h0, h1⟩)
  have hCdiff : DifferentiableOn ℂ C U := by
    intro s hs
    have hs1 : s.re < 1 := hs.2
    have h1s : 1 - s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [hs.1]
    have hlin : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) - s) s :=
      (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
    exact ((DirichletCharacter.differentiableAt_LFunction χ⁻¹ (1 - s)
      (Or.inl h1s)).comp s hlin).differentiableWithinAt
  have hCan : AnalyticAt ℂ C ρ :=
    DifferentiableOn.analyticAt hCdiff (hUopen.mem_nhds ⟨h0, h1⟩)
  have hev : χ.LFunction =ᶠ[nhds ρ] F * C := by
    filter_upwards [hUopen.mem_nhds ⟨h0, h1⟩] with s hs
    have hs0 : 0 < s.re := hs.1
    have hs1 : s.re < 1 := hs.2
    have hsne : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
    have h1sre : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have h1sne0 : 1 - s ≠ 0 := by intro h; rw [h] at h1sre; simp at h1sre
    have hΓs := gammaFactor_ne_zero_of_re_pos_k7q2 χ hs0
    have hΓ1 := gammaFactor_ne_zero_of_re_pos_k7q2 χ⁻¹ h1sre
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [show (1 - s) - 1 / 2 = 1 / 2 - s by ring] at hfe
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hsne), hfe,
      completed_eq_L_mul_gf_k7q2 χ⁻¹ (Or.inl h1sne0) hΓ1]
    simp only [F, A, B, C, D, Pi.mul_apply]
    field_simp [hΓs]
  have hFne : F ρ ≠ 0 := by
    have hqpow : (q : ℂ) ^ (1 / 2 - ρ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    have hroot := rootNumber_ne_zero_k7q2 hχ
    have h1ρre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hΓ1 := gammaFactor_ne_zero_of_re_pos_k7q2 χ⁻¹ h1ρre
    have hΓ0 := gammaFactor_ne_zero_of_re_pos_k7q2 χ h0
    simp only [F, A, B, D]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hqpow hroot) hΓ1) hΓ0
  have hordF : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hFne)
  have hgan : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ := by
    apply DifferentiableOn.analyticAt (s := Set.univ)
    · intro s _
      exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).differentiableWithinAt
    · exact Filter.univ_mem
  have hgd : HasDerivAt (fun s : ℂ => 1 - s) (-1) ρ :=
    (hasDerivAt_id ρ).const_sub (1 : ℂ)
  have hg' : deriv (fun s : ℂ => 1 - s) ρ ≠ 0 := by
    rw [hgd.deriv]; norm_num
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero
    (f := (χ⁻¹).LFunction) (g := fun s : ℂ => 1 - s) hgan hg'
  calc
    analyticOrderAt χ.LFunction ρ = analyticOrderAt (F * C) ρ := analyticOrderAt_congr hev
    _ = analyticOrderAt F ρ + analyticOrderAt C ρ := analyticOrderAt_mul hFan hCan
    _ = analyticOrderAt C ρ := by rw [hordF, zero_add]
    _ = analyticOrderAt (χ⁻¹).LFunction (1 - ρ) := by
          simpa [C, Function.comp_def] using hcomp

private lemma analyticOrderNatAt_inv_one_sub_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt χ.LFunction ρ = analyticOrderNatAt (χ⁻¹).LFunction (1 - ρ) := by
  simp [analyticOrderNatAt, analyticOrderAt_L_inv_one_sub_k7q2 hχ h0 h1]


private lemma coeff_one_w4n7q (m : ℕ) :
    coeff (1 : DirichletCharacter ℂ 1) m =
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1 := by
  have hm : IsUnit (m : ZMod 1) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_one_right m
  simp [coeff, MulChar.one_apply hm]

private lemma psi_sub_Ioc_w4n7q (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) =
      ∑ m ∈ Finset.Ioc a b, (ArithmeticFunction.vonMangoldt m : ℝ) := by
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  have hdisj : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ioc] at hx1 hx2
    omega
  have hunion : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma prefix_E_mono_w4n7q {q T x x' : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T)
    (hx : 2 ≤ x) (hxx' : x ≤ x') :
    x / T * Real.log (q * x * T) ^ 2 + Real.log q + Real.log x ≤
      x' / T * Real.log (q * x' * T) ^ 2 + Real.log q + Real.log x' := by
  have hx0 : 0 < x := by linarith
  have hx'0 : 0 < x' := by linarith
  have hT0 : 0 < T := by linarith
  have hqpos : 0 < q := by linarith
  have harg1 : 1 ≤ q * x * T := by
    have hqx : (2 : ℝ) ≤ q * x := by
      have h := mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
      simpa using h
    have h := mul_le_mul hqx hT (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    norm_num at h
    have h4 : (4 : ℝ) ≤ q * x * T := by simpa [mul_assoc] using h
    linarith
  have harg2 : 1 ≤ q * x' * T := by
    have hxx : (2 : ℝ) ≤ x' := by linarith
    have hqx : (2 : ℝ) ≤ q * x' := by
      have h := mul_le_mul hq hxx (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
      simpa using h
    have h := mul_le_mul hqx hT (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    norm_num at h
    have h4 : (4 : ℝ) ≤ q * x' * T := by simpa [mul_assoc] using h
    linarith
  have hlog1 : 0 ≤ Real.log (q * x * T) := Real.log_nonneg harg1
  have hlog2 : Real.log (q * x * T) ≤ Real.log (q * x' * T) := by
    apply Real.log_le_log (by positivity)
    have : q * x * T ≤ q * x' * T := by
      apply mul_le_mul_of_nonneg_right _ hT0.le
      exact mul_le_mul_of_nonneg_left hxx' hqpos.le
    exact this
  have hsq : Real.log (q * x * T) ^ 2 ≤ Real.log (q * x' * T) ^ 2 :=
    pow_le_pow_left₀ hlog1 hlog2 2
  have hdiv : x / T ≤ x' / T := div_le_div_of_nonneg_right hxx' hT0.le
  have hprod : x / T * Real.log (q * x * T) ^ 2 ≤
      x' / T * Real.log (q * x' * T) ^ 2 :=
    mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
  have hlogx : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx'
  linarith

private theorem real_window_w4n7q :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T T' : ℝ, 2 ≤ T → T ≤ T' → T' ≤ T + 4 → ∀ x : ℝ, 2 ≤ x →
      ∀ W : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ W ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| ∧ |ρ.im| < T') →
      ‖∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ‖ ≤
        A * ((x : ℝ) / T * Real.log ((q : ℝ) * T)) := by
  obtain ⟨A0, hA0, hA⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  refine ⟨16 * A0, by positivity, ?_⟩
  intro q _ χ _ T T' hT hTT' hT' x hx W hW
  set f := DirichletCharacter.LFunction χ
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hqT2 : 2 ≤ (q : ℝ) * T := by
    calc (2 : ℝ) = 1 * 2 := by ring
      _ ≤ (q : ℝ) * T := mul_le_mul hq1 hT (by norm_num) hqpos.le
  have hlog : ∀ t : ℝ, |t| ≤ T + 3 →
      Real.log ((q : ℝ) * (|t| + 2)) ≤ 4 * Real.log ((q : ℝ) * T) := by
    intro t ht
    have hlogpos : 0 < Real.log ((q : ℝ) * T) := Real.log_pos (by linarith)
    have h1 : |t| + 2 ≤ 4 * T := by
      have := abs_nonneg t; nlinarith
    have hargle : (q : ℝ) * (|t| + 2) ≤ 4 * ((q : ℝ) * T) := by
      calc (q : ℝ) * (|t| + 2) ≤ (q : ℝ) * (4 * T) :=
            mul_le_mul_of_nonneg_left h1 hqpos.le
        _ = 4 * ((q : ℝ) * T) := by ring
    have hlog4 : Real.log (4 : ℝ) ≤ 2 * Real.log ((q : ℝ) * T) := by
      have h4le : (4 : ℝ) ≤ ((q : ℝ) * T) ^ 2 := by nlinarith
      calc Real.log 4 ≤ Real.log (((q : ℝ) * T) ^ 2) :=
            Real.log_le_log (by norm_num) h4le
        _ = 2 * Real.log ((q : ℝ) * T) := by rw [Real.log_pow]; norm_num
    calc Real.log ((q : ℝ) * (|t| + 2))
        ≤ Real.log (4 * ((q : ℝ) * T)) :=
          Real.log_le_log (by positivity) hargle
      _ = Real.log 4 + Real.log ((q : ℝ) * T) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ 4 * Real.log ((q : ℝ) * T) := by linarith
  have hcount : ∀ t : ℝ, |t| ≤ T + 3 → ∀ S ⊆ W, (∀ ρ ∈ S, |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℝ) ≤ 4 * A0 * Real.log ((q : ℝ) * T) := by
    intro t ht S hS hSt
    have h := hA q χ t S fun ρ hρ => by
      obtain ⟨hz, h0, h1, -, -⟩ := (hW ρ).1 (hS hρ)
      exact ⟨hz, h0, h1, hSt ρ hρ⟩
    calc _ ≤ A0 * Real.log ((q : ℝ) * (|t| + 2)) := h
      _ ≤ A0 * (4 * Real.log ((q : ℝ) * T)) :=
            mul_le_mul_of_nonneg_left (hlog t ht) hA0
      _ = _ := by ring
  classical
  let P1 : ℂ → Prop := fun ρ => 0 ≤ ρ.im
  let P2 : ℂ → Prop := fun ρ => |ρ.im| ≤ T + 2
  have hsplit : ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) =
      ∑ ρ ∈ (W.filter P1).filter P2, (analyticOrderNatAt f ρ : ℝ) +
      ∑ ρ ∈ (W.filter P1).filter (fun ρ => ¬ P2 ρ), (analyticOrderNatAt f ρ : ℝ) +
      (∑ ρ ∈ (W.filter (fun ρ => ¬ P1 ρ)).filter P2, (analyticOrderNatAt f ρ : ℝ) +
      ∑ ρ ∈ (W.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ P2 ρ),
        (analyticOrderNatAt f ρ : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have hmem : ∀ ρ ∈ W, T ≤ |ρ.im| ∧ |ρ.im| < T + 4 := fun ρ hρ => by
    obtain ⟨-, -, -, h1, h2⟩ := (hW ρ).1 hρ
    exact ⟨le_of_lt h1, by linarith⟩
  have sub1 : ∀ (Q R : ℂ → Prop) [DecidablePred Q] [DecidablePred R],
      (W.filter Q).filter R ⊆ W := fun Q R _ _ ρ h =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
  have w1 := hcount (T + 1) (by rw [abs_of_pos (by linarith)]; linarith) _ (sub1 P1 P2)
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_nonneg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have w2 := hcount (T + 3) (by rw [abs_of_pos (by linarith)]) _ (sub1 P1 (fun ρ => ¬ P2 ρ))
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2, not_le] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_nonneg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have w3 := hcount (-(T + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) _
    (sub1 (fun ρ => ¬ P1 ρ) P2)
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2, not_le] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_neg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have w4 := hcount (-(T + 3)) (by rw [abs_neg, abs_of_pos (by linarith)]) _
    (sub1 (fun ρ => ¬ P1 ρ) (fun ρ => ¬ P2 ρ))
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2, not_le] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_neg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have htot : ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) ≤ 16 * A0 * Real.log ((q : ℝ) * T) := by
    rw [hsplit]; linarith
  have hterm : ∀ ρ ∈ W, ‖(analyticOrderNatAt f ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (analyticOrderNatAt f ρ : ℝ) * ((x : ℝ) / T) := fun ρ hρ => by
    obtain ⟨-, -, hre, hle, -⟩ := (hW ρ).1 hρ
    have hle' : T ≤ |ρ.im| := le_of_lt hle
    have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ ρ.re ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hre.le
        _ = x := Real.rpow_one x
    have hρ : T ≤ ‖ρ‖ := hle'.trans (Complex.abs_im_le_norm ρ)
    have hρ0 : 0 < ‖ρ‖ := lt_of_lt_of_le hT0 hρ
    rw [norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ hρ0]
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := Nat.cast_nonneg _
    calc (analyticOrderNatAt f ρ : ℝ) * ‖(x : ℂ) ^ ρ‖ ≤
          (analyticOrderNatAt f ρ : ℝ) * x :=
          mul_le_mul_of_nonneg_left hpow hm
      _ = (analyticOrderNatAt f ρ : ℝ) * ((x : ℝ) / T) * T := by field_simp
      _ ≤ (analyticOrderNatAt f ρ : ℝ) * ((x : ℝ) / T) * ‖ρ‖ :=
          mul_le_mul_of_nonneg_left hρ (by positivity)
  calc ‖∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ W, ‖(analyticOrderNatAt f ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) * ((x : ℝ) / T) := Finset.sum_le_sum hterm
    _ = (∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ)) * ((x : ℝ) / T) := by rw [Finset.sum_mul]
    _ ≤ 16 * A0 * Real.log ((q : ℝ) * T) * ((x : ℝ) / T) :=
        mul_le_mul_of_nonneg_right htot (by positivity)
    _ = _ := by ring

private lemma tsum_half_ind_eq_Icc_w4n7q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) :
    (∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0)) =
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) -
        (if ((⌊x⌋₊ : ℕ) : ℝ) = x then
          (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt ⌊x⌋₊ : ℂ) * χ (⌊x⌋₊ : ZMod q)
        else 0) := by
  classical
  let a : ℕ → ℂ := fun m => χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)
  let n := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hn2 : 2 ≤ n := Nat.le_floor hx
  let f : ℕ → ℂ := fun m => a m *
    (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0)
  have ha0 : ∀ m ∉ Finset.range (n + 1), f m = 0 := by
    intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    have hxlt : x < (m : ℝ) := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hnotlt : ¬ ((m : ℝ) < x) := not_lt.mpr hxlt.le
    have hne : (m : ℝ) ≠ x := ne_of_gt hxlt
    simp [f, hnotlt, hne]
  have htsum : (∑' m : ℕ, f m) = ∑ m ∈ Finset.range (n + 1), f m :=
    tsum_eq_sum ha0
  have hf0 : f 0 = 0 := by
    have hΛ0 : ArithmeticFunction.vonMangoldt 0 = 0 := by
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
    simp [f, a, hΛ0]
  have hmid : ∀ m ∈ Finset.Icc 1 (n - 1), (m : ℝ) < x := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have h1 : ((m : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm.2
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have hfl := Nat.floor_le hx0
    rw [hsub] at h1
    linarith
  have hsum_mid : (∑ m ∈ Finset.range n, f m) = ∑ m ∈ Finset.Icc 1 (n - 1), a m := by
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hf0, zero_add]
    apply Finset.sum_congr rfl
    intro m hm
    have hlt := hmid m hm
    simp [f, hlt]
  have hstep : Finset.sum (Finset.range (n + 1)) f =
      (∑ m ∈ Finset.Icc 1 n, a m) -
        (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else 0) := by
    rw [Finset.sum_range_succ, hsum_mid]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hnle : (n : ℝ) ≤ x := Nat.floor_le hx0
    by_cases hnx : (n : ℝ) = x
    · have hnot : ¬ (n : ℝ) < x := by linarith
      have hxx : ¬ x < x := lt_irrefl x
      simp only [hnot, hnx, hxx, if_false, if_true]
      ring
    · have hlt : (n : ℝ) < x := lt_of_le_of_ne hnle hnx
      simp only [hlt, hnx, if_true, if_false]
      ring
  change (∑' m : ℕ, f m) = (∑ m ∈ Finset.Icc 1 n,
      (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) -
    (if (n : ℝ) = x then (1 / 2 : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) else 0)
  rw [htsum, hstep]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm; simp [a, mul_comm]
  · by_cases h : (n : ℝ) = x
    · simp only [if_pos h]; simp [a]; ring
    · simp only [if_neg h]

private theorem half_kernel_error_real_w4n7q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) {c T : ℝ} (hc : 1 < c) (hT : 0 < T) (m : ℕ) :
    ‖χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0) -
      χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        LeanLab.DERZ1997.Decomp1529b.perronI (x / m) c T‖ ≤
      ArithmeticFunction.vonMangoldt m * (x / m) ^ c *
          min 1 (1 / (T * |Real.log (x / m)|)) +
        (if (m : ℝ) = x then ArithmeticFunction.vonMangoldt m * c / T else 0) := by
  have hE0 : 0 ≤ ArithmeticFunction.vonMangoldt m * (x / m) ^ c *
      min 1 (1 / (T * |Real.log (x / m)|)) := by
    have : 0 ≤ x / (m : ℝ) := by positivity
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hF : 0 ≤ (if ((0 : ℕ) : ℝ) = x then
        ArithmeticFunction.vonMangoldt 0 * c / T else 0) := by
      split_ifs
      · have := ArithmeticFunction.vonMangoldt_nonneg (n := 0)
        have : 0 < c := by linarith
        positivity
      · exact le_rfl
    simpa [LeanLab.DERZ1997.Decomp1529b.perronI] using add_nonneg hE0 hF
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : ‖(χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ))‖ ≤
      ArithmeticFunction.vonMangoldt m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  by_cases hmn : (m : ℝ) = x
  · have hdiv : x / (m : ℝ) = 1 := by
      rw [← hmn]; exact div_self hm0.ne'
    have hlt : ¬ ((m : ℝ) < x) := by linarith
    rw [if_neg hlt, if_pos hmn, if_pos hmn, hdiv]
    rw [show χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) * (1 / 2 : ℂ) -
        χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
          LeanLab.DERZ1997.Decomp1529b.perronI 1 c T =
        -((χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) *
          (LeanLab.DERZ1997.Decomp1529b.perronI 1 c T - 1 / 2)) by ring,
      norm_neg, norm_mul]
    have hk := LeanLab.DERZ1997.Decomp1529b.perron_one (by linarith : 0 < c) hT
    have h1 := mul_le_mul hh hk (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    have h2 : ArithmeticFunction.vonMangoldt m * (c / T) =
        ArithmeticFunction.vonMangoldt m * c / T := by ring
    have hEzero : ArithmeticFunction.vonMangoldt m * (1 : ℝ) ^ c *
        min 1 (1 / (T * |Real.log 1|)) = 0 := by
      rw [Real.log_one, abs_zero, mul_zero, div_zero]
      norm_num
    rw [hEzero, zero_add]
    linarith [h1, h2]
  · rw [show (if (m : ℝ) = x then ArithmeticFunction.vonMangoldt m * c / T else 0) = 0 from
      if_neg hmn, add_zero]
    have hx0 : (0 : ℝ) < x := by linarith
    have hne : (m : ℝ) ≠ x := hmn
    have hw : (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0) =
        (if (m : ℝ) < x then (1 : ℂ) else 0) := by
      by_cases hlt : (m : ℝ) < x
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt, if_neg hmn]
    rw [hw]
    have hk : ‖LeanLab.DERZ1997.Decomp1529b.perronI (x / m) c T -
          (if (m : ℝ) < x then (1 : ℂ) else 0)‖ ≤
        (x / m) ^ c * min 1 (1 / (T * |Real.log (x / m)|)) := by
      by_cases hlt : (m : ℝ) < x
      · have hy : 1 < x / m := (one_lt_div hm0).mpr hlt
        simpa [hlt, abs_of_pos (Real.log_pos hy)] using
          LeanLab.DERZ1997.Decomp1529b.perron_gt_one hy (by linarith) hT
      · have hlt' : x < (m : ℝ) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        have hy : x / m < 1 := (div_lt_one hm0).mpr hlt'
        have hy0 : 0 < x / m := div_pos hx0 hm0
        have hne1 : x / m ≠ 1 := ne_of_lt hy
        simpa [hlt, hy] using
          LeanLab.DERZ1997.Decomp1529b.perron_lt_one hy0 hy (by linarith) hT
    rw [show χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
          (if (m : ℝ) < x then (1 : ℂ) else 0) -
        χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
          LeanLab.DERZ1997.Decomp1529b.perronI (x / m) c T =
        -((χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) *
          (LeanLab.DERZ1997.Decomp1529b.perronI (x / m) c T -
            (if (m : ℝ) < x then (1 : ℂ) else 0))) by ring,
      norm_neg, norm_mul]
    exact (mul_le_mul hh hk (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq
      (by ring)

private theorem real_perron_tsum_w4n7q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) {c T : ℝ} (hc : 1 < c) (hT : 0 < T) :
    ‖(∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0)) -
      ∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        LeanLab.DERZ1997.Decomp1529b.perronI (x / m) c T‖ ≤
      (∑' m : ℕ, ArithmeticFunction.vonMangoldt m * (x / m) ^ c *
          min 1 (1 / (T * |Real.log (x / m)|))) +
        (∑' m : ℕ, if (m : ℝ) = x then ArithmeticFunction.vonMangoldt m * c / T else 0) := by
  classical
  have hx0 : (0 : ℝ) < x := by linarith
  let a : ℕ → ℂ := fun m => χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
    (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0)
  let b : ℕ → ℂ := fun m => χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
    LeanLab.DERZ1997.Decomp1529b.perronI (x / m) c T
  let E : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m * (x / m) ^ c *
    min 1 (1 / (T * |Real.log (x / m)|))
  let F : ℕ → ℝ := fun m => if (m : ℝ) = x then ArithmeticFunction.vonMangoldt m * c / T else 0
  have hE0 : ∀ m, 0 ≤ E m := fun m => by dsimp [E]; positivity
  have hE : Summable E := by
    apply (LeanLab.DERZ1997.Perron136.perron_coeff_summable hx0 hc).of_nonneg_of_le hE0
    intro m
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hF : Summable F := by
    by_cases hint : ∃ n : ℕ, (n : ℝ) = x
    · obtain ⟨n, hn⟩ := hint
      refine summable_of_ne_finset_zero (s := {n}) ?_
      intro m hm
      simp only [Finset.mem_singleton] at hm
      have hne : (m : ℝ) ≠ x := by
        intro h
        exact hm (Nat.cast_injective (by rw [h, hn]))
      simp [F, hne]
    · refine summable_of_ne_finset_zero (s := (∅ : Finset ℕ)) ?_
      intro m _
      have hne : (m : ℝ) ≠ x := fun h => hint ⟨m, h⟩
      simp [F, hne]
  have ha0 : ∀ m ∉ Finset.range (⌊x⌋₊ + 1), a m = 0 := by
    intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    have hxlt : x < (m : ℝ) := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hnotlt : ¬ ((m : ℝ) < x) := not_lt.mpr hxlt.le
    have hne : (m : ℝ) ≠ x := ne_of_gt hxlt
    simp [a, hnotlt, hne]
  have ha : Summable a := summable_of_ne_finset_zero ha0
  have he : ∀ m, ‖a m - b m‖ ≤ E m + F m := fun m =>
    half_kernel_error_real_w4n7q χ hx hc hT m
  have hd : Summable (fun m => a m - b m) := (hE.add hF).of_norm_bounded he
  have hb : Summable b := by
    convert ha.sub hd using 1
    funext m
    simp [a, b]
  rw [← ha.tsum_sub hb, ← hE.tsum_add hF]
  exact tsum_of_norm_bounded (hE.add hF).hasSum he

private theorem real_perron_explicit_w4n7q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) {T : ℝ} (hT : 2 ≤ T) :
    ‖(∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0)) -
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        -(deriv (DirichletCharacter.LFunction χ)
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
          DirichletCharacter.LFunction χ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)) *
        (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
          (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I))‖ ≤
      (434 : ℝ) * (x * Real.log x ^ 2 / T + Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlx1 : (1 / 2 : ℝ) ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hc : 1 < 1 + 1 / Real.log x := by
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hc3 : 1 + 1 / Real.log x ≤ 3 := by
    have h1 : 1 / Real.log x ≤ 2 := by
      rw [div_le_iff₀ hlx]; linarith
    linarith
  have hts := real_perron_tsum_w4n7q χ hx hc hT0
  have hbridge : (∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        LeanLab.DERZ1997.Decomp1529b.perronI (x / m) (1 + 1 / Real.log x) T) =
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        -(deriv (DirichletCharacter.LFunction χ)
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
          DirichletCharacter.LFunction χ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)) *
        ((x : ℝ) : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
          (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)) := by
    have h1 := LeanLab.DERZ1997.Decomp1529b.perron_character_tsum197 χ hx0 hc hT0
    have h2 := LeanLab.DERZ1997.Decomp574a.character_perron_logderiv574 χ x
      (1 + 1 / Real.log x) T hc
    exact h1.symm.trans h2
  have hEtail := LeanLab.DERZ1997.Decomp1529b2.perron_tail_arbitrary266 hx hT
  have hFbound : (∑' m : ℕ, if (m : ℝ) = x then
      ArithmeticFunction.vonMangoldt m * (1 + 1 / Real.log x) / T else 0) ≤
      (3 / 2 : ℝ) * Real.log x := by
    by_cases hint : ∃ n : ℕ, (n : ℝ) = x
    · obtain ⟨n, hn⟩ := hint
      have hsumF : (∑' m : ℕ, if (m : ℝ) = x then
          ArithmeticFunction.vonMangoldt m * (1 + 1 / Real.log x) / T else 0) =
          ArithmeticFunction.vonMangoldt n * (1 + 1 / Real.log x) / T := by
        rw [tsum_eq_single n]
        · simp [hn]
        · intro m hm
          have hne : (m : ℝ) ≠ x := by
            intro h
            exact hm (Nat.cast_injective (by rw [h, hn]))
          simp [hne]
      rw [hsumF]
      have hn2 : 2 ≤ n := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by rw [hn]; exact hx
        exact_mod_cast h2
      have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlogeq : Real.log n = Real.log x := congrArg Real.log hn
      have hcT : (1 + 1 / Real.log x) / T ≤ (3 / 2 : ℝ) := by
        rw [div_le_iff₀ hT0]
        nlinarith [hc3, hT]
      calc ArithmeticFunction.vonMangoldt n * (1 + 1 / Real.log x) / T
          = ArithmeticFunction.vonMangoldt n * ((1 + 1 / Real.log x) / T) := by ring
        _ ≤ Real.log n * (3 / 2) :=
            mul_le_mul hΛle hcT (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        _ = (3 / 2 : ℝ) * Real.log x := by rw [hlogeq]; ring
    · have hzero : ∀ m : ℕ, (if (m : ℝ) = x then
          ArithmeticFunction.vonMangoldt m * (1 + 1 / Real.log x) / T else 0) = (0 : ℝ) := by
        intro m; rw [if_neg (fun h => hint ⟨m, h⟩)]
      rw [show (fun m : ℕ => if (m : ℝ) = x then
          ArithmeticFunction.vonMangoldt m * (1 + 1 / Real.log x) / T else 0) = fun _ => 0 from
        funext hzero]
      simp only [tsum_zero]
      have hlog0 : 0 ≤ Real.log x := hlx.le
      positivity
  rw [hbridge] at hts
  have hEtail' : (∑' m : ℕ, ArithmeticFunction.vonMangoldt m *
      (x / m) ^ (1 + 1 / Real.log x) * min 1 (1 / (T * |Real.log (x / m)|))) ≤
      432 * (x * Real.log x ^ 2 / T) + 32 * Real.log x := hEtail
  calc ‖(∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if (m : ℝ) < x then (1 : ℂ) else if (m : ℝ) = x then (1 / 2 : ℂ) else 0)) -
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        -(deriv (DirichletCharacter.LFunction χ)
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
          DirichletCharacter.LFunction χ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)) *
        (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
          (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I))‖
      ≤ _ := hts
    _ ≤ (432 * (x * Real.log x ^ 2 / T) + 32 * Real.log x) + (3 / 2) * Real.log x :=
        add_le_add hEtail' hFbound
    _ ≤ 434 * (x * Real.log x ^ 2 / T + Real.log x) := by
        have hX : 0 ≤ x * Real.log x ^ 2 / T := by positivity
        have hL : 0 ≤ Real.log x := hlx.le
        nlinarith

private theorem real_contour_w4n7q : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 → ∀ T' K : ℝ, 2 ≤ T' → 0 ≤ K →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ τ ∈ ({T', -T'} : Set ℝ),
        χ.LFunction (σ + τ * Complex.I) ≠ 0 ∧
        ‖deriv χ.LFunction (σ + τ * Complex.I) / χ.LFunction (σ + τ * Complex.I)‖ ≤ K) →
      ∀ b : ℂ, LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.IsB χ b →
      ∀ x : ℝ, 2 ≤ x → ∀ Z' : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z' ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T') →
      ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T')..T',
          -(deriv χ.LFunction (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
            χ.LFunction (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)) *
          (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) /
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)) +
        (∑ ρ ∈ Z', (analyticOrderNatAt χ.LFunction ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
        ((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b -
        ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
          else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ ≤
        D * ((K + 1) * x / T' + Real.log ((q : ℝ) * T') / T' + Real.log x) := by
  obtain ⟨A1, hA1, h1⟩ := LeanLab.PNTPort.ExplicitPsi1.CharContour1122.near_horizontal_bound
  obtain ⟨A2, hA2, h2⟩ := LeanLab.PNTPort.ExplicitPsi1.CharContour1122.far_horizontal_bound
  obtain ⟨AL, -, hfl⟩ := LeanLab.PNTPort.ExplicitPsi1.CharEdges1122.logDeriv_far_left1122
  refine ⟨2 * A1 + 2 * A2, by positivity, ?_⟩
  intro q _ χ hprim hχ T' K hT' hK hgood b hb x hx Z' hZ'
  have hx2 : (2 : ℝ) ≤ x := hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx := LeanLab.PNTPort.ExplicitPsi1.CharContour1122.half_le_log hx2
  have hT0 : 0 < T' := by linarith
  have hc1 : 1 < 1 + 1 / Real.log x := by
    have : 0 < 1 / Real.log x := by
      have : 0 < Real.log x := by linarith
      positivity
    linarith
  have hc0 : 0 < 1 + 1 / Real.log x := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with h | h
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hre1 : ∀ z : ℂ, 1 ≤ z.re → χ.LFunction z ≠ 0 := fun z h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h
  have hgoodz : ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 2 → (z.im = T' ∨ z.im = -T') →
      χ.LFunction z ≠ 0 := by
    intro z h1 h2 h3
    have hm : z.im ∈ ({T', -T'} : Set ℝ) := by
      rcases h3 with h | h <;> rw [h] <;> simp
    have := (hgood z.re ⟨h1, h2⟩ z.im hm).1
    rwa [Complex.re_add_im] at this
  have hbd : ∀ z ∈ RectangleBorder (⟨-1 / 2, -T'⟩ : ℂ) ⟨1 + 1 / Real.log x, T'⟩,
      χ.LFunction z ≠ 0 := by
    intro z hz
    have hzR := (LeanLab.PNTPort.ExplicitPsi1.mem_rect (c := 1 + 1 / Real.log x) (T := T') (by linarith) hT0.le).1
      (rectangleBorder_subset_rectangle _ _ hz)
    rcases LeanLab.PNTPort.ExplicitPsi1.border_cases hz with h | h | h | h
    · by_cases h1 : 1 ≤ z.re
      · exact hre1 z h1
      · exact hgoodz z hzR.1.1 (by linarith) (Or.inr h)
    · refine (hfl q χ hprim z (by rw [h]) (fun j => ?_)).1
      have hh := Complex.abs_re_le_norm (z + j)
      have e : (z + j).re = -1 / 2 + j := by simp [h]
      rw [e] at hh
      rcases le_or_gt 1 j with hj | hj
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        rw [abs_of_nonneg (by linarith)] at hh; linarith
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
        rw [abs_of_neg (by linarith)] at hh; linarith
    · by_cases h1 : 1 ≤ z.re
      · exact hre1 z h1
      · exact hgoodz z hzR.1.1 (by linarith) (Or.inl h)
    · exact hre1 z (by rw [h]; linarith)
  have hZset : (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ
      (1 + 1 / Real.log x) T').toFinset.erase 0 = Z' := by
    ext ρ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, hZ']
    constructor
    · rintro ⟨hne, hR, hz⟩
      have hR' := (LeanLab.PNTPort.ExplicitPsi1.mem_rect (c := 1 + 1 / Real.log x) (T := T') (by linarith) hT0.le).1 hR
      have hre0 : 0 < ρ.re := by
        by_contra hneg
        push_neg at hneg
        obtain ⟨k, hk⟩ :=
          (LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.LFunction_eq_zero_iff_of_re_nonpos
            hprim hχ ha hneg).1 hz
        have hkre := congrArg Complex.re hk
        simp at hkre
        have hlt : ((a + 2 * k : ℕ) : ℝ) < 1 := by push_cast; linarith [hR'.1.1]
        have hnat : a + 2 * k = 0 := by
          have : a + 2 * k < 1 := by exact_mod_cast hlt
          omega
        have ha0 : a = 0 := by omega
        have hk0 : k = 0 := by omega
        subst ha0 hk0
        apply hne
        rw [hk]; simp
      have hre1' : ρ.re < 1 := by
        by_contra h
        push_neg at h
        exact hre1 ρ h hz
      have him : |ρ.im| < T' := by
        have hle : |ρ.im| ≤ T' := abs_le.mpr hR'.2
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          refine hgoodz ρ (by linarith) (by linarith) ?_ hz
          rcases abs_eq (by linarith : (0 : ℝ) ≤ T') |>.1 h with h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
      exact ⟨hz, hre0, hre1', him⟩
    · rintro ⟨hz, hre0, hre1', him⟩
      refine ⟨fun h => by rw [h] at hre0; simp at hre0, ?_, hz⟩
      rw [LeanLab.PNTPort.ExplicitPsi1.mem_rect (c := 1 + 1 / Real.log x) (T := T') (by linarith) hT0.le]
      rw [abs_lt] at him
      exact ⟨⟨by linarith, by linarith⟩, ⟨him.1.le, him.2.le⟩⟩
  have hR1 : RectangleIntegral' (fun s : ℂ => -(deriv χ.LFunction s /
        χ.LFunction s) * (x : ℂ) ^ s / s)
        ⟨-1 / 2, -T'⟩ ⟨1 + 1 / Real.log x, T'⟩ =
      -(((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b) -
        ∑ ρ ∈ Z', (analyticOrderNatAt χ.LFunction ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    unfold LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.IsB at hb
    rcases hb with ⟨ho, rfl⟩ | ⟨he, hlim⟩
    · have h0 := (LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.residue_zero_odd
        hprim hχ ho hx0).1
      have hR := LeanLab.PNTPort.ExplicitPsi1.CharRect1122.char_rect_explicit_of_ne_zero
        χ hχ hx0 hc0 hT0 h0 hbd
      have hZ0 : (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ
          (1 + 1 / Real.log x) T').toFinset = Z' := by
        rw [← hZset, Finset.erase_eq_of_notMem]
        rw [Set.Finite.mem_toFinset]
        exact fun h => h0 h.2
      rw [if_neg (LeanLab.PNTPort.ExplicitPsi1.CharContour1122.not_even_of_odd' ho), hR, hZ0]
      simp
    · obtain ⟨b0, hb0, hR⟩ :=
        LeanLab.PNTPort.ExplicitPsi1.CharRect1122.char_rect_explicit_even_primitive
          χ hχ hprim he hx0 hc0 hT0 hbd
      have hbb : b0 = b := tendsto_nhds_unique hb0 hlim
      rw [if_pos he, hR, hZset, hbb]
  have hR2 := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.tendsto_rect_left_char
    hprim hχ ha hx1 hT0
  have htr : (if a = 0 then ((-(1 / 2) * Real.log (1 - (x⁻¹) ^ 2) : ℝ) : ℂ)
        else (((1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)) =
      ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ) := by
    rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · rw [if_pos rfl, if_pos he]
    · rw [if_neg one_ne_zero, if_neg
        (LeanLab.PNTPort.ExplicitPsi1.CharContour1122.not_even_of_odd' ho)]
  rw [htr] at hR2
  have hleft := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.left_edge_tendsto_zero_of_leaf
    hprim hχ hx1 hT0
  have hK1b := h1 q χ x hx2 (-T') K (by linarith) hK
    (fun σ hσ => (hgood σ hσ (-T') (by simp)).2)
  have hK1t := h1 q χ x hx2 T' K (by linarith) hK
    (fun σ hσ => (hgood σ hσ T' (by simp)).2)
  rw [abs_neg, abs_of_pos hT0] at hK1b
  rw [abs_of_pos hT0] at hK1t
  have hK2b := fun Kn : ℕ => h2 q χ hprim x hx2 (-T')
    (by rw [abs_neg, abs_of_pos hT0]; exact hT')
    (-2 * (Kn : ℝ) - 1 / 2) (by have := (Nat.cast_nonneg Kn : (0 : ℝ) ≤ Kn); linarith)
  have hK2t := fun Kn : ℕ => h2 q χ hprim x hx2 T'
    (by rw [abs_of_pos hT0]; exact hT')
    (-2 * (Kn : ℝ) - 1 / 2) (by have := (Nat.cast_nonneg Kn : (0 : ℝ) ≤ Kn); linarith)
  simp only [abs_neg, abs_of_pos hT0] at hK2b hK2t
  have hcore := LeanLab.PNTPort.ExplicitPsi1.CharContour1122.contour_core
    (fun s : ℂ => -(deriv χ.LFunction s / χ.LFunction s) * (x : ℂ) ^ s / s)
    (1 + 1 / Real.log x) T' (A1 * ((K + 1) * x / T'))
    (A2 * (Real.log ((q : ℝ) * T') / T')) _ hR2 hleft hK1b hK1t hK2b hK2t
  rw [hR1] at hcore
  have e : ∀ P S zl tr : ℂ, P + S + zl + b - tr = P - (-(zl + b) - S) - tr := by
    intros; ring
  rw [e]
  refine hcore.trans ?_
  have hlq : 0 ≤ Real.log ((q : ℝ) * T') := Real.log_nonneg (by nlinarith)
  have t1 : 0 ≤ (K + 1) * x / T' := by positivity
  have t2 : 0 ≤ Real.log ((q : ℝ) * T') / T' := by positivity
  have t3 : 0 ≤ Real.log x := by linarith
  nlinarith [mul_nonneg hA1 t2, mul_nonneg hA1 t3, mul_nonneg hA2 t1, mul_nonneg hA2 t3]

private lemma real_triv_bound_w4n7q {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 2 ≤ x) :
    ‖((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ ≤
      2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hu_le : x⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hx0]
    linarith
  have hu2_le : (x⁻¹) ^ 2 ≤ 1 / 4 := by nlinarith
  have hone : (1 : ℝ) ≤ 2 * Real.log x := by
    have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h := Real.log_two_gt_d9
    linarith
  have hlog_no : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → |Real.log (1 - u)| ≤ 1 := by
    intro u hu hu1
    have hpos : 0 < 1 - u := by linarith
    have hneg : Real.log (1 - u) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    rw [abs_of_nonpos hneg]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have he : Real.log ((1 - u)⁻¹) = -Real.log (1 - u) := Real.log_inv _
    rw [he] at hle
    have hinv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [ne_of_gt hpos]; ring
    have hratio : u / (1 - u) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    linarith
  have hlog_yes : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → |Real.log (1 + u)| ≤ 1 := by
    intro u hu hu1
    have hpos : 0 < 1 + u := by linarith
    have hnonneg : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hnonneg]
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog_sq : |Real.log (1 - (x⁻¹) ^ 2)| ≤ 1 := by
    have hu2pos : 0 < (x⁻¹) ^ 2 := by positivity
    exact hlog_no ((x⁻¹) ^ 2) hu2pos (by linarith)
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs with he
  · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2) * |Real.log (1 - (x⁻¹) ^ 2)|
        ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hlog_sq (by norm_num)
      _ = 1 / 2 := by norm_num
      _ ≤ 1 := by norm_num
      _ ≤ 2 * Real.log x := hone
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hdiff : |Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)| ≤ 2 := by
      calc |Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)|
          ≤ |Real.log (1 + x⁻¹)| + |Real.log (1 - x⁻¹)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hlog_yes _ hu0 hu_le) (hlog_no _ hu0 hu_le)
        _ = 2 := by norm_num
    calc (1 / 2) * |Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)|
        ≤ (1 / 2) * 2 := mul_le_mul_of_nonneg_left hdiff (by norm_num)
      _ = 1 := by norm_num
      _ ≤ 2 * Real.log x := hone

private lemma norm_add_sub_chain_w4n7q (a b c d e f g : ℂ) :
    ‖a + b + c - d - e - f + g‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_add_le (a + b + c - d - e - f) g
  have h2 := norm_sub_le (a + b + c - d - e) f
  have h3 := norm_sub_le (a + b + c - d) e
  have h4 := norm_sub_le (a + b + c) d
  have h5 := norm_add_le (a + b) c
  have h6 := norm_add_le a b
  linarith

set_option maxHeartbeats 2000000 in
private theorem nonprincipal_prefix_real_w4n7q :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ x : ℝ, 2 ≤ x → T ≤ x →
      ‖(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
          (∑ ρ ∈ Z, (mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ‖ ≤
        D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log q + Real.log x) := by
  obtain ⟨CG, hCG, hG⟩ := LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.good_height_ge_two
  obtain ⟨DC, hDC, hC⟩ := real_contour_w4n7q
  obtain ⟨AW, hAW, hW⟩ := real_window_w4n7q
  obtain ⟨Cb, hCb, hB⟩ := LeanLab.PNTPort.ExplicitPsi1.CharBRegroup1122.b_regroup
  refine ⟨434 + DC * (4 * CG + 3) + AW + Cb + 4, by
    have h1 := hDC; have h2 := hCG
    positivity, ?_⟩
  intro q _ χ hprim hχ T hT Z hZ x hx hTx
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hxT4 : (4 : ℝ) ≤ (q : ℝ) * x * T := by
    have hxTgood : (4 : ℝ) ≤ x * T := by
      have h := mul_le_mul hx hT (by norm_num : (0 : ℝ) ≤ 2) hx0.le
      norm_num at h
      exact h
    have hqT : (4 : ℝ) ≤ (q : ℝ) * (x * T) := by
      have h := mul_le_mul hq1 hxTgood (by norm_num : (0 : ℝ) ≤ 4) hqpos.le
      norm_num at h
      exact h
    simpa [mul_assoc] using hqT
  have hL1 : (1 : ℝ) ≤ Real.log ((q : ℝ) * x * T) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hxT4
    have : (1 : ℝ) < Real.log 4 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hlogq_le : Real.log q ≤ Real.log ((q : ℝ) * x * T) := by
    apply Real.log_le_log (by positivity)
    calc q = (q : ℝ) * 1 := by ring
      _ ≤ (q : ℝ) * x * T := by
        have : (1 : ℝ) ≤ x * T := by nlinarith
        nlinarith
  have hlogx_le : Real.log x ≤ Real.log ((q : ℝ) * x * T) := by
    apply Real.log_le_log hx0
    have hqT : (1 : ℝ) ≤ (q : ℝ) * T := by
      exact one_le_mul_of_one_le_of_one_le hq1 (by linarith)
    calc x = 1 * x := by ring
      _ ≤ ((q : ℝ) * T) * x := mul_le_mul_of_nonneg_right hqT hx0.le
      _ = (q : ℝ) * x * T := by ring
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * x * T) := by linarith
  -- good height
  obtain ⟨T', hTT', hT'4, hT'5, hgood⟩ := hG q χ hprim T hT
  have hT'2 : 2 ≤ T' := by linarith
  have hT'0 : 0 < T' := by linarith
  have hT'leT4 : T' ≤ T + 4 := hT'4
  -- zero set at good height
  obtain ⟨Z0, hZ0⟩ := LeanLab.BhowmikGrimmelt2026.character_zero_finset504 χ T'
  let Z' : Finset ℂ := Z0
  have hZ'mem : ∀ ρ : ℂ, ρ ∈ Z' ↔ χ.LFunction ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T' := by
    intro ρ
    dsimp [Z']
    rw [hZ0 ρ]
    constructor
    · rintro ⟨hz, h0, h1, him⟩
      refine ⟨hz, h0, h1, ?_⟩
      by_contra hge
      have hEq : |ρ.im| = T' := le_antisymm him (le_of_not_gt hge)
      have hposT : 0 ≤ T' := by linarith
      rcases (abs_eq hposT).mp hEq with himT | himT
      · have hne := (hgood ρ.re ⟨by linarith, by linarith⟩ T' (by simp)).1
        apply hne
        have heq : ρ = (ρ.re : ℂ) + (T' : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [himT]
        rw [← heq]; exact hz
      · have hne := (hgood ρ.re ⟨by linarith, by linarith⟩ (-T') (by simp)).1
        apply hne
        have heq : ρ = (ρ.re : ℂ) + (((-T' : ℝ) : ℂ)) * Complex.I := by
          apply Complex.ext <;> simp [himT]
        rw [← heq]; exact hz
    · rintro ⟨hz, h0, h1, him⟩
      exact ⟨hz, h0, h1, him.le⟩
  let W : Finset ℂ := Z'.filter (fun ρ => ¬ |ρ.im| ≤ T)
  have hWmem : ∀ ρ : ℂ, ρ ∈ W ↔ χ.LFunction ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| ∧ |ρ.im| < T' := by
    intro ρ
    dsimp [W]
    rw [Finset.mem_filter, hZ'mem ρ]
    constructor
    · rintro ⟨⟨hz, h0, h1, him⟩, hgt⟩
      exact ⟨hz, h0, h1, not_le.mp hgt, him⟩
    · rintro ⟨hz, h0, h1, hge, him⟩
      exact ⟨⟨hz, h0, h1, him⟩, not_le.mpr hge⟩
  have hZeq : Z = Z'.filter (fun ρ => |ρ.im| ≤ T) := by
    ext ρ
    rw [Finset.mem_filter, hZ'mem ρ]
    constructor
    · intro hρ
      have hz := (hZ ρ).1 hρ
      obtain ⟨hL, h0, h1, himle⟩ := hz
      refine ⟨⟨hL, h0, h1, ?_⟩, himle⟩
      rcases lt_or_eq_of_le (himle.trans hTT') with h | h
      · exact h
      · exfalso
        have hEq : |ρ.im| = T' := h
        have hposT : 0 ≤ T' := by linarith
        rcases (abs_eq hposT).mp hEq with himT | himT
        · have hne := (hgood ρ.re ⟨by linarith, by linarith⟩ T' (by simp)).1
          apply hne
          have heq : ρ = (ρ.re : ℂ) + (T' : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [himT]
          rw [← heq]; exact hL
        · have hne := (hgood ρ.re ⟨by linarith, by linarith⟩ (-T') (by simp)).1
          apply hne
          have heq : ρ = (ρ.re : ℂ) + (((-T' : ℝ) : ℂ)) * Complex.I := by
            apply Complex.ext <;> simp [himT]
          rw [← heq]; exact hL
    · rintro ⟨⟨hL, h0, h1, him⟩, himle⟩
      exact (hZ ρ).mpr ⟨hL, h0, h1, himle⟩
  have hsplitZ : ∀ f : ℂ → ℂ, (∑ ρ ∈ Z', f ρ) = (∑ ρ ∈ Z, f ρ) + (∑ ρ ∈ W, f ρ) := by
    intro f
    rw [hZeq]
    have h := Finset.sum_filter_add_sum_filter_not Z' (fun ρ : ℂ => |ρ.im| ≤ T) f
    have hW' : Z'.filter (fun ρ : ℂ => ¬ |ρ.im| ≤ T) = W := rfl
    rw [hW'] at h
    exact h.symm
  -- existence of b and bounds
  obtain ⟨b, hb⟩ := LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.exists_isB hprim hχ
  have hZ1mem : ∀ ρ : ℂ, ρ ∈ Z.filter (fun ρ => |ρ.im| < 1) ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 := by
    intro ρ
    rw [Finset.mem_filter, hZ]
    constructor
    · rintro ⟨⟨h0, h1, h2, _⟩, h4⟩; exact ⟨h0, h1, h2, h4⟩
    · rintro ⟨h0, h1, h2, h4⟩; exact ⟨⟨h0, h1, h2, by linarith⟩, h4⟩
  have hbdisj : ((χ.Odd ∧ b = deriv (DirichletCharacter.LFunction χ) 0 /
        DirichletCharacter.LFunction χ 0) ∨
      (χ.Even ∧ Tendsto (fun s => deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s - 1 / s) (nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ)) (nhds b))) := by
    unfold LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.IsB at hb
    exact hb
  have hbb : ‖b + ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ‖ ≤
      Cb * Real.log q := by
    have h := hB q χ hprim hχ b hbdisj (Z.filter (fun ρ => |ρ.im| < 1)) hZ1mem
    simpa [mult] using h
  -- notation
  let S (y : ℝ) : ℂ := ∑' m : ℕ, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) *
    (if (m : ℝ) < y then (1 : ℂ) else if (m : ℝ) = y then (1 / 2 : ℂ) else 0)
  let J (y : ℝ) : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T')..T',
    -(deriv χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + t * Complex.I) /
      χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + t * Complex.I)) *
    (y : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + t * Complex.I) /
      (((1 + 1 / Real.log y : ℝ) : ℂ) + t * Complex.I))
  let fz : ℂ → ℂ := fun ρ => (mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ
  have hmult : ∀ ρ : ℂ, (mult χ ρ : ℂ) =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) := fun ρ => by
    simp [mult]
  have hPer := real_perron_explicit_w4n7q χ hx hT'2
  have hK0 : 0 ≤ CG * Real.log ((q : ℝ) * max T 5) ^ 2 := by positivity
  have hCon := hC q χ hprim hχ T' (CG * Real.log ((q : ℝ) * max T 5) ^ 2)
    hT'2 hK0 hgood b hb x hx Z' hZ'mem
  have hWb := hW q χ hprim T T' hT hTT' hT'leT4 x hx W hWmem
  have hbS1 := hbb
  have htriv := real_triv_bound_w4n7q χ hx
  have hzl : ‖(((if χ.Even then Real.log x else 0 : ℝ) : ℂ))‖ ≤ Real.log x := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    split_ifs
    · rw [abs_of_nonneg h0]
    · simpa using h0
  have hts := tsum_half_ind_eq_Icc_w4n7q χ hx
  -- Ehalf
  let n := ⌊x⌋₊
  let EH : ℂ := if (n : ℝ) = x then
    (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) else 0
  have hEH : ‖EH‖ ≤ (1 / 2) * Real.log x := by
    dsimp [EH]
    split_ifs with hnx
    · have hn2 : 2 ≤ n := Nat.le_floor hx
      have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
        have := ArithmeticFunction.vonMangoldt_le_log (n := n)
        have hlogeq : Real.log (n : ℝ) = Real.log x := by rw [hnx]
        simpa [hlogeq] using this
      have hχle := χ.norm_le_one (n : ZMod q)
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, norm_mul, h12, Complex.norm_real, Real.norm_of_nonneg hΛ0]
      nlinarith [norm_nonneg (χ (n : ZMod q)), hχle, hΛ0, hΛle]
    · simp only [norm_zero]
      have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      linarith
  have hmainexpr : (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) =
      S x + EH := by
    dsimp [S, EH, n]
    rw [hts]
    ring
  -- Handle rows sum split and triangle
  set L := Real.log ((q : ℝ) * x * T) with hLdef
  set Eexpr : ℝ := x / T * L ^ 2 + Real.log q + Real.log x with hEdef
  have hX0 : 0 ≤ x / T * L ^ 2 := by positivity
  have hE0 : 0 ≤ Eexpr := by
    dsimp [Eexpr]
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have htx : 0 ≤ x / T := div_nonneg hx0.le hT0.le
    nlinarith [mul_nonneg htx (sq_nonneg L)]
  have hE_ge_L : L ≤ Eexpr := by
    have hLsq : L ≤ L ^ 2 := by nlinarith [hL1]
    have hxT : 1 ≤ x / T := (one_le_div hT0).mpr hTx
    have hle2 : L ^ 2 ≤ x / T * L ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg L) hxT
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    dsimp [Eexpr]; linarith
  have hE_ge_X : x / T * L ^ 2 ≤ Eexpr := by
    dsimp [Eexpr]; have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    linarith
  -- perron bound
  have hPerb : ‖S x - J x‖ ≤ 434 * Eexpr := by
    have hPer' : ‖S x - J x‖ ≤ 434 * (x * Real.log x ^ 2 / T' + Real.log x) := hPer
    refine hPer'.trans ?_
    have h1 : x * Real.log x ^ 2 / T' ≤ x / T * L ^ 2 := by
      have hsq : Real.log x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogx_le 2
      have hdiv : x / T' ≤ x / T := div_le_div_of_nonneg_left hx0.le hT0 hTT'
      calc x * Real.log x ^ 2 / T' = (x / T') * Real.log x ^ 2 := by ring
        _ ≤ (x / T) * L ^ 2 := by
          apply mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
        _ = x / T * L ^ 2 := by ring
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    dsimp [Eexpr]
    linarith [h1, hlogq0]
  -- contour bound
  have hmaxlog : Real.log ((q : ℝ) * max T 5) ≤ 2 * L := by
    have hT0max : max T 5 ≤ T + 3 := max_le (by linarith) (by linarith)
    have hle : (q : ℝ) * max T 5 ≤ ((q : ℝ) * x * T) ^ 2 := by
      have hTle : T + 3 ≤ 2 * x * T := by
        have h1 : T + 3 ≤ 2 * (T * T) := by nlinarith [hT]
        have h2 : T * T ≤ x * T := mul_le_mul_of_nonneg_right hTx hT0.le
        calc T + 3 ≤ 2 * (T * T) := h1
          _ ≤ 2 * (x * T) := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 2 * x * T := by ring
      have hmul : (q : ℝ) * max T 5 ≤ (q : ℝ) * (T + 3) :=
        mul_le_mul_of_nonneg_left hT0max hqpos.le
      have hmul2 : (q : ℝ) * (T + 3) ≤ (q : ℝ) * (2 * x * T) :=
        mul_le_mul_of_nonneg_left hTle hqpos.le
      have hsq : (q : ℝ) * (2 * x * T) ≤ ((q : ℝ) * x * T) ^ 2 := by
        have hxT2 : (2 : ℝ) ≤ x * T := by
          have h := mul_le_mul hx hT (by norm_num : (0 : ℝ) ≤ 2) hx0.le
          linarith
        have hxTpos : 0 ≤ x * T := by positivity
        have hqposT : 0 ≤ (q : ℝ) * (x * T) := mul_nonneg hqpos.le hxTpos
        calc (q : ℝ) * (2 * x * T)
            = (q : ℝ) * (x * T) * 2 := by ring
          _ ≤ (q : ℝ) * (x * T) * (x * T) :=
              mul_le_mul_of_nonneg_left hxT2 hqposT
          _ ≤ (q : ℝ) * (x * T) * ((q : ℝ) * (x * T)) := by
              apply mul_le_mul_of_nonneg_left _ hqposT
              exact le_mul_of_one_le_left hxTpos hq1
          _ = ((q : ℝ) * x * T) ^ 2 := by ring
      linarith
    calc Real.log ((q : ℝ) * max T 5)
        ≤ Real.log (((q : ℝ) * x * T) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * L := by rw [Real.log_pow, ← hLdef]; norm_num
  have hKle : CG * Real.log ((q : ℝ) * max T 5) ^ 2 ≤ 4 * CG * L ^ 2 := by
    have hpos2 : 0 ≤ Real.log ((q : ℝ) * max T 5) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ q := hq1
      have h2 : (1 : ℝ) ≤ max T 5 := le_trans (by norm_num) (le_max_right T 5)
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hsq : Real.log ((q : ℝ) * max T 5) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ hpos2 hmaxlog 2
    nlinarith [hCG.le, hL1, sq_nonneg L]
  have hConb : ‖J x + (∑ ρ ∈ Z', fz ρ) +
      ((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b -
      ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ ≤
      DC * (4 * CG + 3) * Eexpr := by
    dsimp [fz, mult]
    refine hCon.trans ?_
    have h1 : (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * x / T' ≤
        (4 * CG + 1) * (x / T * L ^ 2) := by
      have hTdiv : x / T' ≤ x / T := div_le_div_of_nonneg_left hx0.le hT0 hTT'
      have hA : CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1 ≤ (4 * CG + 1) * L ^ 2 := by
        have hL2 : 1 ≤ L ^ 2 := by nlinarith [hL1]
        nlinarith [hKle, hL2]
      calc (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * x / T'
          = (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * (x / T') := by ring
        _ ≤ ((4 * CG + 1) * L ^ 2) * (x / T) :=
            mul_le_mul hA hTdiv (by positivity) (by positivity)
        _ = (4 * CG + 1) * (x / T * L ^ 2) := by ring
    have h2 : Real.log ((q : ℝ) * T') / T' ≤ L := by
      have hqT'le : (q : ℝ) * T' ≤ ((q : ℝ) * x * T) ^ 2 := by
        have hT'le : T' ≤ 2 * x * T := by
          have h1 : T' ≤ T + 4 := hT'leT4
          have h2 : T + 4 ≤ 2 * x * T := by
            have h1 : T + 4 ≤ 2 * (T * T) := by nlinarith [hT]
            have h2' : T * T ≤ x * T := mul_le_mul_of_nonneg_right hTx hT0.le
            calc T + 4 ≤ 2 * (T * T) := h1
              _ ≤ 2 * (x * T) := mul_le_mul_of_nonneg_left h2' (by norm_num)
              _ = 2 * x * T := by ring
          linarith
        have hmul : (q : ℝ) * T' ≤ (q : ℝ) * (2 * x * T) :=
          mul_le_mul_of_nonneg_left hT'le hqpos.le
        have hsq : (q : ℝ) * (2 * x * T) ≤ ((q : ℝ) * x * T) ^ 2 := by
          have hxT2 : (2 : ℝ) ≤ x * T := by
            have h := mul_le_mul hx hT (by norm_num : (0 : ℝ) ≤ 2) hx0.le
            linarith
          have hxTpos : 0 ≤ x * T := by positivity
          have hqposT : 0 ≤ (q : ℝ) * (x * T) := mul_nonneg hqpos.le hxTpos
          calc (q : ℝ) * (2 * x * T)
              = (q : ℝ) * (x * T) * 2 := by ring
            _ ≤ (q : ℝ) * (x * T) * (x * T) :=
                mul_le_mul_of_nonneg_left hxT2 hqposT
            _ ≤ (q : ℝ) * (x * T) * ((q : ℝ) * (x * T)) := by
                apply mul_le_mul_of_nonneg_left _ hqposT
                exact le_mul_of_one_le_left hxTpos hq1
            _ = ((q : ℝ) * x * T) ^ 2 := by ring
        linarith
      have hlog : Real.log ((q : ℝ) * T') ≤ 2 * L := by
        calc _ ≤ Real.log (((q : ℝ) * x * T) ^ 2) :=
              Real.log_le_log (by positivity) hqT'le
          _ = 2 * L := by rw [Real.log_pow, ← hLdef]; norm_num
      have h2T : 2 / T' ≤ 1 := by
        rw [div_le_one hT'0]; linarith
      have h2LT : 2 * L / T' ≤ L := by
        calc 2 * L / T' = (2 / T') * L := by ring
          _ ≤ 1 * L := mul_le_mul_of_nonneg_right h2T hlog0
          _ = L := one_mul L
      calc Real.log ((q : ℝ) * T') / T' ≤ (2 * L) / T' :=
            div_le_div_of_nonneg_right hlog hT'0.le
        _ ≤ L := h2LT
    have h3 : Real.log x ≤ Eexpr := le_trans hlogx_le hE_ge_L
    have hsum : (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * x / T' +
        Real.log ((q : ℝ) * T') / T' + Real.log x ≤ (4 * CG + 3) * Eexpr := by
      have hX : x / T * L ^ 2 ≤ Eexpr := hE_ge_X
      have h1E : (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * x / T' ≤
          (4 * CG + 1) * Eexpr :=
        h1.trans (mul_le_mul_of_nonneg_left hX (by positivity))
      have h2E : L ≤ Eexpr := hE_ge_L
      nlinarith [h1E, h2E, h3, hE0]
    calc DC * ((CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * x / T' +
          Real.log ((q : ℝ) * T') / T' + Real.log x)
        ≤ DC * ((4 * CG + 3) * Eexpr) := mul_le_mul_of_nonneg_left hsum hDC
      _ = DC * (4 * CG + 3) * Eexpr := by ring
  have hWb2 : ‖∑ ρ ∈ W, fz ρ‖ ≤ AW * Eexpr := by
    have h : ‖∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (x : ℂ) ^ ρ / ρ‖ ≤ AW * ((x : ℝ) / T * Real.log ((q : ℝ) * T)) := hWb
    dsimp [fz]
    simp only [mult]
    dsimp [fz] at *
    have hlogqT_le : Real.log ((q : ℝ) * T) ≤ L := by
      apply Real.log_le_log (by positivity)
      have h1 : (1 : ℝ) ≤ x := by linarith
      nlinarith
    have hlogqT0 : 0 ≤ Real.log ((q : ℝ) * T) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ q * T := by nlinarith [hq1, hT]
      simpa using this
    have hXL : (x : ℝ) / T * Real.log ((q : ℝ) * T) ≤ Eexpr := by
      calc x / T * Real.log ((q : ℝ) * T)
          ≤ x / T * L := mul_le_mul_of_nonneg_left hlogqT_le (by positivity)
        _ ≤ x / T * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [hL1]) (by positivity)
        _ ≤ Eexpr := hE_ge_X
    exact h.trans (mul_le_mul_of_nonneg_left hXL hAW)
  have hbbE : ‖b + ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ‖ ≤
      Cb * Eexpr := by
    refine hbb.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ hCb
    have := hlogq_le
    linarith [hE_ge_L]
  -- assemble identity
  have hId : (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
        (∑ ρ ∈ Z, (mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ =
      (S x - J x) +
      (J x + (∑ ρ ∈ Z', fz ρ) +
        ((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b -
        ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
          else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)) +
      EH - (∑ ρ ∈ W, fz ρ) -
      (b + ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ) -
      (((if χ.Even then Real.log x else 0 : ℝ) : ℂ)) +
      ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ) := by
    have hsz := hsplitZ fz
    have hsumZ : (∑ ρ ∈ Z, (mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ) =
        (∑ ρ ∈ Z', fz ρ) - (∑ ρ ∈ W, fz ρ) := by
      dsimp [fz]
      rw [hsz]
      ring
    rw [hsumZ, hmainexpr]
    dsimp [EH, n]
    ring
  rw [hId]
  -- too nested; use linarith-like norm chain via iterate
  have hchain := norm_add_sub_chain_w4n7q
    (S x - J x)
    (J x + (∑ ρ ∈ Z', fz ρ) +
      ((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b -
      ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ))
    EH
    (∑ ρ ∈ W, fz ρ)
    (b + ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ)
    (((if χ.Even then Real.log x else 0 : ℝ) : ℂ))
    ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
      else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)
  refine hchain.trans ?_
  have hbound_sum :
      ‖S x - J x‖ + ‖J x + (∑ ρ ∈ Z', fz ρ) +
        ((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b -
        ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
          else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ +
      ‖EH‖ + ‖∑ ρ ∈ W, fz ρ‖ +
      ‖b + ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ‖ +
      ‖(((if χ.Even then Real.log x else 0 : ℝ) : ℂ))‖ +
      ‖((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ ≤
      (434 + DC * (4 * CG + 3) + AW + Cb + 4) * Eexpr := by
    have hlogxE : Real.log x ≤ Eexpr := le_trans hlogx_le hE_ge_L
    have hEh : (1 / 2) * Real.log x ≤ Eexpr := by linarith [hlogxE, hE0]
    have htr : ‖((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ ≤
        2 * Eexpr := by
      have h := htriv
      have h3 := mul_le_mul_of_nonneg_left hlogxE (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hW3 : ‖∑ ρ ∈ W, fz ρ‖ ≤ AW * Eexpr := hWb2
    have hbbE' := hbbE
    have hz3 : ‖(((if χ.Even then Real.log x else 0 : ℝ) : ℂ))‖ ≤ Eexpr :=
      hzl.trans hlogxE
    have hPer3 := hPerb
    have hCon3 := hConb
    have hEH3 : ‖EH‖ ≤ Eexpr := hEH.trans (hEh.trans (le_refl Eexpr))
    have hCoefnonneg : 0 ≤ DC * (4 * CG + 3) + AW + Cb + 5 := by
      have : 0 ≤ DC := hDC
      have : 0 ≤ CG := hCG.le
      have : 0 ≤ AW := hAW
      have : 0 ≤ Cb := hCb
      positivity
    calc _ ≤ 434 * Eexpr + DC * (4 * CG + 3) * Eexpr +
          Eexpr + AW * Eexpr + Cb * Eexpr + Eexpr + 2 * Eexpr := by
          linarith [hPer3, hCon3, hEH3, hW3, hbbE', hz3, htr]
      _ = (434 + DC * (4 * CG + 3) + AW + Cb + 4) * Eexpr := by ring
  simpa [Eexpr, L] using hbound_sum

set_option maxHeartbeats 2000000 in
private theorem zeta_good_formula_w4n7q :
    ∃ D0 : ℝ, 0 ≤ D0 ∧ ∀ T : ℝ, 5 ≤ T → ∀ B : ℝ, 0 ≤ B →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * Complex.I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * Complex.I) /
          riemannZeta ((σ : ℂ) + y * Complex.I)‖ ≤ B * Real.log T ^ 2) →
      ∀ x : ℝ, 2 ≤ x →
      ∃ Z' : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z' ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
        ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
            (x : ℂ) ^ ρ / ρ‖ ≤
          D0 * (1 + B) * (x / T * Real.log (x * T) ^ 2 + Real.log x) := by
  obtain ⟨A, hA, hpsi⟩ := LeanLab.Cai2002.psi_explicit_formula_truncated
  refine ⟨2 * A, by positivity, ?_⟩
  intro T hT B hB hgood x hx
  let hfin := LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite T
  let Z' : Finset ℂ := hfin.toFinset
  have hZ'mem : ∀ ρ : ℂ, ρ ∈ Z' ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ρ
    dsimp [Z']
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨Z', hZ'mem, ?_⟩
  have hbound_nonint : ∀ y : ℝ, 2 ≤ y → (∀ n : ℕ, (n : ℝ) ≠ y) →
      ‖(Chebyshev.psi y : ℂ) - (y : ℂ) +
        ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (y : ℂ) ^ ρ / ρ‖ ≤
        (2 * A) * (1 + B) * (y / T * Real.log (y * T) ^ 2 + Real.log y) := by
    intro y hy hyn
    have h0 := hpsi hy hT hB hyn hgood hfin
    have hy0 : 0 < y := by linarith
    have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hlogy_le : Real.log y ≤ Real.log (y * T) := by
      apply Real.log_le_log hy0
      calc y = y * 1 := by ring
        _ ≤ y * T := by nlinarith [hT]
    have hlogT_le : Real.log T ≤ Real.log (y * T) := by
      apply Real.log_le_log (by linarith)
      calc T = 1 * T := by ring
        _ ≤ y * T := by nlinarith [hy]
    have hsqy : Real.log y ^ 2 ≤ Real.log (y * T) ^ 2 :=
      pow_le_pow_left₀ hlogy hlogy_le 2
    have hsqT : Real.log T ^ 2 ≤ Real.log (y * T) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT_le 2
    have hX1 : y * Real.log y ^ 2 / T ≤ y / T * Real.log (y * T) ^ 2 := by
      calc y * Real.log y ^ 2 / T = (y / T) * Real.log y ^ 2 := by ring
        _ ≤ (y / T) * Real.log (y * T) ^ 2 :=
              mul_le_mul_of_nonneg_left hsqy (by positivity)
        _ = y / T * Real.log (y * T) ^ 2 := by ring
    have hX3 : y * Real.log T ^ 2 / T ≤ y / T * Real.log (y * T) ^ 2 := by
      calc y * Real.log T ^ 2 / T = (y / T) * Real.log T ^ 2 := by ring
        _ ≤ (y / T) * Real.log (y * T) ^ 2 :=
              mul_le_mul_of_nonneg_left hsqT (by positivity)
        _ = y / T * Real.log (y * T) ^ 2 := by ring
    have hX0 : 0 ≤ y / T * Real.log (y * T) ^ 2 := by positivity
    have hAB : 0 ≤ A * (1 + B) := by positivity
    have hsum_le : y * Real.log y ^ 2 / T + Real.log y + y * Real.log T ^ 2 / T ≤
        2 * (y / T * Real.log (y * T) ^ 2 + Real.log y) := by linarith
    calc ‖(Chebyshev.psi y : ℂ) - (y : ℂ) +
        ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (y : ℂ) ^ ρ / ρ‖
        ≤ A * (1 + B) * (y * Real.log y ^ 2 / T + Real.log y +
            y * Real.log T ^ 2 / T) := h0
      _ ≤ A * (1 + B) * (2 * (y / T * Real.log (y * T) ^ 2 + Real.log y)) :=
            mul_le_mul_of_nonneg_left hsum_le hAB
      _ = (2 * A) * (1 + B) * (y / T * Real.log (y * T) ^ 2 + Real.log y) := by ring
  by_cases hxint : ∃ n : ℕ, (n : ℝ) = x
  · obtain ⟨m, hm⟩ := hxint
    have hm2 : 2 ≤ m := by
      have h2 : (2 : ℝ) ≤ (m : ℝ) := by rw [hm]; exact hx
      exact_mod_cast h2
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    let f : ℝ → ℝ := fun y => ‖(Chebyshev.psi (m : ℝ) : ℂ) - (y : ℂ) +
      ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
        (y : ℂ) ^ ρ / ρ‖
    have hpow (ρ : ℂ) : ContinuousAt (fun y : ℝ => (y : ℂ) ^ ρ) (m : ℝ) :=
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hmpos)).comp
        Complex.continuous_ofReal.continuousAt
    have hsumcont : ContinuousAt (fun y : ℝ => ∑ ρ ∈ Z',
        (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (y : ℂ) ^ ρ / ρ) (m : ℝ) := by
      apply tendsto_finsetSum Z'
      intro ρ hρ
      exact (continuousAt_const.mul (hpow ρ)).div_const ρ
    have hcont : ContinuousAt f (m : ℝ) := by
      dsimp [f]
      exact ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).add
        hsumcont).norm
    have hlimcont : ContinuousAt (fun y : ℝ =>
        (2 * A) * (1 + B) * (y / T * Real.log (y * T) ^ 2 + Real.log y)) (m : ℝ) := by
      have h1 : ContinuousAt (fun y : ℝ => Real.log y) (m : ℝ) :=
        Real.continuousAt_log hmpos.ne'
      have hmul : ContinuousAt (fun y : ℝ => y * T) (m : ℝ) :=
        continuousAt_id.mul continuousAt_const
      have hlogmT : ContinuousAt (fun y : ℝ => Real.log y) ((m : ℝ) * T) :=
        Real.continuousAt_log (by positivity)
      have h2 : ContinuousAt (fun y : ℝ => Real.log (y * T)) (m : ℝ) :=
        ContinuousAt.comp (f := fun y : ℝ => y * T) (g := Real.log) (x := (m : ℝ))
          hlogmT hmul
      have h3 : ContinuousAt (fun y : ℝ =>
          y / T * Real.log (y * T) ^ 2 + Real.log y) (m : ℝ) := by
        apply ContinuousAt.add
        · exact (continuousAt_id.div_const T).mul (h2.pow 2)
        · exact h1
      exact h3.const_mul ((2 * A) * (1 + B))
    have hle : f (m : ℝ) ≤
        (2 * A) * (1 + B) * ((m : ℝ) / T * Real.log ((m : ℝ) * T) ^ 2 +
          Real.log (m : ℝ)) := by
      apply le_of_tendsto_of_tendsto (b := nhdsWithin (m : ℝ) (Set.Ioi (m : ℝ)))
        (hcont.tendsto.mono_left inf_le_left)
        (hlimcont.tendsto.mono_left inf_le_left)
      filter_upwards [Ioo_mem_nhdsGT (show (m : ℝ) < (m : ℝ) + 1 by linarith)] with y hy
      have hy_gt : (m : ℝ) < y := hy.1
      have hy_lt : y < (m : ℝ) + 1 := hy.2
      have hy2 : 2 ≤ y := by
        have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hyn : ∀ n : ℕ, (n : ℝ) ≠ y := by
        intro n hn
        have h1 : (m : ℝ) < (n : ℝ) := by rw [hn]; exact hy_gt
        have h2 : (n : ℝ) < (m : ℝ) + 1 := by rw [hn]; exact hy_lt
        have h1n : m < n := by exact_mod_cast h1
        have h2n : n < m + 1 := by exact_mod_cast h2
        omega
      have hfloor : ⌊y⌋₊ = m :=
        (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr
          ⟨hy_gt.le, hy_lt⟩
      have hpsi_eq : Chebyshev.psi y = Chebyshev.psi (m : ℝ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor, hfloor]
      have hb := hbound_nonint y hy2 hyn
      rw [hpsi_eq] at hb
      simpa [f] using hb
    have hgoal : f (m : ℝ) = ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ‖ := by
      rw [← hm]
    have hrhs : (2 * A) * (1 + B) * ((m : ℝ) / T * Real.log ((m : ℝ) * T) ^ 2 +
          Real.log (m : ℝ)) =
        (2 * A) * (1 + B) * (x / T * Real.log (x * T) ^ 2 + Real.log x) := by
      rw [← hm]
    rw [← hgoal, ← hrhs]
    exact hle
  · have hxn : ∀ n : ℕ, (n : ℝ) ≠ x := fun n h => hxint ⟨n, h⟩
    simpa using hbound_nonint x hx hxn

set_option maxHeartbeats 2000000 in
private theorem zeta_prefix_real_w4n7q :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet (1 : DirichletCharacter ℂ 1) T Z →
      ∀ x : ℝ, 2 ≤ x → T ≤ x →
      ‖((Chebyshev.psi x : ℂ) - (x : ℂ)) +
          (∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) * (x : ℂ) ^ ρ / ρ)‖ ≤
        D * (x / T * Real.log (x * T) ^ 2 + Real.log x) := by
  obtain ⟨D0, hD0, hGood⟩ := zeta_good_formula_w4n7q
  obtain ⟨Cg, hCg, hpm⟩ := LeanLab.PNTPort.ExplicitPsi1.good_height_pm
  obtain ⟨AW, hAW, hW⟩ := real_window_w4n7q
  refine ⟨5 * D0 * (1 + Cg) + AW, by
    have h1 := hD0; have h2 := hCg; have h3 := hAW
    positivity, ?_⟩
  intro T hT Z hZ x hx hTx
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hxT4 : (4 : ℝ) ≤ x * T := by nlinarith [hx, hT]
  have hL1 : (1 : ℝ) ≤ Real.log (x * T) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hxT4
    have : (1 : ℝ) < Real.log 4 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hlogx_le : Real.log x ≤ Real.log (x * T) := by
    apply Real.log_le_log hx0
    calc x = x * 1 := by ring
      _ ≤ x * T := by nlinarith [hT]
  have hlog0 : 0 ≤ Real.log (x * T) := by linarith
  let T0 : ℝ := max T 5
  have hT05 : 5 ≤ T0 := le_max_right T 5
  have hTT0 : T ≤ T0 := le_max_left T 5
  obtain ⟨T', hT'I, hgoodpm⟩ := hpm T0 hT05
  have hT'5 : 5 ≤ T' := by linarith [hT'I.1]
  have hT'2 : 2 ≤ T' := by linarith
  have hT'0 : 0 < T' := by linarith
  have hTT' : T ≤ T' := le_trans hTT0 hT'I.1
  have hT'leT4 : T' ≤ T + 4 := by
    have hT0le : T0 ≤ T + 3 := max_le (by linarith) (by linarith)
    linarith [hT'I.2]
  have hgood : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T', -T'} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * Complex.I) ≠ 0 ∧
      ‖deriv riemannZeta ((σ : ℂ) + y * Complex.I) /
        riemannZeta ((σ : ℂ) + y * Complex.I)‖ ≤ Cg * Real.log T' ^ 2 := by
    intro σ hσ y hy
    obtain ⟨hne, hb⟩ := hgoodpm σ hσ y hy
    refine ⟨hne, ?_⟩
    have hlogmono : Real.log T0 ≤ Real.log T' :=
      Real.log_le_log (by linarith) hT'I.1
    have hsq : Real.log T0 ^ 2 ≤ Real.log T' ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogmono 2
    exact hb.trans (mul_le_mul_of_nonneg_left hsq hCg.le)
  obtain ⟨Z', hZ'mem, hGbound⟩ := hGood T' hT'5 Cg hCg.le hgood x hx
  have hzeta_of_is : ∀ ρ : ℂ, ρ ∈ Z ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ρ
    have h := hZ ρ
    simpa [DirichletCharacter.LFunction_modOne_eq] using h
  let W : Finset ℂ := Z'.filter (fun ρ => ¬ |ρ.im| ≤ T)
  have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  have hnoT' : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≠ T' := by
    intro ρ hz h0 h1 hEq
    have hposT : 0 ≤ T' := by linarith
    rcases (abs_eq hposT).mp hEq with himT | himT
    · have hne := (hgood ρ.re ⟨by linarith, by linarith⟩ T' (by simp)).1
      apply hne
      have heq : ρ = (ρ.re : ℂ) + (T' : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [himT]
      rw [← heq]; exact hz
    · have hne := (hgood ρ.re ⟨by linarith, by linarith⟩ (-T') (by simp)).1
      apply hne
      have heq : ρ = (ρ.re : ℂ) + (((-T' : ℝ) : ℂ)) * Complex.I := by
        apply Complex.ext <;> simp [himT]
      rw [← heq]; exact hz
  have hWmem : ∀ ρ : ℂ, ρ ∈ W ↔
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| ∧ |ρ.im| < T' := by
    intro ρ
    dsimp [W]
    rw [Finset.mem_filter, hZ'mem ρ]
    constructor
    · rintro ⟨⟨hz, h0, h1, him⟩, hgt⟩
      refine ⟨?_, h0, h1, not_le.mp hgt, ?_⟩
      · rw [DirichletCharacter.LFunction_modOne_eq]; exact hz
      · rcases lt_or_eq_of_le him with h | h
        · exact h
        · exfalso; exact hnoT' ρ hz h0 h1 h
    · rintro ⟨hz, h0, h1, hge, him⟩
      rw [DirichletCharacter.LFunction_modOne_eq] at hz
      exact ⟨⟨hz, h0, h1, him.le⟩, not_le.mpr hge⟩
  have hZeq : Z = Z'.filter (fun ρ => |ρ.im| ≤ T) := by
    ext ρ
    rw [Finset.mem_filter, hZ'mem ρ]
    constructor
    · intro hρ
      have h := (hzeta_of_is ρ).mp hρ
      exact ⟨⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 hTT'⟩, h.2.2.2⟩
    · rintro ⟨⟨hz, h0, h1, _⟩, him⟩
      exact (hzeta_of_is ρ).mpr ⟨hz, h0, h1, him⟩
  have hsplitZ : ∀ f : ℂ → ℂ, (∑ ρ ∈ Z', f ρ) = (∑ ρ ∈ Z, f ρ) + (∑ ρ ∈ W, f ρ) := by
    intro f
    rw [hZeq]
    have h := Finset.sum_filter_add_sum_filter_not Z' (fun ρ : ℂ => |ρ.im| ≤ T) f
    have hW' : Z'.filter (fun ρ : ℂ => ¬ |ρ.im| ≤ T) = W := rfl
    rw [hW'] at h
    exact h.symm
  have hmultZ : ∀ ρ : ℂ, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) =
      (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) := by
    intro ρ
    simp only [mult, LeanLab.DERZ1997.Decomp1529a.zetaMult,
      DirichletCharacter.LFunction_modOne_eq]
  have hsumZ : (∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) * (x : ℂ) ^ ρ / ρ) =
      (∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
      (∑ ρ ∈ W, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
    have hsz := hsplitZ (fun ρ : ℂ => (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
      (x : ℂ) ^ ρ / ρ)
    have hcong : (∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) * (x : ℂ) ^ ρ / ρ) =
        ∑ ρ ∈ Z, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [hmultZ ρ]
    rw [hcong, hsz]
    ring
  set L := Real.log (x * T) with hLdef
  set Ez : ℝ := x / T * L ^ 2 + Real.log x with hEzdef
  have hLpos : 0 < L := by linarith [hL1]
  have hE0 : 0 ≤ Ez := by
    dsimp [Ez]
    have htx : 0 ≤ x / T := div_nonneg hx0.le hT0.le
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg htx (sq_nonneg L)]
  have hX0 : 0 ≤ x / T * L ^ 2 := by
    exact mul_nonneg (div_nonneg hx0.le hT0.le) (sq_nonneg L)
  have hLogx : Real.log x ≤ Ez := by
    dsimp [Ez]
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    linarith
  -- Bound good formula
  have hG' : ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
      ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
        (x : ℂ) ^ ρ / ρ‖ ≤ D0 * (1 + Cg) * (4 * (x / T * L ^ 2) + L) := by
    refine hGbound.trans ?_
    have hxT'le : x * T' ≤ 3 * (x * T) := by
      have h1 : T' ≤ 3 * T := by
        have := hT'leT4; nlinarith
      nlinarith
    have hlog : Real.log (x * T') ≤ 2 * L := by
      have h2 : Real.log (x * T') ≤ Real.log (3 * (x * T)) :=
        Real.log_le_log (mul_pos hx0 hT'0) hxT'le
      have h3 : Real.log (3 * (x * T)) = Real.log 3 + L := by
        rw [Real.log_mul (by norm_num) (mul_ne_zero hx0.ne' hT0.ne')]
      have hlog3 : Real.log 3 ≤ L := by
        have h43 : (3 : ℝ) ≤ x * T := by nlinarith [hxT4]
        have hcalc : Real.log 3 ≤ Real.log (x * T) := Real.log_le_log (by norm_num) h43
        linarith [hLdef]
      linarith
    have hTdiv : x / T' ≤ x / T := div_le_div_of_nonneg_left hx0.le hT0 hTT'
    have hlogxT'pos : 0 ≤ Real.log (x * T') := by
      have h1 : (1 : ℝ) ≤ x * T' := by nlinarith [hx, hT'2]
      exact Real.log_nonneg h1
    have hsqle : Real.log (x * T') ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ hlogxT'pos hlog 2
    have h1 : x / T' * Real.log (x * T') ^ 2 ≤ 4 * (x / T * L ^ 2) := by
      have hm := mul_le_mul hTdiv hsqle (sq_nonneg _) (by positivity)
      calc x / T' * Real.log (x * T') ^ 2
          ≤ (x / T) * (2 * L) ^ 2 := hm
        _ = 4 * (x / T * L ^ 2) := by ring
    have hAB0 : 0 ≤ D0 * (1 + Cg) := by positivity
    have hsum_le : x / T' * Real.log (x * T') ^ 2 + Real.log x ≤
        4 * (x / T * L ^ 2) + L := by
      have : Real.log x ≤ L := hlogx_le
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le hAB0
  -- window bound
  have hWb : ‖∑ ρ ∈ W, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) *
      (x : ℂ) ^ ρ / ρ‖ ≤ AW * Ez := by
    have hb := hW 1 (1 : DirichletCharacter ℂ 1) hprim1 T T' hT hTT' hT'leT4 x hx W hWmem
    have hxle : (x : ℝ) / T * Real.log ((1 : ℝ) * T) ≤ Ez := by
      have hlogT_le : Real.log ((1 : ℝ) * T) ≤ L := by
        simpa using (Real.log_le_log hT0 (by nlinarith [hx] : T ≤ x * T))
      calc x / T * Real.log ((1 : ℝ) * T)
          ≤ x / T * L := mul_le_mul_of_nonneg_left hlogT_le (by positivity)
        _ ≤ x / T * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [hL1]) (by positivity)
        _ ≤ Ez := by
          dsimp [Ez]
          have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
          linarith
    have h2 : AW * ((x : ℝ) / T * Real.log ((1 : ℝ) * T)) ≤ AW * Ez :=
      mul_le_mul_of_nonneg_left hxle hAW
    have hb' : ‖∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℂ) *
        (x : ℂ) ^ ρ / ρ‖ ≤ AW * ((x : ℝ) / T * Real.log ((1 : ℝ) * T)) := by
      simpa using hb
    have hmulW : ∑ ρ ∈ W, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) *
        (x : ℂ) ^ ρ / ρ =
        ∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      simp [mult]
    rw [hmulW]
    exact hb'.trans h2
  rw [hsumZ]
  have hAeq : ((Chebyshev.psi x : ℂ) - (x : ℂ)) +
        ((∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
          (∑ ρ ∈ W, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) =
      (((Chebyshev.psi x : ℂ) - (x : ℂ)) +
        ∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
        (∑ ρ ∈ W, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
    ring
  rw [hAeq]
  have hRHS : (5 * D0 * (1 + Cg) + AW) * Ez =
      (5 * D0 * (1 + Cg) + AW) * (x / T * Real.log (x * T) ^ 2 + Real.log x) := by
    rw [hEzdef]
  rw [hRHS]
  refine (norm_sub_le _ _).trans ?_
  have hWb' : ‖∑ ρ ∈ W, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
        (x : ℂ) ^ ρ / ρ‖ ≤ AW * Ez := by
    have heq : (∑ ρ ∈ W, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ) =
        ∑ ρ ∈ W, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ; rw [hmultZ ρ]
    rw [heq]; exact hWb
  have hG2 : ‖((Chebyshev.psi x : ℂ) - (x : ℂ)) +
        (∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ)‖ ≤ D0 * (1 + Cg) * (4 * Ez + Ez) := by
    have h4 : 4 * (x / T * L ^ 2) + L ≤ 4 * Ez + Ez := by
      dsimp [Ez]
      have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hL_le_X0 : L ≤ x / T * L ^ 2 := by
        have hxT1 : (1 : ℝ) ≤ x / T := (one_le_div hT0).mpr hTx
        have hLsq : L ≤ L ^ 2 := by nlinarith [hL1]
        have hmul : 1 * L ^ 2 ≤ x / T * L ^ 2 :=
          mul_le_mul_of_nonneg_right hxT1 (sq_nonneg L)
        calc L ≤ L ^ 2 := hLsq
          _ = 1 * L ^ 2 := by ring
          _ ≤ x / T * L ^ 2 := hmul
      linarith
    have hAB0 : 0 ≤ D0 * (1 + Cg) := by positivity
    exact hG'.trans (mul_le_mul_of_nonneg_left h4 hAB0)
  calc ‖((Chebyshev.psi x : ℂ) - (x : ℂ)) +
        (∑ ρ ∈ Z', (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ)‖ +
        ‖∑ ρ ∈ W, (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ‖
      ≤ D0 * (1 + Cg) * (4 * Ez + Ez) + AW * Ez := add_le_add hG2 hWb'
    _ ≤ (5 * D0 * (1 + Cg) + AW) * Ez := by
      have hAB0 : 0 ≤ D0 * (1 + Cg) := by positivity
      nlinarith [hE0, hAB0, hAW]

/-! ## The four cited leaves -/

/-- LEAF: HARD, CITED. Davenport, Multiplicative Number Theory, chapter 17
displays 9 to 11 for the zeta function and chapter 19 pages 115 to 118 for a
primitive character; Montgomery and Vaughan, Multiplicative Number Theory I,
Theorems 12.5 and 12.10. The truncated explicit formula at a real point, taken
as a difference between two points, so that the constant `b(χ)`, the low zeros
and the trivial zeros cancel. For the principal character of modulus one the
coefficient is `Λ(m) - 1`, and the main term `x' - x` differs from the
number of integers in the interval by at most one, which the error absorbs.
The zero set exists because the zeros in a rectangle are finitely many. -/
theorem leaf_P10_explicit_formula_difference :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, IsZeroSet χ T Z ∧
        ∀ x x' : ℝ, 2 ≤ x → x ≤ x' → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m) +
            ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ≤
          D * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
  obtain ⟨Dc, hDc0, hDc⟩ := nonprincipal_prefix_real_w4n7q
  obtain ⟨Dz, hDz0, hDz⟩ := zeta_prefix_real_w4n7q
  refine ⟨max (2 * Dc + 1) (2 * Dz + 2), ?_, ?_⟩
  · exact le_trans (by linarith : (0 : ℝ) ≤ 2 * Dc + 1) (le_max_left _ _)
  intro q _ χ hprim T hT
  by_cases hχ1 : χ = 1
  · have hq1 : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at hprim
      exact hprim.symm
    subst q
    subst χ
    let Z : Finset ℂ := (LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite T).toFinset
    have hZ : IsZeroSet (1 : DirichletCharacter ℂ 1) T Z := by
      intro ρ
      dsimp [Z]
      rw [Set.Finite.mem_toFinset]
      simp [LeanLab.DERZ1997.Decomp1529a.zetaZeros, DirichletCharacter.LFunction_modOne_eq]
    refine ⟨Z, hZ, ?_⟩
    intro x x' hx hxx' hTx
    have hx' : T ≤ x' := le_trans hTx hxx'
    have hbnd1 := hDz T hT Z hZ x hx hTx
    have hbnd2 := hDz T hT Z hZ x' (le_trans hx hxx') hx'
    have hmono : x / T * Real.log (x * T) ^ 2 + Real.log x ≤
        x' / T * Real.log (x' * T) ^ 2 + Real.log x' := by
      have h := prefix_E_mono_w4n7q (q := 1) (T := T) (x := x) (x' := x')
        (by norm_num) hT hx hxx'
      simpa using h
    let a := ⌊x⌋₊
    let b := ⌊x'⌋₊
    have hab : a ≤ b := Nat.floor_le_floor hxx'
    have hsumIoc : ∑ m ∈ Finset.Ioc a b, (ArithmeticFunction.vonMangoldt m : ℂ) =
        ((Chebyshev.psi x' - Chebyshev.psi x : ℝ) : ℂ) := by
      rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor x']
      have h := psi_sub_Ioc_w4n7q a b hab
      rw [h, Complex.ofReal_sum]
    have hcoeffsum : ∑ m ∈ Finset.Ioc a b, coeff (1 : DirichletCharacter ℂ 1) m =
        ((Chebyshev.psi x' - Chebyshev.psi x : ℝ) : ℂ) -
          ((b : ℂ) - (a : ℂ)) := by
      calc ∑ m ∈ Finset.Ioc a b, coeff (1 : DirichletCharacter ℂ 1) m
          = ∑ m ∈ Finset.Ioc a b, (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1) := by
            apply Finset.sum_congr rfl; intro m _; exact coeff_one_w4n7q m
        _ = (∑ m ∈ Finset.Ioc a b, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) -
              ∑ m ∈ Finset.Ioc a b, (1 : ℂ) := by rw [Finset.sum_sub_distrib]
        _ = ((Chebyshev.psi x' - Chebyshev.psi x : ℝ) : ℂ) - ((b - a : ℕ) : ℂ) := by
            rw [hsumIoc, Finset.sum_const, Nat.card_Ioc]
            simp [nsmul_eq_mul]
        _ = ((Chebyshev.psi x' - Chebyshev.psi x : ℝ) : ℂ) - ((b : ℂ) - (a : ℂ)) := by
            rw [Nat.cast_sub hab]
    have hzerodiff : ∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) *
          (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ) =
        (∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) * (x' : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ρ hρ; ring
    let FZ (y : ℝ) : ℂ := ((Chebyshev.psi y : ℂ) - (y : ℂ)) +
      ∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) * (y : ℂ) ^ ρ / ρ
    have hId : (∑ m ∈ Finset.Ioc a b, coeff (1 : DirichletCharacter ℂ 1) m) +
          ∑ ρ ∈ Z, (mult (1 : DirichletCharacter ℂ 1) ρ : ℂ) *
            (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ) =
        (FZ x' - FZ x) + ((x' : ℂ) - (x : ℂ) - ((b : ℂ) - (a : ℂ))) := by
      rw [hcoeffsum, hzerodiff]
      dsimp [FZ]
      push_cast
      ring
    rw [hId]
    have hF2 : ‖FZ x'‖ ≤ Dz * (x' / T * Real.log (x' * T) ^ 2 + Real.log x') := by
      dsimp [FZ]; exact hbnd2
    have hF1 : ‖FZ x‖ ≤ Dz * (x' / T * Real.log (x' * T) ^ 2 + Real.log x') := by
      dsimp [FZ]
      exact hbnd1.trans (mul_le_mul_of_nonneg_left hmono hDz0)
    have hcorr : ‖(x' : ℂ) - (x : ℂ) - ((b : ℂ) - (a : ℂ))‖ ≤ 2 := by
      have ha0 : (a : ℝ) ≤ x := Nat.floor_le (by linarith)
      have ha1 : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
      have hb0 : (b : ℝ) ≤ x' := Nat.floor_le (by linarith)
      have hb1 : x' < (b : ℝ) + 1 := Nat.lt_floor_add_one x'
      have heq : (x' : ℂ) - (x : ℂ) - ((b : ℂ) - (a : ℂ)) =
          (((x' - (b : ℝ)) - (x - (a : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |x' - (b : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have h2 : |x - (a : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      calc |(x' - (b : ℝ)) - (x - a : ℝ)| ≤ |x' - b| + |x - a| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have htri := norm_add_le (FZ x' - FZ x) ((x' : ℂ) - (x : ℂ) - ((b : ℂ) - (a : ℂ)))
    have hsub := norm_sub_le (FZ x') (FZ x)
    have hEpos : (0 : ℝ) ≤ x' / T * Real.log (x' * T) ^ 2 + Real.log x' := by
      have h : 0 ≤ x' / T := div_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
      have h3 : 0 ≤ Real.log (x' * T) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg h h3]
    have hsum_le : ‖FZ x' - FZ x‖ + ‖(x' : ℂ) - (x : ℂ) - ((b : ℂ) - (a : ℂ))‖ ≤
        ‖FZ x'‖ + ‖FZ x‖ + 2 := add_le_add hsub hcorr
    refine htri.trans ?_
    refine hsum_le.trans ?_
    have hmain : ‖FZ x'‖ + ‖FZ x‖ + 2 ≤
        max (2 * Dc + 1) (2 * Dz + 2) * (x' / T * Real.log (x' * T) ^ 2 + Real.log x') := by
      let E' : ℝ := x' / T * Real.log (x' * T) ^ 2 + Real.log x'
      have hE1 : (1 : ℝ) ≤ E' := by
        have hx'T : (4 : ℝ) ≤ x' * T := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ x' * T := mul_le_mul (by linarith) hT (by norm_num) (by linarith)
        have hlog : (1 : ℝ) ≤ Real.log (x' * T) := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx'T
          have hlog4 : (1 : ℝ) < Real.log 4 := by
            have e : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            have := Real.log_two_gt_d9; linarith
          linarith
        have hdiv : (1 : ℝ) ≤ x' / T := (one_le_div (by linarith)).mpr hx'
        have hsq1 : (1 : ℝ) ≤ Real.log (x' * T) ^ 2 := by nlinarith [hlog]
        have hprod : (1 : ℝ) ≤ x' / T * Real.log (x' * T) ^ 2 := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ x' / T * Real.log (x' * T) ^ 2 :=
                mul_le_mul hdiv hsq1 (by norm_num) (by linarith)
        have hlogx' : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
        dsimp [E']
        linarith
      have hEpos' : (0 : ℝ) ≤ E' := by linarith
      have hD : 2 * Dz + 2 ≤ max (2 * Dc + 1) (2 * Dz + 2) := le_max_right _ _
      have hFsum : ‖FZ x'‖ + ‖FZ x‖ ≤ 2 * Dz * E' := by
        have hFsum' : ‖FZ x'‖ + ‖FZ x‖ ≤ 2 * (Dz * E') := by
          have h1' : ‖FZ x'‖ ≤ Dz * E' := by dsimp [E']; exact hF2
          have h2' : ‖FZ x‖ ≤ Dz * E' := by dsimp [E']; exact hF1
          linarith
        linarith
      have h2le : (2 : ℝ) ≤ 2 * E' := by linarith
      have hcomb : ‖FZ x'‖ + ‖FZ x‖ + 2 ≤ (2 * Dz + 2) * E' := by
        calc ‖FZ x'‖ + ‖FZ x‖ + 2 ≤ 2 * Dz * E' + 2 * E' := add_le_add hFsum h2le
          _ = (2 * Dz + 2) * E' := by ring
      have hprod := mul_le_mul_of_nonneg_right hD hEpos'
      exact hcomb.trans hprod
    simpa only [Nat.cast_one, one_mul] using hmain
  · obtain ⟨Z, hZ⟩ := LeanLab.BhowmikGrimmelt2026.character_zero_finset504 χ T
    refine ⟨Z, fun ρ => hZ ρ, ?_⟩
    intro x x' hx hxx' hTx
    have hq1R : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hbnd1 := hDc q χ hprim hχ1 T hT Z (fun ρ => hZ ρ) x hx hTx
    have hbnd2 := hDc q χ hprim hχ1 T hT Z (fun ρ => hZ ρ) x' (le_trans hx hxx')
      (le_trans hTx hxx')
    have hmono := prefix_E_mono_w4n7q (q := (q : ℝ)) (T := T) (x := x) (x' := x')
      hq1R hT hx hxx'
    have hcoeff_ne : ∀ m : ℕ, coeff χ m =
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q) := by
      intro m; simp [coeff, hχ1]
    let a := ⌊x⌋₊
    let b := ⌊x'⌋₊
    have hab : a ≤ b := Nat.floor_le_floor hxx'
    have hcoeffsum : ∑ m ∈ Finset.Ioc a b, coeff χ m =
        (∑ m ∈ Finset.Icc 1 b, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) -
          ∑ m ∈ Finset.Icc 1 a, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q) := by
      calc ∑ m ∈ Finset.Ioc a b, coeff χ m
          = ∑ m ∈ Finset.Ioc a b, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q) := by
            apply Finset.sum_congr rfl; intro m _; exact hcoeff_ne m
        _ = _ := by
            have hsplit := Finset.sum_Ioc_consecutive
              (fun m => (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q))
              (Nat.zero_le a) hab
            have hIa : Finset.Ioc 0 a = Finset.Icc 1 a := by
              ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
            have hIb : Finset.Ioc 0 b = Finset.Icc 1 b := by
              ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
            rw [hIa, hIb] at hsplit
            rw [← hsplit]
            ring
    have hzerodiff : ∑ ρ ∈ Z, (mult χ ρ : ℂ) *
          (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ) =
        (∑ ρ ∈ Z, (mult χ ρ : ℂ) * (x' : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ρ hρ; ring
    let S1 : ℂ := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (mult χ ρ : ℂ) / ρ
    let G (y : ℝ) : ℂ := (∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
      (∑ ρ ∈ Z, (mult χ ρ : ℂ) * (y : ℂ) ^ ρ / ρ) - S1
    have hId : (∑ m ∈ Finset.Ioc a b, coeff χ m) +
          ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ) =
        G x' - G x := by
      rw [hcoeffsum, hzerodiff]
      dsimp [G, a, b]
      ring
    rw [hId]
    have hG1 : ‖G x'‖ ≤ Dc * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 +
        Real.log q + Real.log x') := by
      dsimp [G]; exact hbnd2
    have hG2 : ‖G x‖ ≤ Dc * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 +
        Real.log q + Real.log x') := by
      dsimp [G]
      exact hbnd1.trans (mul_le_mul_of_nonneg_left hmono hDc0)
    have hEpos : (0 : ℝ) ≤ x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 +
        Real.log q + Real.log x' := by
      have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1R
      have hlogx : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
      have h : 0 ≤ x' / T := div_nonneg (by linarith) (by linarith)
      have : 0 ≤ Real.log ((q : ℝ) * x' * T) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg h this]
    have htri := norm_sub_le (G x') (G x)
    refine htri.trans ?_
    have hD : 2 * Dc + 1 ≤ max (2 * Dc + 1) (2 * Dz + 2) := le_max_left _ _
    have hE1 : (0 : ℝ) ≤ x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 +
        Real.log q + Real.log x' := hEpos
    let E : ℝ := x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log q + Real.log x'
    have hE1' : (0 : ℝ) ≤ E := by dsimp [E]; exact hE1
    have hsum : ‖G x'‖ + ‖G x‖ ≤ 2 * (Dc * E) := by
      have h1' : ‖G x'‖ ≤ Dc * E := by dsimp [E]; exact hG1
      have h2' : ‖G x‖ ≤ Dc * E := by dsimp [E]; exact hG2
      linarith
    have h2 : 2 * (Dc * E) ≤
        max (2 * Dc + 1) (2 * Dz + 2) * E := by
      calc 2 * (Dc * E) = (2 * Dc) * E := by ring
        _ ≤ max (2 * Dc + 1) (2 * Dz + 2) * E :=
            mul_le_mul_of_nonneg_right (by linarith) hE1'
    have h2' : 2 * (Dc * E) ≤
        max (2 * Dc + 1) (2 * Dz + 2) *
          (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
      refine h2.trans (le_of_eq ?_)
      dsimp [E]
      have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
      have hxpos : (0 : ℝ) < x' := by linarith
      rw [Real.log_mul hqpos.ne' hxpos.ne']
      ring
    exact hsum.trans h2'


/-- LEAF: MEDIUM, CITED. Davenport chapter 16 display 3 and the remark after
it on page 102: the number of zeros of `L(s, χ)` with `|γ - τ| ≤ 1` is
`O(log q(|τ| + 2))`, uniformly in the primitive character. Zeros of the set
have height at most `T`, so the bound is stated through `T`. -/
theorem leaf_P10_unit_height_count :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ τ : ℝ,
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (mult χ ρ : ℝ)) ≤
          K0 * Real.log ((q : ℝ) * (T + 2)) := by
  let Zc : ℝ := LeanLab.PNTPort.DirichletZF.Z
  let K0 : ℝ := 2 * ((Real.log (384 * Zc) / Real.log 4 + 3) / Real.log (7 / 6))
  have hZc1 : (1 : ℝ) ≤ Zc := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hZcpos : 0 < Zc := by linarith
  have hlogpos : 0 < Real.log (384 * Zc) := by
    apply Real.log_pos
    nlinarith [hZc1]
  have hK0 : 0 ≤ K0 := by
    have h4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have h76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
    dsimp [K0]
    positivity
  refine ⟨K0, hK0, ?_⟩
  intro q _ χ hχ T hT Z hZ τ
  let q' : ℕ+ := ⟨q, Nat.pos_of_ne_zero (NeZero.ne q)⟩
  let F : Finset ℂ := Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
  let F1 : Finset ℂ := F.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re)
  let F2 : Finset ℂ := F.filter (fun ρ => ¬ (1 / 2 : ℝ) ≤ ρ.re)
  let G : Finset ℂ := (LeanLab.PerelliPintz1992.Section6.zeroTruncation
      (q := q') χ⁻¹ (1 / 2) T).filter
      (fun z => |z.im - (-τ)| ≤ 1 / 2 ∧ (1 / 2 : ℝ) < z.re)
  have hsplit : (∑ ρ ∈ F, (mult χ ρ : ℝ)) =
      (∑ ρ ∈ F1, (mult χ ρ : ℝ)) + (∑ ρ ∈ F2, (mult χ ρ : ℝ)) := by
    have h := Finset.sum_filter_add_sum_filter_not F (fun ρ : ℂ => (1 / 2 : ℝ) ≤ ρ.re)
      (fun ρ : ℂ => (mult χ ρ : ℝ))
    simpa [F1, F2] using h.symm
  have hF1_eq : F1 = (LeanLab.PerelliPintz1992.Section6.zeroTruncation
      (q := q') χ (1 / 2) T).filter (fun ρ => |ρ.im - τ| ≤ 1 / 2) := by
    ext ρ
    constructor
    · intro hρ
      simp only [F1, F, Finset.mem_filter] at hρ
      obtain ⟨⟨hρZ, hρτ⟩, hρre⟩ := hρ
      have hz := (hZ ρ).1 hρZ
      refine Finset.mem_filter.mpr ⟨?_, hρτ⟩
      exact (LeanLab.PerelliPintz1992.Section6.mem_zeroTruncation (q := q') χ (1 / 2) T ρ).mpr
        ⟨⟨hρre, hz.2.1, hz.2.2.1, hz.2.2.2⟩, hz.1⟩
    · intro hρ
      simp only [F1, F, Finset.mem_filter] at hρ ⊢
      obtain ⟨hZtr, hρτ⟩ := hρ
      have hmem := (LeanLab.PerelliPintz1992.Section6.mem_zeroTruncation
        (q := q') χ (1 / 2) T ρ).mp hZtr
      exact ⟨⟨(hZ ρ).mpr ⟨hmem.2, hmem.1.2.1, hmem.1.2.2.1, hmem.1.2.2.2⟩, hρτ⟩,
        hmem.1.1⟩
  let B : ℝ := Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * (q : ℝ) * (T + 5) ^ 2) /
    Real.log (7 / 6)
  have hbound1 : (∑ ρ ∈ F1, (mult χ ρ : ℝ)) ≤ B := by
    rw [hF1_eq]
    have h := LeanLab.PerelliPintz1992.Section6.zeroTruncation_unit_bound
      (q := q') χ (σ := (1 / 2 : ℝ)) (T := T) (by norm_num) (by linarith) τ
    simpa [B, Zc, q', mult] using h
  have hsum2 : (∑ ρ ∈ F2, (mult χ ρ : ℝ)) = ∑ z ∈ G, (mult χ⁻¹ z : ℝ) := by
    refine Finset.sum_nbij (fun ρ : ℂ => 1 - ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [F2, F, Finset.mem_filter] at hρ
      obtain ⟨⟨hρZ, hρτ⟩, hρre⟩ := hρ
      have hlt : ρ.re < 1 / 2 := not_le.mp hρre
      have hz := (hZ ρ).1 hρZ
      have h1re : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith [hz.2.2.1]
      have h2re : (1 - ρ).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith [hz.2.1]
      have h3re : (1 / 2 : ℝ) ≤ (1 - ρ).re := by
        rw [Complex.sub_re, Complex.one_re]; linarith
      have him : |(1 - ρ).im| ≤ T := by simpa using hz.2.2.2
      have hτ : |(1 - ρ).im - (-τ)| ≤ 1 / 2 := by
        have e : (1 - ρ).im - (-τ) = -(ρ.im - τ) := by simp; ring
        rw [e, abs_neg]
        exact hρτ
      have hzero : (χ⁻¹).LFunction (1 - ρ) = 0 :=
        (LFunction_eq_zero_iff_inv_one_sub_k7q2 hχ hz.2.1 hz.2.2.1).mp hz.1
      refine Finset.mem_filter.mpr ⟨?_, hτ, ?_⟩
      · exact (LeanLab.PerelliPintz1992.Section6.mem_zeroTruncation
          (q := q') χ⁻¹ (1 / 2) T (1 - ρ)).mpr
          ⟨⟨h3re, h1re, h2re, him⟩, hzero⟩
      · rw [Complex.sub_re, Complex.one_re]; linarith
    · intro a ha b hb h
      simp only [F2, F] at ha hb
      linear_combination -h
    · intro z hz
      change z ∈ (LeanLab.PerelliPintz1992.Section6.zeroTruncation (q := q') χ⁻¹ (1 / 2) T).filter
        (fun z => |z.im - (-τ)| ≤ 1 / 2 ∧ (1 / 2 : ℝ) < z.re) at hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hZtr, hzτ, hzre_gt⟩ := hz
      have hmem := (LeanLab.PerelliPintz1992.Section6.mem_zeroTruncation
        (q := q') χ⁻¹ (1 / 2) T z).mp hZtr
      have hzzero : (χ⁻¹).LFunction z = 0 := hmem.2
      have hre_z := hmem.1
      have hzre_ge : (1 / 2 : ℝ) ≤ z.re := hre_z.1
      have hzre0 : 0 < z.re := hre_z.2.1
      have hzre1 : z.re < 1 := hre_z.2.2.1
      refine ⟨1 - z, ?_, by ring⟩
      have hρre0 : 0 < (1 - z).re := by
        rw [Complex.sub_re, Complex.one_re]; linarith
      have hρre1 : (1 - z).re < 1 := by
        rw [Complex.sub_re, Complex.one_re]; linarith
      have hρrelt : (1 - z).re < 1 / 2 := by
        rw [Complex.sub_re, Complex.one_re]; linarith
      have hρhim : |(1 - z).im| ≤ T := by simpa using hre_z.2.2.2
      have hzero : χ.LFunction (1 - z) = 0 := by
        have hχinv := isPrimitive_inv_k7q2 hχ
        have := (LFunction_eq_zero_iff_inv_one_sub_k7q2 hχinv
          hzre0 hzre1).mp hzzero
        simpa [inv_inv] using this
      have hρτ : |(1 - z).im - τ| ≤ 1 / 2 := by
        have e : (1 - z).im - τ = -(z.im - (-τ)) := by simp; ring
        rw [e, abs_neg]
        exact hzτ
      have hmemF2 : 1 - z ∈ F2 := by
        change 1 - z ∈ F.filter (fun ρ => ¬ (1 / 2 : ℝ) ≤ ρ.re)
        rw [Finset.mem_filter]
        constructor
        · change 1 - z ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
          rw [Finset.mem_filter]
          exact ⟨(hZ (1 - z)).mpr ⟨hzero, hρre0, hρre1, hρhim⟩, hρτ⟩
        · exact not_le.mpr hρrelt
      exact hmemF2
    · intro ρ hρ
      simp only [F2, F, Finset.mem_filter] at hρ
      obtain ⟨⟨hρZ, _⟩, _⟩ := hρ
      have hz := (hZ ρ).1 hρZ
      show (mult χ ρ : ℝ) = (mult χ⁻¹ (1 - ρ) : ℝ)
      simp only [mult]
      rw [analyticOrderNatAt_inv_one_sub_k7q2 hχ hz.2.1 hz.2.2.1]
  have hboundG : (∑ z ∈ G, (mult χ⁻¹ z : ℝ)) ≤ B := by
    let Gbig : Finset ℂ := (LeanLab.PerelliPintz1992.Section6.zeroTruncation
      (q := q') χ⁻¹ (1 / 2) T).filter (fun z => |z.im - (-τ)| ≤ 1 / 2)
    have hsub : G ⊆ Gbig := by
      intro z hz
      change z ∈ (LeanLab.PerelliPintz1992.Section6.zeroTruncation
        (q := q') χ⁻¹ (1 / 2) T).filter
        (fun z => |z.im - (-τ)| ≤ 1 / 2 ∧ (1 / 2 : ℝ) < z.re) at hz
      rw [Finset.mem_filter] at hz
      obtain ⟨h0, h1, h2⟩ := hz
      exact Finset.mem_filter.mpr ⟨h0, h1⟩
    have hle : (∑ z ∈ G, (mult χ⁻¹ z : ℝ)) ≤ ∑ z ∈ Gbig, (mult χ⁻¹ z : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro z _ _
      exact Nat.cast_nonneg _
    have h := LeanLab.PerelliPintz1992.Section6.zeroTruncation_unit_bound
      (q := q') χ⁻¹ (σ := (1 / 2 : ℝ)) (T := T) (by norm_num) (by linarith) (-τ)
    have hbig : (∑ z ∈ Gbig, (mult χ⁻¹ z : ℝ)) ≤ B := by
      change (∑ ρ ∈ (LeanLab.PerelliPintz1992.Section6.zeroTruncation
        (q := q') χ⁻¹ (1 / 2) T).filter (fun ρ => |ρ.im - (-τ)| ≤ 1 / 2),
          (analyticOrderNatAt (χ⁻¹).LFunction ρ : ℝ)) ≤ B
      exact h
    exact hle.trans hbig
  have hbound2 : (∑ ρ ∈ F2, (mult χ ρ : ℝ)) ≤ B := by
    rw [hsum2]; exact hboundG
  have hsum_le : (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ 2 * B := by
    rw [hsplit]; linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hT2 : 0 < T + 2 := by linarith
  have hS : Real.log 4 ≤ Real.log ((q : ℝ) * (T + 2)) := by
    apply Real.log_le_log (by norm_num)
    calc (4 : ℝ) = 1 * (2 + 2) := by norm_num
      _ ≤ (q : ℝ) * (T + 2) := by
        apply mul_le_mul hq1 (by linarith) (by norm_num) (by positivity)
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hl76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
    apply Real.log_le_log hqpos
    calc (q : ℝ) = (q : ℝ) * 1 := by ring
      _ ≤ (q : ℝ) * (T + 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith) hqpos.le
  have hlogT_le : Real.log (T + 2) ≤ Real.log ((q : ℝ) * (T + 2)) := by
    apply Real.log_le_log hT2
    calc T + 2 = 1 * (T + 2) := by ring
      _ ≤ (q : ℝ) * (T + 2) := by
        apply mul_le_mul_of_nonneg_right hq1 hT2.le
  have hlog384_le : Real.log (384 * Zc) ≤
      (Real.log (384 * Zc) / Real.log 4) * Real.log ((q : ℝ) * (T + 2)) := by
    calc Real.log (384 * Zc) =
        (Real.log (384 * Zc) / Real.log 4) * Real.log 4 := by
          field_simp [ne_of_gt hl4]
      _ ≤ (Real.log (384 * Zc) / Real.log 4) * Real.log ((q : ℝ) * (T + 2)) := by
          apply mul_le_mul_of_nonneg_left hS
          positivity
  have hT5 : T + 5 ≤ 4 * (T + 2) := by linarith
  have hprod_le : 24 * Zc * (q : ℝ) * (T + 5) ^ 2 ≤
      384 * Zc * (q : ℝ) * (T + 2) ^ 2 := by
    have hs : (T + 5) ^ 2 ≤ 16 * (T + 2) ^ 2 := by nlinarith [hT5]
    have hcoef : 0 ≤ 24 * Zc * (q : ℝ) := by
      have := hZcpos
      positivity
    calc 24 * Zc * (q : ℝ) * (T + 5) ^ 2
        ≤ 24 * Zc * (q : ℝ) * (16 * (T + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hs hcoef
      _ = 384 * Zc * (q : ℝ) * (T + 2) ^ 2 := by ring
  have hlognum_le : Real.log (24 * Zc * (q : ℝ) * (T + 5) ^ 2) ≤
      Real.log (384 * Zc * (q : ℝ) * (T + 2) ^ 2) := by
    apply Real.log_le_log (by positivity) hprod_le
  have hlogprod : Real.log (384 * Zc * (q : ℝ) * (T + 2) ^ 2) =
      Real.log (384 * Zc) + Real.log (q : ℝ) + 2 * Real.log (T + 2) := by
    have h384 : 384 * Zc ≠ 0 := by positivity
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hTne : T + 2 ≠ 0 := ne_of_gt hT2
    have h1 : 384 * Zc * (q : ℝ) ≠ 0 := mul_ne_zero h384 hqne
    have h2 : (T + 2) ^ 2 ≠ 0 := pow_ne_zero 2 hTne
    rw [Real.log_mul h1 h2, Real.log_mul h384 hqne, Real.log_pow]
    norm_num
  have hlognum_bound : Real.log (24 * Zc * (q : ℝ) * (T + 5) ^ 2) ≤
      (Real.log (384 * Zc) / Real.log 4 + 3) * Real.log ((q : ℝ) * (T + 2)) := by
    rw [hlogprod] at hlognum_le
    nlinarith [hlognum_le, hlog384_le, hlogq_le, hlogT_le]
  have hB_le : B ≤ ((Real.log (384 * Zc) / Real.log 4 + 3) / Real.log (7 / 6)) *
      Real.log ((q : ℝ) * (T + 2)) := by
    dsimp only [B]
    rw [div_le_iff₀ hl76]
    have : ((Real.log (384 * Zc) / Real.log 4 + 3) / Real.log (7 / 6)) *
        Real.log ((q : ℝ) * (T + 2)) * Real.log (7 / 6) =
        (Real.log (384 * Zc) / Real.log 4 + 3) * Real.log ((q : ℝ) * (T + 2)) := by
      field_simp [ne_of_gt hl76]
    rw [this]
    exact hlognum_bound
  calc (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ 2 * B := hsum_le
    _ ≤ 2 * (((Real.log (384 * Zc) / Real.log 4 + 3) / Real.log (7 / 6)) *
          Real.log ((q : ℝ) * (T + 2))) := by
        exact mul_le_mul_of_nonneg_left hB_le (by norm_num)
    _ = K0 * Real.log ((q : ℝ) * (T + 2)) := by
        dsimp only [K0]; ring

/-- LEAF: HARD, CITED. The Vinogradov Korobov zero free region for Dirichlet
L functions, Iwaniec and Kowalski Theorem 8.29 and Montgomery 1971 Topics in
Multiplicative Number Theory chapter 11: no zero with
`σ > 1 - c / (log q + (log (|t| + 3))^(2/3) (log log (|t| + 3))^(1/3))` apart
from one real zero of a real character, and Siegel's theorem, Davenport
chapter 21, for that zero: `1 - β1 ≥ c(δ) q^(-δ)`. With `q ≤ (log y)^(B+1)`
and `|γ| ≤ y` both bounds exceed `c / (log y)^(3/4)` for large `y`. The
threshold on `y` is ineffective through Siegel's constant. -/
theorem leaf_P10_zero_free_log_power (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  sorry

/-- LEAF: HARD, CITED. Huxley 1975, Acta Arithmetica 26, pages 435 to 444,
Large values of Dirichlet polynomials III, and Iwaniec and Kowalski
Theorem 10.4: `N(σ, T, χ) ≪ (q T)^((12/5)(1 - σ)) (log q T)^A` for a single
primitive character, uniformly for `0 ≤ σ ≤ 1` and `T ≥ 2`. Below one half
the bound follows from the zero count of Davenport chapter 16. -/
theorem leaf_P10_huxley_density :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-! ## Elementary helpers, all proved -/

/-- Liu and Zhan 1997 page 389 below Lemma 5.1: the lab coefficient equals the
centered coefficient for a primitive character, since the primitive principal
character has modulus one. Restated from Recut880. -/
theorem squareCharacterCoefficient_eq_coeff {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) = coeff χ := by
  have : NeZero q := ⟨by omega⟩
  funext m
  by_cases hp : χ = 1
  · have hq1 : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hp, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm
    subst q
    have hm : IsUnit (m : ZMod 1) :=
      (ZMod.isUnit_iff_coprime m 1).2 (Nat.coprime_one_right m)
    simp [squareCharacterCoefficient, coeff, hp, MulChar.one_apply hm]
  · simp [squareCharacterCoefficient, coeff, hp]

/-- Any fixed multiple of a logarithm power is eventually below any fixed
positive power. Restated from PrimeShortIntervalCharacter_Leaves. -/
theorem eventually_logpow_le (δ A c : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, c * Real.log y ^ A ≤ y ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound
    (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  have hL : 0 ≤ Real.log y := Real.log_nonneg hy1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
  have h0 : c * Real.log y ^ A ≤ (|c| + 1) * Real.log y ^ A :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (Real.rpow_nonneg hL _)
  calc _ ≤ (|c| + 1) * Real.log y ^ A := h0
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * y ^ δ) := by gcongr
    _ = y ^ δ := by field_simp

/-- The square window between `t` and `t + u` is the integer interval between
the floors of the two square roots, once `t + u ≤ 3 y`. -/
theorem window_eq_Ioc_floor_sqrt {y t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (h3 : t + u ≤ 3 * y) :
    (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u) =
    Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊ := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : Real.sqrt ((n : ℝ) ^ 2) = n := Real.sqrt_sq hn
  have h1 : ⌊Real.sqrt t⌋₊ < n ↔ t < (n : ℝ) ^ 2 := by
    rw [Nat.floor_lt (Real.sqrt_nonneg _), ← Real.sqrt_lt_sqrt_iff ht.le, hsq]
  have h2 : n ≤ ⌊Real.sqrt (t + u)⌋₊ ↔ (n : ℝ) ^ 2 ≤ t + u := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _),
      ← Real.sqrt_le_sqrt_iff (by linarith : (0 : ℝ) ≤ t + u), hsq]
  constructor
  · rintro ⟨-, ha, hb⟩
    exact ⟨h1.2 ha, h2.2 hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨?_, h1.1 ha, h2.1 hb⟩
    rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.sqrt_nonneg _), ← hsq]
    exact Real.sqrt_le_sqrt (by linarith [h2.1 hb])

/-- The complex power of a square root is the half power. -/
theorem ofReal_sqrt_cpow {t : ℝ} (ht : 0 ≤ t) (ρ : ℂ) :
    ((Real.sqrt t : ℝ) : ℂ) ^ ρ = (t : ℂ) ^ (ρ / 2) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht, ← Complex.cpow_mul]
  · congr 1
    push_cast
    ring
  · rw [← Complex.ofReal_log ht, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact neg_lt_zero.mpr Real.pi_pos
  · rw [← Complex.ofReal_log ht, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact Real.pi_pos.le


/-- Liu and Zhan 1997 pages 388 and 389: the dyadic square energy is bounded
by the pointwise remainder and the L2 mass of the zero increments. Restated
from VonMangoldtZeroTransfer870, which imports the user of this file, with
the unit height bound renamed `K`. -/
theorem energy_le_zero_moment_and_remainder {y u T K R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y) (hK : 0 ≤ K)
    (c : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ K)
    (happrox : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 2 * y * R ^ 2 +
      256 * u ^ 2 * K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1) := by
  let A (t : ℝ) := ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n
  let D (t : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) *
    ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)
  let C := 128 * u ^ 2 * K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
    ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)
  have hyy : y ≤ 2 * y := by linarith
  have hlo : (2 * y) / 4 ≤ y := by linarith
  have haa : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume y (2 * y) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable _ c u y (2 * y)
  have hD : ContinuousOn (fun t => ‖D t‖ ^ 2) (Set.uIcc ((2 * y) / 4) (2 * y)) := by
    rw [Set.uIcc_of_le (hlo.trans hyy)]
    have hpow (z : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.Ioi 0) :=
      fun t ht => (Complex.continuousAt_ofReal_cpow_const t z (Or.inr ht.ne')).continuousWithinAt
    have hpos : Set.Icc ((2 * y) / 4) (2 * y) ⊆ Set.Ioi 0 :=
      fun t ht => lt_of_lt_of_le (by positivity) ht.1
    have hshift : Set.MapsTo (fun t => t + u) (Set.Icc ((2 * y) / 4) (2 * y)) (Set.Ioi 0) :=
      fun t ht => add_pos_of_pos_of_nonneg (hpos ht) hu
    refine (continuousOn_finsetSum Z fun ρ _ => ?_).norm.pow 2
    exact continuousOn_const.mul
      ((((hpow _).comp (continuousOn_id.add continuousOn_const) hshift).sub
        ((hpow _).mono hpos)).div_const _)
  have hdi : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume ((2 * y) / 4) (2 * y) :=
    hD.intervalIntegrable
  have hshort : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume y (2 * y) :=
    hdi.mono_set (by
      rw [Set.uIcc_of_le hyy, Set.uIcc_of_le (hlo.trans hyy)]
      exact Set.Icc_subset_Icc_left hlo)
  have hz : (∫ t in y..2 * y, ‖D t‖ ^ 2) ≤ C := by
    refine (intervalIntegral.integral_mono_interval hlo hyy le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdi).trans ?_
    exact square_zero_increment_energy_of_unit_count (by positivity) hu (by linarith)
      hK Z m hZ hunit
  have hpt (t : ℝ) (ht : t ∈ Set.Icc y (2 * y)) : ‖A t‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 := by
    have h := (norm_sub_le (A t + D t) (D t)).trans (add_le_add (happrox t ht) le_rfl)
    rw [add_sub_cancel_right] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (R - ‖D t‖)])
  change (∫ t in y..2 * y, ‖A t‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in y..2 * y, 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hyy haa (intervalIntegrable_const.add (hshort.const_mul 2)) hpt
    _ = 2 * y * R ^ 2 + 2 * (∫ t in y..2 * y, ‖D t‖ ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hshort.const_mul 2),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    _ ≤ 2 * y * R ^ 2 + 2 * C := by gcongr
    _ = _ := by dsimp [C]; ring

/-- Saffari and Vaughan 1977 as used by Liu and Zhan 1997 page 389: a Huxley
density bound at height `P` with `P ^ (12/5) ≤ Y ^ (1 - η)` gives the
exponential count hypothesis of the weighted zero sum at the scale `Y`. -/
theorem count_of_density {Y P DH d η : ℝ} (hY : 1 < Y) (hP : 2 ≤ P) (hPY : P ≤ Y)
    (_hDH : 0 ≤ DH) (hDHlog : DH ≤ Real.log Y) (hd : 0 ≤ d) (hη : η ≤ 1)
    (hheight : P ^ (12 / 5 : ℝ) ≤ Y ^ (1 - η)) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hstrip : ∀ ρ ∈ Z, 0 ≤ ρ.re)
    (hcount : ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        DH * Real.log P ^ d * P ^ ((12 / 5) * (1 - σ))) :
    ∀ v : ℝ, 0 ≤ v →
      (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log Y ≤ v), (m ρ : ℝ)) ≤
        Real.log Y ^ (d + 1) * Real.exp ((1 - η) * v) := by
  intro v hv
  set L := Real.log Y with hLdef
  have hY0 : 0 < Y := by linarith
  have hL : 0 < L := Real.log_pos hY
  have hP0 : 0 < P := by linarith
  set σ := max 0 (1 - v / L) with hσdef
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg hv hL.le])⟩
  have hsub : Z.filter (fun ρ => (1 - ρ.re) * L ≤ v) ⊆ Z.filter (fun ρ => σ ≤ ρ.re) := by
    intro ρ hρ
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hρ
    have h1 : 1 - ρ.re ≤ v / L := (le_div_iff₀ hL).mpr he
    exact Finset.mem_filter.mpr ⟨hz, max_le (hstrip ρ hz) (by linarith)⟩
  have hs : (1 - σ) * L ≤ v := by
    have hs' : 1 - σ ≤ v / L := by linarith [le_max_right 0 (1 - v / L)]
    exact (le_div_iff₀ hL).mp hs'
  have hlogP : Real.log P ≤ L := Real.log_le_log hP0 hPY
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ DH * Real.log P ^ d * P ^ ((12 / 5) * (1 - σ)) := hcount σ hσ
    _ ≤ L * L ^ d * Real.exp ((1 - η) * v) := by
      refine mul_le_mul (mul_le_mul hDHlog (Real.rpow_le_rpow hlogP0 hlogP hd)
        (Real.rpow_nonneg hlogP0 _) hL.le) ?_ (Real.rpow_nonneg hP0.le _) (by positivity)
      calc P ^ ((12 / 5) * (1 - σ)) = (P ^ (12 / 5 : ℝ)) ^ (1 - σ) := Real.rpow_mul hP0.le _ _
        _ ≤ (Y ^ (1 - η)) ^ (1 - σ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hP0.le _) hheight (sub_nonneg.mpr hσ.2)
        _ = Real.exp ((1 - η) * ((1 - σ) * L)) := by
          rw [← Real.rpow_mul hY0.le, Real.rpow_def_of_pos hY0]
          congr 1
          ring
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hη))
    _ = _ := by
      rw [Real.rpow_add_one hL.ne']
      ring

/-! ## The assembly -/

set_option maxHeartbeats 4000000 in
/-- Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, one primitive character,
widths from `y ^ (71/120)` up to `y`, derived from the four leaves. This is the
hypothesis of block_square_vonMangoldt_primitive_energy_of_liu_zhan.
CONDITIONAL ON leaf_P10_explicit_formula_difference,
leaf_P10_unit_height_count, leaf_P10_zero_free_log_power and
leaf_P10_huxley_density. -/
theorem short_dyadic_mean_of_leaves (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧
      ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          dyadicSquareEnergy y u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
            K * u ^ 2 / Real.log y ^ (4 * B) := by
  obtain ⟨D, hD, hEF⟩ := leaf_P10_explicit_formula_difference
  obtain ⟨K0, hK0, hCount⟩ := leaf_P10_unit_height_count
  obtain ⟨c, hc, hZF⟩ := leaf_P10_zero_free_log_power B hB
  obtain ⟨DH, d, hDH, hd, hHux⟩ := leaf_P10_huxley_density
  set R : ℝ := 19 * D + 1 with hRdef
  set M : ℝ := 4 * K0 with hMdef
  have hR : 0 < R := by positivity
  have hM : 0 ≤ M := by positivity
  have hsave := square_zero_weighted_density_log_saving (4 * B + 2) (d + 1) (1 / 100) c
    (by norm_num) hc
  have hsave2 := (tendsto_id.const_mul_atTop two_pos :
    Filter.Tendsto (fun y : ℝ => 2 * y) atTop atTop).eventually hsave
  have main : ∀ᶠ y : ℝ in atTop, ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        dyadicSquareEnergy y u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          (2 * R ^ 2 + 256 * M) * u ^ 2 / Real.log y ^ (4 * B) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      eventually_logpow_le (11 / 120) (2 * B + 3) 1 (by norm_num),
      eventually_logpow_le (11 / 120) (2 * B + 1) (2 * D) (by norm_num),
      eventually_logpow_le (1 / 100) ((12 / 5) * (3 * B + 4)) 1 (by norm_num),
      eventually_logpow_le (1 / 2) (3 * B + 4) 1 (by norm_num),
      eventually_logpow_le 1 (B + 1) 1 (by norm_num),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 2 DH), hZF, hsave2]
      with y hy16 hE2 hE3 hE4 hE5 hE6 hE7 hZFy hsavey
    intro u hu huy q hq hqL χ hχ
    have : NeZero q := ⟨by omega⟩
    -- basic sizes
    set L := Real.log y with hLdef
    have hL2 : 2 ≤ L := (le_max_left _ _).trans hE7
    have hLDH : DH ≤ L := (le_max_right _ _).trans hE7
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hy0 : 0 < y := by linarith
    have hy1 : 1 < y := by linarith
    have hu0 : 0 < u := (Real.rpow_pos_of_pos hy0 _).trans hu
    have hsy : Real.sqrt y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
    have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hsy4 : 4 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) hy0.le).mpr (by norm_num; linarith)
    have hsyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hsy_le : 2 * Real.sqrt y + 2 ≤ y := by
      have := mul_le_mul_of_nonneg_right hsy4 hsy0.le
      linarith
    set P := L ^ (2 * B) with hPdef
    have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
    have hPne : P ≠ 0 := hP.ne'
    have hpow3 : L ^ (2 * B + 3) = P * L ^ 3 := by
      rw [show (2 * B + 3 : ℝ) = 2 * B + ((3 : ℕ) : ℝ) by norm_num, Real.rpow_add hL0,
        Real.rpow_natCast]
    have hpow1 : L ^ (2 * B + 1) = P * L := by
      rw [Real.rpow_add_one hL0.ne']
    have hpow4 : L ^ (4 * B) = P ^ 2 := by
      rw [hPdef, ← Real.rpow_two, ← Real.rpow_mul hL0.le]
      congr 1
      ring
    have hL4 : 0 < L ^ (4 * B) := Real.rpow_pos_of_pos hL0 _
    -- the truncation height
    set T := y / u * L ^ (2 * B + 3) with hTdef
    have hyu1 : 1 ≤ y / u := (one_le_div hu0).mpr huy
    have hLp2 : 2 ≤ L ^ (2 * B + 3) := by
      calc (2 : ℝ) ≤ L := hL2
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (2 * B + 3) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hT2 : 2 ≤ T := by
      calc (2 : ℝ) ≤ L ^ (2 * B + 3) := hLp2
        _ ≤ y / u * L ^ (2 * B + 3) := le_mul_of_one_le_left (by positivity) hyu1
    have hT0 : 0 < T := by linarith
    have hyu : y / u ≤ y ^ (49 / 120 : ℝ) := by
      have h1 : y / u ≤ y / y ^ (71 / 120 : ℝ) :=
        div_le_div_of_nonneg_left hy0.le (Real.rpow_pos_of_pos hy0 _) hu.le
      have h2 : y ^ (49 / 120 : ℝ) = y / y ^ (71 / 120 : ℝ) := by
        rw [show (49 / 120 : ℝ) = 1 - 71 / 120 by norm_num, Real.rpow_sub hy0, Real.rpow_one]
      rw [h2]
      exact h1
    have hTle : T ≤ Real.sqrt y := by
      rw [hsy]
      calc T = y / u * L ^ (2 * B + 3) := rfl
        _ ≤ y ^ (49 / 120 : ℝ) * y ^ (11 / 120 : ℝ) := by
          apply mul_le_mul hyu _ (by positivity) (by positivity)
          simpa using hE2
        _ = y ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
    have hsy_le_y : Real.sqrt y ≤ y := by linarith
    have hTy : T ≤ y := hTle.trans hsy_le_y
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqy : (q : ℝ) ≤ y := hqL.trans (by simpa using hE6)
    have hqT' : (q : ℝ) * T ≤ y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4) := by
      have h1 : (q : ℝ) * T ≤ L ^ (B + 1) * (y ^ (49 / 120 : ℝ) * L ^ (2 * B + 3)) := by
        apply mul_le_mul hqL _ hT0.le (by positivity)
        exact mul_le_mul_of_nonneg_right hyu (by positivity)
      calc (q : ℝ) * T ≤ L ^ (B + 1) * (y ^ (49 / 120 : ℝ) * L ^ (2 * B + 3)) := h1
        _ = y ^ (49 / 120 : ℝ) * (L ^ (B + 1) * L ^ (2 * B + 3)) := by ring
        _ = y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4) := by
          rw [← Real.rpow_add hL0]
          ring_nf
    have hqT : (q : ℝ) * T ≤ y := by
      calc (q : ℝ) * T ≤ y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4) := hqT'
        _ ≤ y ^ (49 / 120 : ℝ) * y ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using hE5
        _ = y ^ (109 / 120 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
        _ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num)
        _ = y := Real.rpow_one y
    have hqT2 : 2 ≤ (q : ℝ) * T := by
      calc (2 : ℝ) = 1 * 2 := by ring
        _ ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (by positivity)
    have hheight : ((q : ℝ) * T) ^ (12 / 5 : ℝ) ≤ (2 * y) ^ (1 - 1 / 100 : ℝ) := by
      calc ((q : ℝ) * T) ^ (12 / 5 : ℝ)
          ≤ (y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4)) ^ (12 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hqT' (by norm_num)
        _ = y ^ (49 / 50 : ℝ) * L ^ ((12 / 5) * (3 * B + 4)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy0.le,
            ← Real.rpow_mul hL0.le]
          congr 1
          · norm_num
          · congr 1
            ring
        _ ≤ y ^ (49 / 50 : ℝ) * y ^ (1 / 100 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using hE4
        _ = y ^ (99 / 100 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
        _ ≤ (2 * y) ^ (1 - 1 / 100 : ℝ) := by
          rw [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num]
          exact Real.rpow_le_rpow hy0.le (by linarith) (by norm_num)
    -- the zero set
    obtain ⟨Z, hZ, hformula⟩ := hEF q χ hχ T hT2
    have hZmem : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := fun ρ hρ =>
      ⟨((hZ ρ).1 hρ).2.1, ((hZ ρ).1 hρ).2.2.1.le, ((hZ ρ).1 hρ).2.2.2⟩
    set K := K0 * Real.log ((q : ℝ) * (T + 2)) with hKdef
    have hqT2' : 1 ≤ (q : ℝ) * (T + 2) := one_le_mul_of_one_le_of_one_le hq1 (by linarith)
    have hK : 0 ≤ K := mul_nonneg hK0 (Real.log_nonneg hqT2')
    have hunit : ∀ τ : ℝ,
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (mult χ ρ : ℝ) ≤ K :=
      hCount q χ hχ T hT2 Z hZ
    have hKle : K ≤ 2 * K0 * L := by
      have h1 : (q : ℝ) * (T + 2) ≤ y ^ 2 := by
        calc (q : ℝ) * (T + 2) ≤ y * y := mul_le_mul hqy (by linarith) (by linarith) hy0.le
          _ = y ^ 2 := (sq y).symm
      have h2 : Real.log ((q : ℝ) * (T + 2)) ≤ 2 * L := by
        calc _ ≤ Real.log (y ^ 2) := Real.log_le_log (by linarith) h1
          _ = 2 * L := by
            rw [Real.log_pow]
            push_cast
            ring
      calc K = K0 * Real.log ((q : ℝ) * (T + 2)) := rfl
        _ ≤ K0 * (2 * L) := mul_le_mul_of_nonneg_left h2 hK0
        _ = 2 * K0 * L := by ring
    have hlogT : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ 2 * L := by
      have h1 : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (⌈2 * T⌉₊ + 1 : ℝ) ≤ y := by linarith
      have h3 : Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ L := Real.log_le_log (by positivity) h2
      linarith
    have hlog0 : 0 ≤ 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) := by
      have : 0 ≤ Real.log (⌈2 * T⌉₊ + 1 : ℝ) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * T⌉₊])
      linarith
    -- the zero mass
    have hlog2y : L ≤ Real.log (2 * y) := Real.log_le_log hy0 (by linarith)
    have hstrip : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log (2 * y) ^ (3 / 4 : ℝ) := by
      intro ρ hρ
      obtain ⟨hz, hre0, hre1, him⟩ := (hZ ρ).1 hρ
      refine ⟨hre0.le, ?_⟩
      have h1 := hZFy q hqL χ hχ ρ hz hre0 hre1 (him.trans hTy)
      have h2 : L ^ (3 / 4 : ℝ) ≤ Real.log (2 * y) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hL0.le hlog2y (by norm_num)
      have h3 : c / Real.log (2 * y) ^ (3 / 4 : ℝ) ≤ c / L ^ (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left hc.le (by positivity) h2
      linarith
    have hcount2 := count_of_density (Y := 2 * y) (P := (q : ℝ) * T) (by linarith) hqT2
      (by linarith) hDH (hLDH.trans hlog2y) hd (by norm_num) hheight
      Z (mult χ) (fun ρ hρ => (hZmem ρ hρ).1.le) (hHux q χ hχ T hT2 Z hZ)
    have hmass : ∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1) ≤
        Real.log (2 * y) ^ (-(4 * B + 2)) := hsavey Z (mult χ) hstrip hcount2
    have hmass2 : Real.log (2 * y) ^ (-(4 * B + 2)) ≤ L ^ (-(4 * B + 2)) := by
      rw [Real.rpow_neg (Real.log_nonneg (by linarith)), Real.rpow_neg hL0.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hL0.le hlog2y (by positivity))
    have hsum0 : 0 ≤ ∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1) :=
      Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hmassK : K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        (∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) ≤ M / L ^ (4 * B) := by
      have hpowE : L ^ (4 * B + 2) = L ^ (4 * B) * L ^ 2 := by
        rw [Real.rpow_add hL0, Real.rpow_two]
      calc K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
            (∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1))
          ≤ (2 * K0 * L) * (2 * L) * L ^ (-(4 * B + 2)) :=
            mul_le_mul (mul_le_mul hKle hlogT hlog0 (by positivity)) (hmass.trans hmass2)
              hsum0 (by positivity)
        _ = M / L ^ (4 * B) := by
            rw [Real.rpow_neg hL0.le, hpowE, hMdef]
            field_simp
            ring
    -- the pointwise approximation
    rw [squareCharacterCoefficient_eq_coeff hq χ hχ]
    have happrox : ∀ t ∈ Set.Icc y (2 * y),
        ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), coeff χ n) +
          ∑ ρ ∈ Z, (mult χ ρ : ℂ) *
            ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤
          R * u / (Real.sqrt y * P) := by
      intro t ht
      obtain ⟨hty, ht2y⟩ := ht
      have ht0 : 0 < t := by linarith
      have htu0 : 0 ≤ t + u := by linarith
      have hx : Real.sqrt y ≤ Real.sqrt t := Real.sqrt_le_sqrt hty
      have hxx' : Real.sqrt t ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt (by linarith)
      have hx'2 : Real.sqrt (t + u) ≤ 2 * Real.sqrt y := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (2 * Real.sqrt y) ^ 2 = 4 * y := by
          rw [mul_pow, Real.sq_sqrt hy0.le]
          norm_num
        linarith
      have hx2 : 2 ≤ Real.sqrt t := by linarith
      have hTx : T ≤ Real.sqrt t := hTle.trans hx
      rw [window_eq_Ioc_floor_sqrt ht0 hu0.le (by linarith)]
      simp_rw [← ofReal_sqrt_cpow ht0.le, ← ofReal_sqrt_cpow htu0]
      refine (hformula (Real.sqrt t) (Real.sqrt (t + u)) hx2 hxx' hTx).trans ?_
      -- bound the two error terms
      have hx'y : Real.sqrt (t + u) ≤ y := by linarith
      have hx'0 : 0 ≤ Real.sqrt (t + u) := Real.sqrt_nonneg _
      have hqxT : (q : ℝ) * Real.sqrt (t + u) * T ≤ y ^ 3 := by
        have : (q : ℝ) * Real.sqrt (t + u) ≤ y * y := mul_le_mul hqy hx'y hx'0 hy0.le
        calc (q : ℝ) * Real.sqrt (t + u) * T ≤ (y * y) * y :=
              mul_le_mul this hTy hT0.le (by positivity)
          _ = y ^ 3 := by ring
      have hqxT1 : 1 ≤ (q : ℝ) * Real.sqrt (t + u) * T :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 (by linarith)) (by linarith)
      have hlog3 : Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ≤ 3 * L := by
        calc _ ≤ Real.log (y ^ 3) := Real.log_le_log (by linarith) hqxT
          _ = 3 * L := by
            rw [Real.log_pow]
            push_cast
            ring
      have hlog3' : Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2 ≤ 9 * L ^ 2 := by
        have h0 : 0 ≤ Real.log ((q : ℝ) * Real.sqrt (t + u) * T) := Real.log_nonneg hqxT1
        calc _ ≤ (3 * L) ^ 2 := pow_le_pow_left₀ h0 hlog3 2
          _ = 9 * L ^ 2 := by ring
      have hlogqx : Real.log ((q : ℝ) * Real.sqrt (t + u)) ≤ 2 * L := by
        have h1 : (q : ℝ) * Real.sqrt (t + u) ≤ y ^ 2 := by
          calc (q : ℝ) * Real.sqrt (t + u) ≤ y * y := mul_le_mul hqy hx'y hx'0 hy0.le
            _ = y ^ 2 := (sq y).symm
        calc _ ≤ Real.log (y ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * L := by
            rw [Real.log_pow]
            push_cast
            ring
      have hTeq : T = y * (P * L ^ 3) / u := by
        rw [hTdef, hpow3]
        ring
      have hterm1 : Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2 ≤
          18 * u / (Real.sqrt y * P) := by
        have h1 : Real.sqrt (t + u) / T ≤ 2 * u / (Real.sqrt y * P * L ^ 3) := by
          rw [hTeq, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          calc Real.sqrt (t + u) * u * (Real.sqrt y * P * L ^ 3)
              ≤ (2 * Real.sqrt y) * u * (Real.sqrt y * P * L ^ 3) := by gcongr
            _ = 2 * u * (y * (P * L ^ 3)) := by
              linear_combination (2 * u * P * L ^ 3) * hsyy
        calc Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2
            ≤ 2 * u / (Real.sqrt y * P * L ^ 3) * (9 * L ^ 2) :=
              mul_le_mul h1 hlog3' (sq_nonneg _) (by positivity)
          _ = 18 * u / (Real.sqrt y * P) / L := by
              field_simp
              ring
          _ ≤ 18 * u / (Real.sqrt y * P) := div_le_self (by positivity) hL1
      have hterm2 : D * Real.log ((q : ℝ) * Real.sqrt (t + u)) ≤ u / (Real.sqrt y * P) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2 * D * L ^ (2 * B + 1) * y ^ (1 / 2 : ℝ) ≤ y ^ (71 / 120 : ℝ) := by
          calc 2 * D * L ^ (2 * B + 1) * y ^ (1 / 2 : ℝ)
              ≤ y ^ (11 / 120 : ℝ) * y ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hE3 (by positivity)
            _ = y ^ (71 / 120 : ℝ) := by
              rw [← Real.rpow_add hy0]
              norm_num
        rw [hpow1, ← hsy] at h1
        calc D * Real.log ((q : ℝ) * Real.sqrt (t + u)) * (Real.sqrt y * P)
            ≤ D * (2 * L) * (Real.sqrt y * P) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogqx hD) (by positivity)
          _ = 2 * D * (P * L) * Real.sqrt y := by ring
          _ ≤ y ^ (71 / 120 : ℝ) := h1
          _ ≤ u := hu.le
      have hpos : 0 ≤ u / (Real.sqrt y * P) := by positivity
      calc D * (Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2 +
            Real.log ((q : ℝ) * Real.sqrt (t + u)))
          = D * (Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2) +
            D * Real.log ((q : ℝ) * Real.sqrt (t + u)) := by ring
        _ ≤ D * (18 * u / (Real.sqrt y * P)) + u / (Real.sqrt y * P) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 hD) hterm2
        _ = (18 * D + 1) * (u / (Real.sqrt y * P)) := by ring
        _ ≤ R * (u / (Real.sqrt y * P)) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [hRdef]
          linarith
        _ = R * u / (Real.sqrt y * P) := by ring
    -- assemble
    have hE := energy_le_zero_moment_and_remainder hy0 hu0.le huy hK (coeff χ) Z (mult χ)
      hZmem hunit happrox
    have hscale : 2 * y * (R * u / (Real.sqrt y * P)) ^ 2 =
        2 * R ^ 2 * u ^ 2 / L ^ (4 * B) := by
      rw [hpow4, div_pow, mul_pow, mul_pow, Real.sq_sqrt hy0.le]
      field_simp
    calc dyadicSquareEnergy y u (coeff χ) ≤ _ := hE
      _ = 2 * y * (R * u / (Real.sqrt y * P)) ^ 2 + 256 * u ^ 2 *
          (K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
            ∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) := by ring
      _ ≤ 2 * R ^ 2 * u ^ 2 / L ^ (4 * B) + 256 * u ^ 2 * (M / L ^ (4 * B)) := by
          rw [hscale]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmassK (by positivity))
      _ = (2 * R ^ 2 + 256 * M) * u ^ 2 / L ^ (4 * B) := by ring
  obtain ⟨y0, hy0⟩ := eventually_atTop.mp main
  exact ⟨2 * R ^ 2 + 256 * M, y0, by positivity, hy0⟩


/-- P0088 page 5 hypothesis A2.2 and page 15: the statement of
leaf_block_square_vonMangoldt_primitive_energy, derived from the four leaves
through the cutoff transfer of VonMangoldtWindow870. CONDITIONAL ON
leaf_P10_explicit_formula_difference, leaf_P10_unit_height_count,
leaf_P10_zero_free_log_power and leaf_P10_huxley_density. -/
theorem vonMangoldt_primitive_energy_of_leaves (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 :=
  block_square_vonMangoldt_primitive_energy_of_liu_zhan B ε hB hε hε'
    (short_dyadic_mean_of_leaves B hB)

/-- CONDITIONAL on the fixed-modulus density estimate of Ramachandra
1973 page 170 Remark 1 and Prachar chapter VIII Satz 6.2. At modulus one the
real-endpoint prefix in Davenport chapter 17 supplies the zeta formula
with the complete finite set of zeros. -/
theorem psc_leaf_huxley_short_of_P15
    (hDensity : type_of% @LeanLab.Perelli1996.Decomp582a.leaf_zero_density)
    (hPrachar : LeanLab.Perelli1996.PracharRegion1801.PracharSatz62) :
    type_of% @psc_leaf_huxley_short := by
  refine psc_leaf_huxley_short_of_P15_and_formula hDensity hPrachar ?_
  obtain ⟨D, hD, hprefix⟩ := zeta_prefix_real_w4n7q
  refine ⟨6 * D + 1, by positivity, ?_⟩
  intro x T hx hT hTx
  let χ : DirichletCharacter ℂ 1 := 1
  let Z := (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ T).toFinset
  have hZ : IsZeroSet χ T Z := by
    intro ρ
    simp only [Z, Set.Finite.mem_toFinset, LeanLab.HelfgottMajor.ZeroCount1623.stripZeros,
      Set.mem_ofPred_eq]
  have hp := hprefix T hT Z hZ x hx hTx
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 1 / 2 ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hx)
  have hLt : Real.log T ≤ Real.log x := Real.log_le_log hT0 hTx
  have hLprod : Real.log (x * T) ≤ 2 * Real.log x := by
    rw [Real.log_mul hx0.ne' hT0.ne']
    linarith
  have hLprod0 : 0 ≤ Real.log (x * T) := Real.log_nonneg (by nlinarith)
  have hsq := pow_le_pow_left₀ hLprod0 hLprod 2
  have hmain := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ x / T)
  have hratio : 1 ≤ x / T := (one_le_div hT0).mpr hTx
  have hlogsmall : Real.log x ≤ 2 * (x / T * Real.log x ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ Real.log x)
    have h' := le_mul_of_one_le_left (sq_nonneg (Real.log x)) hratio
    nlinarith only [h, h']
  have herror : x / T * Real.log (x * T) ^ 2 + Real.log x ≤
      6 * (x / T * Real.log x ^ 2) := by
    linarith only [hmain, hlogsmall]
  have hresult : D * (x / T * Real.log (x * T) ^ 2 + Real.log x) ≤
      (6 * D + 1) * (x / T * Real.log x ^ 2) := calc
    _ ≤ D * (6 * (x / T * Real.log x ^ 2)) := mul_le_mul_of_nonneg_left herror hD
    _ = (6 * D) * (x / T * Real.log x ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simpa only [χ, Z, mult, DirichletCharacter.LFunction_modOne_eq, mul_div_assoc] using
    hp.trans hresult

end LeanLab.KumchevLiu2007.BlockSplit628.P10

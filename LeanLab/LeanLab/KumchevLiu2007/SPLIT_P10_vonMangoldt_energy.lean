import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.KumchevLiu2007.SquareZeroWeighted870
import LeanLab.KumchevLiu2007.SquareZeroDensity870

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
  sorry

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

end LeanLab.KumchevLiu2007.BlockSplit628.P10

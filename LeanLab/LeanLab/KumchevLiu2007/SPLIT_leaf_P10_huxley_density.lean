import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy

/-!
Split of `leaf_P10_huxley_density` for one primitive character. The three
leaves separate the total zero count at exponent six fifths, used below one
half, from the large values zero density bound on the middle range and on the
upper range from three quarters to one. The assembly combines the three
estimates with one common constant and one common logarithm exponent.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical


/-! ## Private helpers for the total zero count leaf -/

private lemma gammaFactor_ne_zero_of_re_pos_p10hz9 {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.one_re]
      linarith)

private lemma completed_eq_L_mul_gf_p10hz9 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : s ≠ 0 ∨ q ≠ 1) (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      χ.LFunction s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hΓ]

private lemma ne_one_of_primitive_p10hz9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro h
  apply hq
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

private lemma rootNumber_ne_zero_p10hz9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  rcases eq_or_ne q 1 with rfl | hN
  · rw [DirichletCharacter.rootNumber_modOne]; exact one_ne_zero
  have hne := ne_one_of_primitive_p10hz9 hχ hN
  intro hRoot
  have h := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [hRoot, mul_zero, zero_mul] at h
  have h2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    convert h using 2; ring
  have hΓ := gammaFactor_ne_zero_of_re_pos_p10hz9 χ (s := 2) (by norm_num)
  rw [completed_eq_L_mul_gf_p10hz9 χ (Or.inr hN) hΓ] at h2
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
    (by norm_num)) hΓ h2

private lemma isPrimitive_inv_p10hz9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  rwa [DirichletCharacter.conductor_inv]

private lemma gammaFactor_differentiableAt_of_ne_p10hz9 {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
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

private lemma LFunction_eq_zero_iff_inv_one_sub_p10hz9 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    χ.LFunction ρ = 0 ↔ (χ⁻¹).LFunction (1 - ρ) = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hρne0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have h1ρre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1ρne0 : 1 - ρ ≠ 0 := by intro h; rw [h] at h1ρre; simp at h1ρre
  have hΓ0 := gammaFactor_ne_zero_of_re_pos_p10hz9 χ h0
  have hΓ1 := gammaFactor_ne_zero_of_re_pos_p10hz9 χ⁻¹ h1ρre
  have hCne : (q : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) (rootNumber_ne_zero_p10hz9 hχ)
  have hfe := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel] at hfe
  have hfe' : DirichletCharacter.completedLFunction χ ρ =
      ((q : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ) *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) := by
    simpa [mul_assoc] using hfe
  constructor
  · intro hz
    have hc0 : DirichletCharacter.completedLFunction χ ρ = 0 := by
      rw [completed_eq_L_mul_gf_p10hz9 χ (Or.inl hρne0) hΓ0, hz, zero_mul]
    rw [hfe'] at hc0
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left hCne
    rw [completed_eq_L_mul_gf_p10hz9 χ⁻¹ (Or.inl h1ρne0) hΓ1] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right hΓ1
  · intro hz
    have hχinv := isPrimitive_inv_p10hz9 hχ
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      rw [completed_eq_L_mul_gf_p10hz9 χ⁻¹ (Or.inl h1ρne0) hΓ1, hz, zero_mul]
    have hfei := hχinv.completedLFunction_one_sub ρ
    have hC'ne : (q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) (rootNumber_ne_zero_p10hz9 hχinv)
    have hfei' : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) =
        ((q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹) *
          DirichletCharacter.completedLFunction χ ρ := by
      simpa [mul_assoc] using hfei
    rw [hfei'] at hc1
    have hc0 : DirichletCharacter.completedLFunction χ ρ = 0 :=
      (mul_eq_zero.mp hc1).resolve_left hC'ne
    rw [completed_eq_L_mul_gf_p10hz9 χ (Or.inl hρne0) hΓ0] at hc0
    exact (mul_eq_zero.mp hc0).resolve_right hΓ0

private lemma analyticOrderAt_L_inv_one_sub_p10hz9 {q : ℕ} [NeZero q]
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
      exact (gammaFactor_differentiableAt_of_ne_p10hz9 χ⁻¹
        (gammaFactor_ne_zero_of_re_pos_p10hz9 χ⁻¹ h1sre)).comp s hlin
    have hDd : DifferentiableAt ℂ D s :=
      gammaFactor_differentiableAt_of_ne_p10hz9 χ
        (gammaFactor_ne_zero_of_re_pos_p10hz9 χ hs0)
    have hDne : D s ≠ 0 := gammaFactor_ne_zero_of_re_pos_p10hz9 χ hs0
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
    have hΓs := gammaFactor_ne_zero_of_re_pos_p10hz9 χ hs0
    have hΓ1 := gammaFactor_ne_zero_of_re_pos_p10hz9 χ⁻¹ h1sre
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [show (1 - s) - 1 / 2 = 1 / 2 - s by ring] at hfe
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hsne), hfe,
      completed_eq_L_mul_gf_p10hz9 χ⁻¹ (Or.inl h1sne0) hΓ1]
    simp only [F, A, B, C, D, Pi.mul_apply]
    field_simp [hΓs]
  have hFne : F ρ ≠ 0 := by
    have hqpow : (q : ℂ) ^ (1 / 2 - ρ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    have hroot := rootNumber_ne_zero_p10hz9 hχ
    have h1ρre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hΓ1 := gammaFactor_ne_zero_of_re_pos_p10hz9 χ⁻¹ h1ρre
    have hΓ0 := gammaFactor_ne_zero_of_re_pos_p10hz9 χ h0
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

private lemma analyticOrderNatAt_inv_one_sub_p10hz9 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt χ.LFunction ρ = analyticOrderNatAt (χ⁻¹).LFunction (1 - ρ) := by
  simp [analyticOrderNatAt, analyticOrderAt_L_inv_one_sub_p10hz9 hχ h0 h1]

private lemma zero_order_window_bound_p10hz9 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧
      ρ.re < 1 ∧ |ρ.im - τ| ≤ 1 / 2) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) /
        Real.log (7 / 6) := by
  let q' : ℕ+ := ⟨q, Nat.pos_of_ne_zero (NeZero.ne q)⟩
  have h := LeanLab.PerelliPintz1992.Section6.zero_window_multiplicity_bound (q := q') χ τ S hS
  simpa [q'] using h

private lemma zero_order_total_bound_p10hz9 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 2 ≤ T →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧
          1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q,
          ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            C * (q : ℝ) * T * Real.log ((q : ℝ) * T) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hZpos := LeanLab.PNTPort.DirichletZF.Z_pos
  let A := |Real.log (384 * LeanLab.PNTPort.DirichletZF.Z)| / Real.log 2 + 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨3 * (A / Real.log (7 / 6)), by positivity, ?_⟩
  intro q _ T hT Z hZeros
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : 0 < T := by linarith
  have hqT2 : 2 ≤ (q : ℝ) * T := by
    have hh := mul_le_mul_of_nonneg_right hq1 hT0.le
    nlinarith
  let L := Real.log ((q : ℝ) * T)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqT2
  have hL0 : 0 < L := hl2.trans_le hL2
  have hlog (τ : ℝ) (hτ : |τ| ≤ T + 1) :
      Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) /
        Real.log (7 / 6) ≤ A / Real.log (7 / 6) * L := by
    have hs : (|τ| + 4) ^ 2 ≤ (4 * T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have harg : 24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2 ≤
        384 * LeanLab.PNTPort.DirichletZF.Z * ((q : ℝ) * T) ^ 2 := by
      calc
        _ ≤ 24 * LeanLab.PNTPort.DirichletZF.Z * q * (4 * T) ^ 2 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 24 * LeanLab.PNTPort.DirichletZF.Z * (q : ℝ) ^ 2 * (4 * T) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqSq (by positivity)) (sq_nonneg _)
        _ = _ := by ring
    have hn := Real.log_le_log (by positivity) harg
    have he : Real.log (384 * LeanLab.PNTPort.DirichletZF.Z * ((q : ℝ) * T) ^ 2) =
        Real.log (384 * LeanLab.PNTPort.DirichletZF.Z) + 2 * L := by
      calc
        _ = Real.log (384 * LeanLab.PNTPort.DirichletZF.Z) +
            Real.log (((q : ℝ) * T) ^ 2) := Real.log_mul (by positivity) (by positivity)
        _ = _ := by simp only [Real.log_pow, Nat.cast_ofNat, L]
    rw [he] at hn
    have hab : |Real.log (384 * LeanLab.PNTPort.DirichletZF.Z)| ≤
        (|Real.log (384 * LeanLab.PNTPort.DirichletZF.Z)| / Real.log 2) * L := by
      calc
        _ = (|Real.log (384 * LeanLab.PNTPort.DirichletZF.Z)| / Real.log 2) *
            Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)
    have hnum : Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) ≤ A * L := by
      calc
        _ ≤ Real.log (384 * LeanLab.PNTPort.DirichletZF.Z) + 2 * L := hn
        _ ≤ |Real.log (384 * LeanLab.PNTPort.DirichletZF.Z)| + 2 * L :=
          by linarith [le_abs_self (Real.log (384 * LeanLab.PNTPort.DirichletZF.Z))]
        _ ≤ (|Real.log (384 * LeanLab.PNTPort.DirichletZF.Z)| / Real.log 2) * L + 2 * L :=
          by linarith [hab]
        _ = _ := by dsimp [A]; ring
    calc
      _ ≤ (A * L) / Real.log (7 / 6) := div_le_div_of_nonneg_right hnum hl76.le
      _ = _ := by ring
  let J : ℕ := ⌊2 * T⌋₊ + 1
  let f : ℂ → ℕ := fun ρ => ⌊ρ.im + T⌋₊
  let center : ℕ → ℝ := fun j => (j : ℝ) - T + 1 / 2
  have hJ : (J : ℝ) ≤ 3 * T := by
    have hf := Nat.floor_le (show 0 ≤ 2 * T by positivity)
    dsimp [J]
    push_cast
    linarith
  have hχBound (χ : DirichletCharacter ℂ q) :
      (∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        3 * T * (A / Real.log (7 / 6) * L) := by
    have hmap : ∀ ρ ∈ Z χ, f ρ ∈ Finset.range J := by
      intro ρ hρ
      have him := (hZeros χ ρ hρ).2.2.2
      have hf : f ρ ≤ ⌊2 * T⌋₊ := Nat.floor_mono (by linarith [(abs_le.mp him).2])
      apply Finset.mem_range.mpr
      dsimp [J]
      omega
    have hp := Finset.sum_fiberwise_of_maps_to hmap
      (fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℝ))
    calc
      _ = ∑ j ∈ Finset.range J, ∑ ρ ∈ (Z χ).filter (fun ρ => f ρ = j),
          (analyticOrderNatAt χ.LFunction ρ : ℝ) := hp.symm
      _ ≤ ∑ j ∈ Finset.range J, A / Real.log (7 / 6) * L := by
        apply Finset.sum_le_sum
        intro j hj
        have hjN : j ≤ ⌊2 * T⌋₊ := by
          have hh := Finset.mem_range.mp hj
          dsimp [J] at hh
          omega
        have hjR : (j : ℝ) ≤ 2 * T :=
          (show (j : ℝ) ≤ (⌊2 * T⌋₊ : ℝ) by exact_mod_cast hjN).trans
            (Nat.floor_le (by positivity))
        have hc : |center j| ≤ T + 1 := by
          apply abs_le.mpr
          dsimp [center]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
        have hmem : ∀ ρ ∈ (Z χ).filter (fun ρ => f ρ = j),
            χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
              |ρ.im - center j| ≤ 1 / 2 := by
          intro ρ hρ
          obtain ⟨hρZ, hfj⟩ := Finset.mem_filter.mp hρ
          have hz := hZeros χ ρ hρZ
          refine ⟨hz.1, hz.2.1, hz.2.2.1, ?_⟩
          have hlo : (f ρ : ℝ) ≤ ρ.im + T :=
            Nat.floor_le (by linarith [(abs_le.mp hz.2.2.2).1])
          have hhi : ρ.im + T < (f ρ : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [hfj] at hlo hhi
          apply abs_le.mpr
          dsimp [center]
          constructor <;> linarith
        exact (zero_order_window_bound_p10hz9 q χ (center j) _ hmem).trans (hlog _ hc)
      _ = (J : ℝ) * (A / Real.log (7 / 6) * L) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
  have hcard : Fintype.card (DirichletCharacter ℂ q) ≤ q := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact Nat.totient_le q
  change _ ≤ (3 * (A / Real.log (7 / 6))) * (q : ℝ) * T * L
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, 3 * T * (A / Real.log (7 / 6) * L) :=
      Finset.sum_le_sum (fun χ _ => hχBound χ)
    _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
        (3 * T * (A / Real.log (7 / 6) * L)) := by simp
    _ ≤ (q : ℝ) * (3 * T * (A / Real.log (7 / 6) * L)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- LEAF: the zero-count step below half. This is the total count of zeros of
a primitive character with height at most `T` and multiplicity, bounded by a
power of `Real.log ((q : ℝ) * T)` times `((q : ℝ) * T) ^ (6 / 5 : ℝ)`. It supplies
the range `σ ≤ 1 / 2` after the exponent comparison. -/
theorem leaf_P10_huxley_total_zero_count :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        (∑ ρ ∈ Z, (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ (6 / 5 : ℝ) := by
  obtain ⟨C, hCpos, htotal⟩ := zero_order_total_bound_p10hz9
  refine ⟨2 * C, 1, by linarith, by norm_num, ?_⟩
  intro q _ χ hχ T hT Z hZ
  classical
  let R : Finset ℂ := Z.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re)
  let Lf : Finset ℂ := Z.filter (fun ρ => ¬ (1 / 2 : ℝ) ≤ ρ.re)
  let Rinv : Finset ℂ := Lf.image (fun ρ : ℂ => 1 - ρ)
  have hright : (∑ ρ ∈ R, (mult χ ρ : ℝ)) ≤ C * (q : ℝ) * T * Real.log ((q : ℝ) * T) := by
    have hzero : ∀ ψ ρ, ρ ∈ (if ψ = χ then R else ∅) →
        ψ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
      intro ψ ρ hρ
      by_cases hψ : ψ = χ
      · rw [hψ] at hρ ⊢
        have hρR : ρ ∈ R := by simpa using hρ
        obtain ⟨hρZ, hρre⟩ := Finset.mem_filter.mp hρR
        have hz := (hZ ρ).mp hρZ
        exact ⟨hz.1, hρre, hz.2.2.1, hz.2.2.2⟩
      · simp [hψ] at hρ
    have hall := htotal q T hT (fun ψ => if ψ = χ then R else ∅) hzero
    have hsingle := Finset.single_le_sum
      (f := fun ψ : DirichletCharacter ℂ q =>
        ∑ ρ ∈ (if ψ = χ then R else ∅), (mult ψ ρ : ℝ))
      (fun ψ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (Finset.mem_univ χ)
    have hsingle' : (∑ ρ ∈ R, (mult χ ρ : ℝ)) ≤
        ∑ ψ : DirichletCharacter ℂ q,
          ∑ ρ ∈ (if ψ = χ then R else ∅), (mult ψ ρ : ℝ) := by
      simpa [mult] using hsingle
    exact hsingle'.trans hall
  have hRinvzero : ∀ ψ ρ, ρ ∈ (if ψ = χ⁻¹ then Rinv else ∅) →
      ψ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ψ ρ hρ
    by_cases hψ : ψ = χ⁻¹
    · rw [hψ] at hρ ⊢
      have hρR : ρ ∈ Rinv := by simpa using hρ
      obtain ⟨ρ₀, hρ₀L, hρeq⟩ := Finset.mem_image.mp hρR
      rw [← hρeq]
      obtain ⟨hρ₀Z, hρ₀not⟩ := Finset.mem_filter.mp hρ₀L
      push_neg at hρ₀not
      have hz := (hZ ρ₀).mp hρ₀Z
      have hρ₀0 : 0 < ρ₀.re := hz.2.1
      have hρ₀1 : ρ₀.re < 1 := hz.2.2.1
      have hzero := (LFunction_eq_zero_iff_inv_one_sub_p10hz9 hχ hρ₀0 hρ₀1).mp hz.1
      refine ⟨hzero, ?_, ?_, ?_⟩
      · show 1 / 2 ≤ (1 - ρ₀).re
        rw [Complex.sub_re, Complex.one_re]
        linarith
      · show (1 - ρ₀).re < 1
        rw [Complex.sub_re, Complex.one_re]
        linarith
      · show |(1 - ρ₀).im| ≤ T
        rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
        exact hz.2.2.2
    · simp [hψ] at hρ
  have hrightinv : (∑ ρ ∈ Rinv, (mult (χ⁻¹) ρ : ℝ)) ≤
      C * (q : ℝ) * T * Real.log ((q : ℝ) * T) := by
    have hall := htotal q T hT (fun ψ => if ψ = χ⁻¹ then Rinv else ∅) hRinvzero
    have hsingle := Finset.single_le_sum
      (f := fun ψ : DirichletCharacter ℂ q =>
        ∑ ρ ∈ (if ψ = χ⁻¹ then Rinv else ∅), (mult ψ ρ : ℝ))
      (fun ψ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (Finset.mem_univ χ⁻¹)
    have hsingle' : (∑ ρ ∈ Rinv, (mult (χ⁻¹) ρ : ℝ)) ≤
        ∑ ψ : DirichletCharacter ℂ q,
          ∑ ρ ∈ (if ψ = χ⁻¹ then Rinv else ∅), (mult ψ ρ : ℝ) := by
      simpa [mult] using hsingle
    exact hsingle'.trans hall
  have hleftEq : (∑ ρ ∈ Rinv, (mult (χ⁻¹) ρ : ℝ)) =
      (∑ ρ ∈ Lf, (mult χ ρ : ℝ)) := by
    dsimp only [Rinv]
    rw [Finset.sum_image (f := fun ρ : ℂ => (mult (χ⁻¹) ρ : ℝ))
      (g := fun ρ : ℂ => 1 - ρ) (s := Lf)
      (fun x _ y _ h => sub_right_inj.mp h)]
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨hρZ, hρnot⟩ := Finset.mem_filter.mp hρ
    have hz := (hZ ρ).mp hρZ
    have hm := analyticOrderNatAt_inv_one_sub_p10hz9 hχ hz.2.1 hz.2.2.1
    dsimp only [mult]
    exact_mod_cast hm.symm
  have hleft : (∑ ρ ∈ Lf, (mult χ ρ : ℝ)) ≤
      C * (q : ℝ) * T * Real.log ((q : ℝ) * T) := by
    rw [← hleftEq]
    exact hrightinv
  have hsplit : (∑ ρ ∈ Z, (mult χ ρ : ℝ)) =
      (∑ ρ ∈ R, (mult χ ρ : ℝ)) + (∑ ρ ∈ Lf, (mult χ ρ : ℝ)) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not Z (fun ρ : ℂ => (1 / 2 : ℝ) ≤ ρ.re)
      (fun ρ => (mult χ ρ : ℝ))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by
    have hT0 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hqT1
  have hpow : (q : ℝ) * T ≤ ((q : ℝ) * T) ^ (6 / 5 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hqT1
      (by norm_num : (1 : ℝ) ≤ 6 / 5)
    simpa only [Real.rpow_one] using this
  have hbound : (∑ ρ ∈ Z, (mult χ ρ : ℝ)) ≤
      (2 * C) * Real.log ((q : ℝ) * T) * ((q : ℝ) * T) := by
    rw [hsplit]
    calc (∑ ρ ∈ R, (mult χ ρ : ℝ)) + (∑ ρ ∈ Lf, (mult χ ρ : ℝ))
        ≤ C * (q : ℝ) * T * Real.log ((q : ℝ) * T) +
          C * (q : ℝ) * T * Real.log ((q : ℝ) * T) := add_le_add hright hleft
      _ = (2 * C) * Real.log ((q : ℝ) * T) * ((q : ℝ) * T) := by ring
  calc (∑ ρ ∈ Z, (mult χ ρ : ℝ))
      ≤ (2 * C) * Real.log ((q : ℝ) * T) * ((q : ℝ) * T) := hbound
    _ ≤ (2 * C) * Real.log ((q : ℝ) * T) * ((q : ℝ) * T) ^ (6 / 5 : ℝ) := by
      apply mul_le_mul_of_nonneg_left hpow
      exact mul_nonneg (by positivity) hlog0
    _ = (2 * C) * Real.log ((q : ℝ) * T) ^ (1 : ℝ) * ((q : ℝ) * T) ^ (6 / 5 : ℝ) := by
      rw [Real.rpow_one]

/-- LEAF: the large values zero-density bound on the middle range
`σ ∈ [1 / 2, 3 / 4]`. The number of zeros of a primitive character with real
part at least `σ` and height at most `T`, counted with multiplicity, is at most
`D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))`. -/
theorem leaf_P10_huxley_density_mid_range :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4 : ℝ) →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-- LEAF: the zero-density bound on the upper range `σ ∈ [3 / 4, 1]`. The same
estimate as on the middle range, now for zeros closest to the line
`Re s = 1`, where the exponent `(12 / 5) * (1 - σ)` is at most three fifths. -/
theorem leaf_P10_huxley_density_high_range :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (3 / 4 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-- For `x ≥ 2` and `0 ≤ e ≤ d`, the logarithm power `Real.log x ^ e` is at
most `Real.log 2 ^ (-d)` times `Real.log x ^ d`. This lets one common exponent
dominate every smaller logarithm exponent. -/
private lemma huxley_log_rpow_le {x d e : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hde : e ≤ d) :
    Real.log x ^ e ≤ Real.log 2 ^ (-d) * Real.log x ^ d := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hscale : (1 : ℝ) ≤ Real.log 2 ^ (-d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlog2pos hlog2le (by linarith)
  by_cases h1 : (1 : ℝ) ≤ Real.log x
  · have hpow : Real.log x ^ e ≤ Real.log x ^ d :=
      Real.rpow_le_rpow_of_exponent_le h1 hde
    have hpow0 : 0 ≤ Real.log x ^ d := Real.rpow_nonneg hlogx.le d
    calc Real.log x ^ e ≤ Real.log x ^ d := hpow
      _ = 1 * Real.log x ^ d := (one_mul _).symm
      _ ≤ Real.log 2 ^ (-d) * Real.log x ^ d :=
          mul_le_mul_of_nonneg_right hscale hpow0
  · push_neg at h1
    have hpow1 : Real.log x ^ e ≤ 1 := Real.rpow_le_one hlogx.le h1.le he
    have hbase : Real.log 2 ^ d ≤ Real.log x ^ d :=
      Real.rpow_le_rpow hlog2pos.le hlog2x hd
    have hmul : Real.log 2 ^ (-d) * Real.log 2 ^ d = 1 := by
      rw [← Real.rpow_add hlog2pos]
      rw [show -d + d = 0 by ring, Real.rpow_zero]
    have hone : (1 : ℝ) ≤ Real.log 2 ^ (-d) * Real.log x ^ d := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hlog2pos.le (-d))
    exact le_trans hpow1 hone

/-- Dominating one branch bound with a bigger constant and common exponent. -/
private lemma huxley_mul_log_le {x M C d e : ℝ} (hx : 2 ≤ x) (hC : 0 ≤ C) (hCM : C ≤ M)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : e ≤ d) :
    C * Real.log x ^ e ≤ M * Real.log 2 ^ (-d) * Real.log x ^ d := by
  have h1 := huxley_log_rpow_le hx hd he hde
  have hsc : 0 ≤ Real.log 2 ^ (-d) := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hpow : 0 ≤ Real.log x ^ d := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  calc C * Real.log x ^ e ≤ C * (Real.log 2 ^ (-d) * Real.log x ^ d) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = C * Real.log 2 ^ (-d) * Real.log x ^ d := by ring
    _ ≤ M * Real.log 2 ^ (-d) * Real.log x ^ d := by
        apply mul_le_mul_of_nonneg_right _ hpow
        exact mul_le_mul_of_nonneg_right hCM hsc

set_option maxHeartbeats 1000000 in
theorem leaf_P10_huxley_density_split :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  obtain ⟨D1, d1, hD1, hd1, hzero⟩ := leaf_P10_huxley_total_zero_count
  obtain ⟨D2, d2, hD2, hd2, hmid⟩ := leaf_P10_huxley_density_mid_range
  obtain ⟨D3, d3, hD3, hd3, hhigh⟩ := leaf_P10_huxley_density_high_range
  set d : ℝ := max (max d1 d2) d3 with hd_def
  set M : ℝ := max (max D1 D2) D3 with hM_def
  set D : ℝ := M * Real.log 2 ^ (-d) with hD_def
  have hd0 : 0 ≤ d := by
    rw [hd_def]
    exact le_trans (le_trans hd1 (le_max_left _ _)) (le_max_left _ _)
  have hM0 : 0 ≤ M := by
    rw [hM_def]
    exact le_trans (le_trans hD1 (le_max_left _ _)) (le_max_left _ _)
  have hD0 : 0 ≤ D := by
    rw [hD_def]
    exact mul_nonneg hM0 (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
  refine ⟨D, d, hD0, hd0, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hx : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith
  have hx0 : (0 : ℝ) < (q : ℝ) * T := by linarith
  have hx1 : (1 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hx1
  have hle12 : d1 ≤ d := by rw [hd_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hle22 : d2 ≤ d := by rw [hd_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hle32 : d3 ≤ d := by rw [hd_def]; exact le_max_right _ _
  have hD12 : D1 ≤ M := by rw [hM_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hD22 : D2 ≤ M := by rw [hM_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hD32 : D3 ≤ M := by rw [hM_def]; exact le_max_right _ _
  have hmono1 : D1 * Real.log ((q : ℝ) * T) ^ d1 ≤ D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le (x := (q : ℝ) * T) hx hD1 hD12 hd0 hd1 hle12
  have hmono2 : D2 * Real.log ((q : ℝ) * T) ^ d2 ≤ D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le (x := (q : ℝ) * T) hx hD2 hD22 hd0 hd2 hle22
  have hmono3 : D3 * Real.log ((q : ℝ) * T) ^ d3 ≤ D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le (x := (q : ℝ) * T) hx hD3 hD32 hd0 hd3 hle32
  by_cases h1 : σ ≤ 1 / 2
  · have hsub : Z.filter (fun ρ => σ ≤ ρ.re) ⊆ Z := Finset.filter_subset (fun ρ : ℂ => σ ≤ ρ.re) Z
    have hsum : (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
        (∑ ρ ∈ Z, (mult χ ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hzero' : (∑ ρ ∈ Z, (mult χ ρ : ℝ)) ≤
        D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ (6 / 5 : ℝ) :=
      hzero q χ hχ T hT Z hZ
    have hexp : (6 : ℝ) / 5 ≤ (12 / 5) * (1 - σ) := by
      have hσ1 := hσ.2
      linarith
    have hpow : ((q : ℝ) * T) ^ (6 / 5 : ℝ) ≤
        ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp
    have hmul1 : D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ (6 / 5 : ℝ) ≤
        D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hD1 (Real.rpow_nonneg hlog0 _))
    have hmul2 : D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) ≤
        D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
      mul_le_mul_of_nonneg_right hmono1 (Real.rpow_nonneg hx0.le _)
    exact le_trans hsum (le_trans hzero' (le_trans hmul1 hmul2))
  · push_neg at h1
    by_cases h2 : σ ≤ 3 / 4
    · have hmid' := hmid q χ hχ T hT Z hZ σ ⟨le_of_lt h1, h2⟩
      exact le_trans hmid' (mul_le_mul_of_nonneg_right hmono2 (Real.rpow_nonneg hx0.le _))
    · push_neg at h2
      have hhigh' := hhigh q χ hχ T hT Z hZ σ ⟨le_of_lt h2, hσ.2⟩
      exact le_trans hhigh' (mul_le_mul_of_nonneg_right hmono3 (Real.rpow_nonneg hx0.le _))

end LeanLab.KumchevLiu2007.BlockSplit628.P10

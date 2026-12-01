import LeanLab.PNTPort.DirichletZF.U1482Jensen

/-!
Montgomery and Vaughan 2007, Multiplicative Number Theory I, Theorem 10.17, page 351, source copy
`papers/MV2007-ch10.pdf`, for a primitive character of modulus at least two, along the printed
proof: the zeros `ρ = β + iγ` of `L(s, χ)` with `0 ≤ β ≤ 1`, `T ≤ γ ≤ T + 1`, counted with
multiplicity, number `≪ log (q (|T| + 2))` with an absolute constant.

* Right half `1 / 2 ≤ β ≤ 1`: Jensen's inequality on a disc. The lab already has this count,
  `rw_count_L` of `PNTPort/DirichletZF/U1482Jensen.lean`.
* Left half `0 ≤ β < 1 / 2`: the functional equation, Mathlib's
  `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`. A zero `ρ` of `L(s, χ)` of order
  `m` gives a zero `1 - ρ` of `L(s, χ⁻¹)` of order at least `m`, except that the trivial zero
  `s = 0` of an even character costs one, the simple zero of the inverse Gamma factor. The
  reflected zeros lie in the right half of the box about `-T - 1 / 2` for `χ⁻¹`. MV print the
  reflection as `ρ ↦ 1 - conj ρ` for `χ` itself; the form with `χ⁻¹` gives the same count and
  avoids complex conjugation.

Used by `SPLIT_jutila_linnik8_1129.lean` for the range `α < 4 / 5` of Jutila's Lemma-8. No open
step and no cited input in this file.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Complex Filter Topology
open LeanLab.PNTPort.DirichletZF
open LeanLab.PNTPort.DirichletZF.U1482

noncomputable section

/-- An entire function with a nonzero value has finite order at every point. -/
theorem order_ne_top_of_entire1129 {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0)
    (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  have hU : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have := hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    (by simpa [EventuallyEq] using h) (Set.mem_univ w)
  exact hw this

/-- The inverse of the Archimedean Gamma factor of Montgomery and Vaughan display 10.18, in
Mathlib's normalisation `Gammaℝ s` or `Gammaℝ (s + 1)`, is entire. -/
theorem differentiable_gammaFactor_inv1129 {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (fun s ↦ (DirichletCharacter.gammaFactor χ s)⁻¹) := by
  rcases χ.even_or_odd with h | h
  · have e : (fun s ↦ (DirichletCharacter.gammaFactor χ s)⁻¹) = fun s ↦ (Gammaℝ s)⁻¹ :=
      funext fun s ↦ by rw [h.gammaFactor_def]
    rw [e]; exact differentiable_Gammaℝ_inv
  · have e : (fun s ↦ (DirichletCharacter.gammaFactor χ s)⁻¹) =
        (fun s ↦ (Gammaℝ s)⁻¹) ∘ (fun s : ℂ ↦ s + 1) :=
      funext fun s ↦ by
        show (DirichletCharacter.gammaFactor χ s)⁻¹ = (Gammaℝ (s + 1))⁻¹
        rw [h.gammaFactor_def]
    rw [e]; exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)

/-- `1 / Gammaℝ` has derivative `1 / 2` at `0`: the pole of `Γ(s / 2)` at `s = 0` is simple,
the source of the trivial zero `s = 0` of an even character, MV page 351. -/
theorem hasDerivAt_Gammaℝ_inv_zero1129 : HasDerivAt (fun s : ℂ ↦ (Gammaℝ s)⁻¹) 2⁻¹ 0 := by
  have h00 : (Gammaℝ 0)⁻¹ = 0 := inv_eq_zero.mpr (Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩)
  rw [hasDerivAt_iff_tendsto_slope]
  have t := Gammaℝ_residue_zero.inv₀ (two_ne_zero)
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [slope_def_field, sub_zero, h00, mul_inv, div_eq_mul_inv]
  ring

/-- In the closed right half plane the inverse Gamma factor has no zero except possibly a
simple one at `s = 0`. -/
theorem gammaFactor_inv_order_le1129 {N : ℕ} (χ : DirichletCharacter ℂ N) {ρ : ℂ}
    (hρ : 0 ≤ ρ.re) :
    analyticOrderAt (fun s ↦ (DirichletCharacter.gammaFactor χ s)⁻¹) ρ ≤
      ((if ρ = 0 then 1 else 0 : ℕ) : ℕ∞) := by
  by_cases h0 : ρ = 0
  · subst h0
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rcases χ.even_or_odd with h | h
    · have e : (fun s ↦ (DirichletCharacter.gammaFactor χ s)⁻¹) = fun s ↦ (Gammaℝ s)⁻¹ :=
        funext fun s ↦ by rw [h.gammaFactor_def]
      rw [e, (differentiable_Gammaℝ_inv.analyticAt 0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (inv_eq_zero.mpr (Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩))
        (by rw [hasDerivAt_Gammaℝ_inv_zero1129.deriv]; norm_num)]
      simp
    · have hne : (DirichletCharacter.gammaFactor χ 0)⁻¹ ≠ 0 := by
        rw [h.gammaFactor_def, zero_add, Gammaℝ_one]; norm_num
      exact le_of_eq_of_le (analyticOrderAt_eq_zero.mpr (Or.inr hne)) zero_le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have hne : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
      rcases χ.even_or_odd with h | h
      · rw [h.gammaFactor_def, Ne, Gammaℝ_eq_zero_iff]
        rintro ⟨n, hn⟩
        have hre : ρ.re = -(2 * (n : ℝ)) := by rw [hn]; simp
        have hn0 : (n : ℝ) = 0 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have : n = 0 := by exact_mod_cast hn0
        apply h0
        rw [hn, this]; simp
      · rw [h.gammaFactor_def]
        exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    exact le_of_eq_of_le (analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero hne))) zero_le

/-- Montgomery and Vaughan page 351, proof of Theorem 10.17, the reflection step: for a
primitive character `χ` of modulus `q ≥ 2` and `Re ρ ≥ 0`, the order of `L(s, χ)` at `ρ` is at
most the order of `L(s, χ⁻¹)` at `1 - ρ`, plus one if `ρ = 0`. From the functional equation,
Corollary 10.8 of MV, which is Mathlib's `completedLFunction_one_sub`. -/
theorem order_reflect_le1129 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q)
    (hprim : χ.IsPrimitive) (ρ : ℂ) (hρ : 0 ≤ ρ.re) :
    analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≤
      analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) + (if ρ = 0 then 1 else 0) := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ 1 := by omega
  have hχ : χ ≠ 1 := by
    intro hχ1
    rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at hprim
    omega
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  set Λ := DirichletCharacter.completedLFunction χ with hΛ
  set Λ' := DirichletCharacter.completedLFunction χ⁻¹ with hΛ'
  set g : ℂ → ℂ := fun s ↦ (DirichletCharacter.gammaFactor χ s)⁻¹ with hg
  set g' : ℂ → ℂ := fun s ↦ (DirichletCharacter.gammaFactor χ⁻¹ s)⁻¹ with hg'
  have aΛ : ∀ z, AnalyticAt ℂ Λ z :=
    fun z ↦ (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have aΛ' : ∀ z, AnalyticAt ℂ Λ' z :=
    fun z ↦ (DirichletCharacter.differentiable_completedLFunction hχ').analyticAt z
  have ag : ∀ z, AnalyticAt ℂ g z := fun z ↦ (differentiable_gammaFactor_inv1129 χ).analyticAt z
  have ag' : ∀ z, AnalyticAt ℂ g' z :=
    fun z ↦ (differentiable_gammaFactor_inv1129 χ⁻¹).analyticAt z
  have hL : DirichletCharacter.LFunction χ = Λ * g := funext fun s ↦ by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hq1)]
    simp [hΛ, hg, div_eq_mul_inv]
  have hL' : DirichletCharacter.LFunction χ⁻¹ = Λ' * g' := funext fun s ↦ by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hq1)]
    simp [hΛ', hg', div_eq_mul_inv]
  have o1 : analyticOrderAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderAt Λ ρ + analyticOrderAt g ρ := by
    rw [hL]; exact analyticOrderAt_mul (aΛ ρ) (ag ρ)
  have o2 : analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) =
      analyticOrderAt Λ' (1 - ρ) + analyticOrderAt g' (1 - ρ) := by
    rw [hL']; exact analyticOrderAt_mul (aΛ' _) (ag' _)
  -- the root number does not vanish
  have hW : DirichletCharacter.rootNumber χ ≠ 0 := by
    intro hW0
    have h2 : DirichletCharacter.LFunction χ 2 = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hq1)]
      have := hprim.completedLFunction_one_sub (-1 : ℂ)
      rw [hW0, mul_zero, zero_mul] at this
      have e : (1 : ℂ) - (-1) = 2 := by norm_num
      rw [e] at this
      rw [this, zero_div]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp) h2
  -- the functional equation as an identity of functions
  set E : ℂ → ℂ := fun s ↦ (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ with hE
  have aE : ∀ z, AnalyticAt ℂ E z := fun z ↦
    (((differentiable_id.sub_const (1 / 2 : ℂ)).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hq0))).mul_const _).analyticAt z
  have hcomp : Λ ∘ (fun s : ℂ ↦ 1 - s) = E * Λ' := funext fun s ↦ by
    show DirichletCharacter.completedLFunction χ (1 - s) =
      (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ s
    exact hprim.completedLFunction_one_sub s
  have hder : deriv (fun s : ℂ ↦ 1 - s) (1 - ρ) ≠ 0 := by
    have : deriv (fun s : ℂ ↦ 1 - s) (1 - ρ) = -1 := by
      rw [deriv_const_sub]; simp
    rw [this]; norm_num
  have o3 : analyticOrderAt (Λ ∘ (fun s : ℂ ↦ 1 - s)) (1 - ρ) = analyticOrderAt Λ ρ := by
    have := analyticOrderAt_comp_of_deriv_ne_zero (f := Λ) (g := fun s : ℂ ↦ 1 - s)
      (z₀ := 1 - ρ) (analyticAt_const.sub analyticAt_id) hder
    rw [this]
    show analyticOrderAt Λ (1 - (1 - ρ)) = _
    rw [sub_sub_cancel]
  have hE0 : analyticOrderAt E (1 - ρ) = 0 := by
    refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hq0))) hW
  have o4 : analyticOrderAt Λ ρ = analyticOrderAt Λ' (1 - ρ) := by
    rw [← o3, hcomp, analyticOrderAt_mul (aE _) (aΛ' _), hE0, zero_add]
  have hfin : analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) ≠ ⊤ :=
    order_ne_top_of_entire1129 (DirichletCharacter.differentiable_LFunction hχ')
      (w := 2) (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχ') (by simp)) _
  have hgo := gammaFactor_inv_order_le1129 χ hρ
  have hmain : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≤
      ((analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) +
        (if ρ = 0 then 1 else 0) : ℕ) : ℕ∞) := by
    rw [o1, o4, Nat.cast_add, Nat.cast_analyticOrderNatAt hfin, o2]
    exact add_le_add (le_self_add) hgo
  exact ENat.toNat_le_of_le_natCast hmain

/-- Montgomery and Vaughan 2007, Theorem 10.17, page 351, for a primitive character of modulus
at least two, the case the printed proof treats first: the number of zeros in the closed
rectangle `0 ≤ β ≤ 1`, `T ≤ γ ≤ T + 1`, with multiplicity, as a sum of analytic orders over any
finite set of zeros there, is at most `C log (q (|T| + 2))`, `C` absolute. The closed rectangle
holds the trivial zero `s = 0` of an even character. No open step. -/
theorem mv_theorem10_17_primitive1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2 ≤ q →
      χ.IsPrimitive → ∀ (T : ℝ) (S : Finset ℂ),
        (∀ ρ ∈ S, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧
          T ≤ ρ.im ∧ ρ.im ≤ T + 1) →
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          C * Real.log ((q : ℝ) * (|T| + 2)) := by
  classical
  have hZ := one_le_Z
  have hZ0 : 0 < Z := Z_pos
  have hK : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ Real.log (122 * Z) := Real.log_nonneg (by linarith)
  refine ⟨2 * ((Real.log (122 * Z) + 2) / Real.log (7 / 6)) + 1, ?_, ?_⟩
  · have := div_nonneg (by linarith : (0 : ℝ) ≤ Real.log (122 * Z) + 2) hK.le
    linarith
  intro q _ χ hq2 hprim T S hS
  have hq0 : q ≠ 0 := by omega
  have hχ : χ ≠ 1 := by
    intro hχ1
    rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at hprim
    omega
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  set τ : ℝ := T + 1 / 2 with hτ
  set L := DirichletCharacter.LFunction χ with hLdef
  set L' := DirichletCharacter.LFunction χ⁻¹ with hL'def
  set R : ℝ := Real.log (24 * Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) with hR
  -- per zero bound
  have hper : ∀ ρ ∈ S, (analyticOrderNatAt L ρ : ℝ) ≤
      ((if 1 / 2 ≤ ρ.re then (analyticOrderNatAt L ρ : ℝ) else 0) +
        (if ρ.re < 1 / 2 ∧ analyticOrderNatAt L' (1 - ρ) ≠ 0 then
          (analyticOrderNatAt L' (1 - ρ) : ℝ) else 0)) + (if ρ = 0 then 1 else 0) := by
    intro ρ hρ
    obtain ⟨-, h0, -⟩ := hS ρ hρ
    by_cases h : 1 / 2 ≤ ρ.re
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have h1 : (0 : ℝ) ≤ (if ρ.re < 1 / 2 ∧ analyticOrderNatAt L' (1 - ρ) ≠ 0 then
          (analyticOrderNatAt L' (1 - ρ) : ℝ) else 0) := by split_ifs <;> simp
      have h2 : (0 : ℝ) ≤ (if ρ = 0 then 1 else 0) := by split_ifs <;> norm_num
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      have hlt : ρ.re < 1 / 2 := not_le.mp h
      have key := order_reflect_le1129 χ hq2 hprim ρ h0
      have key' : (analyticOrderNatAt L ρ : ℝ) ≤
          (analyticOrderNatAt L' (1 - ρ) : ℝ) + (if ρ = 0 then 1 else 0) := by
        have : ((analyticOrderNatAt L ρ : ℕ) : ℝ) ≤
            ((analyticOrderNatAt L' (1 - ρ) + (if ρ = 0 then 1 else 0) : ℕ) : ℝ) := by
          exact_mod_cast key
        push_cast at this
        exact this
      by_cases hm : analyticOrderNatAt L' (1 - ρ) = 0
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hh ↦ hh.2 hm))]
        rw [hm] at key'
        simpa using key'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt, hm⟩)]
        linarith
  -- the right half
  have hA : (∑ ρ ∈ S, (if 1 / 2 ≤ ρ.re then (analyticOrderNatAt L ρ : ℝ) else 0)) ≤ R := by
    rw [← Finset.sum_filter]
    refine (rw_count_L hχ τ).2 _ ?_
    intro ρ hρ
    obtain ⟨hρS, hhalf⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, -, -, hT1, hT2⟩ := hS ρ hρS
    show L ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ 1 / 2
    refine ⟨hz, hhalf, ?_, ?_⟩
    · by_contra hcc; push Not at hcc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcc hz
    · rw [abs_le, hτ]; constructor <;> linarith
  -- the left half, reflected
  have hBR : Real.log (24 * Z * q * (|(-τ)| + 4) ^ 2) / Real.log (7 / 6) = R := by
    rw [hR, abs_neg]
  have hB : (∑ ρ ∈ S, (if ρ.re < 1 / 2 ∧ analyticOrderNatAt L' (1 - ρ) ≠ 0 then
      (analyticOrderNatAt L' (1 - ρ) : ℝ) else 0)) ≤ R := by
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun ρ : ℂ ↦ 1 - ρ)
        (S.filter (fun ρ ↦ ρ.re < 1 / 2 ∧ analyticOrderNatAt L' (1 - ρ) ≠ 0) : Set ℂ) :=
      fun x _ y _ h ↦ sub_right_injective h
    rw [← Finset.sum_image (f := fun x : ℂ ↦ (analyticOrderNatAt L' x : ℝ)) hinj, ← hBR]
    refine (rw_count_L hχ' (-τ)).2 _ ?_
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hρS, hlt, hm⟩ := Finset.mem_filter.mp hρ
    obtain ⟨-, -, -, hT1, hT2⟩ := hS ρ hρS
    have hz : L' (1 - ρ) = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hm
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    have him : (1 - ρ).im = -ρ.im := by simp
    show L' (1 - ρ) = 0 ∧ 1 / 2 ≤ (1 - ρ).re ∧ (1 - ρ).re < 1 ∧ |(1 - ρ).im - -τ| ≤ 1 / 2
    refine ⟨hz, by rw [hre]; linarith, ?_, ?_⟩
    · by_contra hcc; push Not at hcc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχ') hcc hz
    · rw [him, abs_le, hτ]; constructor <;> linarith
  -- the trivial zero
  have hC : (∑ ρ ∈ S, (if ρ = 0 then (1 : ℝ) else 0)) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have htotal : (∑ ρ ∈ S, (analyticOrderNatAt L ρ : ℝ)) ≤ 2 * R + 1 := by
    calc (∑ ρ ∈ S, (analyticOrderNatAt L ρ : ℝ))
        ≤ ∑ ρ ∈ S, (((if 1 / 2 ≤ ρ.re then (analyticOrderNatAt L ρ : ℝ) else 0) +
          (if ρ.re < 1 / 2 ∧ analyticOrderNatAt L' (1 - ρ) ≠ 0 then
            (analyticOrderNatAt L' (1 - ρ) : ℝ) else 0)) + (if ρ = 0 then 1 else 0)) :=
          Finset.sum_le_sum hper
      _ ≤ 2 * R + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          linarith
  refine htotal.trans ?_
  -- arithmetic of the logarithms
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hT0 := abs_nonneg T
  set u : ℝ := |T| + 2 with hu
  have hu2 : 2 ≤ u := by rw [hu]; linarith
  have hτT : |τ| ≤ |T| + 1 / 2 := by
    have := abs_add_le T (1 / 2)
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  have hv0 : 0 ≤ |τ| + 4 := by positivity
  have hv : |τ| + 4 ≤ 9 / 4 * u := by rw [hu]; linarith
  have hX4 : (4 : ℝ) ≤ q * u := by nlinarith
  have hXpos : 0 < (q : ℝ) * u := by linarith
  have harg : 24 * Z * q * (|τ| + 4) ^ 2 ≤ 122 * Z * ((q : ℝ) * u) ^ 2 := by
    have h1 : (|τ| + 4) ^ 2 ≤ (9 / 4 * u) ^ 2 := pow_le_pow_left₀ hv0 hv 2
    have h2 : (q : ℝ) ≤ q * q := by nlinarith
    have hZq : 0 ≤ 24 * Z * q := by positivity
    have h3 : 24 * Z * q * (|τ| + 4) ^ 2 ≤ 24 * Z * q * (9 / 4 * u) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hZq
    have h4 : 24 * Z * q * (9 / 4 * u) ^ 2 ≤ 24 * Z * (q * q) * (9 / 4 * u) ^ 2 := by
      have : 24 * Z * (q : ℝ) ≤ 24 * Z * (q * q) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h5 : 0 ≤ Z * ((q : ℝ) * u) ^ 2 := by positivity
    nlinarith
  have hlogarg : Real.log (24 * Z * q * (|τ| + 4) ^ 2) ≤
      Real.log (122 * Z) + 2 * Real.log ((q : ℝ) * u) := by
    have e : Real.log (122 * Z) + 2 * Real.log ((q : ℝ) * u) =
        Real.log (122 * Z * ((q : ℝ) * u) ^ 2) := by
      rw [Real.log_mul (mul_pos (by norm_num) Z_pos).ne' (pow_pos hXpos 2).ne', Real.log_pow]
      norm_num
    rw [e]
    exact Real.log_le_log (by positivity) harg
  have hl1 : 1 ≤ Real.log ((q : ℝ) * u) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    linarith
  have hRle : R ≤ (Real.log (122 * Z) + 2) / Real.log (7 / 6) * Real.log ((q : ℝ) * u) := by
    rw [hR, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hK.le
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hl1)]
  have hfinal : 2 * R + 1 ≤ (2 * ((Real.log (122 * Z) + 2) / Real.log (7 / 6)) + 1) *
      Real.log ((q : ℝ) * u) := by
    nlinarith
  exact hfinal

end

end LeanLab.LPZ2007

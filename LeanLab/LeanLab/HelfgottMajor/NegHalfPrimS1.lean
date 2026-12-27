import LeanLab.HelfgottMajor.NegHalfConjS1

/-!
Route burst S1 burst-20261127, unit S1-23 second step. Reduction of the open leaf
`NegHalfConjS1.inv_pos_half_le_of_complex` to primitive characters. No existing file is edited.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, page 41, where the zero count of
Lemma 4.3 is applied to primitive characters only.

Inducing a character from its conductor multiplies its L function by finitely many Euler
factors, each analytic and nonzero on the open right half plane, so the strip zeros and their
multiplicities agree. Hence the positive half envelope sums of `χ` and of `χ⁻¹` are those of
the primitive character `χ*` inducing `χ` and of `χ*⁻¹`, which induces `χ⁻¹`. The leaf
`inv_pos_half_le_primitive` is the same comparison for a primitive complex character, the
setting of the explicit count `ZeroCount1623.bookMain` and `ZeroCount1623.bookError`.
The four private helpers are copies, under new names, of the proved private lemmas of
DecompF1602.lean. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.NegHalfPrimS1
open Real LeanLab.HelfgottMajor.SplitGaussian123

private lemma nh_euler_factor_ne {r : ℕ} (χ : DirichletCharacter ℂ r) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod r) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖χ (p : ZMod r) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hz
  have hh : χ (p : ZMod r) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
  rw [hh, norm_one] at hn
  exact (lt_irrefl 1) hn

private lemma nh_euler_product_ne {r : ℕ} (χ : DirichletCharacter ℂ r) (Q : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (∏ p ∈ Q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact nh_euler_factor_ne χ (Nat.prime_of_mem_primeFactors hp) hs

/-- Inducing a character preserves every zero in the open critical strip. -/
private lemma nh_changeLevel_eq_zero {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) s = 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hs),
    mul_eq_zero, or_iff_left (nh_euler_product_ne χ q hs0)]

/-- Inducing a character preserves analytic orders in the open critical strip. -/
private lemma nh_order_changeLevel {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ)) s =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) s := by
  let P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors,
    (1 - χ (p : ZMod r) * (p : ℂ) ^ (-z))
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  have hP : AnalyticAt ℂ P s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hps : (p : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ) _
      (isOpen_compl_singleton.mem_nhds hs)
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) =ᶠ[nhds s]
      (fun z => DirichletCharacter.LFunction χ z * P z) := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hz)
  unfold analyticOrderNatAt
  congr 1
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (DirichletCharacter.LFunction χ * P) s = _
  have hP0 : P s ≠ 0 := nh_euler_product_ne χ q hs0
  have hPo : analyticOrderAt P s = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hP0)
  rw [analyticOrderAt_mul hL hP, hPo, add_zero]

/-- Inducing a character preserves the positive half envelope sum: the strip zeros and their
multiplicities agree. Stated for any `χ'` equal to the induced character. -/
theorem pos_half_changeLevel {r q : ℕ} [NeZero r] [NeZero q] (hd : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (χ' : DirichletCharacter ℂ q)
    (h : DirichletCharacter.changeLevel hd ψ = χ') (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ' ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ' ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult ψ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  subst h
  let e : {ρ : ℂ // DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd ψ) ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} ≃
      {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} :=
    { toFun := fun x => ⟨x.1, (nh_changeLevel_eq_zero hd ψ x.2.2.1 x.2.2.2.1).mp x.2.1, x.2.2⟩
      invFun := fun y => ⟨y.1, (nh_changeLevel_eq_zero hd ψ y.2.2.1 y.2.2.2.1).mpr y.2.1, y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun y => ?_
  show (ZeroCount1623.mult (DirichletCharacter.changeLevel hd ψ) y.1 : ℝ) * _ =
    (ZeroCount1623.mult ψ y.1 : ℝ) * _
  rw [show ZeroCount1623.mult (DirichletCharacter.changeLevel hd ψ) y.1 =
    ZeroCount1623.mult ψ y.1 from nh_order_changeLevel hd ψ y.2.2.1 y.2.2.2.1]
  rfl

/-- LEAF: P0014 Lemma 4.5 page 41, displays 4.33 to 4.35, zeros below the axis, for a
primitive complex character. HARD. For `ψ` primitive with `ψ⁻¹ ≠ ψ`, the envelope sum over
the strip zeros of `L(·, ψ⁻¹)` above `T` is at most 3.226 times that of `L(·, ψ)`. Not a
printed display; the explicit book count gives it only for `q T` above about `e ^ 34`, see
notes/burst-20261127/HelfgottMajor-S1-23.md. -/
theorem inv_pos_half_le_primitive (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult ψ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult ψ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  exact NegHalfConjS1.inv_pos_half_le_of_complex r ψ hc δ T hT

/-- Assembly. The statement of `NegHalfConjS1.inv_pos_half_le_of_complex` character for
character, from the primitive leaf and the reduction `pos_half_changeLevel`. -/
theorem inv_pos_half_le_of_complex_S1 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ⁻¹ ≠ χ) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 : DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ :=
    DirichletCharacter.changeLevel_primitiveCharacter χ
  have h2 : DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ = χ⁻¹ := by
    rw [map_inv, h1]
  have hc' : χ.primitiveCharacter⁻¹ ≠ χ.primitiveCharacter := by
    intro h; apply hc; rw [← h2, h, h1]
  rw [pos_half_changeLevel χ.conductor_dvd_level _ χ⁻¹ h2 δ T,
    pos_half_changeLevel χ.conductor_dvd_level _ χ h1 δ T]
  exact inv_pos_half_le_primitive χ.conductor χ.primitiveCharacter
    (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc' δ T hT

end LeanLab.HelfgottMajor.NegHalfPrimS1

#print axioms LeanLab.HelfgottMajor.NegHalfPrimS1.pos_half_changeLevel
#print axioms LeanLab.HelfgottMajor.NegHalfPrimS1.inv_pos_half_le_of_complex_S1

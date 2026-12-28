import LeanLab.BHP1997.DecompF12895

open scoped BigOperators

open scoped Classical

/-- LEAF: conductor agreement on integers coprime to the modulus. -/
theorem leaf_conductor_apply_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (h : IsCoprime n (q : ℤ)) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  calc
    χ (n : ZMod q) = (DirichletCharacter.changeLevel χ.conductor_dvd_level
        χ.primitiveCharacter) (n : ZMod q) :=
      congrArg (fun ψ : DirichletCharacter ℂ q => ψ (n : ZMod q))
        χ.changeLevel_primitiveCharacter.symm
    _ = _ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
      χ.conductor_dvd_level h

/-- LEAF: vanishing of the character on integers not coprime to the modulus. -/
theorem leaf_conductor_apply_not_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (h : ¬ IsCoprime n (q : ℤ)) :
    χ (n : ZMod q) = 0 := by
  exact (χ.apply_eq_zero_iff n).mpr h

/-- LEAF: the primitive case, where the hypothesis at the full modulus and e = 1 is the bound. -/
theorem leaf_primitive_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
        ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ))
    (hprim : χ.IsPrimitive) :
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ D * Real.sqrt (q : ℝ) := by
  simpa only [Nat.cast_one, one_mul] using
    hprimitive q dvd_rfl χ hprim hne 1 le_rfl

/-- LEAF: the nonprimitive case bound on the coprime filtered primitive sum.
The factor one is false at modulus six. See `leaf_filtered_primitive_bound_false`. -/
theorem leaf_filtered_primitive_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
        ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ))
    (hnon : ¬ χ.IsPrimitive) :
    ‖∑' n : ℤ, f n *
      (if IsCoprime n (q : ℤ) then
        χ.primitiveCharacter (n : ZMod χ.conductor) else 0)‖ ≤ D * Real.sqrt (q : ℝ) := by
  sorry

/-- Assembly of the conductor bound. CONDITIONAL on the false nonprimitive factor-one leaf. -/
theorem leaf_bound_one_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D) (hprimitive : ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 → ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)) : ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ D * Real.sqrt (q : ℝ) := by
  by_cases hprim : χ.IsPrimitive
  · exact leaf_primitive_bound χ hne f hf hD hprimitive hprim
  · have hrew :
        (∑' n : ℤ, f n * χ (n : ZMod q)) =
          ∑' n : ℤ, f n *
            (if IsCoprime n (q : ℤ) then
              χ.primitiveCharacter (n : ZMod χ.conductor) else 0) := by
      apply tsum_congr
      intro n
      by_cases hc : IsCoprime n (q : ℤ)
      · rw [if_pos hc, leaf_conductor_apply_coprime χ n hc]
      · rw [if_neg hc, leaf_conductor_apply_not_coprime χ n hc]
    rw [hrew]
    exact leaf_filtered_primitive_bound χ hne f hf hD hprimitive hprim

/-- The nonprimitive factor-one bound is false. The primitive case and conductor agreement isolate the nonprimitive lab leaf
from the modulus-six counterexample. Auxiliary to BHP1997 page 12. -/
theorem leaf_filtered_primitive_bound_false :
    ¬ (type_of% @leaf_filtered_primitive_bound) := by
  classical
  intro hfiltered
  apply LeanLab.BHP1997.ConductorCounterexample925.leaf_bound_one_false
  intro q _ χ hne f hf D hD hprimitive
  by_cases hprim : χ.IsPrimitive
  · exact leaf_primitive_bound χ hne f hf hD hprimitive hprim
  · have hrewrite (n : ℤ) : χ (n : ZMod q) =
        if IsCoprime n (q : ℤ) then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
      by_cases hc : IsCoprime n (q : ℤ)
      · rw [ite_eq_left hc, leaf_conductor_apply_coprime χ n hc]
      · rw [ite_eq_right hc, leaf_conductor_apply_not_coprime χ n hc]
    simpa only [hrewrite] using hfiltered χ hne f hf hD hprimitive hprim

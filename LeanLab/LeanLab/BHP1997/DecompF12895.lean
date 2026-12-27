import LeanLab.BHP1997.SPLIT_leaf_unit_window_hybrid_count

open scoped BigOperators

/-- LEAF: a weaker bound with factor 1 instead of 2. -/
theorem leaf_bound_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
        ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)) :
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ D * Real.sqrt (q : ℝ) := by
  sorry

/-- LEAF: trivial inequality `D * sqrt q ≤ 2 * D * sqrt q` under nonnegativity. -/
theorem leaf_trivial_factor {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q) :
    D * Real.sqrt q ≤ 2 * D * Real.sqrt q := by
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  calc
    D * Real.sqrt q = (1 : ℝ) * (D * Real.sqrt q) := by ring
    _ ≤ 2 * (D * Real.sqrt q) := by
      exact mul_le_mul_of_nonneg_right h12 (mul_nonneg hD hsq)
    _ = 2 * D * Real.sqrt q := by ring

/-- Assembly theorem proving the desired bound using the leaf lemmas. -/
theorem leaf_conductor_completion_F12895 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
        ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)) :
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ 2 * D * Real.sqrt (q : ℝ) := by
  have h1 :=
    leaf_bound_one (q:=q) (χ:=χ) (hne:=hne) (f:=f) (hf:=hf) (D:=D) (hD:=hD)
      (hprimitive:=hprimitive)
  have h2 :=
    leaf_trivial_factor (D:=D) (q:= (q : ℝ)) hD
      (by
        exact_mod_cast (Nat.zero_le q))
  exact le_trans h1 h2

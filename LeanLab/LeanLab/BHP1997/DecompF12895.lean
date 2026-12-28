import LeanLab.BHP1997.SPLIT_leaf_unit_window_hybrid_count

open scoped BigOperators

/-- LEAF: a weaker bound with factor 1 instead of 2. -/
theorem leaf_bound_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
        ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)) :
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ D * Real.sqrt (q : ℝ) := by
  -- The proof is not available in the current context; we leave it as a sorry.
  sorry

/-- LEAF: trivial inequality `D * sqrt q ≤ 2 * D * sqrt q` under nonnegativity. -/
theorem leaf_trivial_factor {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q) :
    D * Real.sqrt q ≤ 2 * D * Real.sqrt q := by
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have h12 : (1 : ℝ) ≤ 2 := by exact one_le_two
  calc
    D * Real.sqrt q = (1 : ℝ) * (D * Real.sqrt q) := by
      simpa [one_mul]
    _ ≤ 2 * (D * Real.sqrt q) := by
      exact mul_le_mul_of_nonneg_right h12 (mul_nonneg hD hsq)
    _ = 2 * D * Real.sqrt q := by
      simpa [mul_comm, mul_left_comm, mul_assoc]

/-- The factor-two bound follows from the checked conductor completion. -/
theorem leaf_conductor_completion_F12895 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
        ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)) :
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ 2 * D * Real.sqrt (q : ℝ) := by
  exact LeanLab.BHP1997.UnitWindow918.leaf_conductor_completion χ hne f hf hD hprimitive


namespace LeanLab.BHP1997.ConductorCounterexample925

/-- The factor one auxiliary bound fails for a character induced from modulus three to six.
The coefficient at two subtracts one from the primitive sum. The induced character
vanishes at two. BHP1997 page 12 uses the hybrid count, with an implicit constant. -/
theorem leaf_bound_one_false :
    ¬ (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (_hne : χ ≠ 1)
      (f : ℤ → ℂ) (_hf : (Function.support f).Finite) {D : ℝ} (_hD : 0 ≤ D)
      (_hprimitive :
        ∀ (d : ℕ) [NeZero d], d ∣ q → ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ e : ℕ, 1 ≤ e → ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)),
      ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ D * Real.sqrt (q : ℝ)) := by
  classical
  intro h
  let f : ℤ → ℂ := fun n => if n = 1 then 5 / 2 else if n = 2 then 1 else 0
  have hf : (Function.support f).Finite := by
    refine (Set.toFinite ({1, 2} : Finset ℤ)).subset ?_
    intro n hn
    by_contra hnone
    have hn' : n ≠ 1 ∧ n ≠ 2 := by simpa using hnone
    exact (Function.mem_support.mp hn) (by simp [f, hn'.1, hn'.2])
  let ψ₀ : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  have hψ₀two : ψ₀ (2 : ZMod 3) = -1 := by
    have hq : quadraticChar (ZMod 3) 2 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
    simp [ψ₀, MulChar.ringHomComp_apply, hq]
  have hu3 : IsUnit (2 : ZMod 3) := by exact (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  have hψ₀ : ψ₀ ≠ 1 := by
    intro heq
    have := congrArg (fun ψ : DirichletCharacter ℂ 3 => ψ (2 : ZMod 3)) heq
    rw [hψ₀two, MulChar.one_apply hu3] at this
    norm_num at this
  have h36 : 3 ∣ 6 := by decide
  let χ := DirichletCharacter.changeLevel h36 ψ₀
  have hχ : χ ≠ 1 := fun heq => hψ₀ ((DirichletCharacter.changeLevel_eq_one_iff h36).1 heq)
  have hsum {d : ℕ} (ψ : DirichletCharacter ℂ d) (e : ℕ) (he : 1 ≤ e) :
      (∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)) =
        f (e : ℤ) + f (2 * (e : ℤ)) * ψ (2 : ZMod d) := by
    rw [tsum_eq_sum (s := ({1, 2} : Finset ℤ))]
    · simp [Finset.sum_insert, show (1 : ℤ) ≠ 2 by decide, mul_comm (e : ℤ) 2]
    · intro n hn
      have hn' : n ≠ 1 ∧ n ≠ 2 := by simpa using hn
      have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
      rcases le_or_gt n 0 with hn0 | hn0
      · have hc : (e : ℤ) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn0
        simp [f, show (e : ℤ) * n ≠ 1 by omega, show (e : ℤ) * n ≠ 2 by omega]
      · have hn3 : 3 ≤ n := by omega
        have hc : 3 ≤ (e : ℤ) * n := by nlinarith [mul_nonneg (show 0 ≤ (e : ℤ) - 1 by omega) (show 0 ≤ n by omega)]
        simp [f, show (e : ℤ) * n ≠ 1 by omega, show (e : ℤ) * n ≠ 2 by omega]
  have hprimeThree (ψ : DirichletCharacter ℂ 3) (hne : ψ ≠ 1) : ψ (2 : ZMod 3) = -1 := by
    have hs : ψ (2 : ZMod 3) ^ 2 = 1 := by rw [← map_pow, show (2 : ZMod 3) ^ 2 = 1 by decide, map_one]
    rcases sq_eq_one_iff.mp hs with hs₁ | hs₂
    · exfalso
      apply hne
      apply MulChar.ext'
      intro z
      fin_cases z
      · exact (DirichletCharacter.map_zero' ψ (by decide)).trans
          (DirichletCharacter.map_zero' 1 (by decide)).symm
      · change ψ (1 : ZMod 3) = (1 : DirichletCharacter ℂ 3) 1
        exact (map_one ψ).trans (map_one (1 : DirichletCharacter ℂ 3)).symm
      · exact hs₁.trans (MulChar.one_apply hu3).symm
    · exact hs₂
  have hprimitive : ∀ (d : ℕ) [NeZero d], d ∣ 6 →
      ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 → ∀ e : ℕ, 1 ≤ e →
        ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ 1 * Real.sqrt (d : ℝ) := by
    intro d _ hd ψ hp hne e he
    have hdle : d ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hdcase : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
      have hcases : ∀ n ∈ Finset.Icc 1 6, n ∣ 6 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
        decide
      exact hcases d (Finset.mem_Icc.mpr ⟨NeZero.pos d, hdle⟩) hd
    rcases hdcase with rfl | rfl | rfl | rfl
    · exact (hne (DirichletCharacter.level_one ψ)).elim
    · exfalso
      apply hne
      apply MulChar.ext'
      intro z
      fin_cases z
      · exact (DirichletCharacter.map_zero' ψ (by decide)).trans
          (DirichletCharacter.map_zero' 1 (by decide)).symm
      · change ψ (1 : ZMod 2) = (1 : DirichletCharacter ℂ 2) 1
        exact (map_one ψ).trans (map_one (1 : DirichletCharacter ℂ 2)).symm
    · rw [hsum ψ e he, hprimeThree ψ hne]
      have hs : 3 / 2 ≤ Real.sqrt 3 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
        nlinarith [Real.sqrt_nonneg 3]
      by_cases he1 : e = 1
      · subst e
        norm_num [f, Complex.norm_of_nonneg, show (0 : ℝ) ≤ 3 / 2 by norm_num]
        linarith
      · by_cases he2 : e = 2
        · subst e
          norm_num [f]
        · have he3 : (3 : ℤ) ≤ e := by exact_mod_cast (show 3 ≤ e by omega)
          have hne1 : (e : ℤ) ≠ 1 := by omega
          have hne2 : (e : ℤ) ≠ 2 := by omega
          have hne21 : 2 * (e : ℤ) ≠ 1 := by omega
          have hne22 : 2 * (e : ℤ) ≠ 2 := by omega
          simp [f, hne1, hne2, hne21, hne22]
    · have hinj : Function.Injective (ZMod.unitsMap h36) := by
        have hcard : Fintype.card (ZMod 6)ˣ = Fintype.card (ZMod 3)ˣ := by
          rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
          decide
        exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).2
          (ZMod.unitsMap_surjective h36)
      have hfac : ψ.FactorsThrough 3 := (DirichletCharacter.factorsThrough_iff_ker_unitsMap h36).2 (by
        intro u hu
        rw [MonoidHom.mem_ker] at hu ⊢
        have heq : u = 1 := hinj (hu.trans (map_one _).symm)
        rw [heq, map_one])
      have hc : ψ.conductor ∣ 3 := ψ.conductor_dvd_of_mem_conductorSet hfac
      change ψ.conductor = 6 at hp
      rw [hp] at hc
      omega
  have hbound := h 6 χ hχ f hf (D := 1) (by norm_num) hprimitive
  have hzero : χ (2 : ZMod 6) = 0 := MulChar.map_nonunit χ (fun hu =>
    (by decide : ¬ Nat.Coprime 2 6) ((ZMod.isUnit_iff_coprime 2 6).1 hu))
  have hsum1 : (∑' n : ℤ, f n * χ (n : ZMod 6)) = f 1 + f 2 * χ (2 : ZMod 6) := by
    simpa only [Nat.cast_one, one_mul, mul_one] using hsum χ 1 (by decide)
  rw [hsum1, hzero] at hbound
  have hbad : (5 / 2 : ℝ) ≤ Real.sqrt 6 := by
    convert hbound using 1 <;> norm_num [f, Complex.norm_of_nonneg]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]

end LeanLab.BHP1997.ConductorCounterexample925

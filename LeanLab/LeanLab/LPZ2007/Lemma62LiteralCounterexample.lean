import LeanLab.LPZ2007.Elementary
import LeanLab.ChenExplicit.Reductions

/-!
The modulus-one case of the literal statement of Lemma 6.2 in P0045.
The example uses the singular series formula in display 2 and the sum in display 13.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

/-- The LPZ coefficient is twice the positive product over odd primes. -/
private theorem lemma62_twoC0_pos : 0 < twoC0 := by
  let s : Set Nat.Primes := {p | 2 < (p : ℕ)}
  let e : s ≃ {p : ℕ // p.Prime ∧ 2 < p} :=
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hs : Function.mulSupport gC0 ⊆ s := by
    intro p hp
    change 2 < (p : ℕ)
    have hp2 := p.2.two_le
    by_contra h
    have hpEq : (p : ℕ) = 2 := by omega
    exact hp (by simp [gC0, hpEq])
  have hprod : (∏' p : s, gC0 p) = LeanLab.ChenExplicit.twinC := by
    calc
      _ = ∏' p : s, (1 - 1 / (((e p).1 : ℝ) - 1) ^ 2) := by
        apply tprod_congr
        intro p
        have hp2 : (2 : ℕ) < (p.1 : ℕ) := p.2
        have hne : (p.1 : ℕ) ≠ 2 := by omega
        simp only [gC0, hne, ite_false]
        rfl
      _ = _ := e.tprod_eq (fun p => (1 : ℝ) - 1 / ((p.1 : ℝ) - 1) ^ 2)
  rw [twoC0_eq, ← tprod_subtype_eq_of_mulSupport_subset hs, hprod]
  exact mul_pos zero_lt_two LeanLab.ChenExplicit.twinC_pos

/-- The literal Lemma 6.2 bound at modulus one fails at arbitrarily large scales. -/
theorem lemma62_literal_modulus_one_counterexamples :
    ∀ X0 : ℝ, ∃ X : ℝ, ∃ m : ℕ, X0 ≤ X ∧ X / 2 ≤ m ∧ (m : ℝ) ≤ X ∧
      (twoC0 / 4) * Lg X < Amr X m 1 := by
  intro X0
  obtain ⟨k, hk⟩ := exists_nat_gt (max X0 1)
  have hk1 : (1 : ℝ) ≤ k := (le_max_right X0 1).trans hk.le
  have hk0 : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k by linarith)
  let N : ℕ := 4 * k ^ 2
  let J : ℕ := N - 2 * k
  let m : ℕ := 2 ^ N
  let X : ℝ := m
  have hkN : k ≤ N := by dsimp only [N]; nlinarith
  have hN : 0 < N := hk0.trans_le hkN
  have hJlt : J < N := by dsimp only [J]; omega
  have hNk : 2 * k ≤ N := by dsimp only [N]; nlinarith
  have hL : Lg X = (N : ℝ) := by
    simp [Lg, X, m, Nat.cast_pow, Real.logb_pow]
  have hSqrt : √(N : ℝ) = 2 * (k : ℝ) := by
    have hNsq : (N : ℝ) = (2 * (k : ℝ)) ^ 2 := by
      simp only [N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring
    rw [hNsq, Real.sqrt_sq (by positivity)]
  have hLp : Lp X = (J : ℝ) := by
    rw [Lp, hL, hSqrt, show (J : ℝ) = (N : ℝ) - 2 * (k : ℝ) by
      simp only [J, Nat.cast_sub hNk, Nat.cast_mul, Nat.cast_ofNat]]
  have hf : (Icc 1 ⌊Lp X⌋₊).filter (fun ν => 2 ^ ν < m ∧ 1 ∣ m - 2 ^ ν) = Icc 1 J := by
    rw [hLp, Nat.floor_natCast]
    refine filter_eq_self.mpr fun ν hν => ⟨?_, one_dvd _⟩
    exact Nat.pow_lt_pow_right (by decide) ((mem_Icc.mp hν).2.trans_lt hJlt)
  have hc := lemma62_twoC0_pos
  have hAmr : (J : ℝ) * twoC0 ≤ Amr X m 1 := by
    unfold Amr
    rw [hf]
    calc
      _ = ∑ _ν ∈ Icc 1 J, twoC0 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro ν hν
        have hν0 : 0 < ν := (mem_Icc.mp hν).1
        have hνlt : ν < N := (mem_Icc.mp hν).2.trans_lt hJlt
        have hpow : (2 : ℕ) ^ ν < m := Nat.pow_lt_pow_right (by decide) hνlt
        have hEven : Even (m - 2 ^ ν) := even_iff_two_dvd.mpr <|
          Nat.dvd_sub (dvd_pow_self 2 hN.ne') (dvd_pow_self 2 hν0.ne')
        rw [eq2_proof _ hEven (Nat.sub_ne_zero_of_lt hpow)]
        apply le_mul_of_one_le_right hc.le
        apply one_le_prod₀
        intro p hp
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
        exact (one_le_div (by linarith)).mpr (by linarith)
  have hJ : (N : ℝ) / 2 ≤ (J : ℝ) := by
    simp only [J, Nat.cast_sub hNk, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, N]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show (0 : ℝ) ≤ k by positivity)]
  have hX0 : X0 ≤ X := by
    refine ((le_max_left X0 1).trans hk.le).trans ?_
    change (k : ℝ) ≤ (m : ℝ)
    exact_mod_cast (show k ≤ m from hkN.trans (Nat.lt_two_pow_self (n := N)).le)
  refine ⟨X, m, hX0, ?_, le_rfl, ?_⟩
  · change (m : ℝ) / 2 ≤ m
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [hL]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right hJ hc.le, mul_pos hNr hc]

/-- The unrestricted literal formulation of Lemma 6.2 is false. -/
theorem not_lemma62_literal : ¬ Lemma62Literal := by
  intro h
  obtain ⟨X, m, _, hlo, hhi, hbad⟩ := lemma62_literal_modulus_one_counterexamples 0
  exact hbad.not_ge (h X m hlo hhi 1 (by decide) (twoC0 / 4) (by linarith [lemma62_twoC0_pos]))

end LeanLab.LPZ2007

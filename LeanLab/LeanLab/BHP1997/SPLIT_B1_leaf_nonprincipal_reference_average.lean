/- Job B1 unit 16: proof of leaf_nonprincipal_reference_average. AI wrote the Lean code. -/
/-
The target statement is FALSE as stated, so this file proves its negation and gives no
wiring. The leaf asks for cancellation of the reference average at every non-principal
character for every family `c0`, with no size hypothesis on `c0`. Counterexample:
`c0 x k = x` at `k = ⌊x⌋` and zero elsewhere, read at a large prime `x = p`, modulus 4
and the non-principal character modulo 4. The prime `p` passes the sifted weight, the
reference sum is the single term `p χ(p)` of norm `p`, and the reference width is at most
`p`, so the average has norm at least 1, which no `C * (log p)^(-2)` bounds for large `p`.
The same refutation is already recorded as `leaf_nonprincipal_reference_average_false` in
LeanLab.BHP1997.Refute_leaf_auxiliary_family_supply; this file restates the statement
explicitly and imports only the target's own imports. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_lower_mean_value_supply

namespace LeanLab.BHP1997.Decomp312a
open Classical Complex DecompC165b Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- FALSE as stated: the negation of `leaf_nonprincipal_reference_average`, with the
statement written out exactly as in the target. -/
theorem leaf_nonprincipal_reference_average_b1_false :
    ¬ (∀ (c0 : ℝ → ℕ → ℝ),
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖referenceAverage (section4SiftedFamily c0) x χ‖ ≤ C * Real.log x ^ (-A)) := by
  intro H
  obtain ⟨C, X, h⟩ := H (fun x k => if k = ⌊x⌋₊ then x else 0) 2 (by norm_num)
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes ⌈max (max X 8) (Real.exp (|C| + 2))⌉₊
  have hxge : max (max X 8) (Real.exp (|C| + 2)) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hpge)
  have hX : X ≤ (p : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hxge
  have h8 : (8 : ℝ) ≤ (p : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hxge
  have hexp : Real.exp (|C| + 2) ≤ (p : ℝ) := (le_max_right _ _).trans hxge
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog : |C| + 2 ≤ Real.log (p : ℝ) := (Real.le_log_iff_exp_le hp0).mpr hexp
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hlog1 : 1 ≤ Real.log (p : ℝ) := by linarith
  have hl0 : 0 < Real.log (p : ℝ) := by linarith
  have hq : ((4 : ℕ) : ℝ) ≤ Real.log (p : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    push_cast
    nlinarith
  -- the non-principal character modulo 4
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    intro hχ1
    have h3 : χ (3 : ZMod 4) = -1 := by
      show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (3 : ZMod 4) = -1
      rw [MulChar.ringHomComp_apply]
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      rw [this]
      simp
    have hu : IsUnit (3 : ZMod 4) := IsUnit.of_mul_eq_one (3 : ZMod 4) (by decide)
    rw [hχ1, MulChar.one_apply hu] at h3
    norm_num at h3
  have hp8 : 8 ≤ p := by exact_mod_cast h8
  have hcop : Nat.Coprime p 4 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hχp : ‖χ ((p : ℕ) : ZMod 4)‖ = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hcop]
    exact χ.unit_norm_eq_one _
  have a := h (p : ℝ) hX 4 (by norm_num) hq χ hχ
  -- the sifted weight keeps the prime p
  have hsw : siftedWeight p ⌈Real.exp (Real.log (p : ℝ) ^ (9 / 10 : ℝ))⌉₊ = 1 := by
    unfold siftedWeight
    rw [if_pos]
    right
    rw [hp.minFac_eq, Nat.ceil_le]
    have h1 : Real.log (p : ℝ) ^ (9 / 10 : ℝ) ≤ Real.log (p : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    calc Real.exp (Real.log (p : ℝ) ^ (9 / 10 : ℝ)) ≤ Real.exp (Real.log (p : ℝ)) :=
          Real.exp_le_exp.mpr h1
      _ = (p : ℝ) := Real.exp_log hp0
  have hw0 : 0 < referenceWidth (p : ℝ) := referenceWidth_pos hp0
  have hwle : referenceWidth (p : ℝ) ≤ (p : ℝ) := referenceWidth_le_x (by linarith)
  have hmem : p ∈ Finset.Ioc ⌊(p : ℝ) - referenceWidth (p : ℝ)⌋₊ ⌊(p : ℝ)⌋₊ := by
    rw [Nat.floor_natCast, Finset.mem_Ioc]
    refine ⟨?_, le_rfl⟩
    rw [Nat.floor_lt' hp.ne_zero]
    linarith
  have hsum : (∑ k ∈ Finset.Ioc ⌊(p : ℝ) - referenceWidth (p : ℝ)⌋₊ ⌊(p : ℝ)⌋₊,
      ((section4SiftedFamily (fun x k => if k = ⌊x⌋₊ then x else 0) (p : ℝ) k : ℝ) : ℂ) *
        χ (k : ZMod 4)) = ((p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod 4) := by
    rw [Finset.sum_eq_single_of_mem p hmem]
    · simp only [section4SiftedFamily, Nat.floor_natCast, ite_true, hsw, mul_one]
    · intro k _ hk
      simp only [section4SiftedFamily, Nat.floor_natCast, if_neg hk, zero_mul,
        Complex.ofReal_zero]
  unfold referenceAverage at a
  rw [hsum, norm_div, norm_mul, hχp, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp0, abs_of_pos hw0] at a
  have hone : (1 : ℝ) ≤ (p : ℝ) / referenceWidth (p : ℝ) := (one_le_div hw0).mpr hwle
  have e : Real.log (p : ℝ) ^ (-(2 : ℝ)) = (Real.log (p : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hl0.le]
    norm_num
  rw [e] at a
  have hsq : 0 < Real.log (p : ℝ) ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ |C| * (Real.log (p : ℝ) ^ 2)⁻¹ :=
    (hone.trans a).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hsq.le))
  rw [le_mul_inv_iff₀ hsq] at h1
  nlinarith

end LeanLab.BHP1997.Decomp312a

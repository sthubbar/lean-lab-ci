/-
Refutation of two leaf statements of `SPLIT_leaf_auxiliary_family_supply.lean`,
P0069 Baker Harman Pintz 1997 pages 24 to 27, the reference average of display 4.2.
CLOUD S2 burst-20261129, unit S2-10.

`Decomp312a.leaf_nonprincipal_reference_average` quantifies over every coefficient family
`c0` with no hypothesis at all, and asks that the window average of the sifted family
against every non-principal character of modulus at most a power of `log x` be
`O((log x)^(-A))`. It fails: take the spike family, `x ^ 2` at `k = ⌊x⌋₊` and zero
elsewhere, `x = p` a large prime, `A = 1` and the non-principal character mod 4. The prime
`p` survives the sifted weight, the character has modulus one at `p`, the window width is
at most `p`, so the average has norm at least `p`.

`Decomp312a.leaf_principal_reference_average` quantifies over every `u0` and `c0`
independently. It fails at `c0 = 0`, `u0 = 1`, `A = 2`, `q = 1`.

The statements on main are not changed and not used here; this file imports only the two
files that hold the definitions, `Decomp312c` and `Sifted312`, and states the negations
with the same definitions. Both negations are PROVED.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312c
import LeanLab.BHP1997.Sifted312

namespace LeanLab.BHP1997.S2ReferenceFalse
open Classical Complex
open LeanLab.BHP1997.DecompC165b LeanLab.BHP1997.Decomp312c

/-- The non-principal character mod 4 with complex values. -/
private noncomputable def chi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 : chi4 (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := by rw [h]
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at h3
  have h4 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  simp [chi4, MulChar.ringHomComp_apply, h4] at h3
  norm_num at h3

/-- The spike family: the value `x ^ 2` at the single index `⌊x⌋₊` and zero elsewhere. -/
private noncomputable def spike (x : ℝ) (k : ℕ) : ℝ := if k = ⌊x⌋₊ then x ^ 2 else 0

/-- At a prime `p ≥ 81` the reference average of the sifted spike family against any
character mod 4 has norm at least `p`. -/
private theorem spike_average_large (p : ℕ) (hp : p.Prime) (h81 : 81 ≤ p)
    (χ : DirichletCharacter ℂ 4) :
    (p : ℝ) ≤ ‖referenceAverage (section4SiftedFamily spike) (p : ℝ) χ‖ := by
  have hpR : (81 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h81
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog1 : 1 ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp0]
    have := Real.exp_one_lt_d9
    linarith
  have hw0 : 0 < referenceWidth (p : ℝ) := referenceWidth_pos hp0
  have hw1 : referenceWidth (p : ℝ) ≤ p := referenceWidth_le_x (by linarith)
  have hfloor : ⌊(p : ℝ)⌋₊ = p := Nat.floor_natCast p
  have hmem : p ∈ Finset.Ioc ⌊(p : ℝ) - referenceWidth (p : ℝ)⌋₊ ⌊(p : ℝ)⌋₊ := by
    rw [hfloor, Finset.mem_Ioc]
    refine ⟨?_, le_refl p⟩
    rw [Nat.floor_lt' hp.ne_zero]
    linarith
  have hz : ⌈Real.exp (Real.log (p : ℝ) ^ (9 / 10 : ℝ))⌉₊ ≤ p := by
    rw [Nat.ceil_le]
    have h1 : Real.log (p : ℝ) ^ (9 / 10 : ℝ) ≤ Real.log (p : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    calc Real.exp (Real.log (p : ℝ) ^ (9 / 10 : ℝ)) ≤ Real.exp (Real.log (p : ℝ)) :=
          Real.exp_le_exp.mpr h1
      _ = p := Real.exp_log hp0
  have hsw : siftedWeight p ⌈Real.exp (Real.log (p : ℝ) ^ (9 / 10 : ℝ))⌉₊ = 1 := by
    have hm : ⌈Real.exp (Real.log (p : ℝ) ^ (9 / 10 : ℝ))⌉₊ ≤ p.minFac := by
      rw [hp.minFac_eq]
      exact hz
    simp [siftedWeight, hm]
  have hcop : Nat.Coprime p 4 := by
    have h2 : Nat.Coprime p 2 := by
      rw [Nat.coprime_primes hp Nat.prime_two]
      omega
    exact Nat.Coprime.pow_right 2 h2
  have hχ : ‖χ ((p : ℕ) : ZMod 4)‖ = 1 := by
    have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfCoprime p hcop)
    rwa [ZMod.coe_unitOfCoprime] at this
  have hsum : (∑ k ∈ Finset.Ioc ⌊(p : ℝ) - referenceWidth (p : ℝ)⌋₊ ⌊(p : ℝ)⌋₊,
      (section4SiftedFamily spike (p : ℝ) k : ℂ) * χ (k : ZMod 4)) =
      (((p : ℝ) ^ 2 : ℝ) : ℂ) * χ ((p : ℕ) : ZMod 4) := by
    rw [Finset.sum_eq_single p]
    · simp [section4SiftedFamily, spike, hfloor, hsw]
    · intro k _ hk
      simp [section4SiftedFamily, spike, hfloor, hk]
    · intro h
      exact absurd hmem h
  unfold referenceAverage
  rw [hsum, norm_div, norm_mul, hχ, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hw0.le, le_div_iff₀ hw0]
  nlinarith

/-- FALSE as stated: `leaf_nonprincipal_reference_average` of
`SPLIT_leaf_auxiliary_family_supply` cannot hold for every coefficient family `c0`.
The statement there has no hypothesis on `c0` at all, so the spike family, equal to `x ^ 2`
at `k = ⌊x⌋₊` and zero elsewhere, is admissible. At a large prime `x = p` the sifted
weight of `p` is one, the non-principal character mod 4 has modulus one at `p`, and the
reference average has norm at least `p`, which is not `O((log p)^(-1))`. -/
theorem leaf_nonprincipal_reference_average_false :
    ¬ ∀ c0 : ℝ → ℕ → ℝ,
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖referenceAverage (section4SiftedFamily c0) x χ‖ ≤ C * Real.log x ^ (-A) := by
  intro h
  obtain ⟨C, X, hCX⟩ := h spike 1 one_pos
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (⌈max X |C|⌉₊ + 81)
  have h81 : 81 ≤ p := by omega
  have hpR : (81 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h81
  have hp0 : (0 : ℝ) < p := by linarith
  have hbig : max X |C| + 81 ≤ (p : ℝ) := by
    have h1 : max X |C| ≤ (⌈max X |C|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max X |C|⌉₊ + 81 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpN
    push_cast at h2
    linarith
  have hXp : X ≤ (p : ℝ) := by linarith [le_max_left X |C|]
  have hCp : |C| < (p : ℝ) := by linarith [le_max_right X |C|]
  have hlog4 : 4 ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp0]
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 4 ≤ 3 ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
    rw [h1]
    linarith
  have hq : ((4 : ℕ) : ℝ) ≤ Real.log (p : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact_mod_cast hlog4
  have hup := hCX (p : ℝ) hXp 4 (by norm_num) hq chi4 chi4_ne_one
  have hlow := spike_average_large p hp h81 chi4
  have hinv : Real.log (p : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hinv0 : 0 ≤ Real.log (p : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  have hC : C * Real.log (p : ℝ) ^ (-(1 : ℝ)) ≤ |C| := by
    calc C * Real.log (p : ℝ) ^ (-(1 : ℝ)) ≤ |C| * Real.log (p : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hinv0
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hinv (abs_nonneg C)
      _ = |C| := mul_one _
  linarith

/-- FALSE as stated, the sibling leaf: `leaf_principal_reference_average` of
`SPLIT_leaf_auxiliary_family_supply` cannot hold for every `u0` and `c0`. Its statement
has no hypothesis linking `c0` to `u0`. With `c0 = 0` and `u0 = 1` the reference average
vanishes, so the claim at `A = 2`, `q = 1` reads `1 / log x ≤ C * (log x)^(-2)`, that is
`log x ≤ C`, for all large `x`. -/
theorem leaf_principal_reference_average_false :
    ¬ ∀ (u0 : ℝ) (c0 : ℝ → ℕ → ℝ),
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (section4SiftedFamily c0) x χ - (u0 : ℂ) / (Real.log x : ℂ)‖ ≤
            C * Real.log x ^ (-A) := by
  intro h
  obtain ⟨C, X, hCX⟩ := h 1 (fun _ _ => 0) 2 two_pos
  set x : ℝ := Real.exp (max (max X |C|) 0 + 1) with hx
  have hlog : Real.log x = max (max X |C|) 0 + 1 := by rw [hx, Real.log_exp]
  have hlog1 : 1 ≤ Real.log x := by rw [hlog]; linarith [le_max_right (max X |C|) 0]
  have hlogC : |C| < Real.log x := by
    rw [hlog]
    linarith [le_max_left (max X |C|) 0, le_max_right X |C|]
  have hXx : X ≤ x := by
    have h1 : Real.log x ≤ x := by
      rw [hx, Real.log_exp]
      linarith [Real.add_one_le_exp (max (max X |C|) 0 + 1)]
    have h2 : X ≤ Real.log x := by
      rw [hlog]
      linarith [le_max_left (max X |C|) 0, le_max_left X |C|]
    linarith
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    have := Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2)
    simpa using this
  have hup := hCX x hXx 1 le_rfl hq (1 : DirichletCharacter ℂ 1) rfl
  have hzero : referenceAverage (section4SiftedFamily (fun _ _ => (0 : ℝ))) x
      (1 : DirichletCharacter ℂ 1) = 0 := by
    simp [referenceAverage, section4SiftedFamily]
  have hl0 : 0 < Real.log x := by linarith
  rw [hzero, zero_sub, norm_neg, Complex.ofReal_one, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hl0.le, Real.rpow_neg hl0.le, Real.rpow_two] at hup
  have h1 : Real.log x ≤ C := by
    have h2 : 1 / Real.log x * Real.log x ^ 2 ≤ C * (Real.log x ^ 2)⁻¹ * Real.log x ^ 2 :=
      mul_le_mul_of_nonneg_right hup (by positivity)
    have h3 : 1 / Real.log x * Real.log x ^ 2 = Real.log x := by field_simp
    have h4 : C * (Real.log x ^ 2)⁻¹ * Real.log x ^ 2 = C := by field_simp
    linarith
  linarith [le_abs_self C]

end LeanLab.BHP1997.S2ReferenceFalse

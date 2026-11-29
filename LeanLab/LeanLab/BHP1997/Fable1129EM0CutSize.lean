/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-cutsize, layer 4, stacked on em0-cut layer 3.
PROOF of `Fable1129EM0Cut.leaf_cut_size`, the size arithmetic of the sharp cut under display 5.1
of page 43 of P0069 Baker Harman Pintz 1997. The cut is a lab addition; the paper has no cut.

With `Y = x^(11/20+ε)`, `Q = sieveQ ε x`, `T2 = Y / (q Q)`, `V = x^(1/200)`:
* `B = 6 Cτ^4 V` bounds `rawLower` on J by `Decomp514a.abs_rawLower_le`, `|b0(m)| ≤ 3 τ(m)^4`,
  and the divisor bound `τ(m) ≤ Cτ m^(1/800)` of `HeathBrown1985.card_divisors_le_rpow`.
* `(log x)^(A') ≤ (100 A')^(A') V^2` by `Real.log_le_rpow_div`.
* `Q^3 V^4 ≤ Y` from `Q ≤ x^(1/16)`, and `V^2 ≤ 4 Q` from `Q ≥ 1` and the floor in the
  definition of Q.
* `size_arith`: the pure real inequality, each of the three terms over the target is at most
  a constant.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Cut
import LeanLab.HeathBrown1985.DivisorEps

namespace LeanLab.BHP1997.Fable1129EM0CutSize
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Cut
open scoped BigOperators

/-- The pure size arithmetic behind the cut under display 5.1 of page 43, P0069 Baker Harman
Pintz 1997, in abstract real variables: `φ ≤ q ≤ Q`, `B = K V`, `Q^3 V^4 ≤ Y`, `V^2 ≤ 4 Q` and
`1 / (K2 V^2) ≤ Linv` give the cost bound with the constant `(50 π + 512 π^3) K^2 K2`. -/
theorem size_arith {φ q Q Y B K V K2 Linv : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ ≤ q) (hq : 1 ≤ q)
    (hqQ : q ≤ Q) (hY : 0 < Y) (hV : 0 < V) (hB : B = K * V)
    (h1 : Q ^ 3 * V ^ 4 ≤ Y) (h2 : V ^ 2 ≤ 4 * Q) (hK2 : 0 < K2)
    (hL : 1 / (K2 * V ^ 2) ≤ Linv) :
    φ * (Real.pi * B ^ 2 * (48 * Y / (Y / (q * Q)) ^ 3 + 2 / (Y * (Y / (q * Q))))) +
        16 * Real.pi ^ 3 * B ^ 2 * (q / Y + Y / Y ^ 2) ≤
      ((50 * Real.pi + 512 * Real.pi ^ 3) * K ^ 2 * K2) * (Y / (Y / (q * Q)) ^ 2) * Linv := by
  have hπ := Real.pi_pos
  have hQ : 1 ≤ Q := hq.trans hqQ
  have hq0 : 0 < q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hV4 : 0 < V ^ 4 := by positivity
  set G : ℝ := Real.pi * K ^ 2 * (q ^ 2 * Q ^ 2 / (Y * V ^ 2)) with hG
  have hG0 : 0 ≤ G := by positivity
  -- the three ratios
  have hQ3 : q ^ 2 * Q ≤ Q ^ 3 := by nlinarith [mul_le_mul hqQ hqQ hq0.le hQ0.le]
  have hV4Y : V ^ 4 ≤ Y := by
    have : 1 * V ^ 4 ≤ Q ^ 3 * V ^ 4 :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hQ) hV4.le
    linarith
  have r1 : φ * q * Q * V ^ 4 / Y ≤ 1 := by
    rw [div_le_one hY]
    calc φ * q * Q * V ^ 4 ≤ q * q * Q * V ^ 4 := by gcongr
      _ = q ^ 2 * Q * V ^ 4 := by ring
      _ ≤ Q ^ 3 * V ^ 4 := mul_le_mul_of_nonneg_right hQ3 hV4.le
      _ ≤ Y := h1
  have r2 : φ * V ^ 4 / (q * Q * Y) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc φ * V ^ 4 ≤ q * Y := mul_le_mul hφ hV4Y hV4.le hq0.le
      _ = q * 1 * Y := by ring
      _ ≤ q * Q * Y := by gcongr
  have r3 : V ^ 4 * (q + 1) / (q ^ 2 * Q ^ 2) ≤ 32 := by
    rw [div_le_iff₀ (by positivity)]
    have hV44 : V ^ 4 ≤ 16 * Q ^ 2 := by
      have := mul_le_mul h2 h2 (by positivity) (by positivity)
      nlinarith
    have hqq : q + 1 ≤ 2 * q ^ 2 := by nlinarith
    calc V ^ 4 * (q + 1) ≤ (16 * Q ^ 2) * (2 * q ^ 2) :=
          mul_le_mul hV44 hqq (by linarith) (by positivity)
      _ = 32 * (q ^ 2 * Q ^ 2) := by ring
  have e1 : φ * (Real.pi * B ^ 2 * (48 * Y / (Y / (q * Q)) ^ 3 + 2 / (Y * (Y / (q * Q))))) =
      48 * G * (φ * q * Q * V ^ 4 / Y) + 2 * G * (φ * V ^ 4 / (q * Q * Y)) := by
    rw [hG, hB]
    field_simp
  have e2 : 16 * Real.pi ^ 3 * B ^ 2 * (q / Y + Y / Y ^ 2) =
      16 * Real.pi ^ 2 * G * (V ^ 4 * (q + 1) / (q ^ 2 * Q ^ 2)) := by
    rw [hG, hB]
    field_simp
  have e3 : ((50 * Real.pi + 512 * Real.pi ^ 3) * K ^ 2 * K2) * (Y / (Y / (q * Q)) ^ 2) *
      (1 / (K2 * V ^ 2)) = (50 + 512 * Real.pi ^ 2) * G := by
    rw [hG]
    field_simp
  have hR : ((50 * Real.pi + 512 * Real.pi ^ 3) * K ^ 2 * K2) * (Y / (Y / (q * Q)) ^ 2) *
      (1 / (K2 * V ^ 2)) ≤
      ((50 * Real.pi + 512 * Real.pi ^ 3) * K ^ 2 * K2) * (Y / (Y / (q * Q)) ^ 2) * Linv :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  rw [e3] at hR
  rw [e1, e2]
  have t1 := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ 48 * G)
  have t2 := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ 2 * G)
  have t3 := mul_le_mul_of_nonneg_left r3 (by positivity : 0 ≤ 16 * Real.pi ^ 2 * G)
  nlinarith

/-- `Fable1129EM0Cut.leaf_cut_size` PROVED: the size arithmetic of the cut under display 5.1 of
page 43, P0069 Baker Harman Pintz 1997, with `B = 6 Cτ^4 x^(1/200)` from
`|b0(m)| ≤ 3 τ(m)^4` and the divisor bound. -/
theorem leaf_cut_size_closed {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∃ B : ℝ, 0 ≤ B ∧ (∀ m ∈ rightInterval ε x, |rawLower ε x m| ≤ B) ∧
        (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
            (Real.pi * B ^ 2 * (48 * x ^ (11 / 20 + ε) /
                (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 3 +
              2 / (x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε) / (q * sieveQ ε x))))) +
          16 * Real.pi ^ 3 * B ^ 2 *
            (q / x ^ (11 / 20 + ε) + x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε)) ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨Cτ, hCτ, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow 800 (by norm_num)
  set K : ℝ := 6 * Cτ ^ 4 with hK
  set K2 : ℝ := (100 * A') ^ A' with hK2
  have hK0 : 0 < K := by positivity
  have hK20 : 0 < K2 := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max 3 ((50 * Real.pi + 512 * Real.pi ^ 3) * K ^ 2 * K2), fun x hx q hq1 hq2 => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set V : ℝ := x ^ (1 / 200 : ℝ) with hVdef
  have hV1 : 1 ≤ V := Real.one_le_rpow hx1 (by norm_num)
  have hV0 : 0 < V := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hY0 : 0 < Y := by linarith
  have hYx : Y ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show 11 / 20 + ε ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hV2 : V ^ 2 = x ^ (1 / 100 : ℝ) := by
    rw [hVdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hV4 : V ^ 4 = x ^ (1 / 50 : ℝ) := by
    rw [hVdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqQ : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq2
  have hQ1 : 1 ≤ sieveQ ε x := hq1.trans hq2
  -- upper bound for Q
  have hQle : (sieveQ ε x : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
    have hZ0 : 0 ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _) _
    have hfl : (sieveQ ε x : ℝ) ≤
        ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    have hZx : ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) ≤
        x ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      nlinarith
    linarith
  have h1 : (sieveQ ε x : ℝ) ^ 3 * V ^ 4 ≤ Y := by
    have hQ3 : (sieveQ ε x : ℝ) ^ 3 ≤ x ^ (3 / 16 : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hQle 3
      rwa [← Real.rpow_natCast (x ^ (1 / 16 : ℝ)), ← Real.rpow_mul hx0.le,
        show (1 / 16 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 16 by norm_num] at this
    rw [hV4]
    calc (sieveQ ε x : ℝ) ^ 3 * x ^ (1 / 50 : ℝ) ≤ x ^ (3 / 16 : ℝ) * x ^ (1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_right hQ3 (Real.rpow_nonneg hx0.le _)
      _ = x ^ (3 / 16 + 1 / 50 : ℝ) := (Real.rpow_add hx0 _ _).symm
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- lower bound for Q
  have h2 : V ^ 2 ≤ 4 * (sieveQ ε x : ℝ) := by
    set Z : ℝ := ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)
      with hZ
    have hZV : V ^ 2 ≤ Z := by
      rw [hV2, hZ, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      nlinarith
    have hfl : Z / 2 < (sieveQ ε x : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Z / 2)
      simpa [sieveQ, hZ] using this
    have hQ1R : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
    linarith
  -- the logarithm
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA : Real.log x ^ A' ≤ K2 * V ^ 2 := by
    have hη : (0 : ℝ) < 1 / (100 * A') := by positivity
    have h := Real.log_le_rpow_div hx0.le hη
    have h' : Real.log x ≤ (100 * A') * x ^ (1 / (100 * A')) := by
      rw [div_div_eq_mul_div, div_one] at h
      linarith
    calc Real.log x ^ A' ≤ ((100 * A') * x ^ (1 / (100 * A'))) ^ A' :=
          Real.rpow_le_rpow hlog0.le h' hA'.le
      _ = K2 * (x ^ (1 / (100 * A'))) ^ A' :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _)
      _ = K2 * V ^ 2 := by
          rw [hV2, ← Real.rpow_mul hx0.le]
          congr 2
          field_simp
  have hL : 1 / (K2 * V ^ 2) ≤ Real.log x ^ (-A') := by
    rw [Real.rpow_neg hlog0.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog0 _) hLA
  -- the bound B
  refine ⟨K * V, by positivity, ?_, ?_⟩
  · intro m hm
    have hmem := Finset.mem_Ioc.mp hm
    have hm1 : 1 ≤ m := by omega
    have hmY : (m : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hmem.2
    have hm2x : (m : ℝ) ≤ 2 * x := by linarith
    have hτm := hτ m hm1
    have hpow : (m : ℝ) ^ (((800 : ℕ) : ℝ)⁻¹) ≤ (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hm2x (by positivity)
    have hτ2 : (m.divisors.card : ℝ) ≤ Cτ * (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹) :=
      hτm.trans (mul_le_mul_of_nonneg_left hpow hCτ.le)
    have h4 : (m.divisors.card : ℝ) ^ 4 ≤ (Cτ * (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hτ2 4
    have e4 : ((2 * x) ^ (((800 : ℕ) : ℝ)⁻¹)) ^ 4 = (2 : ℝ) ^ (1 / 200 : ℝ) * V := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hVdef,
        ← Real.mul_rpow (by norm_num) hx0.le]
      norm_num
    have h2le : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (1 / 200 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have hC4 : 0 ≤ Cτ ^ 4 := by positivity
    calc |rawLower ε x m| ≤ 3 * ((m.divisors.card : ℕ) : ℝ) ^ 4 := abs_rawLower_le ε x m
      _ ≤ 3 * (Cτ * (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹)) ^ 4 := by linarith
      _ = 3 * Cτ ^ 4 * ((2 : ℝ) ^ (1 / 200 : ℝ) * V) := by rw [mul_pow, e4]; ring
      _ ≤ 3 * Cτ ^ 4 * (2 * V) := by
          have := mul_le_mul_of_nonneg_right h2le hV0.le
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * V := by rw [hK]; ring
  · have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
      have : NeZero q := ⟨by omega⟩
      have : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
      have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      rw [Nat.card_eq_fintype_card] at h
      rw [h]
      exact_mod_cast Nat.totient_le q
    have hmain := size_arith (B := K * V) (K := K) (Nat.cast_nonneg _) hcard hqR hqQ hY0 hV0
      rfl h1 h2 hK20 hL
    refine hmain.trans ?_
    have hP : 0 ≤ (Y / (Y / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') :=
      mul_nonneg (div_nonneg hY0.le (sq_nonneg _)) (Real.rpow_nonneg hlog0.le _)
    have := mul_le_mul_of_nonneg_right
      (le_max_right (3 : ℝ) ((50 * Real.pi + 512 * Real.pi ^ 3) * K ^ 2 * K2)) hP
    simpa only [mul_assoc] using this

example : type_of% @leaf_cut_size_closed = type_of% @leaf_cut_size := rfl

end LeanLab.BHP1997.Fable1129EM0CutSize

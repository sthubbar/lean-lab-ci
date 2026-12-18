/-
P0093 pages 159 and 160. The totient scale in the unsigned mixed mass.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

import LeanLab.Linnik1951.SPLIT_mixed_pair_repair491

namespace LeanLab.Linnik1951

open MeasureTheory

/-- In the modulus range of equation 5.5 a whole totient exceeds any fixed
multiple of the square root of the logarithm. -/
theorem mixed_mass_totient_exceeds_sqrt_log871 (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N q : ℕ, N₀ < N ∧ q.Prime ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
      C * Real.sqrt (Real.log N) < (q.totient : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (40 * C ^ 2)
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max (N₀ + 1) m)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hqN : N₀ < q := (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans hq)
  have hN : q ≤ q ^ 10 := Nat.le_self_pow (by decide) q
  have hmq : (m : ℝ) ≤ q := by exact_mod_cast (le_max_right (N₀ + 1) m).trans hq
  have hqC : 40 * C ^ 2 < (q : ℝ) := hm.trans_le hmq
  refine ⟨q ^ 10, q, hqN.trans_le hN, hp, ?_, ?_⟩
  · rw [Nat.cast_pow, ← Real.rpow_natCast_mul hq0.le]
    norm_num
  have hN1 : (1 : ℝ) ≤ ((q ^ 10 : ℕ) : ℝ) := by
    exact_mod_cast hp.one_lt.le.trans hN
  have hlog : 0 ≤ Real.log ((q ^ 10 : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlog_upper : Real.log ((q ^ 10 : ℕ) : ℝ) ≤ 10 * (q : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hφ : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
    norm_num
    linarith
  apply (sq_lt_sq₀ (mul_nonneg hC (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hlog]
  calc
    C ^ 2 * Real.log ((q ^ 10 : ℕ) : ℝ) ≤ C ^ 2 * (10 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_upper (sq_nonneg C)
    _ < ((q : ℝ) / 2) ^ 2 := by
      nlinarith only [mul_lt_mul_of_pos_right hqC hq0]
    _ ≤ (q.totient : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hφ 2

/-- The square mean bounds in the argument of equation 5.5 supply the unsigned
totient scale when the totient is at most the square root of the logarithm.
Conditional on `MellinBound280`. -/
theorem mixed_mass_totient_small871 (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (q.totient : ℝ) ≤ Real.sqrt (Real.log N) →
          ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
            (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
                (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
              ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
                ‖characterPrime280 χ N z‖) ≤
              C * (N : ℝ) * Real.log N ^ 6 /
                ((q.totient : ℝ) * Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  obtain ⟨B, hB, NB, hX⟩ := hM
  obtain ⟨P, hP, NP, hPbound⟩ := principal_arc_mass491_proved
  refine ⟨Real.sqrt (P * B), by positivity, max 3 (max NB NP), ?_⟩
  intro N hN q hq hqN hφlog χ hχ
  have hN3 : 3 < N := (le_max_left _ _).trans_lt hN
  have hNB : NB < N := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNP : NP < N := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hq7 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
    hqN.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num))
  let L := Real.log N
  let R := (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)
  let r := 1 / R
  let φ : ℝ := q.totient
  have hL : 0 < L := Real.log_pos hNr
  have hR : 0 < R := by dsimp [R]; positivity
  have hφ : 0 < φ := by
    dsimp only [φ]
    exact_mod_cast (Nat.totient_pos.mpr hq)
  have hr : -r ≤ r := neg_le_self (by dsimp [r]; positivity)
  let I := ∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
    ‖characterPrime280 χ N z‖
  let p := ∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2
  let x := ∫ z in -r..r, ‖characterPrime280 χ N z‖ ^ 2
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hr (fun z _ => by positivity)
  have hx0 : 0 ≤ x := intervalIntegral.integral_nonneg hr (fun z _ => by positivity)
  have hCS : I ^ 2 ≤ p * x := mixed_mass_cauchy_schwarz491 N q hN1 hq χ
  have hp : p ≤ P * (N : ℝ) / L ^ 2 := hPbound N hNP q hq hqN
  have hx : x ≤ B * (N : ℝ) / R * L ^ 13 := hX N hNB q hq hq7 χ hχ
  have hφsq : φ ^ 2 ≤ L := (Real.le_sqrt hφ.le hL.le).mp hφlog
  have henergy := hCS.trans (mul_le_mul hp hx hx0 (by positivity))
  change I ≤ Real.sqrt (P * B) * N * L ^ 6 / (φ * Real.sqrt R)
  rw [le_div_iff₀ (by positivity)]
  have hscale : φ * I * Real.sqrt R ≤ Real.sqrt (P * B) * N * L ^ 6 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (φ * I * Real.sqrt R) ^ 2 = φ ^ 2 * I ^ 2 * R := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hR.le]
      _ ≤ L * ((P * N / L ^ 2) * (B * N / R * L ^ 13)) * R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hφsq henergy (sq_nonneg _) hL.le) hR.le
      _ = (Real.sqrt (P * B) * N * L ^ 6) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (mul_pos hP hB).le]
        field_simp
  convert hscale using 1
  ring

end LeanLab.Linnik1951

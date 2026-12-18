import LeanLab.DERZ1997.Decomp1529b
import LeanLab.LPZ2007.PrimeWindow839

/-!
Pintz 2018 page 14 Lemma 4.15 and page 23 display 8.6.
The principal prime window follows from the proved zeta formula at both endpoints.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset LeanLab.DERZ1997.Decomp1529a
open scoped ArithmeticFunction.vonMangoldt

/-- The principal analogue of the prime window estimate in display 8.6.
The height is the square root of the scale and both endpoints are at least
that height. The pole gives the length of the window. -/
theorem pintz_principal_prime_window869 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X a b : ℕ), 4 ≤ X →
      √(X : ℝ) ≤ a → a ≤ b → b ≤ X →
      ‖(∑ m ∈ Ioc a b, if m.Prime then (Λ m : ℂ) else 0) - ((b : ℂ) - a) +
        ∑ ρ ∈ (zetaZeros_finite (√(X : ℝ))).toFinset,
          ((zetaMult ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
        C * √(X : ℝ) * Real.log X ^ 2 := by
  classical
  obtain ⟨D, hD, hζ⟩ := LeanLab.DERZ1997.Decomp1529b.zeta_formula593
  refine ⟨12 * D + 4, by positivity, ?_⟩
  intro X a b hX ha hab hb
  let T := √(X : ℝ)
  let L := Real.log (X : ℝ)
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hT2 : 2 ≤ T := by
    have h := Real.sqrt_le_sqrt hX4
    rwa [show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hTpos : 0 < T := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : (1 / 2 : ℝ) ≤ L :=
    hlog2.trans (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ X by linarith))
  let F := (zetaZeros_finite T).toFinset
  let V (m : ℕ) : ℂ := ∑ ρ ∈ F, (zetaMult ρ : ℂ) * (m : ℂ) ^ ρ / ρ
  let E (m : ℕ) : ℂ := (Chebyshev.psi m : ℂ) - m + V m
  have hpoint (m : ℕ) (hm : T ≤ m) (hmX : m ≤ X) : ‖E m‖ ≤ (6 * D) * T * L ^ 2 := by
    have hm2 : (2 : ℝ) ≤ m := hT2.trans hm
    have hmX' : (m : ℝ) ≤ X := by exact_mod_cast hmX
    have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    have hlog : Real.log (m : ℝ) ≤ L := Real.log_le_log (by linarith) hmX'
    have hmT : (m : ℝ) / T ≤ T := by
      apply (div_le_iff₀ hTpos).mpr
      rw [← pow_two, show T ^ 2 = (X : ℝ) from Real.sq_sqrt (Nat.cast_nonneg X)]
      exact hmX'
    have hterm : (m : ℝ) * Real.log (m : ℝ) ^ 2 / T ≤ T * L ^ 2 := by
      rw [mul_div_right_comm]
      exact mul_le_mul hmT (pow_le_pow_left₀ hlog0 hlog 2) (by positivity) hTpos.le
    have hsqrt : √(m : ℝ) ≤ T := Real.sqrt_le_sqrt hmX'
    have hlogs : Real.log (m : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    have hmain : (m : ℝ) * Real.log (m : ℝ) ^ 2 / T +
        √(m : ℝ) + Real.log (m : ℝ) ^ 2 ≤ 6 * T * L ^ 2 := by
      have hsq : (1 / 4 : ℝ) ≤ L ^ 2 := by nlinarith
      have h1 : T ≤ 4 * T * L ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hsq hTpos.le]
      have h2 : L ^ 2 ≤ T * L ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hT2 (sq_nonneg L), sq_nonneg L]
      linarith
    calc
      _ ≤ D * ((m : ℝ) * Real.log (m : ℝ) ^ 2 / T + √(m : ℝ) + Real.log (m : ℝ) ^ 2) :=
        by simpa only [E, V, F, Complex.ofReal_natCast] using
          hζ m T hm2 hT2 hm (zetaZeros_finite T)
      _ ≤ D * (6 * T * L ^ 2) := mul_le_mul_of_nonneg_left hmain hD.le
      _ = _ := by ring
  have he : ‖E b - E a‖ ≤ (12 * D) * T * L ^ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hpoint b (ha.trans (by exact_mod_cast hab)) hb)
      (hpoint a ha (hab.trans hb))).trans_eq (by ring))
  let f (m : ℕ) : ℂ := (Λ m : ℂ)
  let prime := ∑ m ∈ Ioc a b, if m.Prime then f m else 0
  have hpsum : ∑ m ∈ Ioc a b, f m = (Chebyshev.psi b : ℂ) - (Chebyshev.psi a : ℂ) := by
    simp only [Chebyshev.psi, Nat.floor_natCast, Complex.ofReal_sum]
    change ∑ m ∈ Ioc a b, f m = (∑ m ∈ Ioc 0 b, f m) - ∑ m ∈ Ioc 0 a, f m
    rw [← sum_Ioc_consecutive f (Nat.zero_le a) hab]
    ring
  have hcut : ‖(∑ m ∈ Ioc a b, f m) - prime‖ ≤ 2 * T * L := by
    have h := eq25_prime_power_window839 (1 : DirichletCharacter ℂ 1) (show 1 ≤ X by omega)
      (Ioc a b) (fun m hm => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega,
        (mem_Ioc.mp hm).2.trans hb⟩)
    have hone (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
      rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
    simpa only [hone, mul_one] using h
  have hrewrite : prime - ((b : ℂ) - a) +
      (∑ ρ ∈ F, (zetaMult ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) =
      (E b - E a) - ((∑ m ∈ Ioc a b, f m) - prime) := by
    rw [hpsum]
    simp only [E, V, mul_sub, sub_div, sum_sub_distrib]
    ring
  change ‖prime - ((b : ℂ) - a) + _‖ ≤ _
  rw [hrewrite]
  have hLsq : L ≤ 2 * L ^ 2 := by nlinarith
  calc
    _ ≤ (12 * D) * T * L ^ 2 + 2 * T * L := (norm_sub_le _ _).trans (add_le_add he hcut)
    _ ≤ (12 * D + 4) * T * L ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hLsq (show 0 ≤ 2 * T by positivity)]

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_principal_prime_window869

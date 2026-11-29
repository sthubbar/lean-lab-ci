import LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

namespace LeanLab.ExceptionalSet

open Finset ArithmeticFunction AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-- Finite convolution tail for the prime square model in Pintz and Althöfer 2026 page 9, Section 4.4.
The Fourier coefficient at frequency above the cutoff has an exponential damping factor.
AI wrote the Lean code. Goldbach is open. -/
theorem truncated_prime_energy732 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0) ≤
          C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  let K : ℝ := Nat.factorial 9
  refine ⟨16 * K ^ 2, by positivity, 1, ?_⟩
  intro X hX
  let M : ℕ := X ^ 2
  let S := range (M + 1) ×ˢ range (M + 1)
  let c (p : ℕ × ℕ) := aF X p.1 * aF X p.2
  let k (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) + (p.2 : ℤ)
  let f (n : ℤ) := fourierCoeff (fun t => FX X M t ^ 2) n
  let w (n : ℤ) := if (M : ℤ) < n then ‖f n‖ ^ 2 else 0
  let T := Ioc (M : ℤ) (2 * (M : ℤ))
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hM : (M : ℝ) = (X : ℝ) ^ 2 := by norm_cast
  have hM1 : (1 : ℝ) ≤ M := hM ▸ one_le_pow₀ hX1
  have hF (n : ℤ) : f n = ∑ p ∈ S, if n = k p then c p else 0 := by
    have hc : (fun t => FX X M t ^ 2) =
        (fun t : AddCircle (1 : ℝ) => ∑ p ∈ S, c p * fourier (k p) t) := by
      ext t
      exact trig_sq (aF X) M t
    dsimp only [f]
    rw [hc, fourierCoeff_sum_monomial]
  have hk (p : ℕ × ℕ) (hp : p ∈ S) : k p ≤ 2 * (M : ℤ) := by
    have h₁ : p.1 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).1)
    have h₂ : p.2 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).2)
    dsimp [k]
    omega
  have hsupport (n : ℤ) (hn : n ∉ T) : w n = 0 := by
    by_cases hh : (M : ℤ) < n
    · have hgt : 2 * (M : ℤ) < n := by
        by_contra! hle
        exact hn (mem_Ioc.mpr ⟨hh, hle⟩)
      have hf : f n = 0 := by
        rw [hF]
        refine sum_eq_zero fun p hp => ?_
        exact ite_eq_right (ne_of_gt ((hk p hp).trans_lt hgt))
      simp [w, hh, hf]
    · simp [w, hh]
  have hΛ (u : ℕ) (hu : u ≤ M) : Λ u ≤ (M : ℝ) :=
    vonMangoldt_le_log.trans ((Real.log_le_self (Nat.cast_nonneg u)).trans (Nat.cast_le.mpr hu))
  have hpw (n : ℤ) (hn : (M : ℤ) < n) (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖if n = k p then c p else 0‖ ≤ (X : ℝ) ^ 4 * Real.exp (-(X : ℝ)) := by
    split_ifs with heq
    · have h₁ : p.1 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).1)
      have h₂ : p.2 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).2)
      have hnR : (M : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        have hn' : (M : ℤ) ≤ k p := heq ▸ hn.le
        exact_mod_cast (show (M : ℤ) ≤ (p.1 : ℤ) + (p.2 : ℤ) from hn')
      have hsumexp : -(p.1 : ℝ) / X + -(p.2 : ℝ) / X = -((p.1 : ℝ) + p.2) / X := by ring
      have hexp : Real.exp (-((p.1 : ℝ) + p.2) / X) ≤ Real.exp (-(X : ℝ)) :=
        Real.exp_le_exp.mpr (by
          apply (div_le_iff₀ hX0).2
          rw [hM] at hnR
          nlinarith)
      have hm (u : ℕ) : ‖aF X u‖ = Λ u * Real.exp (-(u : ℝ) / X) := by
        rw [aF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
      simp only [c, norm_mul, hm]
      calc _ = (Λ p.1 * Λ p.2) * Real.exp (-((p.1 : ℝ) + p.2) / X) := by
             rw [← hsumexp, Real.exp_add]
             ring
        _ ≤ ((M : ℝ) * M) * Real.exp (-(X : ℝ)) := by
             exact mul_le_mul (mul_le_mul (hΛ _ h₁) (hΛ _ h₂) vonMangoldt_nonneg (Nat.cast_nonneg _))
               hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [hM]; ring
    · rw [norm_zero]
      positivity
  have hfbound (n : ℤ) (hn : (M : ℤ) < n) : ‖f n‖ ≤ 4 * (X : ℝ) ^ 8 * Real.exp (-(X : ℝ)) := by
    rw [hF]
    calc _ ≤ ∑ p ∈ S, ‖if n = k p then c p else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ S, (X : ℝ) ^ 4 * Real.exp (-(X : ℝ)) :=
           sum_le_sum fun p hp => hpw n hn p hp
      _ = ((M : ℝ) + 1) ^ 2 * ((X : ℝ) ^ 4 * Real.exp (-(X : ℝ))) := by
           simp [S, sum_const, card_product, nsmul_eq_mul, pow_two]
      _ ≤ (2 * (M : ℝ)) ^ 2 * ((X : ℝ) ^ 4 * Real.exp (-(X : ℝ))) :=
           mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
      _ = _ := by rw [hM]; ring
  have hcard : (T.card : ℝ) = M := by
    have hcardZ := Int.card_Ioc_of_le (M : ℤ) (2 * (M : ℤ)) (by omega)
    change (T.card : ℤ) = _ at hcardZ
    exact_mod_cast (show (T.card : ℤ) = M by omega)
  have hexp : (X : ℝ) ^ 9 * Real.exp (-(X : ℝ)) ≤ K := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have h := Real.pow_div_factorial_le_exp (X : ℝ) hX0.le 9
    have hK : 0 < K := by dsimp [K]; positivity
    exact mul_comm (Real.exp X) K ▸ (div_le_iff₀ hK).1 h
  change (∑' n : ℤ, w n) ≤ _
  rw [tsum_eq_sum hsupport]
  calc _ ≤ ∑ _ ∈ T, (4 * (X : ℝ) ^ 8 * Real.exp (-(X : ℝ))) ^ 2 := by
         apply sum_le_sum
         intro n hn
         have h := (mem_Ioc.mp hn).1
         rw [show w n = ‖f n‖ ^ 2 by simp [w, h]]
         exact pow_le_pow_left₀ (norm_nonneg _) (hfbound n h) _
    _ = 16 * ((X : ℝ) ^ 9 * Real.exp (-(X : ℝ))) ^ 2 := by
         rw [sum_const, nsmul_eq_mul, hcard, hM]
         ring
    _ ≤ 16 * K ^ 2 :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp _) (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX1 (by norm_num))

end LeanLab.ExceptionalSet

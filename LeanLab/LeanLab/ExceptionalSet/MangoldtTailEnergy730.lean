import LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-!
The tail energy of the finite Mangoldt model, from the generating function
of Pintz and Althöfer page 5, section 4.2, and the convolution on page 9.
See https://arxiv.org/abs/2610.15559.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

open Finset AddCircle ArithmeticFunction
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-- The squared generating function has bounded tail energy above the truncation point.
This supplies the off window high tail input from the finite Mangoldt model. -/
theorem mangoldt_tail_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  let K : ℝ := 4 * 40320
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * K ^ 2, by positivity, 1, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  let M : ℕ := X ^ 2
  have hM : (M : ℝ) = (X : ℝ) ^ 2 := by simp [M]
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact one_le_pow₀ hX1
  let pairs := range (M + 1) ×ˢ range (M + 1)
  let A : ℤ → ℂ := fun n => fourierCoeff (fun t => FX X M t ^ 2) n
  have hA (n : ℤ) : A n =
      ∑ p ∈ pairs, if n = (p.1 : ℤ) + (p.2 : ℤ) then aF X p.1 * aF X p.2 else 0 := by
    change fourierCoeff (fun t => trig (aF X) M t ^ 2) n = _
    simp_rw [trig_sq]
    exact fourierCoeff_sum_monomial _ _ _ _
  have hzero (n : ℤ) (hn : ((2 * M : ℕ) : ℤ) < n) : A n = 0 := by
    rw [hA]
    apply sum_eq_zero
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have hu := mem_range.mp h1
    have hv := mem_range.mp h2
    exact ite_eq_right (by omega)
  have hΛ (m : ℕ) (hm : m ≤ M) : Λ m ≤ (M : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
      have hm0R : (0 : ℝ) < m := by exact_mod_cast hm0
      have hlog := Real.log_le_sub_one_of_pos hm0R
      exact vonMangoldt_le_log.trans (by linarith)
  have hnorm (m : ℕ) : ‖aF X m‖ = Λ m * Real.exp (-(m : ℝ) / X) := by
    simp only [aF, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)]
  have hterm (n : ℤ) (hn : (M : ℤ) < n) (p : ℕ × ℕ) (hp : p ∈ pairs) :
      ‖if n = (p.1 : ℤ) + (p.2 : ℤ) then aF X p.1 * aF X p.2 else 0‖ ≤
        (M : ℝ) ^ 2 * Real.exp (-(X : ℝ)) := by
    split_ifs with heq
    · obtain ⟨hu, hv⟩ := mem_product.mp hp
      have huM : p.1 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hu)
      have hvM : p.2 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hv)
      have hnR : (M : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have heqR : (n : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast heq
      have hexp : Real.exp (-((n : ℝ)) / X) ≤ Real.exp (-(X : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hX0]
        rw [hM] at hnR
        nlinarith
      rw [norm_mul, hnorm, hnorm]
      calc
        _ = (Λ p.1 * Λ p.2) * Real.exp (-(n : ℝ) / X) := by
          rw [heqR, show -((p.1 : ℝ) + (p.2 : ℝ)) / X =
            -(p.1 : ℝ) / X + -(p.2 : ℝ) / X by ring, Real.exp_add]
          ring
        _ ≤ _ := by
          apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
          rw [sq]
          exact mul_le_mul (hΛ p.1 huM) (hΛ p.2 hvM) vonMangoldt_nonneg (by positivity)
    · simpa only [norm_zero] using (by positivity : 0 ≤ (M : ℝ) ^ 2 * Real.exp (-(X : ℝ)))
  have hdecay : (X : ℝ) ^ 8 * Real.exp (-(X : ℝ)) ≤ 40320 := by
    have h := Real.pow_div_factorial_le_exp (X : ℝ) hX0.le 8
    norm_num [Nat.factorial] at h
    have hb : (X : ℝ) ^ 8 ≤ 40320 * Real.exp (X : ℝ) := by linarith
    calc
      _ ≤ (40320 * Real.exp (X : ℝ)) * Real.exp (-(X : ℝ)) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp
  have hcoef (n : ℤ) (hn : (M : ℤ) < n) : ‖A n‖ ≤ K := by
    have hpairs : (pairs.card : ℝ) ≤ 4 * (X : ℝ) ^ 4 := by
      dsimp [pairs]
      rw [card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hM]
      have : ((X : ℝ) ^ 2 + 1) ≤ 2 * (X : ℝ) ^ 2 := by
        rw [hM] at hM1
        linarith
      nlinarith [mul_le_mul this this (by positivity) (by positivity)]
    rw [hA]
    calc
      _ ≤ ∑ p ∈ pairs, ‖if n = (p.1 : ℤ) + (p.2 : ℤ) then aF X p.1 * aF X p.2 else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ pairs, (M : ℝ) ^ 2 * Real.exp (-(X : ℝ)) :=
        sum_le_sum fun p hp => hterm n hn p hp
      _ = (pairs.card : ℝ) * ((M : ℝ) ^ 2 * Real.exp (-(X : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * (X : ℝ) ^ 4 * ((M : ℝ) ^ 2 * Real.exp (-(X : ℝ))) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)
      _ = 4 * ((X : ℝ) ^ 8 * Real.exp (-(X : ℝ))) := by rw [hM]; ring
      _ ≤ K := mul_le_mul_of_nonneg_left hdecay (by norm_num)
  let E : ℤ → Prop := fun n => (M : ℤ) < n ∧ n ≤ ((2 * M : ℕ) : ℤ)
  change (∑' n : ℤ, if (M : ℤ) < n then ‖A n‖ ^ 2 else 0) ≤ _
  have hcut : (∑' n : ℤ, if (M : ℤ) < n then ‖A n‖ ^ 2 else 0) =
      ∑' n : ℤ, if E n then ‖A n‖ ^ 2 else 0 := by
    apply tsum_congr
    intro n
    by_cases hn : n ≤ ((2 * M : ℕ) : ℤ)
    · simp only [E, hn, and_true]
    · rw [hzero n (lt_of_not_ge hn)]
      simp
  rw [hcut]
  have hpower : (X : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  refine tsum_le_of_sum_le' (by positivity) fun S => ?_
  rw [← sum_filter]
  have hcard : (S.filter E).card ≤ 2 * M := by
    have hsub : S.filter E ⊆ Icc (1 : ℤ) ((2 * M : ℕ) : ℤ) := by
      intro n hn
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by omega, h2⟩
    refine (card_le_card hsub).trans ?_
    simp [Int.card_Icc]
  have hcardR : ((S.filter E).card : ℝ) ≤ 2 * (X : ℝ) ^ 2 := by
    rw [← hM]
    exact_mod_cast hcard
  calc
    _ ≤ ∑ n ∈ S.filter E, K ^ 2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hcoef n (mem_filter.mp hn).2.1) 2
    _ = ((S.filter E).card : ℝ) * K ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (X : ℝ) ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 2 * K ^ 2 * (X : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

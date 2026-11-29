import LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-!
The damped prime convolution after the quadratic cutoff.
Bhowmik and Grimmelt 2026, page 10, display 3.2.
https://arxiv.org/abs/2607.27282
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset Filter
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-- The square of the truncated prime sum has bounded energy beyond the cutoff. -/
theorem leaf_ofw_tail_FX_exact :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  have hdecay : Tendsto (fun x : ℝ => x ^ (18 : ℕ) * Real.exp (-2 * x)) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (18 : ℕ) 2 (by norm_num))
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ X ∧
      48 * (X : ℝ) ^ (18 : ℕ) * Real.exp (-2 * X) ≤ 1 := by
    filter_upwards [hcast.eventually_ge_atTop 1, (hdecay.comp hcast).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 48 by norm_num))] with X hX h
    exact ⟨hX, by dsimp at h; linarith⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨1, zero_le_one, X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hsmallX⟩ := hX₀ X hX
  have hX0 : (0 : ℝ) < X := by positivity
  let M := X ^ 2
  let s := Ioc (M : ℤ) (2 * M)
  let w := range (M + 1) ×ˢ range (M + 1)
  let f : ℤ → ℂ := fourierCoeff (fun t => FX X M t ^ 2)
  have hf (n : ℤ) : f n =
      ∑ p ∈ w, if n = (p.1 : ℤ) + (p.2 : ℤ) then aF X p.1 * aF X p.2 else 0 := by
    change fourierCoeff (fun t => FX X M t ^ 2) n = _
    unfold FX
    simp_rw [trig_sq]
    exact fourierCoeff_sum_monomial _ _ _ _
  have hpoint (n : ℤ) (hn : (M : ℤ) < n) :
      ‖f n‖ ≤ 4 * (X : ℝ) ^ 8 * Real.exp (-(X : ℝ)) := by
    rw [hf]
    refine (norm_sum_le w _).trans ?_
    have hterm (p : ℕ × ℕ) (hp : p ∈ w) :
        ‖(if n = (p.1 : ℤ) + (p.2 : ℤ) then aF X p.1 * aF X p.2 else 0)‖ ≤
          (X : ℝ) ^ 4 * Real.exp (-(X : ℝ)) := by
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      have hp1M : (p.1 : ℝ) ≤ (X : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hp1)
      have hp2M : (p.2 : ℝ) ≤ (X : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hp2)
      split_ifs with he
      swap
      · simp only [norm_zero]
        positivity
      have hsum : (X : ℝ) ^ 2 < (p.1 : ℝ) + p.2 := by
        exact_mod_cast (he ▸ hn)
      have hexp : Real.exp (-(p.1 : ℝ) / X + -(p.2 : ℝ) / X) ≤ Real.exp (-(X : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [← add_div, ← neg_add]
        apply (div_le_iff₀ hX0).mpr
        nlinarith
      have hΛ (k : ℕ) : ArithmeticFunction.vonMangoldt k ≤ (k : ℝ) :=
        (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self (Nat.cast_nonneg _))
      rw [norm_mul, aF, aF, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc
        _ = (ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) *
            Real.exp (-(p.1 : ℝ) / X + -(p.2 : ℝ) / X) := by rw [Real.exp_add]; ring
        _ ≤ ((X : ℝ) ^ 2 * (X : ℝ) ^ 2) * Real.exp (-(X : ℝ)) := by
          gcongr
          · exact (hΛ _).trans hp1M
          · exact (hΛ _).trans hp2M
        _ = _ := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_product, card_range]
    have hcard : (((M + 1) * (M + 1) : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ 4 := by
      have hMp : (M : ℝ) = (X : ℝ) ^ 2 := by exact_mod_cast rfl
      push_cast
      rw [hMp]
      have hx : 1 ≤ (X : ℝ) ^ 2 := one_le_pow₀ hX1
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (X : ℝ) ^ 2 + 1 by positivity)]
    calc
      _ ≤ (4 * (X : ℝ) ^ 4) * ((X : ℝ) ^ 4 * Real.exp (-(X : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hsupp (n : ℤ) (hn : n ∉ s) :
      (if (M : ℤ) < n then ‖f n‖ ^ 2 else 0) = 0 := by
    by_cases hlo : (M : ℤ) < n
    · have hhi : 2 * (M : ℤ) < n := by
        have h := not_and.mp (Finset.mem_Ioc.not.mp hn) hlo
        omega
      have hzero : f n = 0 := by
        rw [hf]
        refine Finset.sum_eq_zero fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        have h1 := mem_range.mp hp1
        have h2 := mem_range.mp hp2
        rw [ite_eq_right (by omega)]
      simp [hlo, hzero]
    · simp [hlo]
  have hcard : (s.card : ℝ) ≤ 3 * (X : ℝ) ^ 2 := by
    change ((Ioc (M : ℤ) (2 * M)).card : ℝ) ≤ _
    have h : (Ioc (M : ℤ) (2 * M)).card = M := by
      rw [Int.card_Ioc]
      have h : 2 * (M : ℤ) - M = (M : ℤ) := by ring
      rw [h]
      simp
    rw [h]
    dsimp [M]
    push_cast
    nlinarith [sq_nonneg (X : ℝ)]
  change (∑' n : ℤ, if (M : ℤ) < n then ‖f n‖ ^ 2 else 0) ≤ _
  rw [tsum_eq_sum hsupp, one_mul]
  calc
    _ ≤ ∑ _n ∈ s, (4 * (X : ℝ) ^ 8 * Real.exp (-(X : ℝ))) ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      rw [ite_eq_left (mem_Ioc.mp hn).1]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpoint n (mem_Ioc.mp hn).1) 2
    _ ≤ (3 * (X : ℝ) ^ 2) * (4 * (X : ℝ) ^ 8 * Real.exp (-(X : ℝ))) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 48 * (X : ℝ) ^ 18 * Real.exp (-2 * X) := by
      rw [show (-2 * (X : ℝ)) = -(X : ℝ) + -(X : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ 1 := hsmallX
    _ ≤ (X : ℝ) ^ (5 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)

end LeanLab.ExceptionalSet.Task736

import LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-! The high frequencies of the truncated prime sum in the arc model.
Pintz and Althöfer, Section 4.4, and the finite truncation used by the lab.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset ArithmeticFunction Filter
open scoped Topology
open PintzAlthofer2026Bessel

/-- Squared coefficients beyond the cutoff X² have total at most a constant times X to the 5/2. -/
theorem prime_fourier_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  have hd := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨48, by norm_num, max 1 N, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := by linarith
  have hdec : (X : ℝ) ^ 8 * Real.exp (-(X : ℝ)) ≤ 1 :=
    (hN X ((le_max_right _ _).trans hX)).le
  let M := X ^ 2
  let S := range (M + 1) ×ˢ range (M + 1)
  let c := fun n : ℤ => fourierCoeff (fun t => FX X M t ^ 2) n
  have expand (n : ℤ) : c n = ∑ p ∈ S, if n = (p.1 : ℤ) + p.2 then
      aF X p.1 * aF X p.2 else 0 := by
    dsimp only [c, S]
    simp_rw [FX, trig_sq]
    exact fourierCoeff_sum_monomial _ _ _ _
  have ends (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ M ∧ p.2 ≤ M := by
    simpa [S, Nat.lt_succ_iff] using hp
  have hzero (n : ℤ) (hn : (2 : ℤ) * M < n) : c n = 0 := by
    rw [expand]
    apply sum_eq_zero
    intro p hp
    obtain ⟨hu, hv⟩ := ends p hp
    exact if_neg (by omega)
  have hΛ (u : ℕ) (hu : u ≤ M) : vonMangoldt u ≤ (X : ℝ) ^ 2 :=
    vonMangoldt_le_log.trans ((Real.log_le_self (by positivity)).trans (by exact_mod_cast hu))
  have hcoeff (n : ℤ) (hn : (M : ℤ) < n) : ‖c n‖ ≤ 4 := by
    rw [expand]
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _p ∈ S, (X : ℝ) ^ 4 * Real.exp (-(X : ℝ)) := by
            apply sum_le_sum
            intro p hp
            obtain ⟨hu, hv⟩ := ends p hp
            split_ifs with he
            · have hsum : (X : ℝ) ^ 2 ≤ (p.1 : ℝ) + p.2 := by
                have : M ≤ p.1 + p.2 := by omega
                exact_mod_cast this
              have hphase : -(p.1 : ℝ) / X + -(p.2 : ℝ) / X ≤ -(X : ℝ) := by
                rw [← add_div, div_le_iff₀ hXpos]
                nlinarith
              have hprod := mul_le_mul (hΛ _ hu) (hΛ _ hv) vonMangoldt_nonneg (sq_nonneg _)
              have hp4 : vonMangoldt p.1 * vonMangoldt p.2 ≤ (X : ℝ) ^ 4 := by nlinarith only [hprod]
              simp only [aF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
              calc _ = (vonMangoldt p.1 * vonMangoldt p.2) * Real.exp (-(p.1 : ℝ) / X + -(p.2 : ℝ) / X) := by
                     rw [Real.exp_add]; ring
                   _ ≤ _ := mul_le_mul hp4 (Real.exp_le_exp.mpr hphase)
                     (Real.exp_pos _).le (by positivity)
            · simp only [norm_zero]; positivity
      _ = (((X : ℝ) ^ 2 + 1) ^ 2) * ((X : ℝ) ^ 4 * Real.exp (-(X : ℝ))) := by
            simp [S, M, nsmul_eq_mul, sq]
      _ ≤ (2 * (X : ℝ) ^ 2) ^ 2 * ((X : ℝ) ^ 4 * Real.exp (-(X : ℝ))) := by
            gcongr
            nlinarith [(one_le_pow₀ hXr : 1 ≤ (X : ℝ) ^ 2)]
      _ = 4 * ((X : ℝ) ^ 8 * Real.exp (-(X : ℝ))) := by ring
      _ ≤ 4 := by linarith
  change (∑' n : ℤ, if (M : ℤ) < n then ‖c n‖ ^ 2 else 0) ≤ _
  rw [tsum_eq_sum (s := Icc (0 : ℤ) (2 * (M : ℤ))) (fun n hn => by
    split_ifs with h
    · have htop : (2 : ℤ) * M < n := by
        by_contra! hle
        exact hn (mem_Icc.mpr ⟨by omega, hle⟩)
      simp [hzero n htop]
    · rfl)]
  calc _ ≤ ∑ _n ∈ Icc (0 : ℤ) (2 * (M : ℤ)), (16 : ℝ) := by
          apply sum_le_sum
          intro n _
          split_ifs with h
          · nlinarith [hcoeff n h, norm_nonneg (c n),
              mul_nonneg (sub_nonneg.mpr (hcoeff n h)) (by positivity : 0 ≤ 4 + ‖c n‖)]
          · norm_num
    _ = (2 * (X : ℝ) ^ 2 + 1) * 16 := by
          have hc : (Icc (0 : ℤ) (2 * (M : ℤ))).card = 2 * M + 1 := by
            rw [Int.card_Icc]
            omega
          rw [sum_const, hc, nsmul_eq_mul]
          simp [M]
    _ ≤ 48 * (X : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith [(one_le_pow₀ hXr : 1 ≤ (X : ℝ) ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)) (by norm_num)

end LeanLab.ExceptionalSet.Task737

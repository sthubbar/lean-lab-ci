/-
Pintz and Althöfer 2026, the truncated prime series in display 4.13.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

namespace LeanLab.ExceptionalSet.DampedTail741

open Finset Real Filter AddCircle PintzAlthofer2026Bessel ArithmeticFunction

/-- Above the truncation frequency the exponential damping bounds each surviving
coefficient by one for large X. There are at most X² such frequencies. -/
theorem tail_FX :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  have ht : Tendsto (fun N : ℕ => 4 * ((N : ℝ) ^ (8 : ℕ) * Real.exp (-(N : ℝ))))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
        tendsto_natCast_atTop_atTop).const_mul 4
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp (ht.eventually_le_const zero_lt_one)
  refine ⟨1, zero_le_one, max 1 N₀, ?_⟩
  intro X hX
  have h1 : 1 ≤ X := (le_max_left _ _).trans hX
  have h1r : (1 : ℝ) ≤ X := by exact_mod_cast h1
  have hpos : (0 : ℝ) < X := by linarith
  let M := X ^ 2
  let S := range (M + 1) ×ˢ range (M + 1)
  let term (n : ℤ) (p : ℕ × ℕ) := if n = (p.1 : ℤ) + (p.2 : ℤ) then
    aF X p.1 * aF X p.2 else 0
  have hcoeff (n : ℤ) : fourierCoeff (fun t => FX X M t ^ 2) n = ∑ p ∈ S, term n p := by
    simp_rw [FX, trig_sq]
    exact fourierCoeff_sum_monomial _ _ _ _
  have htriv (n : ℤ) (hn : (M : ℤ) < n) (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖term n p‖ ≤ (X : ℝ) ^ (4 : ℕ) * Real.exp (-(X : ℝ)) := by
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hu' : p.1 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hu)
    have hv' : p.2 ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hv)
    dsimp only [term]
    split_ifs with he
    · have hsum : (X : ℝ) ^ (2 : ℕ) ≤ (p.1 : ℝ) + p.2 := by
        exact_mod_cast (show X ^ 2 ≤ p.1 + p.2 by omega)
      have hd : Real.exp (-(p.1 : ℝ) / X + -(p.2 : ℝ) / X) ≤ Real.exp (-(X : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [← add_div, div_le_iff₀ hpos]
        linarith only [hsum, sq (X : ℝ)]
      have hw (u : ℕ) (hu : u ≤ M) : Λ u ≤ (X : ℝ) ^ (2 : ℕ) :=
        vonMangoldt_le_log.trans ((Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hu))
      have hc := mul_le_mul (hw _ hu') (hw _ hv') vonMangoldt_nonneg (by positivity)
      have hb := mul_le_mul hc hd (Real.exp_pos _).le (by positivity)
      simp only [aF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_add] at hb
      nlinarith only [hb]
    · simp only [norm_zero]; positivity
  have hbound (n : ℤ) (hn : (M : ℤ) < n) :
      ‖fourierCoeff (fun t => FX X M t ^ 2) n‖ ≤ 1 := by
    rw [hcoeff]
    have hb := (norm_sum_le _ _).trans (sum_le_sum (htriv n hn))
    rw [sum_const, nsmul_eq_mul] at hb
    have hcard : (S.card : ℝ) ≤ 4 * (X : ℝ) ^ (4 : ℕ) := by
      simp only [S, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, M, Nat.cast_pow]
      nlinarith [sq_nonneg ((X : ℝ) ^ (2 : ℕ) - 1), (one_le_pow₀ h1r : (1 : ℝ) ≤ (X : ℝ) ^ 2),
        (one_le_pow₀ h1r : (1 : ℝ) ≤ (X : ℝ) ^ 4)]
    calc _ ≤ _ := hb
      _ ≤ (4 * (X : ℝ) ^ (4 : ℕ)) * ((X : ℝ) ^ (4 : ℕ) * Real.exp (-(X : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * ((X : ℝ) ^ (8 : ℕ) * Real.exp (-(X : ℝ))) := by ring
      _ ≤ 1 := h₀ X ((le_max_right _ _).trans hX)
  let I := Ioc (M : ℤ) (2 * (M : ℤ))
  rw [tsum_eq_sum (s := I) (fun n hn => by
    split_ifs with h
    · rw [hcoeff, sum_eq_zero]
      · simp
      · intro p hp
        obtain ⟨hu, hv⟩ := mem_product.mp hp
        simp only [mem_range] at hu hv
        have hhi : 2 * (M : ℤ) < n := by
          by_contra! hle
          exact hn (mem_Ioc.mpr ⟨h, hle⟩)
        simp [term, show n ≠ (p.1 : ℤ) + (p.2 : ℤ) by omega]
    · rfl)]
  have hterm (n : ℤ) (hn : n ∈ I) :
      (if (M : ℤ) < n then ‖fourierCoeff (fun t => FX X M t ^ 2) n‖ ^ 2 else 0) ≤ 1 := by
    have hn' := (mem_Ioc.mp hn).1
    rw [if_pos hn']
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hbound n hn') 2
  calc _ ≤ ∑ _n ∈ I, (1 : ℝ) := sum_le_sum hterm
    _ = (X : ℝ) ^ (2 : ℕ) := by simp [I, Int.card_Ioc, two_mul]; norm_cast
    _ ≤ _ := by
      rw [one_mul, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1r (by norm_num)

#print axioms tail_FX

end LeanLab.ExceptionalSet.DampedTail741

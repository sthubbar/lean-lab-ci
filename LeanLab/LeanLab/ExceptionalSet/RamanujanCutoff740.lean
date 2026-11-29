import LeanLab.ExceptionalSet.Decomp522a

/-!
Pintz and Althöfer page 8 displays 4.15 to 4.17.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.BG2026
open Finset Real LeanLab.Routes.R5060
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef
open LeanLab.ExceptionalSet.PintzAlthofer2026Tail
open Decomp522a LeanLab.ExceptionalSet.BG2026.Supply385

/-- The truncated Ramanujan series approximates its parity dependent main term.
The first absolute moment of the same weights costs at most a square root of the cutoff. -/
theorem ramanujan_cutoff_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ n P : ℕ, 1 ≤ n → 2 ≤ P →
      |(∑ q ∈ Icc 1 P, bS n q) - (if Even n then Sing n else 0)| ≤
          12*(n.divisors.card:ℝ)^2 / sqrt P ∧
      (∑ q ∈ Icc 1 P, (q:ℝ)*|bS n q|) ≤ C*(n.divisors.card:ℝ)^2*sqrt P := by
  classical
  obtain ⟨C,hC,h415⟩ := LeanLab.ExceptionalSet.PintzAlthofer2026Sum415.sum415
  let L : ℝ := 1 + 1 / log 2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨25*C*exp 1*L, by positivity, fun n P hn hp => ?_⟩
  have hPr : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hp0 : (0:ℝ) < P := by linarith
  have hlogs : (1 + log P / log 2) * (1 + log P) ≤ 25 * L * sqrt P := by
    have hl := log_nonneg hPr
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have hb : 1 + log P / log 2 ≤ L * (1 + log P) := by
      dsimp [L]
      rw [div_eq_mul_inv, one_div]
      nlinarith [inv_pos.mpr h2]
    have hpow := log_square_power (η := 1/2) (by norm_num) hPr
    rw [← sqrt_eq_rpow] at hpow
    norm_num at hpow
    calc _ ≤ L * (1 + log P)^2 := by
            have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + log P by linarith)
            linarith only [hh]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hpow hL.le]
  let T := (n.divisors.card:ℝ)^2
  let sing := if Even n then Sing n else 0
  have htail : |(∑ q ∈ Icc 1 P, bS n q) - sing| ≤ 12*T/sqrt P := by
    by_cases he : Even n
    · simpa [sing, he, Real.norm_eq_abs, T] using singular_partial_error n P hn he (by omega)
    have ho := Nat.not_even_iff_odd.mp he
    simp only [sing, ite_eq_right he, sub_zero]
    have heuler : ∑ d ∈ (primorial P).divisors, bS n d = 0 := by
      rw [bS_euler]
      apply prod_eq_zero (i := 2)
      · exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
      · rw [one_add_bS_prime Nat.prime_two, ite_eq_right (by obtain ⟨k, hk⟩ := ho; omega)]
        norm_num
    rw [trunc_eq, heuler, zero_sub, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d h => abs_bS_le n d ?_).trans ?_)
    · exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp h).1).1 (primorial_pos P)
    · exact tail_sum n hn hp0 _ (fun q h => by exact_mod_cast (mem_filter.mp h).2)
  have hsum : (∑ q ∈ Icc 1 P, (q:ℝ)*|bS n q|) ≤ (C * exp 1 * T) * (25 * L * sqrt P) := by
    calc _ ≤ ∑ q ∈ Icc 1 P, (q:ℝ)*|LeanLab.HeathBrown1985.ramanujan q n| /(Nat.totient q:ℝ)^2 := by
            apply sum_le_sum
            intro q hq
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (abs_bS_le n q (mem_Icc.mp hq).1) (Nat.cast_nonneg _)
      _ ≤ C*(exp 1*(1+log P/log 2))*T*(1+log P) := h415 n P hn
      _ = (C*exp 1*T)*((1+log P/log 2)*(1+log P)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogs (by positivity)
  exact ⟨htail, hsum.trans_eq (by dsimp only [T]; ring)⟩

end LeanLab.ExceptionalSet.BG2026

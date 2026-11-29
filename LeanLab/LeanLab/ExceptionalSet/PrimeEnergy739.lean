import LeanLab.ExceptionalSet.SPLIT_s6_leaf_ofw_high_tail
import LeanLab.ExceptionalSet.SPLIT_s6_leaf_ofw_short
import LeanLab.BhowmikGrimmelt2026.SPLIT_meanSquare38

/-!
Odd frequencies of the weighted Goldbach convolution. AI wrote this Lean code.
Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset

/-- The integers outside the even counting window are exactly the odd naturals up to X. -/
theorem odd_window_tsum_eq (X : ℕ) (f : ℕ → ℝ) :
    (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
      n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
      then f n.toNat else 0) = ∑ k ∈ (Icc 1 X).filter Odd, f k := by
  classical
  let S := (Finset.Icc 1 X).filter Odd
  let W := ((Finset.range (X+1)).filter Even).image (fun k : ℕ => (k : ℤ))
  have hmem (n : ℤ) : (0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ W) ↔
      n ∈ S.image (fun k : ℕ => (k : ℤ)) := by
    constructor
    · rintro ⟨hn, hnX, hout⟩
      lift n to ℕ using hn
      have hle : n ≤ X := by exact_mod_cast hnX
      have hodd : Odd n := Nat.not_even_iff_odd.mp (by
        intro he
        apply hout
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨by simpa using hle, he⟩, rfl⟩)
      refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hle⟩, hodd⟩, rfl⟩
      exact hodd.pos
    · intro h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hI, hodd⟩ := Finset.mem_filter.mp hk
      refine ⟨by positivity, by exact_mod_cast (Finset.mem_Icc.mp hI).2, ?_⟩
      rintro hw
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hw
      obtain rfl : j = k := by exact_mod_cast he
      exact (Nat.not_even_iff_odd.mpr hodd) (Finset.mem_filter.mp hj).2
  change (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ W then f n.toNat else 0) = _
  rw [tsum_eq_sum (s := S.image (fun k : ℕ => (k : ℤ))) (fun n hn => ite_eq_right (mt (hmem n).mp hn))]
  rw [Finset.sum_image (fun i _ j _ h => by exact_mod_cast h)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ite_eq_left ((hmem _).mpr (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), Int.toNat_natCast]

end LeanLab.ExceptionalSet.BG2026.Decomp522a

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

open Finset LeanLab.BhowmikGrimmelt2026
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)

/-- The damped odd frequencies cost at most the undamped odd second moment. -/
theorem odd_prime_energy_bound : type_of% @leaf_ofw_short_primes := by
  classical
  obtain ⟨C, hC, hbound⟩ := meanSquare38_odd_energy
  refine ⟨C, hC.le, 1, ?_⟩
  intro X hX
  rw [odd_window_tsum_eq X (fun k => (RΛ k * Real.exp (-(k : ℝ) / X))^2)]
  calc
    _ ≤ ∑ k ∈ (Icc 1 X).filter Odd, (LeanLab.BhowmikGrimmelt2026.r2 k)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have heq : RΛ k = LeanLab.BhowmikGrimmelt2026.r2 k :=
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b) k).symm
      have hweight : Real.exp (-(k : ℝ) / X) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      rw [heq, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [Real.exp_pos (-(k : ℝ) / X)])
    _ ≤ _ := by simpa using hbound X hX
end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

open Finset Real Filter AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-- Exponential damping bounds the energy past the truncation frequency. -/
theorem damped_prime_tail_energy : type_of% @leaf_ofw_tail_FX := by
  classical
  have hdec := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X₀, hsmall⟩ := Filter.eventually_atTop.mp
    (hdec.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4))
  refine ⟨1, zero_le_one, max 1 X₀, ?_⟩
  intro X hX
  have hx1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hx1
  have hx1r : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  have hx8 : (X : ℝ)^8 * Real.exp (-X) ≤ 1/4 :=
    (hsmall X ((le_max_right _ _).trans hX)).le
  let M := X^2
  let S := Finset.range (M+1) ×ˢ Finset.range (M+1)
  let T := Finset.Ioc (M : ℤ) (2 * (M : ℤ))
  let coeff := fun n : ℤ => fourierCoeff (fun t => FX X M t ^ 2) n
  have hcoeff (n : ℤ) : coeff n = ∑ p ∈ S,
      if n = (p.1 : ℤ) + p.2 then aF X p.1 * aF X p.2 else 0 := by
    dsimp only [coeff, FX, S]
    simp_rw [trig_sq]
    exact fourierCoeff_sum_monomial _ _ _ _
  have hpair (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ M ∧ p.2 ≤ M := by
    simpa [S] using hp
  have hzero (n : ℤ) (hn : 2 * (M : ℤ) < n) : coeff n = 0 := by
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨h₁,h₂⟩ := hpair p hp
    rw [ite_eq_right (by omega)]
  have hΛ (k : ℕ) (hk : k ≤ M) : ArithmeticFunction.vonMangoldt k ≤ (M : ℝ) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_self (Nat.cast_nonneg k)).trans (by exact_mod_cast hk))
  have hterm (n : ℤ) (hn : (M : ℤ) < n) (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖if n = (p.1 : ℤ) + p.2 then aF X p.1 * aF X p.2 else 0‖ ≤
        (M : ℝ)^2 * Real.exp (-X) := by
    split_ifs with he
    · obtain ⟨h₁,h₂⟩ := hpair p hp
      have hsum : (M : ℝ) ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast (show M ≤ p.1 + p.2 by omega)
      have hxsum : -(p.1 : ℝ) / X + -(p.2 : ℝ) / X ≤ -(X : ℝ) := by
        rw [← add_div, div_le_iff₀ hx]
        dsimp [M] at hsum
        push_cast at hsum
        nlinarith
      simp only [aF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
      rw [mul_mul_mul_comm, ← Real.exp_add, sq]
      exact mul_le_mul (mul_le_mul (hΛ _ h₁) (hΛ _ h₂) ArithmeticFunction.vonMangoldt_nonneg
        (Nat.cast_nonneg _)) (Real.exp_le_exp.mpr hxsum) (Real.exp_pos _).le (by positivity)
    · simp only [norm_zero]
      positivity
  have hbound (n : ℤ) (hn : (M : ℤ) < n) : ‖coeff n‖ ≤ 1 := by
    have hcard : (S.card : ℝ) ≤ (2 * (X : ℝ)^2)^2 := by
      simp only [S, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (one_le_pow₀ hx1 : 1 ≤ X ^ 2)
      dsimp [M] at *
      push_cast at *
      nlinarith [sq_nonneg ((X : ℝ)^2 - 1)]
    calc
      _ ≤ ∑ p ∈ S, ‖if n = (p.1 : ℤ) + p.2 then aF X p.1 * aF X p.2 else 0‖ := by
        rw [hcoeff]; exact norm_sum_le _ _
      _ ≤ ∑ _p ∈ S, (M : ℝ)^2 * Real.exp (-X) := Finset.sum_le_sum (hterm n hn)
      _ = (S.card : ℝ) * ((M : ℝ)^2 * Real.exp (-X)) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (by
        dsimp [M]; push_cast
        nlinarith only [hx8])
  change (∑' n : ℤ, if (M : ℤ) < n then ‖coeff n‖^2 else 0) ≤ _
  rw [tsum_eq_sum (s := T) (fun n hn => by
    by_cases h : (M : ℤ) < n
    · have h' : 2 * (M : ℤ) < n := by
        simpa [T, h] using hn
      simp [h, hzero n h']
    · simp [h])]
  calc
    _ ≤ ∑ _n ∈ T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have h := (Finset.mem_Ioc.mp hn).1
      rw [ite_eq_left h]
      nlinarith [hbound n h, norm_nonneg (coeff n),
        mul_nonneg (sub_nonneg.mpr (hbound n h)) (add_nonneg (norm_nonneg (coeff n)) zero_le_one)]
    _ = (X : ℝ)^2 := by
      have hc : T.card = M := by simp [T, Int.card_Ioc, two_mul]
      simp [hc, M]
    _ ≤ _ := by
      rw [one_mul, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1r
      norm_num

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

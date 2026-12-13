import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.PNTSieve.BrunTitchmarsh

/-!
Elementary minor arc inputs. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Perelli Pintz 1993 page 44 display 3. Bound the prime contribution
by the Brun Titchmarsh sieve and the remaining prime powers by Chebyshev. -/
theorem leaf_B1_bt_proved :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      (∑ h ∈ kRange (N - Y) Y, Λ h) ≤ c * Y ∧
      (∑ j ∈ kRange 0 Y, Λ j) ≤ c * Y := by
  have hbt (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
      (((Icc ⌈x⌉₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) ≤
        2 * y / Real.log z + 6 * z * (1 + Real.log z) ^ 3 :=
    LeanLab.PNTSieve.BrunTitchmarsh.primesBetween_le x y z hx hy hz
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let M := Real.log 4 + 4
  have hM : 0 < M := by dsimp [M]; positivity
  let C := 6152 + |K| + 2 * M
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ε hε => ⟨16, ?_⟩⟩
  intro N Y hN hNY hYN
  have hN0 : 0 ≤ N := by linarith
  have hroot : Real.sqrt N ≤ Y := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
      (show 1 / 2 ≤ 7 / 12 + ε by linarith)).trans hNY
  have hY4 : 4 ≤ Y := by
    have ht := Real.sqrt_le_sqrt hN
    norm_num at ht
    exact ht.trans hroot
  have hY : 0 < Y := by linarith
  let S := kRange (N - Y) Y
  have hS : S ⊆ Ioc 0 ⌊N⌋₊ := by
    intro n hn
    have hn' := (mem_filter.mp hn).2
    have hp : 0 < n := by
      have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (sub_nonneg.mpr hYN) hn'.1
      exact Nat.cast_pos.mp hn0
    exact mem_Ioc.mpr ⟨hp, Nat.le_floor (by linarith [hn'.2] : (n : ℝ) ≤ N)⟩
  have hC₁ : 6152 + |K| ≤ C := by dsimp [C]; linarith
  have hC₂ : 2 * M ≤ C := by dsimp [C]; linarith [abs_nonneg K]
  constructor
  · change ∑ n ∈ S, Λ n ≤ C * Y
    by_cases hleft : 0 < N - Y
    · let z := Real.sqrt Y
      let L := Real.log z
      have hz1 : 1 < z := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by linarith)
      have hL : 0 < L := Real.log_pos hz1
      have hlogN : Real.log N ≤ 4 * L := by
        have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith : 0 < N)) hroot
        rw [Real.log_sqrt hN0] at h
        have he : L = Real.log Y / 2 := Real.log_sqrt hY.le
        linarith
      have hsieve := hbt (N - Y) Y z hleft hY hz1
      rw [sub_add_cancel] at hsieve
      have hprimes : ((S.filter Nat.Prime).card : ℝ) ≤ 2 * Y / L + 6 * z * (1 + L) ^ 3 := by
        refine le_trans (b := (((Icc ⌈N - Y⌉₊ ⌊N⌋₊).filter Nat.Prime).card : ℝ)) ?_ hsieve
        have hsub : S.filter Nat.Prime ⊆ (Icc ⌈N - Y⌉₊ ⌊N⌋₊).filter Nat.Prime := by
          intro n hn
          obtain ⟨hnS, hnp⟩ := mem_filter.mp hn
          have hnLeft := (mem_filter.mp hnS).2.1
          exact mem_filter.mpr
            ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hnLeft.le, (mem_Ioc.mp (hS hnS)).2⟩, hnp⟩
        exact_mod_cast card_le_card hsub
      have hLog : (1 + L) ^ 4 ≤ 256 * z := by
        have he := Real.add_one_le_exp (L / 4)
        have hlo : 0 ≤ 1 + L / 4 := by linarith
        have hzexp : Real.exp (L / 4) ^ 4 = z := by
          rw [← Real.exp_nat_mul]
          change Real.exp (4 * (L / 4)) = z
          rw [show (4 : ℝ) * (L / 4) = L by ring, Real.exp_log (by linarith)]
        calc
          _ ≤ (4 * (1 + L / 4)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = 256 * (1 + L / 4) ^ 4 := by ring
          _ ≤ _ := by
            rw [← hzexp]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo (by linarith) 4) (by norm_num)
      have hweighted : ∑ n ∈ S.filter Nat.Prime, Λ n ≤ 6152 * Y := by
        have hsq : z * z = Y := Real.mul_self_sqrt hY.le
        have herr : (1 + L) ^ 3 * L ≤ 256 * z := by
          calc
            _ ≤ (1 + L) ^ 3 * (1 + L) := by gcongr; linarith
            _ = (1 + L) ^ 4 := by ring
            _ ≤ _ := hLog
        calc
          _ ≤ ∑ _n ∈ S.filter Nat.Prime, 4 * L := by
            apply sum_le_sum
            intro n hn
            obtain ⟨hnS, hnp⟩ := mem_filter.mp hn
            rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
            exact (Real.log_le_log (by exact_mod_cast hnp.pos)
              ((mem_filter.mp hnS).2.2.trans_eq (sub_add_cancel N Y))).trans hlogN
          _ = ((S.filter Nat.Prime).card : ℝ) * (4 * L) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 * Y / L + 6 * z * (1 + L) ^ 3) * (4 * L) :=
            mul_le_mul_of_nonneg_right hprimes (by positivity)
          _ = 8 * Y + 24 * z * ((1 + L) ^ 3 * L) := by field_simp; ring
          _ ≤ 8 * Y + 24 * z * (256 * z) := by gcongr
          _ = _ := by linear_combination (6144 : ℝ) * hsq
      have htail : ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n ≤ |K| * Y := by
        have hsub := filter_subset_filter (p := fun n : ℕ => ¬ n.Prime) hS
        calc
          _ ≤ ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          _ = Chebyshev.psi N - Chebyshev.theta N := (Chebyshev.psi_sub_theta_eq_sum_not_prime N).symm
          _ ≤ K * Real.sqrt N := hK N
          _ ≤ |K| * Y := by gcongr; exact le_abs_self _
      rw [← sum_filter_add_sum_filter_not S Nat.Prime]
      exact (add_le_add hweighted htail).trans (by
        convert mul_le_mul_of_nonneg_right hC₁ hY.le using 1
        ring)
    · have hle : N ≤ Y := by linarith
      calc
        _ ≤ Chebyshev.psi N :=
          sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ M * N := Chebyshev.psi_le_const_mul_self hN0
        _ ≤ M * Y := mul_le_mul_of_nonneg_left hle hM.le
        _ ≤ C * Y := mul_le_mul_of_nonneg_right (by linarith) hY.le
  · have hsub : kRange 0 Y ⊆ Ioc 0 ⌊Y⌋₊ := by
      intro n hn
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨Nat.cast_pos.mp h₁, Nat.le_floor (by simpa only [zero_add] using h₂)⟩
    calc
      _ ≤ Chebyshev.psi Y :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ M * Y := Chebyshev.psi_le_const_mul_self hY.le
      _ ≤ C * Y := mul_le_mul_of_nonneg_right (by linarith) hY.le

end LeanLab.Halupczok2012.Split398aMinor

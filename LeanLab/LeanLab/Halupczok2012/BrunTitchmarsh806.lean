import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491

/-!
The short interval upper bound used by Perelli and Pintz 1993 on page 44.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF: Perelli and Pintz 1993 page 44 display 3. The weighted short
interval bound follows from the proved Brun Titchmarsh prime count
and the Mathlib bound for prime powers. Class EASY. -/
theorem leaf_B1_bt_proved : type_of% leaf_B1_bt := by
  obtain ⟨K, hK, hcount⟩ := LeanLab.Linnik1951.brun_titchmarsh_interval1129
  obtain ⟨P, hP⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let c := 4 * K + max P 0 + (Real.log 4 + 4)
  have hc : 0 < c := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp [c]
    positivity
  refine ⟨c, hc, fun ε hε => ⟨4, ?_⟩⟩
  intro N Y hN hY hYN
  have hNpos : 0 < N := by linarith
  have hNneg : 0 ≤ N := by linarith
  have hNsub : 0 ≤ N - Y := sub_nonneg.mpr hYN
  have hroot : Real.sqrt N ≤ Y := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (show (1 / 2 : ℝ) ≤ 7 / 12 + ε by linarith)).trans hY
  have hY2 : 2 ≤ Y :=
    (show (2 : ℝ) ≤ Real.sqrt N from (Real.le_sqrt (by norm_num) hNneg).mpr (by linarith)).trans hroot
  have hY0 : 0 ≤ Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlog : Real.log N ≤ 2 * Real.log Y := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hroot
    rw [Real.log_sqrt hNneg] at h
    linarith
  let u := ⌊N - Y⌋₊
  let H := ⌈Y⌉₊ + 1
  have hHY : Y ≤ (H : ℝ) := by
    dsimp [H]
    push_cast
    linarith [Nat.le_ceil Y]
  have hH2 : 2 ≤ H := by exact_mod_cast hY2.trans hHY
  have hHle : (H : ℝ) ≤ 2 * Y := by
    dsimp [H]
    push_cast
    linarith [Nat.ceil_lt_add_one hY0]
  have hlogH : Real.log Y ≤ Real.log H := Real.log_le_log (by linarith) hHY
  have hwin : kRange (N - Y) Y ⊆ Icc u (u + H) := by
    intro n hn
    obtain ⟨_, hleft, hright⟩ := mem_filter.mp hn
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hNsub).mpr hleft |>.le
    · have hu := Nat.lt_floor_add_one (N - Y)
      have hYceil := Nat.le_ceil Y
      dsimp [u, H]
      exact_mod_cast (show (n : ℝ) ≤ ((⌊N - Y⌋₊ : ℕ) : ℝ) + ((⌈Y⌉₊ : ℕ) : ℝ) + 1 by linarith)
  have hglobal {x l : ℝ} (hx : 0 ≤ x) (hxt : x + l ≤ N) :
      kRange x l ⊆ Ioc 0 ⌊N⌋₊ := by
    intro n hn
    obtain ⟨_, hleft, hright⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨Nat.cast_pos.mp (hx.trans_lt hleft), (Nat.le_floor_iff hNneg).mpr (hright.trans hxt)⟩
  have hNmem : kRange (N - Y) Y ⊆ Ioc 0 ⌊N⌋₊ := hglobal hNsub (by linarith)
  have hshortCount :
      (((kRange (N - Y) Y).filter Nat.Prime).card : ℝ) ≤ 2 * K * Y / Real.log Y := by
    calc
      _ ≤ (((Icc u (u + H)).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hwin)
      _ ≤ K * (H : ℝ) / Real.log H := hcount u H hH2
      _ ≤ K * (H : ℝ) / Real.log Y :=
        div_le_div_of_nonneg_left (by positivity) hlogY hlogH
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hlogY.le
        nlinarith [mul_le_mul_of_nonneg_left hHle hK.le]
  have hsumPrime :
      (∑ n ∈ (kRange (N - Y) Y).filter Nat.Prime, Λ n) ≤ 4 * K * Y := by
    calc
      _ ≤ ∑ _n ∈ (kRange (N - Y) Y).filter Nat.Prime, Real.log N := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hwin, hp⟩ := mem_filter.mp hn
        obtain ⟨_, _, hright⟩ := mem_filter.mp hwin
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by linarith)
      _ = (((kRange (N - Y) Y).filter Nat.Prime).card : ℝ) * Real.log N := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * K * Y / Real.log Y) * (2 * Real.log Y) :=
        mul_le_mul hshortCount hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by field_simp; ring
  have hsumRest :
      (∑ n ∈ (kRange (N - Y) Y).filter (fun n => ¬ n.Prime), Λ n) ≤ max P 0 * Y := by
    have hdiff :
        (∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n) =
          Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi, Chebyshev.theta]
      conv_rhs => rw [← sum_filter_add_sum_filter_not (p := Nat.Prime) (s := Ioc 0 ⌊N⌋₊)]
      have he :
          (∑ n ∈ (Ioc 0 ⌊N⌋₊).filter Nat.Prime, Λ n) =
            ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter Nat.Prime, Real.log n :=
        sum_congr rfl (fun n hn => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2)
      rw [he]
      ring
    calc
      _ ≤ ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hNmem) (fun n _ _ => by simp)
      _ = Chebyshev.psi N - Chebyshev.theta N := hdiff
      _ ≤ P * Real.sqrt N := hP N
      _ ≤ max P 0 * Y := mul_le_mul (le_max_left _ _) hroot (Real.sqrt_nonneg _) (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rw [← sum_filter_add_sum_filter_not (p := Nat.Prime)]
    exact (add_le_add hsumPrime hsumRest).trans (by
      dsimp [c]
      nlinarith [mul_nonneg hY0 (show 0 ≤ Real.log 4 + 4 by positivity)])
  · have hsub : kRange 0 Y ⊆ Ioc 0 ⌊Y⌋₊ := by
      intro n hn
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨Nat.cast_pos.mp hlo, (Nat.le_floor_iff hY0).mpr (by simpa using hhi)⟩
    calc
      _ ≤ Chebyshev.psi Y :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by simp)
      _ ≤ (Real.log 4 + 4) * Y := Chebyshev.psi_le_const_mul_self hY0
      _ ≤ c * Y := by
        dsimp [c]
        nlinarith [mul_nonneg hK.le hY0, mul_nonneg (le_max_right P 0) hY0]

end LeanLab.Halupczok2012.Split398aMinor

/-
P0069 page 43 display 5.2. The very short prefix range of the lower weight.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp514a
import LeanLab.HeathBrown1985.DivisorEps

namespace LeanLab.BHP1997.Task876

open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open Filter MeasureTheory

/-- At most the fourth root of Y terms of the raw lower weight over J
give a weighted second moment on a height interval inside minus Y to Y
bounded by Y over T squared with every fixed log power saved.
This is the very short prefix case of the scale in display 5.2. -/
theorem rawLower_small_support_kernel_mean_square {ε : ℝ} (hε : 0 < ε)
    (A : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
      (S : Finset ℕ), S ⊆ rightInterval ε x →
      (S.card : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) →
      ∀ {T a b : ℝ}, 0 < T → -(x ^ (11 / 20 + ε)) ≤ a → b ≤ x ^ (11 / 20 + ε) →
      (∫ t in a..b,
        ‖∑ m ∈ S, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) := by
  obtain ⟨D, hD, hdiv⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow 40 (by decide)
  let K := 3 * D ^ 4
  have hK : 0 ≤ K := by positivity
  have he : 0 < 11 / 20 + ε := by linarith
  have hpower : 0 < (11 / 20 + ε) * (3 / 10) := mul_pos he (by norm_num)
  have hlittle := (isLittleO_log_rpow_rpow_atTop A hpower).bound (show (0 : ℝ) < 1 by norm_num)
  have hlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧
      Real.log x ^ A ≤ (x ^ (11 / 20 + ε)) ^ (3 / 10 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hlittle] with x hx hb
    have hx0 : 0 ≤ x := by linarith
    have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul, Real.rpow_mul hx0] at hb
    exact ⟨hx, hb⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp hlarge
  refine ⟨max X (2 * K ^ 2), ?_⟩
  intro x hx q χ S hS hcard T a b hT ha hb
  obtain ⟨hx2, hlog⟩ := hX x ((le_max_left _ _).trans hx)
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hC : 0 ≤ max X (2 * K ^ 2) := (by positivity : 0 ≤ 2 * K ^ 2).trans (le_max_right _ _)
  set G := fun t : ℝ => ∑ m ∈ S, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  change (∫ t in a..b, ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
    max X (2 * K ^ 2) * (Y / T ^ 2) * Real.log x ^ (-A)
  have hterm (m : ℕ) (hm : m ∈ S) (t : ℝ) :
      ‖(rawLower ε x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ K * Y ^ (-(2 / 5 : ℝ)) := by
    have hmfloor : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp (hS hm)).1
    have hm1 : 1 ≤ m := by omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmY : Y < (m : ℝ) := Nat.lt_of_floor_lt hmfloor
    have hcoeff : ‖(rawLower ε x m : ℂ) * χ (m : ZMod q)‖ ≤ K * (m : ℝ) ^ (1 / 10 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |rawLower ε x m| * ‖χ (m : ZMod q)‖ ≤ |rawLower ε x m| :=
          mul_le_of_le_one_right (abs_nonneg _) (DirichletCharacter.norm_le_one χ _)
        _ ≤ 3 * (m.divisors.card : ℝ) ^ 4 := abs_rawLower_le ε x m
        _ ≤ 3 * (D * (m : ℝ) ^ ((40 : ℝ)⁻¹)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hdiv m hm1) _) (by norm_num)
        _ = K * (m : ℝ) ^ (1 / 10 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((40 : ℝ)⁻¹)) 4,
            ← Real.rpow_mul hm0.le]
          norm_num [K, mul_assoc]
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
    rw [norm_div, ← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm0, hre]
    calc
      _ ≤ K * (m : ℝ) ^ (1 / 10 : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hcoeff (Real.rpow_nonneg hm0.le _)
      _ = K * (m : ℝ) ^ (-(2 / 5 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub hm0]
        norm_num
      _ ≤ K * Y ^ (-(2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hY hmY.le (by norm_num)) hK
  have hG (t : ℝ) : ‖G t‖ ≤ K * Y ^ (-(3 / 20 : ℝ)) := calc
    _ ≤ ∑ m ∈ S, ‖(rawLower ε x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ S, K * Y ^ (-(2 / 5 : ℝ)) :=
      Finset.sum_le_sum fun m hm => hterm m hm t
    _ = (S.card : ℝ) * (K * Y ^ (-(2 / 5 : ℝ))) := by simp [nsmul_eq_mul]
    _ ≤ Y ^ (1 / 4 : ℝ) * (K * Y ^ (-(2 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = K * Y ^ (-(3 / 20 : ℝ)) := by
      rw [← mul_assoc, mul_comm (Y ^ (1 / 4 : ℝ)) K, mul_assoc, ← Real.rpow_add hY]
      norm_num
  have hGsq (t : ℝ) : ‖G t‖ ^ 2 ≤ K ^ 2 * Y ^ (-(3 / 10 : ℝ)) := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hG t) 2
    have hp : (Y ^ (-(3 / 20 : ℝ))) ^ 2 = Y ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]
      norm_num
    rwa [mul_pow, hp] at hs
  have habsorb : Y ^ (7 / 10 : ℝ) ≤ Y * Real.log x ^ (-A) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL A)).2
    calc
      _ ≤ Y ^ (7 / 10 : ℝ) * Y ^ (3 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hY.le _)
      _ = Y := by rw [← Real.rpow_add hY]; norm_num
  by_cases hab : a ≤ b
  · have hM : 0 ≤ K ^ 2 * Y ^ (-(3 / 10 : ℝ)) / T ^ 2 := by positivity
    have hpoint (t : ℝ) : ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) ≤
        K ^ 2 * Y ^ (-(3 / 10 : ℝ)) / T ^ 2 := by
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hT)
        (le_add_of_nonneg_right (sq_nonneg t))).trans
        (div_le_div_of_nonneg_right (hGsq t) (sq_nonneg T))
    have hYpow : Y * Y ^ (-(3 / 10 : ℝ)) = Y ^ (7 / 10 : ℝ) := calc
      _ = Y ^ (1 : ℝ) * Y ^ (-(3 / 10 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hY]; norm_num
    calc
      _ ≤ (b - a) * (K ^ 2 * Y ^ (-(3 / 10 : ℝ)) / T ^ 2) :=
        by
          by_cases hi : IntervalIntegrable (fun t => ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2)) volume a b
          · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
              intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
                (fun t _ => hpoint t)
          · rw [intervalIntegral.integral_undef hi]
            exact mul_nonneg (sub_nonneg.mpr hab) hM
      _ ≤ (2 * Y) * (K ^ 2 * Y ^ (-(3 / 10 : ℝ)) / T ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
      _ = (2 * K ^ 2) * (Y ^ (7 / 10 : ℝ) / T ^ 2) := by rw [← hYpow]; ring
      _ ≤ max X (2 * K ^ 2) * ((Y * Real.log x ^ (-A)) / T ^ 2) := by
        gcongr
        exact le_max_right _ _
      _ = _ := by ring
  · rw [intervalIntegral.integral_symm b a]
    exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg (le_of_not_ge hab)
      (fun t _ => by positivity))).trans (by positivity)

/-- Display 5.2 for prefixes with at most the fourth root of Y terms.
The proof uses the full endpoint integrals of the sealed prefix statement. -/
theorem rawLower_short_prefix52 {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i : ℕ, ((i - ⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  obtain ⟨K, hK⟩ := rawLower_small_support_kernel_mean_square hε A
  set C := max (max K 1) (2 * K)
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ i hi
  have hxK : K ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx1 : 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  set Y := x ^ (11 / 20 + ε)
  set T := Y / ((q : ℝ) * sieveQ ε x)
  set U := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  set S := (rightInterval ε x).filter (fun m => m ≤ i)
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hU : 0 < U := Real.exp_pos _
  have hq0 : 0 < q := by omega
  have hQ0 : 0 < sieveQ ε x := hq0.trans_le hqQ
  have hT : 0 < T := div_pos hY (by positivity)
  have hcard : (S.card : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    have he : S ⊆ Finset.Ioc ⌊Y⌋₊ i := by
      intro m hm
      have ⟨hJ, hi'⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hJ).1, hi'⟩
    have hm := Finset.card_le_card he
    rw [Nat.card_Ioc] at hm
    exact (Nat.cast_le.mpr hm).trans hi
  have hS : S ⊆ rightInterval ε x := Finset.filter_subset _ _
  have hminus := hK x hxK q 1 S hS hcard (T := T) (a := -Y) (b := -U) hT
    le_rfl (by linarith)
  have hplus := hK x hxK q 1 S hS hcard (T := T) (a := U) (b := Y) hT
    (by linarith) le_rfl
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  calc
    _ ≤ K * (Y / T ^ 2) * Real.log x ^ (-A) + K * (Y / T ^ 2) * Real.log x ^ (-A) :=
      add_le_add hminus hplus
    _ = (2 * K) * (Y / T ^ 2) * Real.log x ^ (-A) := by ring
    _ ≤ C * (Y / T ^ 2) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hL

end LeanLab.BHP1997.Task876

import LeanLab.LanguascoPintzZaccagnini2007.HuxleyContour901
import LeanLab.LanguascoPintzZaccagnini2007.HuxleyResidue901

/-!
Huxley 1972 pages 166 and 167. The short-height exclusion and the block test.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex Real Finset
open scoped ArithmeticFunction.Moebius

/-- Huxley 1972 pages 166 and 167, displays 3.8 to 3.15. For a zero
outside the short height range, either the shifted integral is large or
one block of a partition of the truncated series exceeds the detector threshold. -/
theorem huxley_detector_dichotomy901 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (block : ℕ → ι) (T Y : ℝ) (hT : 2 ≤ T)
    (hY : 8 ≤ Y) (hYT : Y ≤ T ^ 2) (X : ℕ) (hX : 1 ≤ X) (hXY : (X : ℝ) ≤ Y)
    (ρ : ℂ) (hρ : riemannZeta ρ = 0) (hβ : 5 / 6 ≤ ρ.re)
    (ht : 100 * Real.log T ≤ |ρ.im|) (hcard : (S.card : ℝ) ≤ 2 * Real.log T)
    (hcover : ∀ n ∈ Finset.Ioc X ⌊100 * Real.log T * Y⌋₊, block n ∈ S) :
    let M (s : ℂ) := ∑ m ∈ Finset.Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-s)
    let F (w : ℂ) := riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Gamma w
    1 / 3 < ‖VerticalIntegral' F (1 / 2 - ρ.re)‖ ∨
      ∃ j ∈ S, (6 * Real.log T)⁻¹ <
        ‖∑ n ∈ (Finset.Ioc X ⌊100 * Real.log T * Y⌋₊).filter (fun n => block n = j),
          (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) *
            (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ := by
  intro M F
  let K := 100 * Real.log T * Y
  let J := Finset.Ioc X ⌊K⌋₊
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)
  let u (n : ℕ) : ℂ := b n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  let v (j : ι) : ℂ := ∑ n ∈ J.filter (fun n => block n = j), u n
  let E : ℂ := ∑' n : ℕ, if K < n then u n else 0
  let I₀ := VerticalIntegral' F (1 / 2 - ρ.re)
  let R := M 1 * (Y : ℂ) ^ (1 - ρ) * Gamma (1 - ρ)
  have hY₀ : 0 < Y := by linarith
  have hL : 1 / 2 ≤ Real.log T := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT]
  have hK : (X : ℝ) ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ Real.log T - 1 / 2 by linarith) (show 0 ≤ Y by linarith)]
  have hJ (n : ℕ) : n ∈ J ↔ X < n ∧ (n : ℝ) ≤ K := by
    simp only [J, Finset.mem_Ioc, Nat.le_floor_iff (Nat.cast_nonneg X |>.trans hK)]
  have hsource := huxley_shifted_detector_identity901 X hX Y hY₀ ρ hρ hβ
  change (Real.exp (-1 / Y) : ℂ) + (∑' n : ℕ, if X < n then u n else 0) = I₀ + R at hsource
  have hsplit (n : ℕ) :
      (if X < n then u n else 0) = (if n ∈ J then u n else 0) + (if K < n then u n else 0) := by
    simp only [hJ]
    by_cases hn : X < n
    · by_cases hnK : (n : ℝ) ≤ K
      · simp [hn, hnK, not_lt_of_ge hnK]
      · simp [hn, hnK, lt_of_not_ge hnK]
    · have h : (n : ℝ) ≤ X := Nat.cast_le.mpr (le_of_not_gt hn)
      simp [hn, not_lt_of_ge (h.trans hK)]
  have hhead : Summable (fun n : ℕ => if n ∈ J then u n else 0) :=
    summable_of_ne_finset_zero (fun n hn => ite_eq_right hn)
  have htail : Summable (fun n : ℕ => if K < n then u n else 0) := by
    have hy : 0 < 1 / Y := one_div_pos.mpr hY₀
    apply Summable.of_norm_bounded
      (by simpa only [pow_one, mul_comm (-(1 / Y)), mul_neg, div_eq_mul_inv, one_mul] using
        (Real.summable_pow_mul_exp_neg_nat_mul 1 hy))
    intro n
    split_ifs with hn
    · have hnX : (X : ℝ) < n := hK.trans_lt hn
      have hn₁ : (1 : ℝ) ≤ n := (show (1 : ℝ) ≤ X by exact_mod_cast hX).trans hnX.le
      have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
      dsimp only [u]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.neg_re]
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith : -ρ.re ≤ 0)
      rw [show -(Y⁻¹) * (n : ℝ) = -(n : ℝ) / Y by rw [div_eq_mul_inv]; ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hpow).trans
          (huxley_mobius_coefficient_bound901 X n)) (Real.exp_nonneg _)
    · simpa only [norm_zero] using mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _)
  have hhead_total : (∑' n : ℕ, if n ∈ J then u n else 0) = ∑ n ∈ J, u n := by
    rw [tsum_eq_sum (s := J) (fun n hn => ite_eq_right hn)]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
  have hgroup : (∑ j ∈ S, v j) = ∑ n ∈ J, u n :=
    Finset.sum_fiberwise_of_maps_to hcover u
  simp_rw [hsplit] at hsource
  rw [hhead.tsum_add htail, hhead_total, ← hgroup, ← add_assoc] at hsource
  by_cases hI : 1 / 3 < ‖I₀‖
  · exact Or.inl hI
  · right
    have hβ₁ : ρ.re < 1 :=
      lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
    have hRs : ‖R‖ ≤ 1 / 10 := by
      apply (huxley_display38_901 T Y hT (by linarith) hYT (1 - ρ) (M 1)
        (by simp; linarith) (by simp; linarith) (by simpa)
        ((huxley_mobius_polynomial_bound901 X 1 (by norm_num)).trans hXY)).le
    have hEs : ‖E‖ ≤ 1 / 10 :=
      (huxley_display310_901 T Y hT (by linarith) hYT ρ (by linarith) X).le
    exact huxley_display315_901 S v (Real.log T) Y (by linarith) hY hcard I₀ R E
      (le_of_not_gt hI) hRs hEs hsource

#print axioms huxley_detector_dichotomy901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset Real

/-- Huxley 1972 page 167, the blocks before display 3.12. The truncated
range is covered by at most twice the logarithmic height in dyadic intervals,
with the left endpoint open and the right endpoint closed. -/
theorem huxley_dyadic_partition901 (X : ℕ) (L Y : ℝ) (hL : 100 ≤ L)
    (hY : 1 ≤ Y) (hYL : log Y ≤ L / 2) :
    ∃ (J : Finset ℤ) (b : ℕ → ℤ), (J.card : ℝ) ≤ 2 * L ∧
      ∀ n ∈ Finset.Ioc X ⌊100 * L * Y⌋₊, b n ∈ J ∧
        (2 : ℝ) ^ ((b n : ℝ) - 1) * Y < n ∧ (n : ℝ) ≤ (2 : ℝ) ^ (b n : ℝ) * Y := by
  let F := -log Y / log 2
  let G := log (100 * L) / log 2
  let J := Icc (⌈F⌉ : ℤ) (⌈G⌉ : ℤ)
  let b (n : ℕ) : ℤ := ⌈log ((n : ℝ) / Y) / log 2⌉
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := by linarith
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hbase : 0 ≤ log (100 * L) := log_nonneg (by linarith)
  have hlogY : 0 ≤ log Y := log_nonneg hY
  have hFG : F ≤ G := div_le_div_of_nonneg_right (by linarith) hlog₂.le
  have hcard : (J.card : ℝ) = (⌈G⌉ : ℤ) + 1 - (⌈F⌉ : ℤ) := by
    have h : (J.card : ℤ) = (⌈G⌉ : ℤ) + 1 - (⌈F⌉ : ℤ) :=
      Int.card_Icc_of_le _ _ (Int.ceil_mono hFG |>.trans (by omega))
    exact_mod_cast h
  have h100 : log (100 * L) ≤ L / 4 := by
    have h800 : log 800 ≤ 10 := by
      have hh := log_le_log (by norm_num : (0 : ℝ) < 800) (by norm_num : (800 : ℝ) ≤ 2 ^ 10)
      rw [log_pow] at hh
      norm_num at hh
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he : 100 * L = 800 * (L / 8) := by ring
    rw [he, log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < L / 8)]
  have hquot : (log (100 * L) + log Y) / log 2 ≤ (3 / 2) * L := by
    apply (div_le_iff₀ hlog₂).mpr
    have hhalf : (1 / 2 : ℝ) ≤ log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hl := mul_le_mul_of_nonneg_right hhalf hL0.le
    nlinarith
  have hgap : G - F = (log (100 * L) + log Y) / log 2 := by dsimp [F, G]; ring
  refine ⟨J, b, ?_, ?_⟩
  · rw [hcard]
    linarith [Int.le_ceil F, Int.ceil_lt_add_one G, hgap, hquot]
  · intro n hn
    obtain ⟨hnX, hnB⟩ := Finset.mem_Ioc.mp hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hpos : 0 < (n : ℝ) / Y := div_pos hn0 hY0
    have hbound : (n : ℝ) / Y ≤ 100 * L := (div_le_iff₀ hY0).mpr
      ((Nat.le_floor_iff (by positivity : 0 ≤ 100 * L * Y)).mp hnB)
    have hlo : F ≤ log ((n : ℝ) / Y) / log 2 := by
      apply div_le_div_of_nonneg_right _ hlog₂.le
      rw [log_div hn0.ne' hY0.ne']
      linarith [log_nonneg hn1]
    have hhi := div_le_div_of_nonneg_right (log_le_log hpos hbound) hlog₂.le
    refine ⟨Finset.mem_Icc.mpr ⟨Int.ceil_mono hlo, Int.ceil_mono hhi⟩, ?_, ?_⟩
    · apply (lt_div_iff₀ hY0).mp
      apply (log_lt_log_iff (by positivity) hpos).mp
      rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
      have hc := Int.ceil_lt_add_one (log ((n : ℝ) / Y) / log 2)
      have hl : (b n : ℝ) - 1 < log ((n : ℝ) / Y) / log 2 := by
        dsimp [b]
        linarith
      exact (lt_div_iff₀ hlog₂).mp hl
    · apply (div_le_iff₀ hY0).mp
      apply (log_le_log_iff hpos (by positivity)).mp
      rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_iff₀ hlog₂).mp (Int.le_ceil (log ((n : ℝ) / Y) / log 2))

#print axioms huxley_dyadic_partition901

end LeanLab.LPZ2007

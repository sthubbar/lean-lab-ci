import LeanLab.LPZ2007.GrahamCoprimeError
import LeanLab.LPZ2007.GrahamTotientHarmonic
import Mathlib.Data.Nat.Log

/-!
The small product argument in Graham 1978, pages 89 to 90.
AI wrote this Lean code. Goldbach is open.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace LeanLab.LPZ2007.SplitDensity837

/-- The inverse squared logarithmic weight turns a linear partial sum
bound into a uniform bound. Graham 1978, pages 89 to 90, display 18. -/
theorem graham_dyadic_log_weight {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, 0 ≤ f n) (hpartial : ∀ m : ℕ, (∑ n ∈ Icc 1 m, f n) ≤ C * m)
    {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Icc 1 ⌊Z⌋₊, f n / (n * Real.log (2 * Z / n) ^ 2)) ≤
      (2 * C / Real.log 2 ^ 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
  let m := ⌊Z⌋₊
  let S := Icc 1 m
  let K (n : ℕ) := Nat.log 2 (m / n)
  let T := S.image K
  let W (n : ℕ) := f n / (n * Real.log (2 * Z / n) ^ 2)
  have hm : (1 : ℕ) ≤ m := Nat.le_floor (by simpa using hZ)
  have hmP : (0 : ℝ) < m := by exact_mod_cast hm
  have hmZ : (m : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrow (k : ℕ) :
      (∑ n ∈ S.filter (fun n => K n = k), W n) ≤
        (2 * C / Real.log 2 ^ 2) * ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
    let A := (2 : ℝ) ^ (k + 1) / ((m : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hin (n : ℕ) (hn : n ∈ S.filter (fun n => K n = k)) :
        (2 : ℕ) ^ k ≤ m / n ∧ m / n < (2 : ℕ) ^ (k + 1) := by
      obtain ⟨hmem, hK⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hmem
      have hd : 0 < m / n := Nat.div_pos hn₂ hn₁
      exact ⟨hK ▸ Nat.pow_log_le_self 2 hd.ne', hK ▸ Nat.lt_pow_succ_log_self (by decide) (m / n)⟩
    have hterm (n : ℕ) (hn : n ∈ S.filter (fun n => K n = k)) : W n ≤ A * f n := by
      obtain ⟨hbot, htop⟩ := hin n hn
      have hnP : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1
      have hleft : (2 : ℝ) ^ k ≤ Z / n :=
        (show (2 : ℝ) ^ k ≤ ((m / n : ℕ) : ℝ) by exact_mod_cast hbot).trans
          (Nat.cast_div_le.trans (div_le_div_of_nonneg_right hmZ hnP.le))
      have hright : (m : ℝ) < (2 : ℝ) ^ (k + 1) * (n : ℝ) := by
        have hnN : 0 < n := by exact_mod_cast hnP
        exact_mod_cast (Nat.div_lt_iff_lt_mul hnN).mp htop
      have hlower : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * Z / n) := by
        have hpow : (2 : ℝ) ^ (k + 1) ≤ 2 * Z / n := by
          rw [pow_succ, mul_comm _ (2 : ℝ), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hleft (by norm_num)
        simpa only [Real.log_pow] using Real.log_le_log
          (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
      have hkl : 0 < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
      have hlog : 0 < Real.log (2 * Z / n) := hkl.trans_le hlower
      have hh : ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
          (n : ℝ) * Real.log (2 * Z / n) ^ 2 := by
        gcongr
        exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hright.le)
      have hP : 0 < ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by
        positivity
      calc
        W n ≤ f n / (((m : ℝ) / (2 : ℝ) ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) :=
          div_le_div_of_nonneg_left (hf n) hP hh
        _ = A * f n := by
          dsimp [A]
          rw [div_mul_eq_mul_div, div_div_eq_mul_div]
          ring
    have hsub : S.filter (fun n => K n = k) ⊆ Icc 1 (m / (2 : ℕ) ^ k) := by
      intro n hn
      have hn₁ := (mem_Icc.mp (mem_filter.mp hn).1).1
      have hl := (Nat.le_div_iff_mul_le hn₁).mp (hin n hn).1
      refine mem_Icc.mpr ⟨hn₁, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
      rwa [mul_comm]
    have hsum : (∑ n ∈ S.filter (fun n => K n = k), f n) ≤ C * ((m : ℝ) / (2 : ℝ) ^ k) := by
      calc
        _ ≤ ∑ n ∈ Icc 1 (m / (2 : ℕ) ^ k), f n :=
          sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hf i
        _ ≤ C * ((m / (2 : ℕ) ^ k : ℕ) : ℝ) := hpartial _
        _ ≤ C * ((m : ℝ) / (2 : ℝ) ^ k) := by
          gcongr
          exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := m) (n := (2 : ℕ) ^ k))
    calc
      _ ≤ ∑ n ∈ S.filter (fun n => K n = k), A * f n := sum_le_sum hterm
      _ ≤ A * (C * ((m : ℝ) / (2 : ℝ) ^ k)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsum hA
      _ = _ := by
        dsimp [A]
        rw [pow_succ]
        field_simp
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)⁻¹ ^ 2) 1).mpr
    rw [show (fun k : ℕ => (k : ℝ)⁻¹ ^ 2) = (fun k : ℕ => (k : ℝ) ^ (-(2 : ℝ))) by
      funext k
      rw [Real.rpow_neg (Nat.cast_nonneg _), show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, inv_pow]]
    exact Real.summable_nat_rpow.mpr (by norm_num)
  change (∑ n ∈ S, W n) ≤ _
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := K)
    (fun n hn => mem_image_of_mem K hn) W]
  calc
    _ ≤ ∑ k ∈ T, (2 * C / Real.log 2 ^ 2) * ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
      sum_le_sum fun k _ => hrow k
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum T fun _ _ => by positivity)
        (by positivity)

/-- The reciprocal sum over cutoff multiples separates the common divisor.
Graham 1978, page 89, before display 17. -/
theorem graham_log_weight_multiples {r : ℕ} (hr : 0 < r) (Z : ℝ) :
    (∑ d ∈ (Icc 1 ⌊Z⌋₊).filter (fun d => r ∣ d),
      (μ d : ℝ) * Real.log (Z / d) / d) =
      ((μ r : ℝ) / r) * ∑ j ∈ (Icc 1 ⌊Z / (r : ℝ)⌋₊).filter (fun j => j.Coprime r),
        (μ j : ℝ) / j * Real.log ((Z / r) / j) := by
  rw [Nat.floor_div_natCast]
  calc
    _ = ∑ j ∈ Icc 1 (⌊Z⌋₊ / r),
        (μ (r * j) : ℝ) * Real.log (Z / (r * j : ℕ)) / (r * j : ℕ) := by
      refine sum_nbij' (fun d => d / r) (fun j => r * j) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdI, hdr⟩ := mem_filter.mp hd
        have hdpos := (mem_Icc.mp hdI).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdpos hdr) hr,
          Nat.div_le_div_right (mem_Icc.mp hdI).2⟩
      · intro j hj
        obtain ⟨hj₀, hjm⟩ := mem_Icc.mp hj
        have hu := (Nat.le_div_iff_mul_le hr).mp hjm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hj₀, by simpa [Nat.mul_comm] using hu⟩,
          dvd_mul_right _ _⟩
      · intro d hd
        rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2]
      · intro j _
        exact Nat.mul_div_cancel_left _ hr
      · intro d hd
        rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2]
    _ = _ := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hc : j.Coprime r
      · rw [ite_eq_left hc, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm,
          Int.cast_mul, Nat.cast_mul, div_div]
        ring
      · have hz : μ (r * j) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            (fun h => hc (Nat.coprime_of_squarefree_mul h).symm)
        simp [hc, hz]

/-- Graham 1978, page 89, the diagonal form preceding display 17. -/
theorem graham_reciprocal_lcm_coprime {Z W : ℝ} (hZ : Z ≤ W) :
    (∑ d ∈ Icc 1 ⌊Z⌋₊, ∑ e ∈ Icc 1 ⌊W⌋₊,
      ((μ d : ℝ) * Real.log (Z / d)) * ((μ e : ℝ) * Real.log (W / e)) /
        (d.lcm e : ℕ)) =
      ∑ r ∈ Icc 1 ⌊Z⌋₊, ((μ r : ℝ) / r) ^ 2 * (r.totient : ℝ) *
        (∑ j ∈ (Icc 1 ⌊Z / (r : ℝ)⌋₊).filter (fun j => j.Coprime r),
          (μ j : ℝ) / j * Real.log ((Z / r) / j)) *
        (∑ j ∈ (Icc 1 ⌊W / (r : ℝ)⌋₊).filter (fun j => j.Coprime r),
          (μ j : ℝ) / j * Real.log ((W / r) / j)) := by
  rw [reciprocal_lcm_bilinear_eq_totient, min_eq_left (Nat.floor_mono hZ)]
  refine sum_congr rfl fun r hr => ?_
  have hrP := (mem_Icc.mp hr).1
  rw [graham_log_weight_multiples hrP, graham_log_weight_multiples hrP]
  ring

/-- The reciprocal least common multiple form has the squarefree
reciprocal totient sum as its main term. Graham 1978, pages 89 to 90,
displays 17 and 18. -/
theorem graham_reciprocal_lcm_mu_totient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z W : ℝ, 1 ≤ Z → Z ≤ W →
      |(∑ d ∈ Icc 1 ⌊Z⌋₊, ∑ e ∈ Icc 1 ⌊W⌋₊,
        ((μ d : ℝ) * Real.log (Z / d)) * ((μ e : ℝ) * Real.log (W / e)) /
          (d.lcm e : ℕ)) - ∑ r ∈ Icc 1 ⌊Z⌋₊, (μ r : ℝ) ^ 2 / r.totient| ≤ C := by
  obtain ⟨A, hA, hAall⟩ := graham_coprime_moebius_log_power_error 2 (by norm_num)
  let V (r : ℕ) := ∑ d ∈ r.divisors, (Real.sqrt (d : ℝ))⁻¹
  have hV₀ (r : ℕ) : 0 ≤ V r := sum_nonneg fun _ _ => by positivity
  let B := 2 * A + A ^ 2 / Real.log 2 ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let P := (∑' n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ) - 1)) ^ 3
  have hP : 0 ≤ P := pow_nonneg (tsum_nonneg fun _ => by positivity) _
  let U := (2 * P / Real.log 2 ^ 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2
  have hU : 0 ≤ U := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨B * U, mul_nonneg hB hU, ?_⟩
  intro Z W hZ hZW
  rw [graham_reciprocal_lcm_coprime hZW, ← sum_sub_distrib]
  let S (Y : ℝ) (r : ℕ) := ∑ j ∈ (Icc 1 ⌊Y / (r : ℝ)⌋₊).filter (fun j => j.Coprime r),
      (μ j : ℝ) / j * Real.log ((Y / r) / j)
  let Q (r : ℕ) := ((μ r : ℝ) / r) ^ 2 * (r.totient : ℝ)
  have hpoint (r : ℕ) (hr : r ∈ Icc 1 ⌊Z⌋₊) :
      |Q r * S Z r * S W r - (μ r : ℝ) ^ 2 / r.totient| ≤
        B * (V r ^ 2 / ((r : ℝ) * Real.log (2 * Z / r) ^ 2)) := by
    have hr₁ := (mem_Icc.mp hr).1
    have hrP : (0 : ℝ) < r := by exact_mod_cast hr₁
    have hrZ : (r : ℝ) ≤ Z := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hr).2
    have hZr : 1 ≤ Z / (r : ℝ) := by rw [le_div_iff₀ hrP, one_mul]; exact hrZ
    have hWr : 1 ≤ W / (r : ℝ) := by rw [le_div_iff₀ hrP, one_mul]; exact hrZ.trans hZW
    have htP : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr₁
    have htR : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    let t := (r : ℝ) / r.totient
    let L := Real.log (2 * Z / r)
    let D := A * V r / L ^ 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by rw [mul_div_assoc]; linarith)
    have hL : 0 < L := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hL2
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hZsum : |S Z r - t| ≤ D := by
      simpa [S, t, D, V, L, Real.rpow_natCast, mul_div_assoc] using hAall r (Nat.ne_of_gt hr₁) (Z / r) hZr
    have hWsum : |S W r - t| ≤ D := by
      have hWlog : L ≤ Real.log (2 * W / r) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hh : |S W r - t| ≤ A * V r / Real.log (2 * W / r) ^ 2 := by
        simpa [S, t, V, Real.rpow_natCast, mul_div_assoc] using hAall r (Nat.ne_of_gt hr₁) (W / r) hWr
      exact hh.trans (div_le_div_of_nonneg_left (mul_nonneg hA.le (hV₀ r))
        (sq_pos_of_pos hL) (by gcongr))
    have huv : |S Z r * S W r - t ^ 2| ≤ 2 * t * D + D ^ 2 := by
      have heq : S Z r * S W r - t ^ 2 =
          (S Z r - t) * t + t * (S W r - t) + (S Z r - t) * (S W r - t) := by ring
      rw [heq]
      calc
        _ ≤ |(S Z r - t) * t + t * (S W r - t)| + |(S Z r - t) * (S W r - t)| :=
          abs_add_le _ _
        _ ≤ |(S Z r - t) * t| + |t * (S W r - t)| + |(S Z r - t) * (S W r - t)| :=
          add_le_add_left (abs_add_le _ _) _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht, pow_two]
          nlinarith only [mul_le_mul_of_nonneg_right hZsum ht, mul_le_mul_of_nonneg_left hWsum ht,
            mul_le_mul hZsum hWsum (abs_nonneg _) hD]
    have hμ : |(μ r : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
    have hμ₂ : (μ r : ℝ) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using (pow_le_pow_left₀ (abs_nonneg _) hμ 2)
    have hQ : 0 ≤ Q r := by dsimp [Q]; positivity
    have hQt : Q r * t ≤ (r : ℝ)⁻¹ := by
      have h : Q r * t = (μ r : ℝ) ^ 2 * (r : ℝ)⁻¹ := by
        dsimp [Q, t]
        field_simp
      rw [h]
      exact mul_le_of_le_one_left (by positivity) hμ₂
    have hQ' : Q r ≤ (r : ℝ)⁻¹ := by
      have ht₁ : 1 ≤ t := (le_div_iff₀ htP).mpr (by simpa using htR)
      exact (le_mul_of_one_le_right hQ ht₁).trans hQt
    have hV₁ : 1 ≤ V r := by
      have h1 : 1 ∈ r.divisors := Nat.mem_divisors.mpr ⟨one_dvd r, (Nat.ne_of_gt hr₁)⟩
      have := single_le_sum (f := fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹)
        (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) h1
      simpa using this
    have hVL : V r ≤ V r ^ 2 := by nlinarith [mul_nonneg (hV₀ r) (sub_nonneg.mpr hV₁)]
    have hLogSq : Real.log 2 ^ 2 ≤ L ^ 2 := by gcongr
    have hmain : (μ r : ℝ) ^ 2 / r.totient = Q r * t ^ 2 := by
      dsimp [Q, t]
      field_simp
    rw [hmain, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hQ]
    calc
      _ ≤ Q r * (2 * t * D + D ^ 2) := mul_le_mul_of_nonneg_left huv hQ
      _ = 2 * (Q r * t) * D + Q r * D ^ 2 := by ring
      _ ≤ 2 * (r : ℝ)⁻¹ * D + (r : ℝ)⁻¹ * D ^ 2 := by gcongr
      _ ≤ B * (V r ^ 2 / ((r : ℝ) * L ^ 2)) := by
        have hlinear : D ≤ A * V r ^ 2 / L ^ 2 := by dsimp [D]; gcongr
        have hquad : D ^ 2 ≤ (A ^ 2 / Real.log 2 ^ 2) * (V r ^ 2 / L ^ 2) := by
          rw [show D ^ 2 = (A ^ 2 / L ^ 2) * (V r ^ 2 / L ^ 2) by dsimp [D]; ring]
          gcongr
        calc
          _ ≤ 2 * (r : ℝ)⁻¹ * (A * V r ^ 2 / L ^ 2) +
              (r : ℝ)⁻¹ * ((A ^ 2 / Real.log 2 ^ 2) * (V r ^ 2 / L ^ 2)) := by
            gcongr
          _ = _ := by dsimp [B]; ring
  have hpartial (m : ℕ) : (∑ n ∈ Icc 1 m, V n ^ 2) ≤ P * m := by
    have h := graham_divisor_power_second_moment (a := -(1 / 2 : ℝ)) (by norm_num) m
    have hs : Icc 1 m = Ioc 0 m := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hs, mul_comm]
    simpa only [V, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _), neg_div] using h
  have hdyadic := graham_dyadic_log_weight (f := fun r => V r ^ 2) hP
    (fun r => sq_nonneg _) hpartial hZ
  calc
    _ ≤ ∑ r ∈ Icc 1 ⌊Z⌋₊, B * (V r ^ 2 / ((r : ℝ) * Real.log (2 * Z / r) ^ 2)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpoint)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hdyadic hB

/-- Graham 1978, pages 89 to 90, the reciprocal least common multiple
main term for the small product range. -/
theorem graham_reciprocal_lcm_main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z W : ℝ, 1 < Z → Z ≤ W →
      |(∑ d ∈ Icc 1 ⌊Z⌋₊, ∑ e ∈ Icc 1 ⌊W⌋₊,
        ((μ d : ℝ) * Real.log (Z / d)) * ((μ e : ℝ) * Real.log (W / e)) /
          (d.lcm e : ℕ)) - Real.log Z| ≤ C := by
  obtain ⟨C₁, hC₁, hh₁⟩ := graham_reciprocal_lcm_mu_totient
  obtain ⟨C₂, hC₂, hh₂⟩ := graham_mu_totient_harmonic
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro Z W hZ hZW
  exact (abs_sub_le _ (∑ r ∈ Icc 1 ⌊Z⌋₊, (μ r : ℝ) ^ 2 / r.totient) _).trans
    (add_le_add (hh₁ Z W hZ.le hZW) (hh₂ Z hZ.le))

end LeanLab.LPZ2007.SplitDensity837

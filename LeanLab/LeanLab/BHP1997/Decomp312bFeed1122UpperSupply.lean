/-
Feed split S82 burst-20261122 of `upper_mean_value_supply` in
LeanLab.BHP1997.Decomp312b, P0069 Section 4, pages 41 and 42.

This file does not import Decomp312b, so Decomp312b can import it and close its
sorry with `upper_mean_value_supply_of_leaves`. It replaces the earlier split leaf
`leaf_smoothed_reference_family` of SPLIT_upper_mean_value_supply, which takes an
arbitrary auxiliary family and is false, by a corrected leaf: the tapered family
`b` is required to agree with the sifted family on the window I and on the reference
interval I1, which is what the page 42 taper with weight 1 on I and I1 gives. The
absolute approximation on I and the transfer of the I1 density to `b` are then
PROVED below, not assumed.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.Decomp312bFeed1122T131Leaves
import LeanLab.BHP1997.SPLIT_Decomp312bFeed1122UpperSupply_leaf_upper_sifted_tapered


namespace LeanLab.BHP1997.Task792UpperSupply

open Classical Complex Decomp312c Decomp529a Filter
open scoped BigOperators

/-- LEAF. P0069 pages 33 and 42, the prime sum in the innermost
variable after fixing the other five primes. The lower endpoint may include
an ordering cutoff. Class MEDIUM. -/
theorem c5_nonprincipal_prime_window (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        (q : ℝ) ≤ Real.log m ^ A →
        ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          (2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) +
            4 * Real.sqrt n * Real.log n) / Real.log (m + 1) := by
  obtain ⟨c, K, hc, hK, htheta⟩ := Decomp312bFeed1122.t131_thetaChi_delta_bound A hA
  refine ⟨c, K, hc, hK, ?_⟩
  intro m n hm hmn q hq0 χ hχ hq
  let b (p : ℕ) : ℂ := if p.Prime then (Real.log p : ℂ) * χ (p : ZMod q) else 0
  let E : ℝ := K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 2 * Real.sqrt n * Real.log n
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hpre (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc 0 k, b p‖ ≤ E := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
    have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < m) hmkR
    have hqk := hq.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)) hlog hA.le)
    have hδ : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
    have h := htheta (k : ℝ) hkR q χ hqk
    rw [hδ, zero_mul, sub_zero, Nat.floor_natCast, Finset.sum_filter] at h
    refine h.trans (add_le_add ?_ ?_)
    · have he : Real.exp (-c * Real.sqrt (Real.log k)) ≤
          Real.exp (-c * Real.sqrt (Real.log m)) := by
        apply Real.exp_le_exp.mpr
        have hs := Real.sqrt_le_sqrt hlog
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hs)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hknR hK.le) he (Real.exp_pos _).le (by positivity)
    · gcongr
  have hbound (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc m k, b p‖ ≤ 2 * E := by
    rw [show (∑ p ∈ Finset.Ioc m k, b p) =
        (∑ p ∈ Finset.Ioc 0 k, b p) - ∑ p ∈ Finset.Ioc 0 m, b p by
      rw [eq_sub_iff_add_eq, add_comm]
      exact Finset.sum_Ioc_consecutive b (Nat.zero_le m) hmk]
    calc _ ≤ ‖∑ p ∈ Finset.Ioc 0 k, b p‖ + ‖∑ p ∈ Finset.Ioc 0 m, b p‖ := norm_sub_le _ _
         _ ≤ E + E := add_le_add (hpre k hmk hkn) (hpre m le_rfl hmn)
         _ = 2 * E := by ring
  have hlogpos (k : ℕ) (hk : m < k) : 0 < Real.log k := by
    apply Real.log_pos
    exact_mod_cast show 1 < k by omega
  have habel := Decomp312bFeed1122.t131_abel_bound (b := b) (w := fun k => (Real.log k)⁻¹) hmn
    (by positivity : 0 ≤ 2 * E) hbound
    (fun k hk _ => inv_pos.mpr (hlogpos k hk)) (fun k hk _ => by
      apply inv_anti₀ (hlogpos k hk)
      exact Real.log_le_log (by exact_mod_cast show 0 < k by omega)
        (by exact_mod_cast Nat.le_succ k))
  have hsum : (∑ p ∈ Finset.Ioc m n, b p * ((Real.log p)⁻¹ : ℝ)) =
      ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime
    · simp only [b, ite_eq_left hpr, Complex.ofReal_inv]
      have hlog : (Real.log p : ℂ) ≠ 0 := by
        exact_mod_cast (hlogpos p (Finset.mem_Ioc.mp hp).1).ne'
      rw [mul_comm (Real.log p : ℂ), mul_assoc, mul_inv_cancel₀ hlog, mul_one]
    · simp [b, hpr]
  rw [hsum] at habel
  push_cast at habel
  refine habel.trans_eq ?_
  simp only [E, div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
/-- LEAF. P0069 page 42 with display 4.2 on page 24. The nonprincipal
six prime count has arbitrary logarithmic saving. Class MEDIUM. -/
theorem c5_nonprincipal_from_windows : type_of% T131SixPrimeChar1208.leaf_sixPrime_nonprincipal := by
  intro D hD A hA
  obtain ⟨c, K, hc, hK, hprime⟩ := c5_nonprincipal_prime_window (2 * A) (by positivity)
  let C : ℝ := 2 * K + 4 * Real.exp (c ^ 2 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hdec := Decomp312bFeed1122.t131_eventually_log_rpow_mul_exp_neg (c / 10)
    (by positivity) (1 / 2) (by norm_num) (A + 6) 1 one_pos
  have hfar : ∀ᶠ x : ℝ in atTop,
      (30 / c) ^ (6 : ℕ) ≤ Real.log x ∧ 400 ≤ Real.log x ∧ 4 ≤ x ∧ 4 ≤ x ^ (1 / 20 : ℝ) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((30 / c) ^ (6 : ℕ)),
      Real.tendsto_log_atTop.eventually_ge_atTop (400 : ℝ), eventually_ge_atTop (4 : ℝ),
      (tendsto_rpow_atTop (by norm_num : 0 < (1 / 20 : ℝ))).eventually_ge_atTop 4] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hdec.and (hfar.and Decomp312bFeed1122.t131_eventually_left_end_I1))
  refine ⟨32 * C, X, fun x hx q hq hqx χ hχ => ?_⟩
  obtain ⟨hdecX, ⟨hlogbig, hlog400, hx4, hxPow⟩, hleft⟩ := hX x hx
  let ℓ := Real.log x
  let L := ⌊x - referenceWidth x⌋₊
  let U := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hℓ1 : 1 ≤ ℓ := by dsimp [ℓ]; linarith
  have hL : x / 2 ≤ (L : ℝ) := by
    have h := Nat.lt_floor_add_one (x - referenceWidth x)
    change x - referenceWidth x < (L : ℝ) + 1 at h
    linarith
  have hU : (U : ℝ) ≤ x := Nat.floor_le hx0.le
  let R := (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 U).filter
    (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime)
  let f (a : Fin 5 → ℕ) : ℂ := χ ((∏ i, a i : ℕ) : ZMod q) *
    ∑ p ∈ (Finset.Ioc (max (L / ∏ i, a i) (a 4 - 1)) (U / ∏ i, a i)).filter Nat.Prime,
      χ (p : ZMod q)
  let E := Real.exp (-(c / 5) * Real.sqrt ℓ)
  have hE : 0 < E := Real.exp_pos _
  have hterm (a : Fin 5 → ℕ) (ha : a ∈ R) : ‖f a‖ ≤ C * x * ℓ * E * (∏ i, (a i : ℝ))⁻¹ := by
    obtain ⟨_, hD', haPrime⟩ := Finset.mem_filter.mp ha
    let P := ∏ i, a i
    let m := max (L / P) (a 4 - 1)
    let n := U / P
    have hP : 0 < P := Finset.prod_pos (fun i _ => (haPrime i).pos)
    have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
    have hPone : 1 ≤ (P : ℝ) := by exact_mod_cast hP
    have hPcast : (P : ℝ) = ∏ i, (a i : ℝ) := by simp only [P, Nat.cast_prod]
    have hprodLarge : (P : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
      have hg := (upper_five_geometry (hD _ hD')).2.2.2
      rw [← Finset.sum_div] at hg
      have hs : ∑ i, Real.log (a i : ℝ) ≤ (9 / 10 : ℝ) * ℓ := by
        have hdiv : (∑ i, Real.log (a i : ℝ)) / ℓ ≤ 9 / 10 := by linarith
        exact (div_le_iff₀ hℓ).mp hdiv
      have hlogP : Real.log (P : ℝ) = ∑ i, Real.log (a i : ℝ) := by
        rw [hPcast, Real.log_prod]
        intro i _
        exact_mod_cast (haPrime i).ne_zero
      rw [← Real.exp_log hPr, Real.rpow_def_of_pos hx0, hlogP]
      exact Real.exp_le_exp.mpr (by nlinarith only [hs])
    have hmBig : x ^ (1 / 20 : ℝ) ≤ (m : ℝ) := by
      have hm : L < (m + 1) * P := (Nat.div_lt_iff_lt_mul hP).mp
        (Nat.lt_succ_of_le (le_max_left _ _))
      have hmr : (L : ℝ) < ((m : ℝ) + 1) * P := by exact_mod_cast hm
      have hm' := (hL.trans_lt hmr).trans_le (mul_le_mul_of_nonneg_left hprodLarge (by positivity))
      have hPowPos : 0 < x ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hxEq : x ^ (9 / 10 : ℝ) * (x ^ (1 / 20 : ℝ)) ^ (2 : ℕ) = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        norm_num
      have hh : (x ^ (1 / 20 : ℝ)) ^ 2 / 2 < (m : ℝ) + 1 := by
        apply lt_of_mul_lt_mul_right _ hPowPos.le
        calc
          _ = x / 2 := by linear_combination hxEq / 2
          _ < _ := hm'
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hxPow)
        (show 0 ≤ x ^ (1 / 20 : ℝ) by positivity)]
    by_cases hmn : m ≤ n
    · have hm2 : 2 ≤ m := by exact_mod_cast (le_trans (by linarith : (2 : ℝ) ≤ x ^ (1 / 20 : ℝ)) hmBig)
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hm2.trans hmn
      have hnXP : (n : ℝ) ≤ x / P := by
        apply (le_div_iff₀ hPr).mpr
        have hb : (n : ℝ) * P ≤ U := by exact_mod_cast Nat.div_mul_le_self U P
        exact hb.trans hU
      have hnX : (n : ℝ) ≤ x := hnXP.trans (div_le_self hx0.le hPone)
      have hlm : ℓ / 20 ≤ Real.log m := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hmBig
        rw [Real.log_rpow hx0] at h
        dsimp [ℓ]
        linarith
      have hqm : (q : ℝ) ≤ Real.log m ^ (2 * A) := by
        have hlog : ℓ ≤ (Real.log m) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          nlinarith only [hlog400, hlm, hℓ, mul_nonneg (by linarith :
            0 ≤ Real.log m - ℓ / 20) (by linarith : 0 ≤ Real.log m + ℓ / 20),
            mul_nonneg (by linarith : 0 ≤ ℓ - 400) hℓ.le]
        rw [Real.rpow_mul (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m))]
        exact hqx.trans (Real.rpow_le_rpow hℓ.le hlog hA.le)
      have hSqrt : Real.sqrt ℓ / 5 ≤ Real.sqrt (Real.log m) := by
        have h := Real.sqrt_le_sqrt (show ℓ / 25 ≤ Real.log m by linarith)
        rwa [Real.sqrt_div hℓ.le, show Real.sqrt 25 = 5 by norm_num] at h
      have hExp : Real.exp (-c * Real.sqrt (Real.log m)) ≤ E := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hSqrt)]
      have hExpN : Real.exp (-c * Real.sqrt (Real.log n)) ≤ E := by
        refine (Real.exp_le_exp.mpr ?_).trans hExp
        have hnLog := Real.log_le_log (by positivity : (0 : ℝ) < m) (by exact_mod_cast hmn : (m : ℝ) ≤ n)
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (Real.sqrt_le_sqrt hnLog))]
      have hLogN : Real.log n ≤ ℓ := Real.log_le_log (by positivity) hnX
      have hSqrtN : Real.sqrt n ≤ Real.exp (c ^ 2 / 2) * ((n : ℝ) * E) := by
        refine (LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) (by linarith : (1 : ℝ) ≤ n)).trans ?_
        gcongr
      have hmLog : 1 ≤ Real.log (m + 1) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < m)
          (by linarith : (m : ℝ) ≤ m + 1)
        linarith
      have : NeZero q := ⟨by omega⟩
      have hinner := hprime m n hm2 hmn q χ hχ hqm
      have hnn : 0 ≤ 2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 4 * Real.sqrt n * Real.log n := by positivity
      have hnum : 2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 4 * Real.sqrt n * Real.log n ≤
          C * n * ℓ * E := by
        calc
          _ ≤ 2 * K * n * E + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * ℓ := by gcongr
          _ ≤ 2 * K * n * E * ℓ + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * ℓ := by
            refine add_le_add ?_ le_rfl
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ 2 * K * n * E by positivity)
          _ = _ := by dsimp [C]; ring
      change ‖χ (P : ZMod q) * ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤ _
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (hinner.trans ((div_le_self hnn hmLog).trans hnum)).trans ?_
      rw [← hPcast, ← div_eq_mul_inv]
      calc
        _ ≤ C * (x / P) * ℓ * E := by gcongr
        _ = _ := by ring
    · have he : Finset.Ioc m n = ∅ := Finset.Ioc_eq_empty (by omega)
      change ‖χ (P : ZMod q) * ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤ _
      simp only [he, Finset.filter_empty, Finset.sum_empty, mul_zero, norm_zero]
      positivity
  have htotal : ‖∑ a ∈ R, f a‖ ≤ C * x * ℓ * E * (1 + ℓ) ^ (5 : ℕ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast Nat.floor_pos.mpr (show 1 ≤ x by linarith)
    have hlogU : Real.log U ≤ ℓ := Real.log_le_log (by linarith) hU
    exact (c5_reciprocal_product_sum_le U R (Finset.filter_subset _ _)).trans
      (pow_le_pow_left₀ (by positivity) (show 1 + Real.log U ≤ 1 + ℓ by linarith) 5)
  have hscale : ℓ ^ (6 : ℕ) * E ≤ Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * ℓ ^ (-A) := by
    have hroot := Decomp312bFeed1122.t131_rpow_inv_nat_ge (n := 6) (by decide)
      (by positivity : 0 ≤ 30 / c) hlogbig
    have hroot' : 3 ≤ c / 10 * ℓ ^ (1 / 6 : ℝ) := by
      norm_num at hroot
      have hm := mul_le_mul_of_nonneg_left hroot hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at hm
      linarith
    have hcube : 3 * ℓ ^ (1 / 3 : ℝ) ≤ c / 10 * Real.sqrt ℓ := by
      have hm := mul_le_mul_of_nonneg_right hroot' (Real.rpow_nonneg hℓ.le (1 / 3 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hℓ] at hm
      rw [Real.sqrt_eq_rpow]
      convert hm using 2
      norm_num
    have he : E ≤ Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * Real.exp (-(c / 10) * Real.sqrt ℓ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdec' : ℓ ^ (6 : ℕ) * Real.exp (-(c / 10) * Real.sqrt ℓ) ≤ ℓ ^ (-A) := by
      rw [Real.rpow_neg hℓ.le, ← one_div]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hℓ _)).mpr
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, mul_right_comm, ← Real.rpow_add hℓ]
      simpa [ℓ, add_comm] using hdecX
    calc
      _ ≤ ℓ ^ (6 : ℕ) * (Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * Real.exp (-(c / 10) * Real.sqrt ℓ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * (ℓ ^ (6 : ℕ) * Real.exp (-(c / 10) * Real.sqrt ℓ)) := by ring
      _ ≤ _ := by gcongr
  have hraw : ‖∑ a ∈ R, f a‖ ≤ (32 * C) * referenceWidth x * ℓ ^ (-A) := by
    have hp : (1 + ℓ) ^ (5 : ℕ) ≤ (2 * ℓ) ^ (5 : ℕ) := by gcongr; linarith
    calc
      _ ≤ C * x * ℓ * E * (2 * ℓ) ^ (5 : ℕ) := htotal.trans (by gcongr)
      _ = (32 * C) * x * (ℓ ^ (6 : ℕ) * E) := by ring
      _ ≤ _ := by
        unfold referenceWidth
        rw [show (32 * C) * (x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) * ℓ ^ (-A) =
          (32 * C) * x * (Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * ℓ ^ (-A)) by dsimp [ℓ]; ring]
        gcongr
  unfold referenceAverage
  rw [c5_sum_eq_prime_windows D x L U q χ, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (referenceWidth_pos hx0)]
  change ‖∑ a ∈ R, f a‖ / referenceWidth x ≤ 32 * C * ℓ ^ (-A)
  exact (div_le_iff₀ (referenceWidth_pos hx0)).mpr (by simpa only [mul_right_comm] using hraw)

end LeanLab.BHP1997.Task792UpperSupply

namespace LeanLab.BHP1997.Decomp312bFeed1122
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- LEAF: P0069 pages 41 and 42, the numeric constants of the upper construction.
One divisor exponent at least 1 and one threshold in (0, 1/10]. Class EASY. -/
theorem leaf_constants :
    ∃ B0 η : ℝ, 1 ≤ B0 ∧ 0 < η ∧ η ≤ 1 / 10 := by
  exact ⟨1, 1 / 10, le_rfl, by norm_num, le_rfl⟩

/-! The route uses the prime reference density from Decomp312bFeed1122T131Leaves and the
C5 bounds from the assigned split. The lab taper is the Mathlib `ContDiffBump`
centred at 9/8 with inner radius 3/8 and outer radius 1/2. -/

/-- The bump takes values in [0, 1]. PROVED. -/
theorem t131_taper_abs_le_one (r : ℝ) :
    |(⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) r| ≤ 1 := by
  rw [abs_of_nonneg (ContDiffBump.nonneg' _ r)]
  exact ContDiffBump.le_one _

/-- On `(⌊a⌋, ⌊x⌋]` with `a ≥ 3x/4` the bump of `k / x` is 1. PROVED. -/
theorem t131_taper_eq_one_of_mem {x a : ℝ} (hx : 0 < x) (ha : 3 / 4 * x ≤ a) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊) :
    (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) =
      1 := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
  have hlow : a < (k : ℝ) := Nat.lt_of_floor_lt hk1
  have hup : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hk2) (Nat.floor_le hx.le)
  apply ContDiffBump.one_of_mem_closedBall
  have hr : (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)).rIn =
      (3 / 8 : ℝ) := rfl
  rw [Metric.mem_closedBall, Real.dist_eq, hr, abs_le]
  have h1 : 3 / 4 ≤ (k : ℝ) / x := by rw [le_div_iff₀ hx]; linarith
  have h2 : (k : ℝ) / x ≤ 3 / 2 := by rw [div_le_iff₀ hx]; linarith
  constructor <;> linarith

/-- For large `x` the left end of I is at least 3x/4. PROVED. -/
theorem t131_eventually_left_end_I (ε : ℝ) (hε10 : ε ≤ 1 / 10) :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - 2 * x ^ (11 / 20 + ε) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).eventually_ge_atTop 8,
    eventually_ge_atTop (1 : ℝ)] with x h8 hx1
  have hx0 : 0 < x := by linarith
  have hmono : x ^ (11 / 20 + ε) ≤ x ^ (13 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsplit : x = x ^ (13 / 20 : ℝ) * x ^ (7 / 20 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hpos : 0 ≤ x ^ (13 / 20 : ℝ) := Real.rpow_nonneg hx0.le _
  have : 8 * x ^ (13 / 20 : ℝ) ≤ x := by
    calc 8 * x ^ (13 / 20 : ℝ) ≤ x ^ (7 / 20 : ℝ) * x ^ (13 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right h8 hpos
      _ = x := by rw [mul_comm]; exact hsplit.symm
  linarith

/-- The sifted family is additive in the coefficient family. PROVED. -/
theorem t131_section4SiftedFamily_add (a b : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) :
    section4SiftedFamily (fun x k => a x k + b x k) x k =
      section4SiftedFamily a x k + section4SiftedFamily b x k := by
  unfold section4SiftedFamily
  ring

/-- I1 densities add. PROVED. -/
theorem t131_referenceDensity_add {u v : ℝ} {a b : ℝ → ℕ → ℝ}
    (ha : ReferenceDensity u a) (hb : ReferenceDensity v b) :
    ReferenceDensity (u + v) (fun x k => a x k + b x k) := by
  intro A hA
  obtain ⟨C₁, X₁, h₁⟩ := ha A hA
  obtain ⟨C₂, X₂, h₂⟩ := hb A hA
  refine ⟨C₁ + C₂, max X₁ X₂, fun x hx q hq hqA χ => ?_⟩
  have e1 := h₁ x (le_trans (le_max_left _ _) hx) q hq hqA χ
  have e2 := h₂ x (le_trans (le_max_right _ _) hx) q hq hqA χ
  have hadd : referenceAverage (fun x k => a x k + b x k) x χ =
      referenceAverage a x χ + referenceAverage b x χ := by
    unfold referenceAverage
    rw [← add_div]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [hadd]
  have heq : referenceAverage a x χ + referenceAverage b x χ -
      Thm2.delta χ * ((u + v : ℝ) : ℂ) / (Real.log x : ℂ) =
      (referenceAverage a x χ - Thm2.delta χ * (u : ℂ) / (Real.log x : ℂ)) +
      (referenceAverage b x χ - Thm2.delta χ * (v : ℂ) / (Real.log x : ℂ)) := by
    push_cast
    ring
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add e1 e2)

/-- The basic sifted weight lies in [0, 1]. PROVED. -/
theorem t131_siftedWeight_mem (n z : ℕ) : 0 ≤ siftedWeight n z ∧ siftedWeight n z ≤ 1 := by
  unfold siftedWeight
  split_ifs <;> norm_num

/-- LEAF: P0069 pages 41 and 42, the upper seven-step Buchstab construction with
Lemma 28, the final density computation, and the page 42 taper. For a fixed
`ε ∈ (0, 1/10]` it supplies the density constant `u1 ∈ [1, 1.0001)`, the sifted
coefficient family `c1` with its divisor bound and the eventual domination of the
prime indicator on I, the I1 density of the sifted family, and a tapered family `b`
with its divisor bound and the mean value 4.1 that agrees with the sifted family on
I and on I1 for all large `x`. Class HARD. The construction supplies both families
together. CONDITIONAL ON Theorem 4, the principal C5 density and the retained construction. -/
theorem leaf_upper_sifted_tapered (h4 : Thm4.Theorem4Paper) (B0 : ℝ) (hB0 : 1 ≤ B0)
    (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∃ (u1 : ℝ) (c1 b : ℝ → ℕ → ℝ),
      1 ≤ u1 ∧ u1 < 1.0001 ∧
      (∃ C : ℝ, ∀ x k, |section4SiftedFamily c1 x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
      (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
      MeanValue41 ε b ∧ ReferenceDensity u1 (section4SiftedFamily c1) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        primeWeight k ≤ section4SiftedFamily c1 x k) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        b x k = section4SiftedFamily c1 x k) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        b x k = section4SiftedFamily c1 x k) := by
  obtain ⟨v, D, hv0, hv1, hD0, ⟨C, hC⟩, hDd, hm⟩ :=
    Task792UpperSupply.discarded_excess_of_checked_leaves
      Task792UpperSupply.c5_nonprincipal_from_windows h4 ε hε hε10
  set φ : ContDiffBump (9 / 8 : ℝ) := ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ with hφ
  set c1 : ℝ → ℕ → ℝ := fun x k => primeWeight k + D x k with hc1
  -- divisor bound of the sifted family
  have hdiv : ∀ x k, |section4SiftedFamily c1 x k| ≤
      (1 + |C|) * ((k.divisors.card : ℕ) : ℝ) ^ B0 := by
    intro x k
    have hsw := t131_siftedWeight_mem k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
    have hp : 0 ≤ primeWeight k ∧ primeWeight k ≤ 1 := by
      unfold primeWeight; split_ifs <;> norm_num
    have hc : 0 ≤ primeWeight k + D x k := add_nonneg hp.1 (hD0 x k)
    have habs : |section4SiftedFamily c1 x k| ≤ primeWeight k + D x k := by
      simp only [hc1, section4SiftedFamily]
      rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg hsw.1]
      calc _ ≤ (primeWeight k + D x k) * 1 := mul_le_mul_of_nonneg_left hsw.2 hc
        _ = _ := mul_one _
    by_cases hk : k = 0
    · subst hk
      have hD : D x 0 = 0 := by
        have := hC x 0
        simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, mul_zero] at this
        exact abs_nonpos_iff.mp this
      have hp0 : primeWeight 0 = 0 := by unfold primeWeight; simp [Nat.not_prime_zero]
      rw [hD, hp0, add_zero] at habs
      have h0 : (0 : ℝ) ≤ (1 + |C|) * (((0 : ℕ).divisors.card : ℕ) : ℝ) ^ B0 := by
        apply mul_nonneg (by positivity)
        exact Real.rpow_nonneg (by positivity) _
      exact habs.trans h0
    · have hd1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
      have hdB : ((k.divisors.card : ℕ) : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) ^ B0 := by
        calc ((k.divisors.card : ℕ) : ℝ) = ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) :=
              (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 hB0
      have hDk : D x k ≤ |C| * ((k.divisors.card : ℕ) : ℝ) :=
        (le_abs_self _).trans ((hC x k).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
      calc _ ≤ primeWeight k + D x k := habs
        _ ≤ 1 * ((k.divisors.card : ℕ) : ℝ) + |C| * ((k.divisors.card : ℕ) : ℝ) := by
            linarith [hp.2]
        _ = (1 + |C|) * ((k.divisors.card : ℕ) : ℝ) := by ring
        _ ≤ (1 + |C|) * ((k.divisors.card : ℕ) : ℝ) ^ B0 :=
            mul_le_mul_of_nonneg_left hdB (by positivity)
  refine ⟨1 + v, c1, fun x k => φ ((k : ℝ) / x) * section4SiftedFamily c1 x k,
    by linarith, by linarith, ⟨1 + |C|, hdiv⟩, ⟨1 + |C|, fun x k => ?_⟩, hm, ?_, ?_, ?_, ?_⟩
  · -- divisor bound of the tapered family
    rw [abs_mul]
    calc |φ ((k : ℝ) / x)| * |section4SiftedFamily c1 x k|
        ≤ 1 * |section4SiftedFamily c1 x k| :=
          mul_le_mul_of_nonneg_right (t131_taper_abs_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hdiv x k
  · -- reference density
    have h := t131_referenceDensity_add t131_leaf_prime_reference_density hDd
    have hfun : (fun x k => section4SiftedFamily (fun _ k => primeWeight k) x k +
        section4SiftedFamily D x k) = section4SiftedFamily c1 := by
      funext x k
      exact (t131_section4SiftedFamily_add (fun _ k => primeWeight k) D x k).symm
    rw [hfun] at h
    exact h
  · -- domination
    filter_upwards [t131_eventually_left_end_I ε hε10, t131_eventually_cutoff_le,
      eventually_gt_atTop (0 : ℝ)] with x hI hz hx0
    intro k hk
    have hsw := t131_siftedWeight_mem k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
    simp only [hc1, section4SiftedFamily]
    by_cases hkp : k.Prime
    · have hlow : x - 2 * x ^ (11 / 20 + ε) < (k : ℝ) := by
        unfold leftInterval at hk
        exact Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
      have hzk : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k := by
        have : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ k := by linarith
        exact_mod_cast this
      rw [t131_siftedWeight_prime hkp hzk, mul_one]
      have : primeWeight k = 1 := by unfold primeWeight; simp [hkp]
      linarith [hD0 x k]
    · have : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
      rw [this]
      exact mul_nonneg (by linarith [hD0 x k]) hsw.1
  · filter_upwards [t131_eventually_left_end_I ε hε10, eventually_gt_atTop (0 : ℝ)]
      with x hx hx0
    intro k hk
    have : φ ((k : ℝ) / x) = 1 := by
      unfold leftInterval at hk
      exact t131_taper_eq_one_of_mem hx0 hx hk
    simp only [this, one_mul]
  · filter_upwards [t131_eventually_left_end_I1, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    intro k hk
    have : φ ((k : ℝ) / x) = 1 := t131_taper_eq_one_of_mem hx0 hx hk
    simp only [this, one_mul]

/-- Agreement on the window I for all large `x` gives the absolute approximation
with zero error. PROVED. -/
theorem shortApproximation_of_eventually_eq {ε : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x, b x k = a x k) :
    ShortApproximation ε a b := by
  intro A _
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  refine ⟨0, X, fun x hx => ?_⟩
  have hs : (∑ k ∈ leftInterval ε x, |a x k - b x k|) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hX x hx k hk, sub_self, abs_zero]
  rw [hs]
  simp

/-- Agreement on I1 for all large `x` transfers the reference density. PROVED. -/
theorem referenceDensity_of_eventually_eq {u : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      b x k = a x k)
    (ha : ReferenceDensity u a) : ReferenceDensity u b := by
  intro A hA
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨C, X', hC⟩ := ha A hA
  refine ⟨C, max X X', fun x hx q hq hqA χ => ?_⟩
  have heq : referenceAverage b x χ = referenceAverage a x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  rw [heq]
  exact hC x (le_trans (le_max_right _ _) hx) q hq hqA χ

/-- The statement of `upper_mean_value_supply` in Decomp312b, assembled from the
leaves above. CONDITIONAL ON Theorem 4, the C5 density and the retained construction. -/
theorem upper_mean_value_supply_of_leaves (h4 : Thm4.Theorem4Paper) :
    ∃ B0 η : ℝ, 0 < B0 ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ (u1 : ℝ) (c1 b : ℝ → ℕ → ℝ),
        1 ≤ u1 ∧ u1 < 1.0001 ∧
        (∃ C : ℝ, ∀ x k, |section4SiftedFamily c1 x k| ≤
          C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        MeanValue41 ε b ∧ ReferenceDensity u1 b ∧
        ShortApproximation ε (section4SiftedFamily c1) b ∧
        ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ k ∈ leftInterval ε x, primeWeight k ≤ section4SiftedFamily c1 x k := by
  obtain ⟨B0, η, hB0, hη, hη10⟩ := leaf_constants
  refine ⟨B0, η, lt_of_lt_of_le zero_lt_one hB0, hη, ?_⟩
  intro ε hε hεη
  have hε10 : ε ≤ 1 / 10 := le_of_lt (lt_of_lt_of_le hεη hη10)
  obtain ⟨u1, c1, b, hu, hu', hc, hb, hm, hd, hdom, hI, hI1⟩ :=
    leaf_upper_sifted_tapered h4 B0 hB0 ε hε hε10
  obtain ⟨X, hX⟩ := eventually_atTop.mp hdom
  exact ⟨u1, c1, b, hu, hu', hc, hb, hm, referenceDensity_of_eventually_eq hI1 hd,
    shortApproximation_of_eventually_eq hI, X, hX⟩

end LeanLab.BHP1997.Decomp312bFeed1122

import LeanLab.BHP1997.PrincipalWindowScale
import LeanLab.BHP1997.S64PerronBase

/-!
P0069 page 3 display 1.9 and page 52. The window scale at modulus one
suffices for the untwisted principal window estimate at every permitted
modulus. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.SplitP01

open Classical DecompC165b
open scoped BigOperators

/-- CONDITIONAL on the modulus one centered window estimate. Extend a bound
at the base window scale to every modulus in display 1.9 by multiplicative
subdivision of the windows. -/
theorem centered_window_of_modulus_one {ε A : ℝ} (hε : 0 < ε) (a : ℝ → ℕ → ℂ)
    (hbase : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a x m‖ ^ 2 ≤
          C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a x m‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₀, hC₀⟩ := hbase
  have hθ : 0 < 11 / 20 + ε := by linarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp <|
    (tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop ((6 : ℝ) ^ 16))
  let C := max (max C₀ X) 1
  refine ⟨C, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let Q : ℝ := sieveQ ε x
  let M := C * Q ^ 2 * Y * Real.log x ^ (-A)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxC₀ : C₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hYlarge : (6 : ℝ) ^ 16 ≤ Y := hX x (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  have hY1 : 1 ≤ Y := (by norm_num : (1 : ℝ) ≤ 6 ^ 16).trans hYlarge
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hQ0 : 0 < Q := by
    change (0 : ℝ) < (sieveQ ε x : ℝ)
    exact_mod_cast (show 0 < sieveQ ε x from (zero_lt_one.trans_le hq).trans_le hqQ)
  have hqQ' : (q : ℝ) ≤ Q := by
    change (q : ℝ) ≤ (sieveQ ε x : ℝ)
    exact_mod_cast hqQ
  have hQ16 : Q ≤ Y ^ (1 / 16 : ℝ) := S64LowExcCharNP.sieveQ_le_sixteenth hY1
  have hQ2 : Q ^ 2 ≤ Y ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ (Y ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hQ0.le hQ16 2
      _ = _ := by rw [← Real.rpow_mul_natCast hY0.le]; norm_num
  have hz1 : z ≤ 1 := hzhi.trans <| (div_le_one hY0).2 <| calc
    6 * (q : ℝ) * Q = 6 * ((q : ℝ) * Q) := by ring
    _ ≤ 6 * Q ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqQ' hQ0.le) (by norm_num)
    _ ≤ 6 * Y ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hQ2 (by norm_num)
    _ ≤ Y := S64LowExcCharNP.six_mul_eighth_le hYlarge
  have hJ (m : ℕ) (hm : m ∈ rightInterval ε x) : (m : ℝ) ≤ 2 * Y :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg Q)) hY0.le) hL
  have hbase' (w : ℝ) (hwlo : (Q / Y) / 6 ≤ w) (hwhi : w ≤ 6 * (Q / Y)) :
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w), a x m‖ ^ 2 ≤ M := by
    have hwlo' : Q / (6 * Y) ≤ w := by convert hwlo using 1; ring
    have hwhi' : w ≤ 6 * Q / Y := by convert hwhi using 1; ring
    refine (hC₀ x hxC₀ (hq.trans hqQ) w hwlo' hwhi').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg Q))
        hY0.le) hL
  have hw := Task308.short_window_bound_of_base_scale hY0 (div_pos hQ0 hY0) hq
    (show (q : ℝ) * (Q / Y) / 6 ≤ z by convert hzlo using 1; ring)
    (show z ≤ 6 * (q : ℝ) * (Q / Y) by convert hzhi using 1; ring)
    hz1 hM (rightInterval ε x) hJ (a x) hbase'
  exact hw.trans_eq (by dsimp [M]; ring)

/-- A negative result for the prefix route from display 1.8 to display 1.9.
At modulus one the cubic prefix scale exceeds any fixed multiple of the
desired window scale, even if the prefix estimate has a larger fixed
logarithmic saving. -/
theorem cubic_prefix_scale_exceeds_principal_window {ε : ℝ} (hε : 0 < ε)
    (A B K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in Filter.atTop,
      let Y := x ^ (11 / 20 + ε)
      K * (sieveQ ε x : ℝ) ^ 2 * Y * Real.log x ^ (-A) <
        Y ^ 3 * Real.log x ^ (-2 * B) := by
  let θ : ℝ := 11 / 20 + ε
  let d : ℝ := θ * (15 / 8)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hd : 0 < d := mul_pos hθ (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * B - A) hd).bound
    (show 0 < 1 / (K + 1) by positivity)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hsmall] with x hx hpow
  let Y := x ^ θ
  let L := Real.log x
  let Q : ℝ := sieveQ ε x
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL : 0 < L := Real.log_pos hx
  have hLpow : 0 < L ^ (2 * B - A) := Real.rpow_pos_of_pos hL _
  have hK1 : 0 < K + 1 := by positivity
  have hQ1 : Q ≤ Y ^ (1 / 16 : ℝ) := by
    exact S64LowExcCharNP.sieveQ_le_sixteenth (Real.one_le_rpow hx.le hθ.le)
  have hQ2 : Q ^ 2 ≤ Y ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ (Y ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ1 2
      _ = _ := by rw [← Real.rpow_mul_natCast hY.le]; norm_num
  change ‖L ^ (2 * B - A)‖ ≤ _ at hpow
  simp only [Real.norm_eq_abs, abs_of_nonneg hLpow.le,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hpow
  have hdscale : x ^ d = Y ^ (15 / 8 : ℝ) := by
    dsimp [Y, d]
    rw [Real.rpow_mul hx0.le]
  have hbig : (K + 1) * L ^ (2 * B - A) ≤ Y ^ (15 / 8 : ℝ) := by
    calc
      _ ≤ (K + 1) * (1 / (K + 1) * x ^ d) :=
        mul_le_mul_of_nonneg_left hpow hK1.le
      _ = x ^ d := by field_simp
      _ = _ := hdscale
  have hstrict : K * L ^ (2 * B - A) < Y ^ (15 / 8 : ℝ) :=
    (by linarith only [hLpow] : K * L ^ (2 * B - A) < (K + 1) * L ^ (2 * B - A)).trans_le hbig
  have hLsplit : L ^ (2 * B - A) * L ^ (-2 * B) = L ^ (-A) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hYsplit : Y ^ (15 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) = Y ^ 2 := by
    rw [← Real.rpow_add hY, ← Real.rpow_natCast]
    norm_num
  change K * Q ^ 2 * Y * L ^ (-A) < Y ^ 3 * L ^ (-2 * B)
  calc
    _ ≤ K * Y ^ (1 / 8 : ℝ) * Y * L ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2 hK) hY.le)
        (Real.rpow_nonneg hL.le _)
    _ = (K * L ^ (2 * B - A)) * (Y ^ (1 / 8 : ℝ) * Y * L ^ (-2 * B)) := by
      rw [← hLsplit]
      ring
    _ < Y ^ (15 / 8 : ℝ) * (Y ^ (1 / 8 : ℝ) * Y * L ^ (-2 * B)) :=
      mul_lt_mul_of_pos_right hstrict (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hYsplit]; ring


/-- The reference error in page 51 display 5.17 is too large at the
modulus-one window of page 3. Its subexponential term alone eventually
exceeds every fixed multiple of Q with any fixed logarithm power. -/
theorem reference_error_exceeds_principal_window {ε : ℝ} (hε : 0 < ε)
    (A K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in Filter.atTop,
      K * (sieveQ ε x : ℝ) * Real.log x ^ (-A) <
        x ^ (11 / 20 + ε) * Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ)) := by
  let θ : ℝ := 11 / 20 + ε
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hlog := ((isLittleO_log_rpow_rpow_atTop (-A)
    (show 0 < θ / 2 by positivity)).const_mul_left K).bound (show 0 < (1 : ℝ) by norm_num)
  have hroot := ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (20 / θ)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hlog, hroot] with x hx hL hroot
  let L := Real.log x
  let Q : ℝ := sieveQ ε x
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL0 : 0 < L := Real.log_pos hx
  have hQ : Q ≤ x ^ (θ / 16) := by
    have h := S64LowExcCharNP.sieveQ_le_sixteenth (ε := ε)
      (Real.one_le_rpow hx.le hθ.le)
    change Q ≤ (x ^ θ) ^ (1 / 16 : ℝ) at h
    rw [← Real.rpow_mul hx0.le] at h
    simpa only [div_eq_mul_inv, one_mul] using h
  have hsmall : K * L ^ (-A) ≤ x ^ (θ / 2) := by
    change ‖K * L ^ (-A)‖ ≤ 1 * ‖x ^ (θ / 2)‖ at hL
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hK (Real.rpow_nonneg hL0.le _)), abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      using hL
  have hlarge : 5 ≤ (θ / 4) * L ^ (2 / 3 : ℝ) := by
    have h := (div_le_iff₀ hθ).1 (show 20 / θ ≤ L ^ (2 / 3 : ℝ) from hroot)
    linarith
  have hpow : L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hexp : Real.exp (5 * L ^ (1 / 3 : ℝ)) ≤ x ^ (θ / 4) := by
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.2
    calc
      _ ≤ ((θ / 4) * L ^ (2 / 3 : ℝ)) * L ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hL0.le _)
      _ = Real.log x * (θ / 4) := by rw [mul_assoc, hpow, mul_comm]
  change K * Q * L ^ (-A) < x ^ θ * Real.exp (-5 * L ^ (1 / 3 : ℝ))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (lt_div_iff₀ (Real.exp_pos _)).2
  calc
    _ = Q * (K * L ^ (-A)) * Real.exp (5 * L ^ (1 / 3 : ℝ)) := by ring
    _ ≤ x ^ (θ / 16) * x ^ (θ / 2) * x ^ (θ / 4) := by gcongr
    _ = x ^ (θ * (13 / 16)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    _ < x ^ θ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)

end LeanLab.BHP1997.SplitP01

import LeanLab.BHP1997.SPLIT_P02_prime_density

/-!
The nonprincipal prime interval estimate from P0069 pages 33 and 42.
This uses the established prime-density module and avoids the later six-prime estimates.
The finite Abel step follows BHP1997.Task792UpperSupply.
The reference-width comparison follows BHP1997.T131C7Nonprincipal866.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Classical Complex Filter LeanLab.BHP1997
open scoped BigOperators

/-- P0069 pages 33 and 42. Siegel Walfisz for a prime interval, with the
prime power error and Abel denominator retained. -/
theorem nonprincipal_prime_window_siegel_walfisz (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        (q : ℝ) ≤ Real.log m ^ A →
        ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          (2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) +
            4 * Real.sqrt n * Real.log n) / Real.log (m + 1) := by
  obtain ⟨c, K, hc, hK, htheta⟩ := P02PrimeDensity.t131_thetaChi_delta_bound A hA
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
  have habel := P02PrimeDensity.t131_abel_bound (b := b) (w := fun k => (Real.log k)⁻¹) hmn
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

/-- P0069 pages 33 and 42. The same error on windows with a power-size
lower endpoint saves any logarithmic power relative to the reference width. -/
theorem nonprincipal_prime_window_log_saving {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (M : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ m n : ℕ,
      x ^ a ≤ (m : ℝ) → m ≤ n → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * n * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ (-M) := by
  obtain ⟨c, K, hc, hK, hsw⟩ :=
    nonprincipal_prime_window_siegel_walfisz (2 * A) (by positivity)
  let d := c * Real.sqrt a
  have hd : 0 < d := mul_pos hc (Real.sqrt_pos.mpr ha)
  let C := 2 * K + 4 * Real.exp (c ^ 2 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsixth : Tendsto (fun x : ℝ => Real.log x ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hexp : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (M + 1) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (M + 1)) 3
      (by norm_num)).comp hroot
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)]
      with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * (M + 1)) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_pos hx1).le,
      show (1 / 3 : ℝ) * (3 * (M + 1)) = M + 1 by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hexp.and
    ((hsixth.eventually_ge_atTop (6 / d)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (max (1 / a) (1 / a ^ 2)))).and
      (((tendsto_rpow_atTop ha).eventually_ge_atTop 2).and (eventually_gt_atTop (1 : ℝ))))))
  refine ⟨C, X, hC, fun x hx q hq hqA χ hχ m n hm hmn hn => ?_⟩
  obtain ⟨hex, hsix, hlog, hlarge, hx1⟩ := hX x hx
  let L := Real.log x
  let R := L ^ (1 / 3 : ℝ)
  let E := Real.exp (-d * Real.sqrt L)
  let η := Real.exp (-3 * R)
  have hL : 0 < L := Real.log_pos hx1
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlog
  have hm2 : 2 ≤ m := by exact_mod_cast hlarge.trans hm
  have hn2 := hm2.trans hmn
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hlm : a * L ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) hm
    rw [Real.log_rpow (zero_lt_one.trans hx1)] at h
    exact h
  have hlm1 : 1 ≤ Real.log (m : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
    have hm' := (div_le_iff₀ ha).mp h
    exact (by simpa only [mul_comm] using hm' : 1 ≤ a * L).trans hlm
  have hqa : (q : ℝ) ≤ Real.log (m : ℝ) ^ (2 * A) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
    have hsq : L ≤ (a * L) ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).mp h) hL.le
      nlinarith
    have hcomp : L ≤ Real.log (m : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact hsq.trans (pow_le_pow_left₀ (mul_nonneg ha.le hL.le) hlm 2)
    rw [Real.rpow_mul (by linarith : 0 ≤ Real.log (m : ℝ))]
    exact hqA.trans (Real.rpow_le_rpow hL.le hcomp hA.le)
  have hEm : Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) ≤ E := by
    have hs := Real.sqrt_le_sqrt hlm
    rw [Real.sqrt_mul ha.le] at hs
    apply Real.exp_le_exp.mpr
    dsimp [E, d]
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  have hEn : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤ E := by
    refine (Real.exp_le_exp.mpr ?_).trans hEm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h := Real.sqrt_le_sqrt (Real.log_le_log hm0 hmnR)
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hSn : Real.sqrt (n : ℝ) ≤ Real.exp (c ^ 2 / 2) * ((n : ℝ) * E) := by
    refine (LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) ?_).trans ?_
    · exact_mod_cast (by omega : 1 ≤ n)
    · gcongr
  have hlN : Real.log (n : ℝ) ≤ L := Real.log_le_log hn0 hn
  have hden : 1 ≤ Real.log ((m : ℝ) + 1) :=
    hlm1.trans (Real.log_le_log hm0 (by linarith))
  haveI : NeZero q := ⟨by omega⟩
  have hprime := hsw m n hm2 hmn q χ hχ hqa
  have hnum : 2 * K * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) +
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ C * n * (L * E) := by
    calc
      _ ≤ 2 * K * (n : ℝ) * E + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by gcongr
      _ ≤ 2 * K * (n : ℝ) * E * L + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by
        refine add_le_add ?_ le_rfl
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1
          (by positivity : 0 ≤ 2 * K * (n : ℝ) * E)
      _ = _ := by dsimp [C]; ring
  have hη2 : E ≤ η * η := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hsix) (by positivity : 0 ≤ R)
    have heq : L ^ (1 / 6 : ℝ) * R = Real.sqrt L := by
      rw [show R = L ^ (1 / 3 : ℝ) by rfl, ← Real.rpow_add hL, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hthreshold : 6 * R ≤ d * Real.sqrt L := by
      calc
        6 * R = R * 6 := by ring
        _ ≤ R * (L ^ (1 / 6 : ℝ) * d) := hmul
        _ = d * (L ^ (1 / 6 : ℝ) * R) := by ring
        _ = _ := by rw [heq]
    dsimp [E, η]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by change -d * Real.sqrt L ≤ -3 * R + -3 * R; linarith only [hthreshold])
  have hsmall : L * η ≤ L ^ (-M) := by
    calc
      _ = L ^ (-M) * (L ^ (M + 1) * η) := by
        rw [← mul_assoc, ← Real.rpow_add hL, show -M + (M + 1) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ L ^ (-M))
  have hscale : L * E ≤ η * L ^ (-M) := by
    calc
      _ ≤ L * (η * η) := mul_le_mul_of_nonneg_left hη2 hL.le
      _ = η * (L * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  refine (hprime.trans ((div_le_self (by positivity) hden).trans hnum)).trans ?_
  change C * (n : ℝ) * (L * E) ≤ C * (n : ℝ) * η * L ^ (-M)
  calc
    _ ≤ (C * (n : ℝ)) * (η * L ^ (-M)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task913

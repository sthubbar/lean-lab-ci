/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.DecompF6019
import LeanLab.SchnirelmannGoldbach.Chebyshev
import LeanLab.Song2020.Consequences139

namespace LeanLab.Song2020.CosineArcAudit786

open Filter MeasureTheory LeanLab.Song2020.State1562 LeanLab.Song2020.DecompF6019
open LeanLab.CircleOrth (ee ee_add continuous_ee)

noncomputable section

/-- Song page 3, Lemma 3, the phase at one half. Each odd window prime contributes minus
one, while the prime two contributes one. -/
theorem gS_half786 (n : ℕ) (y : ℝ) (h₂ : 2 ∈ windowPrimes n y) :
    gS n y (1 / 2) = 2 - ((windowPrimes n y).card : ℂ) := by
  have he (p : ℕ) : eC ((1 / 2 : ℝ) * p) = (-1 : ℂ) ^ p := by
    unfold eC
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 * (p : ℂ)) =
      (p : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring]
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hsum : (∑ p ∈ (windowPrimes n y).erase 2, eC ((1 / 2 : ℝ) * p)) =
      -(((windowPrimes n y).erase 2).card : ℂ) := by
    calc
      _ = ∑ _p ∈ (windowPrimes n y).erase 2, (-1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
        have hprime := (Finset.mem_filter.mp hp).2.1
        exact (he p).trans (hprime.odd_of_ne_two hne).neg_one_pow
      _ = _ := by simp
  unfold gS
  rw [← Finset.sum_erase_add _ _ h₂, hsum, he]
  have hcard : (((windowPrimes n y).erase 2).card : ℂ) + 1 =
      ((windowPrimes n y).card : ℂ) := by
    exact_mod_cast Finset.card_erase_add_one h₂
  rw [show (-1 : ℂ) ^ (2 : ℕ) = 1 by norm_num]
  linear_combination -hcard

/-- Audit of the cosine arc route to Song page 3, Lemma 3. For every proposed
constant and cutoff, a window with radius n over three and frequency one half
violates the minor arc supremum estimate. -/
theorem cosine_minor_arc_witness786 (B : ℝ) (hB : 0 ≤ B) (N₀ : ℕ) :
    ∃ n : ℕ, Odd n ∧ N₀ ≤ n ∧
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (n : ℝ) / 3 ∧
      (1 / 2 : ℝ) ∈ (majorArcSetF6019 n ((n : ℝ) / 3))ᶜ ∩ Set.Ioc (0 : ℝ) 1 ∧
      B * (((n : ℝ) / 3) / Real.log (n : ℝ) ^ 4) < ‖gS n ((n : ℝ) / 3) (1 / 2)‖ := by
  obtain ⟨c, hc, M, hM⟩ := LeanLab.SchnirelmannGoldbach.pi_lower
  have hloglim : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Mlog, hMlog⟩ := eventually_atTop.mp (hloglim.eventually_gt_atTop (1 + 2 * B / c))
  obtain ⟨Mcount, hMcount⟩ := eventually_atTop.mp
    (Nat.tendsto_primeCounting.eventually_ge_atTop (4 : ℕ))
  let m := max (3 ^ 8) (max N₀ (max M (max Mlog Mcount)))
  let n := 2 * m + 1
  have hm8 : 3 ^ 8 ≤ m := le_max_left _ _
  have hm2 : 2 ≤ m := by omega
  have hn8 : (3 : ℝ) ^ (8 : ℕ) ≤ n := by
    exact_mod_cast (show 3 ^ 8 ≤ n by dsimp [n]; omega)
  have hnpos : (0 : ℝ) < n := by positivity
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ho : Odd n := ⟨m, rfl⟩
  have hm_le_n : (m : ℝ) ≤ n := by
    exact_mod_cast (show m ≤ n by dsimp [n]; omega)
  have hn2 : (n : ℝ) / 3 ≤ m := by
    dsimp [n]
    push_cast
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)]
  have hroot : (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    calc
      _ = ((3 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hn8 (by norm_num)
  have hwindow : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (n : ℝ) / 3 := by
    have hprod : (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) = n := by
      rw [← Real.rpow_add hnpos]
      norm_num
    linarith [mul_le_mul_of_nonneg_left hroot
      (Real.rpow_nonneg hnpos.le ((7 : ℝ) / 8))]
  have hsub : Nat.primesLE m ⊆ windowPrimes n ((n : ℝ) / 3) := by
    intro p hp
    obtain ⟨hp_le, hprime⟩ := Nat.mem_primesLE.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpR : (p : ℝ) ≤ m := by exact_mod_cast hp_le
    have hp_top : (p : ℝ) < (n : ℝ) / 3 + (n : ℝ) / 3 := by
      dsimp [n]
      push_cast
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hprime, abs_lt.mpr ⟨?_, ?_⟩⟩
    · apply Nat.lt_succ_of_le
      exact_mod_cast hp_top.le.trans (Nat.le_ceil _)
    · linarith
    · linarith
  have h₂ : 2 ∈ windowPrimes n ((n : ℝ) / 3) :=
    hsub (Nat.mem_primesLE.mpr ⟨hm2, Nat.prime_two⟩)
  have hcard : (m.primeCounting : ℝ) ≤ (windowPrimes n ((n : ℝ) / 3)).card := by
    exact_mod_cast (show m.primeCounting ≤ (windowPrimes n ((n : ℝ) / 3)).card by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card hsub)
  have hMbig : M ≤ m := by dsimp [m]; omega
  have hMlogbig : Mlog ≤ m := by dsimp [m]; omega
  have hMcountbig : Mcount ≤ m := by dsimp [m]; omega
  have hcount4 : (4 : ℝ) ≤ (windowPrimes n ((n : ℝ) / 3)).card :=
    (by exact_mod_cast hMcount m hMcountbig : (4 : ℝ) ≤ m.primeCounting).trans hcard
  have hlogcmp := Real.log_le_log hmpos hm_le_n
  have hloglarge : 1 + 2 * B / c < Real.log (n : ℝ) :=
    (hMlog m hMlogbig).trans_le hlogcmp
  have hlog1 : 1 ≤ Real.log (n : ℝ) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * B / c)).trans hloglarge.le
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hlogm : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hmass : c * ((n : ℝ) / 3) / Real.log (n : ℝ) ≤
      (windowPrimes n ((n : ℝ) / 3)).card := by
    calc
      _ ≤ c * m / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 hc.le) hlogpos.le
      _ ≤ c * m / Real.log (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogm hlogcmp
      _ ≤ _ := (hM m hMbig).trans hcard
  have hnorm : ((windowPrimes n ((n : ℝ) / 3)).card : ℝ) - 2 ≤
      ‖gS n ((n : ℝ) / 3) (1 / 2)‖ := by
    calc
      _ = -(gS n ((n : ℝ) / 3) (1 / 2)).re := by
        rw [gS_half786 n _ h₂]
        simp
      _ ≤ |(gS n ((n : ℝ) / 3) (1 / 2)).re| := neg_le_abs _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hmain : (c * ((n : ℝ) / 3) / Real.log (n : ℝ)) / 2 ≤
      ‖gS n ((n : ℝ) / 3) (1 / 2)‖ := by linarith
  have hcos : Real.cos (2 * Real.pi * (n : ℝ) * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * Real.pi by ring,
      Real.cos_nat_mul_pi, ho.neg_one_pow]
  have hNbig : N₀ ≤ n := by dsimp [n, m]; omega
  refine ⟨n, ho, hNbig, hwindow, ⟨?_, by norm_num⟩, ?_⟩
  · change ¬ 0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * (1 / 2))
    rw [hcos]
    norm_num
  · apply lt_of_lt_of_le _ hmain
    have hlogcube : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 3 := by
      have h := pow_le_pow_right₀ hlog1 (show 1 ≤ (3 : ℕ) by decide)
      simpa using h
    have hmargin : 2 * B < c * Real.log (n : ℝ) ^ 3 := by
      have hdiv : 2 * B / c < Real.log (n : ℝ) ^ 3 :=
        (by linarith only [hloglarge] : 2 * B / c < Real.log (n : ℝ)).trans_le hlogcube
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp hdiv
    have hypos : (0 : ℝ) < (n : ℝ) / 3 := by positivity
    calc
      _ = B * ((n : ℝ) / 3) / Real.log (n : ℝ) ^ 4 := by rw [mul_div_assoc]
      _ < _ := by
        apply (div_lt_iff₀ (by positivity : 0 < Real.log (n : ℝ) ^ 4)).mpr
        rw [show c * ((n : ℝ) / 3) / Real.log (n : ℝ) / 2 * Real.log (n : ℝ) ^ 4 =
            (c * Real.log (n : ℝ) ^ 3) * ((n : ℝ) / 3) / 2 by
          field_simp]
        exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
          (by simpa only [mul_assoc, mul_left_comm, mul_comm] using
            mul_lt_mul_of_pos_right hmargin hypos)

/-- The exact minor arc leaf of the cosine route is false. -/
theorem cosine_minor_arc_type_false786 : ¬ (type_of% @minor_arc_bound_F6019) := by
  rintro ⟨B, hB, N₀, h⟩
  obtain ⟨n, hnodd, hn, hy, hhalf, hlt⟩ := cosine_minor_arc_witness786 B hB N₀
  exact (not_lt_of_ge (h n hnodd hn _ hy le_rfl _ hhalf)) hlt

/-- Audit of the cosine arc route to Song page 3, Lemma 3. The signed Fourier
coefficients on the cosine set vanish strictly between minus n and n, except
for the constant coefficient, which is one half. -/
theorem cosine_arc_fourier786 (n : ℕ) (hn : 0 < n) (y : ℝ) (k : ℤ)
    (hlo : -(n : ℤ) < k) (hhi : k < n) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1, eC ((k : ℝ) * α)) =
      if k = 0 then (1 / 2 : ℂ) else 0 := by
  classical
  let M := majorArcSetF6019 n y
  let F (k : ℤ) := M.indicator (fun α : ℝ => ee ((k : ℝ) * α))
  have hM : MeasurableSet M := majorArcSetF6019_measurable n y
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hperM (x : ℝ) (j : ℤ) : x + (j : ℝ) / n ∈ M ↔ x ∈ M := by
    change (0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * (x + (j : ℝ) / n))) ↔
      0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * x)
    rw [show 2 * Real.pi * (n : ℝ) * (x + (j : ℝ) / n) =
      2 * Real.pi * (n : ℝ) * x + (j : ℝ) * (2 * Real.pi) by
        field_simp, Real.cos_add_int_mul_two_pi]
  have hper (j : ℤ) : Function.Periodic (F j) 1 := by
    intro x
    have hx : x + 1 ∈ M ↔ x ∈ M := by
      simpa only [Int.cast_natCast, div_self hnR.ne'] using hperM x (n : ℤ)
    have he : ee (j : ℝ) = 1 := by
      unfold ee
      rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    by_cases hxmem : x ∈ M
    · simp only [F, Set.indicator_of_mem hxmem, Set.indicator_of_mem (hx.mpr hxmem),
        mul_add, mul_one, ee_add, he]
    · simp [F, hxmem, mt hx.mp hxmem]
  have hshift (j : ℤ) (d : ℝ) :
      (∫ α in (0 : ℝ)..1, F j (α + d)) = ∫ α in (0 : ℝ)..1, F j α := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) d] using (hper j).intervalIntegral_add_eq d 0
  have hconvert :
      (∫ α in (0 : ℝ)..1, F k α) =
        ∫ α in M ∩ Set.Ioc (0 : ℝ) 1, eC ((k : ℝ) * α) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    unfold F
    rw [integral_indicator hM, Measure.restrict_restrict hM]
    rfl
  rw [← hconvert]
  split_ifs with hk
  · subst k
    let d : ℝ := 1 / (2 * (n : ℝ))
    have hflip (x : ℝ) :
        Real.cos (2 * Real.pi * (n : ℝ) * (x + d)) =
          -Real.cos (2 * Real.pi * (n : ℝ) * x) := by
      rw [show 2 * Real.pi * (n : ℝ) * (x + d) = 2 * Real.pi * (n : ℝ) * x + Real.pi by
        dsimp [d]
        field_simp, Real.cos_add_pi]
    have hcountable : {x : ℝ | Real.cos (2 * Real.pi * (n : ℝ) * x) = 0}.Countable := by
      refine (Set.countable_range (fun j : ℤ =>
        ((2 * (j : ℝ) + 1) * Real.pi / 2) / (2 * Real.pi * (n : ℝ)))).mono ?_
      intro x hx
      obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.mp hx
      exact ⟨j, (div_eq_iff (by positivity : 2 * Real.pi * (n : ℝ) ≠ 0)).mpr
        (by linarith only [hj])⟩
    have hz : ∀ᵐ x : ℝ ∂volume, Real.cos (2 * Real.pi * (n : ℝ) * x) ≠ 0 :=
      hcountable.ae_notMem volume
    have hsum : ∀ᵐ x : ℝ ∂volume, F 0 x + F 0 (x + d) = (1 : ℂ) := by
      filter_upwards [hz] with x hx
      have hm : x ∈ M ↔ 0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * x) := Iff.rfl
      have hmd : x + d ∈ M ↔ 0 ≤ -Real.cos (2 * Real.pi * (n : ℝ) * x) := by
        change (0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * (x + d))) ↔ _
        rw [hflip]
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · simp [F, ee, mt hm.mp (not_le.mpr hneg), hmd.mpr (by linarith)]
      · simp [F, ee, hm.mpr hpos.le, mt hmd.mp (by linarith)]
    have hI (a b : ℝ) : IntervalIntegrable (F 0) volume a b := by
      rw [intervalIntegrable_iff]
      exact (continuous_ee.comp (continuous_const.mul continuous_id)).integrableOn_uIoc.indicator hM
    have hId : IntervalIntegrable (fun x => F 0 (x + d)) volume 0 1 := by
      simpa using (hI (0 + d) (1 + d)).comp_add_right d
    have h := intervalIntegral.integral_congr_ae (a := (0 : ℝ)) (b := 1)
      (hsum.mono fun _ hx _ => hx)
    rw [intervalIntegral.integral_add (hI 0 1) hId, hshift] at h
    norm_num at h
    linear_combination h / 2
  · let d : ℝ := 1 / n
    have hMul (x : ℝ) : F k (x + d) = ee ((k : ℝ) * d) * F k x := by
      have hx : x + d ∈ M ↔ x ∈ M := by simpa [d] using hperM x 1
      by_cases hxmem : x ∈ M
      · simp only [F, Set.indicator_of_mem hxmem, Set.indicator_of_mem (hx.mpr hxmem),
          mul_add, ee_add]
        rw [mul_comm]
      · simp [F, hxmem, mt hx.mp hxmem]
    have hz : ee ((k : ℝ) * d) ≠ 1 := by
      intro he
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp he
      have hx := congrArg Complex.im hj
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.intCast_re, Complex.intCast_im] at hx
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hratio : (k : ℝ) * d = (j : ℝ) := by
        apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
        calc
          2 * Real.pi * ((k : ℝ) * d) = (j : ℝ) * (2 * Real.pi) := by simpa using hx
          _ = _ := mul_comm _ _
      have hjR : (j : ℝ) = (k : ℝ) / n := by
        rw [← hratio]
        simp [d, div_eq_mul_inv]
      have hjlo : (-1 : ℝ) < j := by
        rw [hjR, lt_div_iff₀ hnR, neg_one_mul]
        exact_mod_cast (show -(n : ℤ) < k from hlo)
      have hjhi : (j : ℝ) < 1 := by
        rw [hjR, div_lt_iff₀ hnR, one_mul]
        exact_mod_cast hhi
      have hjlo' : (-1 : ℤ) < j := by exact_mod_cast hjlo
      have hjhi' : j < 1 := by exact_mod_cast hjhi
      have hj0 : j = 0 := by omega
      have hk0 : (k : ℝ) = 0 := by
        rw [hj0, Int.cast_zero] at hjR
        exact (div_eq_zero_iff.mp hjR.symm).resolve_right hnR.ne'
      exact hk (by exact_mod_cast hk0)
    have h := hshift k d
    simp_rw [hMul, intervalIntegral.integral_const_mul] at h
    have hzero : (ee ((k : ℝ) * d) - 1) * (∫ x in (0 : ℝ)..1, F k x) = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz)

/-- Audit of the cosine arc route to Song page 3, Lemma 3. For windows of radius at
most n over three, the cosine arc cubic integral is exactly half of the full integral. -/
theorem cosine_arc_cube786 (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : y ≤ (n : ℝ) / 3) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
      gS n y α ^ 3 * eC (-(n * α))) = (1 / 2 : ℂ) * gCube n y := by
  classical
  let S := majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1
  let P := windowPrimes n y
  let term (p q r : ℕ) (α : ℝ) := eC ((((p : ℤ) + q + r - n : ℤ) : ℝ) * α)
  have hcont (p q r : ℕ) : Continuous (term p q r) := by
    unfold term eC
    fun_prop
  have hexpand (α : ℝ) : gS n y α ^ 3 * eC (-(n * α)) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, term p q r α := by
    change (∑ p ∈ P, eC (α * p)) ^ 3 * eC (-(n * α)) = _
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [term, show eC = ee from rfl, ← ee_add]
    congr 1
    push_cast
    ring
  have hupper (p : ℕ) (hp : p ∈ P) : (p : ℝ) < 2 * (n : ℝ) / 3 := by
    have h := (abs_lt.mp (Finset.mem_filter.mp hp).2.2).2
    linarith
  have hint (p q r : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) :
      (∫ α in S, term p q r α) = (1 / 2 : ℂ) * (if p + q + r = n then 1 else 0) := by
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
    have hi : p + q + r < 2 * n := by
      have h : (p : ℝ) + (q : ℝ) + (r : ℝ) < 2 * (n : ℝ) :=
        by linarith [hupper p hp, hupper q hq, hupper r hr]
      exact_mod_cast h
    have hlow : -(n : ℤ) < (p : ℤ) + q + r - n := by omega
    have hhigh : (p : ℤ) + q + r - n < n := by omega
    have hzero : (p : ℤ) + q + r - n = 0 ↔ p + q + r = n := by omega
    rw [show (∫ α in S, term p q r α) =
      ∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        eC ((((p : ℤ) + q + r - n : ℤ) : ℝ) * α) from rfl,
      cosine_arc_fourier786 n hn y _ hlow hhigh]
    simp only [hzero]
    split_ifs <;> simp
  have hcount : gCube n y = ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P,
      if p + q + r = n then (1 : ℂ) else 0 := by
    simpa [gCube, gS, P] using ternary_nat139 P (fun _ => (1 : ℂ)) n
  change (∫ α in S, gS n y α ^ 3 * eC (-(n * α))) = _
  simp_rw [hexpand]
  rw [integral_finsetSum P (fun p _ =>
    (continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun r _ =>
      hcont p q r).integrableOn_Ioc.mono_set Set.inter_subset_right), hcount,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum P (fun q _ =>
    (continuous_finsetSum _ fun r _ => hcont p q r).integrableOn_Ioc.mono_set
      Set.inter_subset_right), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [integral_finsetSum P (fun r _ => (hcont p q r).integrableOn_Ioc.mono_set
    Set.inter_subset_right), Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr => hint p q r hp hq hr

/-- Audit of the cosine arc route to Song page 3, Lemma 3. The full integral and the
cosine arc integral cannot both have the main term of Lemma 3 to its stated precision. -/
theorem cosine_arc_cannot_share_asymptotic786 :
    ¬ (Lemma3 (7 / 8) ∧ (type_of% @major_arc_asymptotic_F6019)) := by
  rintro ⟨⟨C, N₁, hfull⟩, ⟨A, N₂, harc⟩⟩
  obtain ⟨c, hc, hlower⟩ := singular_lower
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (hloglim.eventually_gt_atTop (max 1 ((C + 2 * A) / (3 * c))))
  obtain ⟨n, hnodd, hn, hy, _, _⟩ :=
    cosine_minor_arc_witness786 0 le_rfl (max N₁ (max N₂ (max N₃ 1)))
  have hnpos : 0 < n := by omega
  let y : ℝ := (n : ℝ) / 3
  have hypos : 0 < y := by dsimp [y]; exact div_pos (by exact_mod_cast hnpos) (by norm_num)
  have hlogbig := hN₃ n (by omega)
  have hlog : 0 < Real.log (n : ℝ) := lt_trans (by positivity : (0 : ℝ) < max 1 ((C + 2 * A) / (3 * c))) hlogbig
  have hs := hlower n hnodd
  have hspos : 0 < singular3 n := hc.trans_le hs
  have hfull := hfull n hnodd (by omega) y hy le_rfl
  have harc := harc n hnodd (by omega) y hy le_rfl
  rw [cosine_arc_cube786 n hnpos y le_rfl] at harc
  have hM : 0 < mainTerm n y := by unfold mainTerm; positivity
  have hE : 0 < y ^ 2 / Real.log (n : ℝ) ^ 4 := by positivity
  have hmain : mainTerm n y ≤ (C + 2 * A) * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
    calc
      _ = ‖(mainTerm n y : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
      _ = ‖(gCube n y - (mainTerm n y : ℂ)) -
          2 * ((1 / 2 : ℂ) * gCube n y - (mainTerm n y : ℂ))‖ := by
        congr 1
        ring
      _ ≤ ‖gCube n y - (mainTerm n y : ℂ)‖ +
          2 * ‖(1 / 2 : ℂ) * gCube n y - (mainTerm n y : ℂ)‖ := by
        simpa [norm_mul] using norm_sub_le (gCube n y - (mainTerm n y : ℂ))
          ((2 : ℂ) * ((1 / 2 : ℂ) * gCube n y - (mainTerm n y : ℂ)))
      _ ≤ _ := by linarith only [hfull, harc]
  have hmargin : C + 2 * A < 3 * singular3 n * Real.log (n : ℝ) := by
    have hd := (lt_of_le_of_lt (le_max_right _ _) hlogbig)
    have hc' : C + 2 * A < Real.log (n : ℝ) * (3 * c) := (div_lt_iff₀ (by positivity)).mp hd
    exact hc'.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hs hlog.le])
  have he : mainTerm n y =
      (3 * singular3 n * Real.log (n : ℝ)) * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
    unfold mainTerm
    field_simp
  rw [he] at hmain
  exact (not_lt_of_ge hmain) (mul_lt_mul_of_pos_right hmargin hE)

end

end LeanLab.Song2020.CosineArcAudit786

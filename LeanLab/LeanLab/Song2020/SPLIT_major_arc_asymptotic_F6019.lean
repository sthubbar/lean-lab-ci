/-
Split of the major arc asymptotic in `LeanLab.Song2020.DecompF6019`.

The target integral over the cosine arc is split along four steps: the cubic
integrand is expanded into a finite sum of single-frequency Fourier integrals
over the arc, the nonzero Fourier coefficients in the range fixed by the window
vanish, the zero Fourier coefficient is asserted to equal one (this is the
failing step: the actual value is one half), and the resulting ordered prime
triple count is matched to the main term by the full-interval estimate.
-/
import LeanLab.Song2020.DecompF6019

namespace LeanLab.Song2020.DecompF6019

open LeanLab.Song2020 LeanLab.Song2020.State1562

noncomputable section

private lemma eC_add_k7q2 (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma continuous_eC_k7q2 : Continuous eC := by
  unfold eC
  fun_prop

/-- LEAF: expansion step. Expand the cube of the finite prime exponential sum
and integrate term by term over the cosine arc times the unit interval, so the
restricted cubic integral is a finite sum of single-frequency Fourier integrals
over that arc. -/
theorem major_arc_cube_expansion_F6019 (n : ℕ) (y : ℝ) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        gS n y α ^ 3 * eC (-(n * α))) =
      ∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
        ∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
          eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
  classical
  let S := majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1
  let P := windowPrimes n y
  let term (p q r : ℕ) (α : ℝ) :=
    eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)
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
    simp only [term, ← eC_add_k7q2]
    congr 1
    push_cast
    ring
  change (∫ α in S, gS n y α ^ 3 * eC (-(n * α))) =
    ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∫ α in S, term p q r α
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum P (fun p _ =>
    (continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun r _ =>
      hcont p q r).integrableOn_Ioc.mono_set Set.inter_subset_right)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MeasureTheory.integral_finsetSum P (fun q _ =>
    (continuous_finsetSum _ fun r _ => hcont p q r).integrableOn_Ioc.mono_set
      Set.inter_subset_right)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MeasureTheory.integral_finsetSum P (fun r _ => (hcont p q r).integrableOn_Ioc.mono_set
    Set.inter_subset_right)]

private theorem cosine_arc_fourier_k7q2 (n : ℕ) (hn : 0 < n) (y : ℝ) (k : ℤ)
    (hlo : -(n : ℤ) < k) (hhi : k < (n : ℤ)) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1, eC ((k : ℝ) * α)) =
      if k = 0 then (1 / 2 : ℂ) else 0 := by
  classical
  let M := majorArcSetF6019 n y
  let F (k : ℤ) := M.indicator (fun α : ℝ => eC ((k : ℝ) * α))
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
    have he : eC (j : ℝ) = 1 := by
      unfold eC
      rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    by_cases hxmem : x ∈ M
    · simp only [F, Set.indicator_of_mem hxmem, Set.indicator_of_mem (hx.mpr hxmem),
        mul_add, mul_one, eC_add_k7q2, he]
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
    rw [MeasureTheory.integral_indicator hM, MeasureTheory.Measure.restrict_restrict hM]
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
    have hz : ∀ᵐ x : ℝ ∂(MeasureTheory.volume),
        Real.cos (2 * Real.pi * (n : ℝ) * x) ≠ 0 :=
      hcountable.ae_notMem MeasureTheory.volume
    have hsum : ∀ᵐ x : ℝ ∂(MeasureTheory.volume), F 0 x + F 0 (x + d) = (1 : ℂ) := by
      filter_upwards [hz] with x hx
      have hm : x ∈ M ↔ 0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * x) := Iff.rfl
      have hmd : x + d ∈ M ↔ 0 ≤ -Real.cos (2 * Real.pi * (n : ℝ) * x) := by
        change (0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * (x + d))) ↔ _
        rw [hflip]
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · simp [F, eC, mt hm.mp (not_le.mpr hneg), hmd.mpr (by linarith)]
      · simp [F, eC, hm.mpr hpos.le, mt hmd.mp (by linarith)]
    have hI (a b : ℝ) : IntervalIntegrable (F 0) MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff]
      exact (continuous_eC_k7q2.comp (continuous_const.mul continuous_id)).integrableOn_uIoc.indicator hM
    have hId : IntervalIntegrable (fun x => F 0 (x + d)) MeasureTheory.volume 0 1 := by
      simpa using (hI (0 + d) (1 + d)).comp_add_right d
    have h := intervalIntegral.integral_congr_ae (a := (0 : ℝ)) (b := 1)
      (hsum.mono fun _ hx _ => hx)
    rw [intervalIntegral.integral_add (hI 0 1) hId, hshift] at h
    norm_num at h
    linear_combination h / 2
  · let d : ℝ := 1 / n
    have hMul (x : ℝ) : F k (x + d) = eC ((k : ℝ) * d) * F k x := by
      have hx : x + d ∈ M ↔ x ∈ M := by simpa [d] using hperM x 1
      by_cases hxmem : x ∈ M
      · simp only [F, Set.indicator_of_mem hxmem, Set.indicator_of_mem (hx.mpr hxmem),
          mul_add, eC_add_k7q2]
        rw [mul_comm]
      · simp [F, hxmem, mt hx.mp hxmem]
    have hz : eC ((k : ℝ) * d) ≠ 1 := by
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
    have hzero : (eC ((k : ℝ) * d) - 1) * (∫ x in (0 : ℝ)..1, F k x) = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz)

/-- LEAF: nonzero frequency step. For positive n and every integer frequency k
strictly between minus n and n with k nonzero, the Fourier integral of e(k alpha)
over the cosine arc times the unit interval vanishes. -/
theorem major_arc_nonzero_fourier_F6019 (n : ℕ) (hn : 0 < n) (y : ℝ) (k : ℤ)
    (hlo : -(n : ℤ) < k) (hhi : k < (n : ℤ)) (hk : k ≠ 0) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
      eC ((k : ℝ) * α)) = 0 := by
  rw [cosine_arc_fourier_k7q2 n hn y k hlo hhi]
  simp [hk]

/-- LEAF: zero frequency step. For positive n and every y, the zero-frequency
Fourier integral of the constant function one over the cosine arc times the unit
interval is asserted to be one. This is the point where the cosine arc differs
from the full interval: the actual value is one half. -/
theorem major_arc_zero_fourier_F6019 :
    ∀ n : ℕ, 0 < n → ∀ y : ℝ,
      (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        eC (((0 : ℤ) : ℝ) * α)) = 1 := by
  sorry

/-- LEAF: prime triple count estimate. The ordered count of prime triples in the
window whose sum is n matches the main term up to a constant times y squared over
the fourth power of log n, uniformly for odd n with n to the 7/8 at most y at most
n over 3. -/
theorem full_interval_triple_count_asymptotic_F6019 :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ‖(∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
          if p + q + r = n then (1 : ℂ) else 0) - (mainTerm n y : ℂ)‖ ≤
        C * (y ^ 2 / Real.log n ^ 4) := by
  sorry

/-- Assembly of the exact target from the four leaves. -/
theorem major_arc_asymptotic_F6019_split :
    ∃ A : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ‖(∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        gS n y α ^ 3 * eC (-(n * α))) - (mainTerm n y : ℂ)‖ ≤
        A * (y ^ 2 / Real.log n ^ 4) := by
  obtain ⟨C, N₀, hC⟩ := full_interval_triple_count_asymptotic_F6019
  refine ⟨C, N₀, ?_⟩
  intro n hn hnN y hy hy3
  have hnpos : 0 < n := by
    rcases hn with ⟨m, hm⟩
    omega
  have hterm : ∀ p ∈ windowPrimes n y, ∀ q ∈ windowPrimes n y,
      ∀ r ∈ windowPrimes n y,
      (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) =
        if p + q + r = n then (1 : ℂ) else 0 := by
    intro p hp q hq r hr
    have hplt : (p : ℝ) < 2 * (n : ℝ) / 3 := by
      have h := (abs_lt.mp (Finset.mem_filter.mp hp).2.2).2
      linarith
    have hqlt : (q : ℝ) < 2 * (n : ℝ) / 3 := by
      have h := (abs_lt.mp (Finset.mem_filter.mp hq).2.2).2
      linarith
    have hrlt : (r : ℝ) < 2 * (n : ℝ) / 3 := by
      have h := (abs_lt.mp (Finset.mem_filter.mp hr).2.2).2
      linarith
    have hsumlt_real : (p : ℝ) + (q : ℝ) + (r : ℝ) < 2 * (n : ℝ) := by
      linarith
    have hsumlt_nat : p + q + r < 2 * n := by
      by_contra hcon
      have hge : 2 * n ≤ p + q + r := by omega
      have hgeR : 2 * (n : ℝ) ≤ (p : ℝ) + (q : ℝ) + (r : ℝ) := by
        exact_mod_cast hge
      linarith
    have hsumlt : (p : ℤ) + (q : ℤ) + (r : ℤ) < 2 * (n : ℤ) := by
      exact_mod_cast hsumlt_nat
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.1.two_le
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.1.two_le
    have hr2 : 2 ≤ r := (Finset.mem_filter.mp hr).2.1.two_le
    have hsum6 : (6 : ℤ) ≤ (p : ℤ) + (q : ℤ) + (r : ℤ) := by
      have hnat : 6 ≤ p + q + r := by omega
      exact_mod_cast hnat
    have hklo : -((n : ℤ)) < (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) := by
      omega
    have hkhi : (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) < (n : ℤ) := by
      omega
    by_cases hsum : p + q + r = n
    · have hk0 : (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) = 0 := by
        omega
      rw [if_pos hsum, hk0]
      exact major_arc_zero_fourier_F6019 n hnpos y
    · have hkne : (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) ≠ 0 := by
        intro h0
        apply hsum
        omega
      rw [if_neg hsum]
      exact major_arc_nonzero_fourier_F6019 n hnpos y _ hklo hkhi hkne
  have hsum_eq :
      (∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
        ∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
          eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) =
      ∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
        if p + q + r = n then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    exact hterm p hp q hq r hr
  rw [major_arc_cube_expansion_F6019 n y, hsum_eq]
  exact hC n hn hnN y hy hy3

end

end LeanLab.Song2020.DecompF6019

#print axioms LeanLab.Song2020.DecompF6019.major_arc_cube_expansion_F6019
#print axioms LeanLab.Song2020.DecompF6019.major_arc_nonzero_fourier_F6019
#print axioms LeanLab.Song2020.DecompF6019.major_arc_zero_fourier_F6019
#print axioms LeanLab.Song2020.DecompF6019.full_interval_triple_count_asymptotic_F6019
#print axioms LeanLab.Song2020.DecompF6019.major_arc_asymptotic_F6019_split

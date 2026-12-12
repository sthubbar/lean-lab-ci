/-
Kumchev and Liu 2007, arXiv 0801.0130, page 12 Lemma 3.6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BuchstabEstimate764
import LeanLab.KumchevLiu2007.Lemma36RoughCount761
import LeanLab.BHP1997.Decomp308a

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.ChenDoubleSieve.Wu04Functional (IsBuchstab)
open scoped BigOperators

/-- Page 12 Lemma 3.6. A continuous solution with the prescribed initial
values agrees above one with the standard Buchstab function. The difference
of the weighted solutions has zero derivative on each next interval. -/
theorem buchstab_agree_above_one (ω w : ℝ → ℝ) (hω : IsBuchstab ω)
    (hw : ContinuousOn w (Set.Ioi 1))
    (hinit : ∀ t : ℝ, 1 < t → t ≤ 2 → w t = t⁻¹)
    (hderiv : ∀ t : ℝ, 2 < t → HasDerivAt (fun u : ℝ => u * w u) (w (t - 1)) t) :
    ∀ t : ℝ, 1 < t → w t = ω t := by
  have hsmall (t : ℝ) (ht : 1 < t) (ht2 : t ≤ 2) : w t = ω t := by
    rw [hinit t ht ht2, hω.2.1 t ht.le ht2, one_div]
  let f (t : ℝ) := t * w t - t * ω t
  have hf2 : f 2 = 0 := by simp [f, hsmall 2 (by norm_num) le_rfl]
  have hsteps (n : ℕ) : ∀ t : ℝ, 1 < t → t ≤ (n : ℝ) + 2 → w t = ω t := by
    induction n with
    | zero =>
      simpa using hsmall
    | succ n ih =>
      intro t ht htN
      by_cases ht2 : t ≤ 2
      · exact hsmall t ht ht2
      have hlt : 2 < t := lt_of_not_ge ht2
      have hcont : ContinuousOn f (Set.Icc 2 t) := by
        exact (continuousOn_id.mul (hw.mono fun u hu => by
          exact (by norm_num : (1 : ℝ) < 2).trans_le hu.1)).sub
          (continuousOn_id.mul (hω.1.mono fun u hu =>
            (by norm_num : (1 : ℝ) ≤ 2).trans hu.1))
      have hd (u : ℝ) (hu : u ∈ Set.Ioo 2 t) : HasDerivAt f 0 u := by
        have h1 : 1 < u - 1 := by linarith [hu.1]
        have h2 : u - 1 ≤ (n : ℝ) + 2 := by
          push_cast at htN
          linarith [hu.2]
        have hh := (hderiv u hu.1).sub (hω.2.2 u hu.1)
        rw [ih (u - 1) h1 h2, sub_self] at hh
        exact hh
      obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f hlt hcont
        (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      rw [(hd u hu).deriv, hf2, sub_zero] at he
      have hf : f t = 0 := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      dsimp [f] at hf
      exact mul_left_cancel₀ (by linarith : t ≠ 0) (sub_eq_zero.mp hf)
  intro t ht
  exact hsteps ⌈t⌉₊ t ht ((Nat.le_ceil t).trans (by linarith))

/-- Page 12 Lemma 3.6 with the threshold uniform over solutions in its
printed differential-delay description. Uniqueness on the sampled range
permits using the threshold for the standard solution. -/
theorem lemma36_buchstab_estimate (c : ℝ) : Task764.lemma36BuchstabEstimate c := by
  intro A hA
  by_cases hc : 0 < c
  · obtain ⟨ω, hω, hzero⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists
    obtain ⟨x0, hx0, hcount⟩ := lemma36_rough_count ω hω hzero c A hc hA
    refine ⟨1, x0, one_pos, hx0, ?_⟩
    intro w hw hinit hderiv x z hx hz hzx hxc
    have hset : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => z < (n : ℝ)) =
        Finset.Ioc ⌊z⌋₊ ⌊x⌋₊ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hnx⟩, hzn⟩
        exact ⟨by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ z)).trans_lt hzn, hnx⟩
      · rintro ⟨hzn, hnx⟩
        have hn : ⌊z⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hzn
        refine ⟨⟨by omega, hnx⟩, (Nat.lt_floor_add_one z).trans_le ?_⟩
        exact_mod_cast hn
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    have hωeq (n : ℕ) (hn : n ∈ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊) :
        ω (Real.log n / Real.log z) = w (Real.log n / Real.log z) := by
      rw [← hset] at hn
      have hzn := (Finset.mem_filter.mp hn).2
      have harg : 1 < Real.log n / Real.log z := by
        rw [lt_div_iff₀ hlogz, one_mul]
        exact Real.log_lt_log (by linarith) hzn
      exact (buchstab_agree_above_one ω w hω hw hinit hderiv _ harg).symm
    have h := hcount x z hx hz hzx hxc
    rw [hset, Finset.sum_congr rfl (fun n hn => congrArg (fun r : ℝ => r / Real.log z) (hωeq n hn)),
      ← Finset.sum_div] at h
    simpa only [one_mul, one_div, inv_mul_eq_div] using h
  · refine ⟨1, 2, one_pos, le_rfl, ?_⟩
    intro w hw hinit hderiv x z hx hz hzx hxc
    have hc' : z ^ c ≤ 1 := by
      rw [← Real.rpow_zero z]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_not_gt hc)
    linarith

end LeanLab.KumchevLiu2007.BlockSplit628

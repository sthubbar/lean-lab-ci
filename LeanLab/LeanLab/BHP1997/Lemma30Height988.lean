/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Thm4Statement

namespace LeanLab.BHP1997.Lemma30

open Filter MeasureTheory Set

/-- Page 45, display 5.6. A bound growing linearly with the height can be
integrated against the window kernel with a constant independent of the
upper height. -/
theorem window_integral_le_of_linear_growth {U T H : ℝ} (hU : 0 < U)
    (hT : 0 ≤ T) (hH : 0 ≤ H) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hlinear : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, f s) ≤ H * (U + t)) :
    (∫ t in (0 : ℝ)..T, f t / (U ^ 2 + t ^ 2)) ≤ 4 * H / U := by
  let F (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  let g (t : ℝ) := (U + t)⁻¹
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < U + t := add_pos_of_pos_of_nonneg hU ht.1
  have huIcc : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hFd (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hFd t).continuousAt
  have hgpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < g t := inv_pos.mpr (hpos t ht)
  have hgc : ContinuousOn g (Icc 0 T) :=
    (continuous_const.add continuous_id).continuousOn.inv₀
      (fun t ht => (hpos t ht).ne')
  have hgd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt g (-g t ^ 2) t := by
    have hb : HasDerivAt (fun v : ℝ => U + v) 1 t := (hasDerivAt_id t).const_add U
    convert hb.inv (hpos t ht).ne' using 1
    simp [g, inv_pow, div_eq_mul_inv]
  have hmv (t : ℝ) (ht : t ∈ Icc 0 T) : (U + t) * g t = 1 :=
    mul_inv_cancel₀ (hpos t ht).ne'
  have hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 T := by
    exact ((huIcc ▸ hgc).pow 2).intervalIntegrable
  have hf2 : IntervalIntegrable (fun t => f t * g t ^ 2) volume 0 T :=
    (hf.continuousOn.mul ((huIcc ▸ hgc).pow 2)).intervalIntegrable
  have hF3 : IntervalIntegrable (fun t => F t * g t ^ 3) volume 0 T :=
    (hFc.continuousOn.mul ((huIcc ▸ hgc).pow 3)).intervalIntegrable
  have hprod (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => F s * g s ^ 2)
        (f t * g t ^ 2 - 2 * (F t * g t ^ 3)) t := by
    rw [huIcc] at ht
    convert (hFd t).mul ((hgd t ht).pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  have hparts := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    (hf2.sub (hF3.const_mul 2))
  have hF0 : F 0 = 0 := by simp [F]
  rw [intervalIntegral.integral_sub hf2 (hF3.const_mul 2), intervalIntegral.integral_const_mul,
    hF0, zero_mul, sub_zero] at hparts
  have hgint : (∫ s in (0 : ℝ)..T, g s ^ 2) = g 0 - g T := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t => -g t) (g t ^ 2) t := by
      intro t ht
      rw [huIcc] at ht
      change HasDerivAt (-g) (g t ^ 2) t
      simpa only [neg_neg] using (hgd t ht).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg2]
    ring
  have hterm (t : ℝ) (ht : t ∈ Icc 0 T) (n : ℕ) :
      F t * g t ^ (n + 1) ≤ H * g t ^ n := by
    calc F t * g t ^ (n + 1) ≤ H * (U + t) * g t ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hlinear t ht) (pow_nonneg (hgpos t ht).le _)
      _ = H * g t ^ n := by
          rw [pow_succ]
          calc H * (U + t) * (g t ^ n * g t) =
              H * g t ^ n * ((U + t) * g t) := by ring
            _ = _ := by rw [hmv t ht, mul_one]
  have hF3bound : (∫ s in (0 : ℝ)..T, F s * g s ^ 3) ≤ H * (g 0 - g T) := by
    rw [← hgint, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT hF3 (hg2.const_mul H)
      (fun t ht => hterm t ht 2)
  have hFend : F T * g T ^ 2 ≤ H * g T := by
    simpa using hterm T ⟨hT, le_rfl⟩ 1
  have hweighted : (∫ t in (0 : ℝ)..T, f t * g t ^ 2) ≤ 2 * H * g 0 := by
    linarith [mul_nonneg hH (hgpos T ⟨hT, le_rfl⟩).le]
  have hkernel :
      (∫ t in (0 : ℝ)..T, f t / (U ^ 2 + t ^ 2)) ≤ 2 * (∫ t in (0 : ℝ)..T, f t * g t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT ?_ (hf2.const_mul 2) ?_
    · refine (hf.continuousOn.div
        (((continuous_const : Continuous fun _ : ℝ => U ^ 2).add (continuous_id.pow 2)).continuousOn)
        (fun t ht => (add_pos_of_pos_of_nonneg (pow_pos hU 2) (sq_nonneg t)).ne')).intervalIntegrable
    · intro t ht
      have hsq : (U + t) ^ 2 ≤ 2 * (U ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (U - t)]
      have hk : 1 / (U ^ 2 + t ^ 2) ≤ 2 / (U + t) ^ 2 := by
        apply (div_le_div_iff₀ (by positivity) (pow_pos (hpos t ht) 2)).mpr
        simpa using hsq
      simpa [g, inv_pow, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hk (hf0 t ht)
  calc _ ≤ 2 * (2 * H * g 0) := hkernel.trans (mul_le_mul_of_nonneg_left hweighted (by norm_num))
    _ = 4 * H / U := by simp [g, div_eq_mul_inv]; ring

/-- Page 45, display 5.6. A shift at most the cutoff height preserves
the weighted estimate from a centered linear-growth bound. -/
theorem window_integral_shift_le {U T H v : ℝ} (hU : 0 < U)
    (hT : 0 ≤ T) (hH : 0 ≤ H) (hv : |v| ≤ U) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t)
    (hlinear : ∀ R : ℝ, U ≤ R → R ≤ T + U → (∫ s in (-R)..R, f s) ≤ H * R) :
    (∫ t in (-T)..T, f (t + v) / (U ^ 2 + t ^ 2)) ≤ 4 * H / U := by
  have hsym (r : ℝ) (p : ℝ → ℝ) (hp : Continuous p) :
      (∫ t in (-r)..r, p t) = ∫ t in (0 : ℝ)..r, p t + p (-t) := by
    have hpneg : Continuous (fun t => p (-t)) := hp.comp continuous_neg
    rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _)
      (hpneg.intervalIntegrable _ _), intervalIntegral.integral_comp_neg,
      neg_zero, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable _ _)
        (hp.intervalIntegrable _ _)]
  have hd : Continuous (fun t : ℝ => U ^ 2 + t ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hd0 (t : ℝ) : U ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hU 2) (sq_nonneg t)).ne'
  let g (t : ℝ) := f (t + v) + f (-t + v)
  have hshift : Continuous (fun t => f (t + v)) := hf.comp (continuous_id.add continuous_const)
  have hg : Continuous g := hshift.add (hshift.comp continuous_neg)
  have hprimitive (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ s in (0 : ℝ)..t, g s) ≤ H * (U + t) := by
    have hv' := abs_le.mp hv
    calc (∫ s in (0 : ℝ)..t, g s) = ∫ s in (-t)..t, f (s + v) :=
          (hsym t (fun s => f (s + v)) hshift).symm
      _ = ∫ s in (-t + v)..(t + v), f s := intervalIntegral.integral_comp_add_right f v
      _ ≤ ∫ s in (-(U + t))..(U + t), f s :=
          intervalIntegral.integral_mono_interval (by linarith [hv'.1]) (by linarith [ht.1])
            (by linarith [hv'.2]) (Filter.Eventually.of_forall hf0) (hf.intervalIntegrable _ _)
      _ ≤ H * (U + t) := hlinear _ (by linarith [ht.1]) (by linarith [ht.2])
  have hbound := window_integral_le_of_linear_growth hU hT hH hg
    (fun t _ => add_nonneg (hf0 _) (hf0 _)) hprimitive
  have hsym' := hsym T (fun t : ℝ => f (t + v) / (U ^ 2 + t ^ 2)) (hshift.div hd hd0)
  rw [hsym']
  simpa only [g, add_div, neg_sq] using hbound

/-- Page 45, display 5.6. Cauchy-Schwarz over the characters and the height
bounds the product mean square by the two fourth moments. -/
theorem integral_product_square_le_fourth_moments {ι : Type*} (S : Finset ι)
    {a b : ℝ} (hab : a ≤ b) {f g : ι → ℝ → ℂ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    (∑ i ∈ S, ∫ t in a..b, ‖f i t * g i t‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ S, ∫ t in a..b, ‖f i t‖ ^ 4) *
        Real.sqrt (∑ i ∈ S, ∫ t in a..b, ‖g i t‖ ^ 4) := by
  let A (i : ι) := ∫ t in a..b, ‖f i t‖ ^ 4
  let B (i : ι) := ∫ t in a..b, ‖g i t‖ ^ 4
  have hA (i : ι) : 0 ≤ A i := intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
  have hB (i : ι) : 0 ≤ B i := intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
  have hpoint (i : ι) :
      (∫ t in a..b, ‖f i t * g i t‖ ^ 2) ≤ Real.sqrt (A i) * Real.sqrt (B i) := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
    let F (t : ℝ) := ‖f i t‖ ^ 2
    let G (t : ℝ) := ‖g i t‖ ^ 2
    have hF : Continuous F := (hf i).norm.pow 2
    have hG : Continuous G := (hg i).norm.pow 2
    have hF2 : MemLp F 2 μ := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
      ((hF.pow 2).intervalIntegrable a b).1
    have hG2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mpr
      ((hG.pow 2).intervalIntegrable a b).1
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (f := F) (g := G)
      (Filter.Eventually.of_forall (fun t => sq_nonneg ‖f i t‖))
      (Filter.Eventually.of_forall (fun t => sq_nonneg ‖g i t‖))
      (by simpa using hF2) (by simpa using hG2)
    simpa only [A, B, F, G, μ, intervalIntegral.integral_of_le hab, norm_mul, mul_pow,
      Real.rpow_two, ← pow_mul, ← Real.sqrt_eq_rpow, show (2 : ℕ) * 2 = 4 by decide] using h
  have hsumA : 0 ≤ ∑ i ∈ S, A i := Finset.sum_nonneg fun i _ => hA i
  have hsumB : 0 ≤ ∑ i ∈ S, B i := Finset.sum_nonneg fun i _ => hB i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (A i)) (fun i => Real.sqrt (B i))
  simp only [Real.sq_sqrt (hA _), Real.sq_sqrt (hB _)] at hcs
  have hh := Real.sqrt_le_sqrt hcs
  have hsum : 0 ≤ ∑ i ∈ S, Real.sqrt (A i) * Real.sqrt (B i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq hsum, Real.sqrt_mul hsumA] at hh
  exact (Finset.sum_le_sum fun i _ => hpoint i).trans hh

/-- The nonprincipal estimate following display 5.6 on page 45. Linear
fourth-moment bounds for the two factors imply the weighted product bound,
uniformly after a translation no larger than the cutoff height. -/
theorem product_window_of_fourth_moments {ι : Type*} (S : Finset ι)
    {T U q L V₀ R₀ K : ℝ} (hU : 0 < U) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hV₀ : 0 ≤ V₀) (hR₀ : 0 ≤ R₀) (hK : 0 ≤ K)
    {V R : ι → ℝ → ℂ} (hV : ∀ i, Continuous (V i)) (hR : ∀ i, Continuous (R i))
    (hV4 : ∀ r : ℝ, U ≤ r → r ≤ T + U →
      (∑ i ∈ S, ∫ t in (-r)..r, ‖V i t‖ ^ 4) ≤ V₀ * (r / U) * (q * U + L ^ 2))
    (hR4 : ∀ r : ℝ, U ≤ r → r ≤ T + U →
      (∑ i ∈ S, ∫ t in (-r)..r, ‖R i t‖ ^ 4) ≤ R₀ * (r / U) * (q * U))
    (hbase : q * U * (q * U + L ^ 2) ≤ K ^ 2) {v : ℝ} (hv : |v| ≤ U) :
    (∑ i ∈ S, ∫ t in (-T)..T, ‖V i (t + v) * R i (t + v)‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      4 * Real.sqrt (V₀ * R₀) * K / U ^ 2 := by
  let f (t : ℝ) := ∑ i ∈ S, ‖V i t * R i t‖ ^ 2
  let H := Real.sqrt (V₀ * R₀) * K / U
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcont (i : ι) : Continuous (fun t => ‖V i t * R i t‖ ^ 2) :=
    ((hV i).mul (hR i)).norm.pow 2
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hcont i
  have hf0 (t : ℝ) : 0 ≤ f t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hlinear (r : ℝ) (hUr : U ≤ r) (hr : r ≤ T + U) :
      (∫ t in (-r)..r, f t) ≤ H * r := by
    have hr0 : 0 < r := hU.trans_le hUr
    unfold f
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _)]
    have hh := integral_product_square_le_fourth_moments S
      (show -r ≤ r by linarith [hr0.le]) hV hR
    refine hh.trans ?_
    have hfirst := Real.sqrt_le_sqrt (hV4 r hUr hr)
    have hsecond := Real.sqrt_le_sqrt (hR4 r hUr hr)
    refine (mul_le_mul hfirst hsecond (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    calc Real.sqrt ((V₀ * (r / U) * (q * U + L ^ 2)) * (R₀ * (r / U) * (q * U))) =
          Real.sqrt (V₀ * R₀) * (r / U) * Real.sqrt (q * U * (q * U + L ^ 2)) := by
            rw [show (V₀ * (r / U) * (q * U + L ^ 2)) * (R₀ * (r / U) * (q * U)) =
                (V₀ * R₀) * ((r / U) ^ 2 * (q * U * (q * U + L ^ 2))) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            ring
      _ ≤ Real.sqrt (V₀ * R₀) * (r / U) * K := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Real.sqrt_sq hK] using Real.sqrt_le_sqrt hbase
      _ = H * r := by dsimp [H]; ring
  have h := window_integral_shift_le hU hT hH hv hf hf0 hlinear
  have hd : Continuous (fun t : ℝ => U ^ 2 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  calc _ = ∫ t in (-T)..T, f (t + v) / (U ^ 2 + t ^ 2) := by
        unfold f
        simp_rw [Finset.sum_div]
        rw [intervalIntegral.integral_finsetSum]
        exact fun i _ => (((hcont i).comp (continuous_id.add continuous_const)).div hd
          (fun t => (add_pos_of_pos_of_nonneg (pow_pos hU 2) (sq_nonneg t)).ne')).intervalIntegrable _ _
    _ ≤ 4 * H / U := h
    _ = _ := by dsimp [H]; ring

/-- Page 45, display 5.6. The weighted mean square of a sum is at most
twice the sum of the two weighted mean squares. -/
theorem window_sum_union_bound {ι : Type*} (X : Finset ι) {T U : ℝ}
    (hT : 0 ≤ T) (hU : 0 < U) (f g : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    (∑ i ∈ X, ∫ t in (-T)..T, ‖f i t + g i t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      2 * ((∑ i ∈ X, ∫ t in (-T)..T, ‖f i t‖ ^ 2 / (U ^ 2 + t ^ 2)) +
        ∑ i ∈ X, ∫ t in (-T)..T, ‖g i t‖ ^ 2 / (U ^ 2 + t ^ 2)) := by
  have hden (t : ℝ) : 0 < U ^ 2 + t ^ 2 := by positivity
  have hcont (v : ℝ → ℂ) (hv : Continuous v) :
      Continuous (fun t => ‖v t‖ ^ 2 / (U ^ 2 + t ^ 2)) :=
    (hv.norm.pow 2).div (by fun_prop) fun t => (hden t).ne'
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hf' := hcont (f i) (hf i)
  have hg' := hcont (g i) (hg i)
  rw [← intervalIntegral.integral_add (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((hcont _ ((hf i).add (hg i))).intervalIntegrable _ _)
    (((hf'.add hg').const_mul (2 : ℝ)).intervalIntegrable _ _)
  intro t _
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i t) (g i t)) 2
  have h₂ : (‖f i t‖ + ‖g i t‖) ^ 2 ≤ 2 * (‖f i t‖ ^ 2 + ‖g i t‖ ^ 2) := by
    nlinarith [sq_nonneg (‖f i t‖ - ‖g i t‖)]
  simpa only [Pi.add_apply, add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (h₁.trans h₂) (hden t).le

end LeanLab.BHP1997.Lemma30

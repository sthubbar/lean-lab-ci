/-
Montgomery and Vaughan 1974 pages 77 and 78, real line form of Lemma 5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task795HilbertGap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace LeanLab.BHP1997.Task795

open Classical Filter MeasureTheory Set
open scoped BigOperators Interval Topology

variable {ι : Type*}

private noncomputable def tailMixed (d x : ℝ) : ℝ := 1 / (x ^ 2 * (x + d) ^ 2)

private noncomputable def middleMixed (d x : ℝ) : ℝ := 1 / (x ^ 2 * (d - x) ^ 2)

private noncomputable def tailPrimitive (d x : ℝ) : ℝ :=
  (-(x⁻¹ + (x + d)⁻¹)) / d ^ 2 + 2 * (Real.log (x + d) - Real.log x) / d ^ 3

private noncomputable def middlePrimitive (d x : ℝ) : ℝ :=
  ((d - x)⁻¹ - x⁻¹) / d ^ 2 + 2 * (Real.log x - Real.log (d - x)) / d ^ 3

private theorem tailPrimitive_deriv {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    HasDerivAt (tailPrimitive d) (tailMixed d x) x := by
  have hx' : x + d ≠ 0 := (add_pos hx hd).ne'
  have hi := (hasDerivAt_id x).inv hx.ne'
  have hj := ((hasDerivAt_id x).add_const d).inv hx'
  have hl := ((Real.hasDerivAt_log hx').comp x ((hasDerivAt_id x).add_const d)).sub
    (Real.hasDerivAt_log hx.ne')
  unfold tailPrimitive
  convert ((hi.add hj).neg.div_const (d ^ 2)).add ((hl.const_mul 2).div_const (d ^ 3)) using 1
  · funext y
    rfl
  · unfold tailMixed
    dsimp
    field_simp [hd.ne', hx.ne', hx']
    ring

private theorem middlePrimitive_deriv {d x : ℝ} (hx : 0 < x) (hxd : x < d) :
    HasDerivAt (middlePrimitive d) (middleMixed d x) x := by
  have hd : 0 < d := hx.trans hxd
  have hx' : d - x ≠ 0 := (sub_pos.mpr hxd).ne'
  have hi := ((hasDerivAt_id x).const_sub d).inv hx'
  have hj := (hasDerivAt_id x).inv hx.ne'
  have hl := (Real.hasDerivAt_log hx.ne').sub
    ((Real.hasDerivAt_log hx').comp x ((hasDerivAt_id x).const_sub d))
  unfold middlePrimitive
  convert ((hi.sub hj).div_const (d ^ 2)).add ((hl.const_mul 2).div_const (d ^ 3)) using 1
  · funext y
    rfl
  · unfold middleMixed
    dsimp
    field_simp [hd.ne', hx.ne', hx']
    ring

private theorem tailPrimitive_limit (d : ℝ) : Tendsto (tailPrimitive d) atTop (𝓝 0) := by
  have hI : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hJ : Tendsto (fun x : ℝ => (x + d)⁻¹) atTop (𝓝 0) :=
    hI.comp (tendsto_atTop_add_const_right atTop d tendsto_id)
  have hL := Real.tendsto_log_comp_add_sub_log d
  change Tendsto (fun x : ℝ =>
    (-(x⁻¹ + (x + d)⁻¹)) / d ^ 2 + 2 * (Real.log (x + d) - Real.log x) / d ^ 3)
    atTop (𝓝 0)
  simpa only [add_zero, neg_zero, zero_div, mul_zero] using
    ((hI.add hJ).neg.div_const (d ^ 2)).add ((hL.const_mul 2).div_const (d ^ 3))

private theorem tailMixed_integral {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    IntegrableOn (tailMixed d) (Ioi a) ∧
      (∫ x in Ioi a, tailMixed d x) = -tailPrimitive d a := by
  have hD (x : ℝ) (hx : x ∈ Ici a) := tailPrimitive_deriv hd (ha.trans_le hx)
  have hP (x : ℝ) (_ : x ∈ Ioi a) : 0 ≤ tailMixed d x := by
    unfold tailMixed
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hP (tailPrimitive_limit d), ?_⟩
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_nonneg' hD hP (tailPrimitive_limit d)

private theorem middleMixed_integral {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < d) :
    IntegrableOn (middleMixed d) (Ioo a b) ∧
      (∫ x in Ioo a b, middleMixed d x) = middlePrimitive d b - middlePrimitive d a := by
  have hC : ContinuousOn (middleMixed d) (Icc a b) := by
    unfold middleMixed
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    exact (mul_pos (sq_pos_of_pos (ha.trans_le hx.1))
      (sq_pos_of_pos (sub_pos.mpr (hx.2.trans_lt hb)))).ne'
  have hi : IntervalIntegrable (middleMixed d) volume a b :=
    (uIcc_of_le hab ▸ hC).intervalIntegrable
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact middlePrimitive_deriv (ha.trans_le hx.1) (hx.2.trans_lt hb)) hi

private theorem mixed_integral_budget {d p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q ≤ d) :
    -tailPrimitive d p - tailPrimitive d q +
      (middlePrimitive d (d - q) - middlePrimitive d p) ≤
        (2 / p + 2 / q) / d ^ 2 := by
  have hd : 0 < d := (add_pos hp hq).trans_le hpq
  have hdp : 0 < d - p := by linarith
  have hdq : 0 < d - q := by linarith
  have hr1 : (d + p)⁻¹ ≤ (d - p)⁻¹ :=
    (inv_le_inv₀ (add_pos hd hp) hdp).mpr (by linarith)
  have hr2 : (d + q)⁻¹ ≤ (d - q)⁻¹ :=
    (inv_le_inv₀ (add_pos hd hq) hdq).mpr (by linarith)
  have hl1 : Real.log (d - p) ≤ Real.log (p + d) :=
    Real.log_le_log hdp (by linarith)
  have hl2 : Real.log (d - q) ≤ Real.log (q + d) :=
    Real.log_le_log hdq (by linarith)
  have he : -tailPrimitive d p - tailPrimitive d q +
      (middlePrimitive d (d - q) - middlePrimitive d p) =
      (2 / p + 2 / q + ((d + p)⁻¹ - (d - p)⁻¹) + ((d + q)⁻¹ - (d - q)⁻¹)) / d ^ 2 +
        2 * ((Real.log (d - p) - Real.log (p + d)) +
             (Real.log (d - q) - Real.log (q + d))) / d ^ 3 := by
    unfold tailPrimitive middlePrimitive
    rw [show d - (d - q) = q by ring, show p + d = d + p by ring, show q + d = d + q by ring]
    ring
  rw [he]
  refine add_le_of_le_of_nonpos ?_ ?_
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg d)
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private noncomputable def twoPole (a b x : ℝ) : ℝ := 1 / ((x - a) ^ 2 * (x - b) ^ 2)

private theorem centered_two_pole_integral_ge {a b c w : ℝ} (hw : 0 < w)
    (ha : w ≤ |c - a|) (hb : w ≤ |c - b|) :
    w * twoPole a b c ≤ ∫ x in Ioo (c - w / 2) (c + w / 2), twoPole a b x := by
  let l := c - w / 2
  let r := c + w / 2
  let f := twoPole a b
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  have hreflect (x : ℝ) (hx : x ∈ Icc l r) : 2 * c - x ∈ Icc l r := by
    constructor
    · have := hx.2
      dsimp [l, r] at *
      linarith
    · have := hx.1
      dsimp [l, r] at *
      linarith
  have hclose (x : ℝ) (hx : x ∈ Icc l r) : |x - c| ≤ w / 2 := by
    have hlo := hx.1
    have hhi := hx.2
    dsimp [l, r] at *
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hneq (x z : ℝ) (hx : x ∈ Icc l r) (hz : w ≤ |c - z|) : x - z ≠ 0 := by
    intro h
    have he : x = z := sub_eq_zero.mp h
    have hclose' := hclose x hx
    rw [he, abs_sub_comm] at hclose'
    linarith
  have hpos (x : ℝ) (hx : x ∈ Icc l r) : 0 < (x - a) ^ 2 * (x - b) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (hneq x a hx ha)) (sq_pos_of_ne_zero (hneq x b hx hb))
  have hc : c ∈ Icc l r := by dsimp [l, r]; exact ⟨by linarith, by linarith⟩
  have hpt (x : ℝ) (hx : x ∈ Icc l r) : f c ≤ (f x + f (2 * c - x)) / 2 := by
    have hc' := hclose x hx
    have ha' : (x - c) ^ 2 ≤ (c - a) ^ 2 := sq_le_sq.mpr (hc'.trans (by linarith))
    have hb' : (x - c) ^ 2 ≤ (c - b) ^ 2 := sq_le_sq.mpr (hc'.trans (by linarith))
    have ham : ((c - a) ^ 2 - (x - c) ^ 2) ^ 2 ≤ ((c - a) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr ha') (sub_le_self _ (sq_nonneg _)) _
    have hbm : ((c - b) ^ 2 - (x - c) ^ 2) ^ 2 ≤ ((c - b) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hb') (sub_le_self _ (sq_nonneg _)) _
    have hden : ((x - a) ^ 2 * (x - b) ^ 2) * ((2 * c - x - a) ^ 2 * (2 * c - x - b) ^ 2)
        ≤ ((c - a) ^ 2 * (c - b) ^ 2) ^ 2 := by
      calc
        _ = ((c - a) ^ 2 - (x - c) ^ 2) ^ 2 * ((c - b) ^ 2 - (x - c) ^ 2) ^ 2 := by ring
        _ ≤ ((c - a) ^ 2) ^ 2 * ((c - b) ^ 2) ^ 2 :=
          mul_le_mul ham hbm (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have hh : f c ^ 2 ≤ f x * f (2 * c - x) := by
      dsimp only [f, twoPole]
      rw [div_pow, div_mul_div_comm, one_pow, one_mul]
      exact one_div_le_one_div_of_le (mul_pos (hpos x hx) (hpos (2 * c - x) (hreflect x hx))) hden
    have hposf (y : ℝ) (hy : y ∈ Icc l r) : 0 < f y := one_div_pos.mpr (hpos y hy)
    apply (sq_le_sq₀ (hposf c hc).le
      (div_nonneg (add_nonneg (hposf x hx).le (hposf _ (hreflect x hx)).le) (by norm_num))).mp
    nlinarith only [hh, sq_nonneg (f x - f (2 * c - x))]
  have hC : ContinuousOn f (Icc l r) :=
    continuousOn_const.div (by fun_prop) (fun x hx => (hpos x hx).ne')
  have hC' : ContinuousOn (fun x => f (2 * c - x)) (Icc l r) :=
    hC.comp (by fun_prop) hreflect
  have hI : IntervalIntegrable f volume l r := (uIcc_of_le hlr ▸ hC).intervalIntegrable
  have hI' : IntervalIntegrable (fun x => f (2 * c - x)) volume l r :=
    (uIcc_of_le hlr ▸ hC').intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hlr
    (intervalIntegrable_const (c := f c)) ((hI.add hI').div_const 2) hpt
  have hr : (∫ x in l..r, f (2 * c - x)) = ∫ x in l..r, f x := by
    rw [intervalIntegral.integral_comp_sub_left,
      show 2 * c - r = l by dsimp [l, r]; ring,
      show 2 * c - l = r by dsimp [l, r]; ring]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add hI hI', hr, ← two_mul, mul_div_cancel_left₀ _ (by norm_num)] at hi
  change w * f c ≤ ∫ x in Ioo l r, f x
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr]
  have hd : r - l = w := by dsimp [l, r]; ring
  simpa only [hd] using hi

private theorem sum_two_pole_le_integral (T : Finset ι) (c w : ι → ℝ) (a b : ℝ) (U : Set ℝ)
    (hw : ∀ r ∈ T, 0 < w r)
    (hga : ∀ r ∈ T, w r ≤ |c r - a|)
    (hgb : ∀ r ∈ T, w r ≤ |c r - b|)
    (hsep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → (w r + w s) / 2 ≤ |c r - c s|)
    (hsub : ∀ r ∈ T, Ioo (c r - w r / 2) (c r + w r / 2) ⊆ U)
    (hi : IntegrableOn (twoPole a b) U) :
    (∑ r ∈ T, w r * twoPole a b (c r)) ≤ ∫ x in U, twoPole a b x := by
  let I (r : ι) := Ioo (c r - w r / 2) (c r + w r / 2)
  have hdis : Set.Pairwise (↑T) (fun r s => Disjoint (I r) (I s)) := by
    intro r hr s hs hrs
    apply disjoint_left.mpr
    intro t ht ht'
    have sep := hsep r hr s hs hrs
    have hx₁ : c r - w r / 2 < t := ht.1
    have hx₂ : t < c r + w r / 2 := ht.2
    have hy₁ : c s - w s / 2 < t := ht'.1
    have hy₂ : t < c s + w s / 2 := ht'.2
    rcases le_total (c r) (c s) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
      linarith
  have hbig : (⋃ r ∈ T, I r) ⊆ U := iUnion₂_subset hsub
  calc
    _ ≤ ∑ r ∈ T, ∫ x in I r, twoPole a b x :=
      Finset.sum_le_sum fun r hr => centered_two_pole_integral_ge (hw r hr) (hga r hr) (hgb r hr)
    _ = ∫ x in ⋃ r ∈ T, I r, twoPole a b x :=
      (integral_biUnion_finset T (fun _ _ => measurableSet_Ioo) hdis
        (fun r hr => hi.mono_set (hsub r hr))).symm
    _ ≤ _ := setIntegral_mono_set hi
      (Eventually.of_forall fun x => by unfold twoPole; positivity) (Eventually.of_forall hbig)

private theorem tail_mixed_sum_bound (T : Finset ι) (c w : ι → ℝ) {d a : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hw : ∀ r ∈ T, 0 < w r)
    (hc : ∀ r ∈ T, w r ≤ c r) (hlo : ∀ r ∈ T, a ≤ c r - w r / 2)
    (hsep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → (w r + w s) / 2 ≤ |c r - c s|) :
    (∑ r ∈ T, w r * tailMixed d (c r)) ≤ -tailPrimitive d a := by
  have he : twoPole 0 (-d) = tailMixed d := by
    funext x
    simp only [twoPole, tailMixed, sub_zero, sub_neg_eq_add]
  obtain ⟨hi, hI⟩ := tailMixed_integral hd ha
  rw [← he] at hi hI ⊢
  refine (sum_two_pole_le_integral T c w 0 (-d) (Ioi a) hw ?_ ?_ hsep ?_ hi).trans_eq hI
  · exact fun r hr => (hc r hr).trans (by simpa only [sub_zero] using le_abs_self (c r))
  · exact fun r hr => (hc r hr).trans (by
      rw [le_abs]
      exact Or.inl (by linarith))
  · intro r hr x hx
    exact (hlo r hr).trans_lt hx.1

private theorem middle_mixed_sum_bound (T : Finset ι) (c w : ι → ℝ) {d p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q ≤ d) (hw : ∀ r ∈ T, 0 < w r)
    (hca : ∀ r ∈ T, w r ≤ c r) (hcb : ∀ r ∈ T, w r ≤ d - c r)
    (hlo : ∀ r ∈ T, p ≤ c r - w r / 2) (hhi : ∀ r ∈ T, c r + w r / 2 ≤ d - q)
    (hsep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → (w r + w s) / 2 ≤ |c r - c s|) :
    (∑ r ∈ T, w r * middleMixed d (c r)) ≤ middlePrimitive d (d - q) - middlePrimitive d p := by
  have he : twoPole 0 d = middleMixed d := by
    funext x
    simp only [twoPole, middleMixed, sub_zero]
    rw [show (x - d) ^ 2 = (d - x) ^ 2 by ring]
  obtain ⟨hi, hI⟩ := middleMixed_integral hp (by linarith) (by linarith : d - q < d)
  rw [← he] at hi hI ⊢
  refine (sum_two_pole_le_integral T c w 0 d (Ioo p (d - q)) hw ?_ ?_ hsep ?_ hi).trans_eq hI
  · exact fun r hr => (hca r hr).trans (by simpa only [sub_zero] using le_abs_self (c r))
  · exact fun r hr => (hcb r hr).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · intro r hr x hx
    exact ⟨(hlo r hr).trans_lt hx.1, hx.2.trans_le (hhi r hr)⟩

variable [DecidableEq ι]

private theorem weighted_mixed_gap_of_lt (S : Finset ι) (lam δ : ι → ℝ) (s t : ι)
    (hs : s ∈ S) (ht : t ∈ S) (hst : lam s < lam t)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ u ∈ S, r ≠ u → δ r ≤ |lam r - lam u|) :
    (∑ r ∈ (S.erase s).erase t, δ r / ((lam r - lam s) ^ 2 * (lam r - lam t) ^ 2)) ≤
      4 * (1 / δ s + 1 / δ t) / (lam s - lam t) ^ 2 := by
  let D := lam t - lam s
  let p := δ s / 2
  let q := δ t / 2
  let T := (S.erase s).erase t
  let L := T.filter fun r => lam r < lam s
  let R := T.filter fun r => lam t < lam r
  let M := T.filter fun r => lam s ≤ lam r ∧ lam r ≤ lam t
  let cl (r : ι) := lam s - lam r
  let cr (r : ι) := lam r - lam t
  let cm (r : ι) := lam r - lam s
  let f (r : ι) := δ r * twoPole (lam s) (lam t) (lam r)
  have hD : 0 < D := sub_pos.mpr hst
  have hp : 0 < p := half_pos (hδ s hs)
  have hq : 0 < q := half_pos (hδ t ht)
  have hne : s ≠ t := fun h => hst.ne (congrArg lam h)
  have hpq : p + q ≤ D := by
    have hd1 := hgap s hs t ht hne
    have hd2 := hgap t ht s hs hne.symm
    rw [abs_sub_comm (lam s), abs_of_pos hD] at hd1
    rw [abs_of_pos hD] at hd2
    dsimp [p, q]
    linarith
  have hm (r : ι) (hr : r ∈ T) : r ∈ S ∧ r ≠ s ∧ r ≠ t := by
    have hr' := Finset.mem_erase.mp (Finset.mem_erase.mp hr).2
    exact ⟨hr'.2, hr'.1, (Finset.mem_erase.mp hr).1⟩
  have hgaps (r : ι) (hr : r ∈ T) :
      δ r ≤ |lam r - lam s| ∧ δ s ≤ |lam r - lam s| ∧
      δ r ≤ |lam r - lam t| ∧ δ t ≤ |lam r - lam t| := by
    obtain ⟨hrS, hrs, hrt⟩ := hm r hr
    exact ⟨hgap r hrS s hs hrs, by rw [abs_sub_comm]; exact hgap s hs r hrS hrs.symm,
      hgap r hrS t ht hrt, by rw [abs_sub_comm]; exact hgap t ht r hrS hrt.symm⟩
  have hwT (r : ι) (hr : r ∈ T) : 0 < δ r := hδ r (hm r hr).1
  have sep (U : Finset ι) (hU : U ⊆ T) (c : ι → ℝ)
      (he : ∀ r u, |c r - c u| = |lam r - lam u|)
      (r : ι) (hr : r ∈ U) (u : ι) (hu : u ∈ U) (hru : r ≠ u) :
      (δ r + δ u) / 2 ≤ |c r - c u| := by
    have h₁ := hgap r (hm r (hU hr)).1 u (hm u (hU hu)).1 hru
    have h₂ := hgap u (hm u (hU hu)).1 r (hm r (hU hr)).1 hru.symm
    rw [abs_sub_comm (lam u)] at h₂
    rw [he]
    linarith
  have hL : (∑ r ∈ L, f r) ≤ -tailPrimitive D p := by
    have he (r : ι) : f r = δ r * tailMixed D (cl r) := by
      dsimp [f, cl, D, twoPole, tailMixed]
      congr 2
      ring
    simp_rw [he]
    apply tail_mixed_sum_bound L cl δ hD hp (fun r hr => hwT r (Finset.mem_filter.mp hr).1)
    · intro r hr
      have hle := (hgaps r (Finset.mem_filter.mp hr).1).1
      have hsign := (Finset.mem_filter.mp hr).2
      rwa [abs_of_nonpos (sub_nonpos.mpr hsign.le), neg_sub] at hle
    · intro r hr
      have hle := (hgaps r (Finset.mem_filter.mp hr).1)
      have hsign := (Finset.mem_filter.mp hr).2
      obtain ⟨ha, hb, _, _⟩ := hle
      rw [abs_of_nonpos (sub_nonpos.mpr hsign.le), neg_sub] at ha hb
      dsimp only [p, cl]
      linarith
    · refine sep L (Finset.filter_subset _ _) cl (fun r u => ?_)
      dsimp only [cl]
      rw [abs_sub_comm (lam r) (lam u)]
      congr 1
      ring
  have hR : (∑ r ∈ R, f r) ≤ -tailPrimitive D q := by
    have he (r : ι) : f r = δ r * tailMixed D (cr r) := by
      dsimp [f, cr, D, twoPole, tailMixed]
      congr 2
      ring
    simp_rw [he]
    apply tail_mixed_sum_bound R cr δ hD hq (fun r hr => hwT r (Finset.mem_filter.mp hr).1)
    · intro r hr
      have hle := (hgaps r (Finset.mem_filter.mp hr).1).2.2.1
      have hsign := (Finset.mem_filter.mp hr).2
      rwa [abs_of_nonneg (sub_nonneg.mpr hsign.le)] at hle
    · intro r hr
      obtain ⟨_, _, ha, hb⟩ := hgaps r (Finset.mem_filter.mp hr).1
      have hsign := (Finset.mem_filter.mp hr).2
      rw [abs_of_nonneg (sub_nonneg.mpr hsign.le)] at ha hb
      dsimp only [q, cr]
      linarith
    · refine sep R (Finset.filter_subset _ _) cr (fun r u => ?_)
      dsimp only [cr]
      congr 1
      ring
  have hM : (∑ r ∈ M, f r) ≤ middlePrimitive D (D - q) - middlePrimitive D p := by
    have he (r : ι) : f r = δ r * middleMixed D (cm r) := by
      dsimp [f, cm, D, twoPole, middleMixed]
      congr 2
      ring
    simp_rw [he]
    apply middle_mixed_sum_bound M cm δ hp hq hpq (fun r hr => hwT r (Finset.mem_filter.mp hr).1)
    · intro r hr
      have hle := (hgaps r (Finset.mem_filter.mp hr).1).1
      have hsign := (Finset.mem_filter.mp hr).2.1
      rwa [abs_of_nonneg (sub_nonneg.mpr hsign)] at hle
    · intro r hr
      have hle := (hgaps r (Finset.mem_filter.mp hr).1).2.2.1
      have hsign := (Finset.mem_filter.mp hr).2.2
      rw [abs_of_nonpos (sub_nonpos.mpr hsign), neg_sub] at hle
      dsimp only [D, cm]
      linarith
    · intro r hr
      obtain ⟨ha, hb, _, _⟩ := hgaps r (Finset.mem_filter.mp hr).1
      have hsign := (Finset.mem_filter.mp hr).2.1
      rw [abs_of_nonneg (sub_nonneg.mpr hsign)] at ha hb
      dsimp only [p, cm]
      linarith
    · intro r hr
      obtain ⟨_, _, ha, hb⟩ := hgaps r (Finset.mem_filter.mp hr).1
      have hsign := (Finset.mem_filter.mp hr).2.2
      rw [abs_of_nonpos (sub_nonpos.mpr hsign), neg_sub] at ha hb
      dsimp only [D, q, cm]
      linarith
    · refine sep M (Finset.filter_subset _ _) cm (fun r u => ?_)
      dsimp only [cm]
      congr 1
      ring
  have hsum : ∑ r ∈ T, f r = (∑ r ∈ L, f r) + (∑ r ∈ R, f r) + ∑ r ∈ M, f r := by
    simp only [L, R, M, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hl : lam r < lam s
    · have hm' : ¬ lam s ≤ lam r := not_le_of_gt hl
      have hr' : ¬ lam t < lam r := by linarith
      simp [hl, hm', hr']
    · by_cases hr : lam t < lam r
      · have hm' : ¬ lam r ≤ lam t := not_le_of_gt hr
        simp [hl, hr, hm']
      · simp [hl, hr, le_of_not_gt hl, le_of_not_gt hr]
  calc
    _ = ∑ r ∈ T, f r := by simp only [T, f, twoPole, mul_one_div]
    _ ≤ -tailPrimitive D p - tailPrimitive D q +
        (middlePrimitive D (D - q) - middlePrimitive D p) := by
      rw [hsum, sub_eq_add_neg]
      exact add_le_add (add_le_add hL hR) hM
    _ ≤ (2 / p + 2 / q) / D ^ 2 := mixed_integral_budget hp hq hpq
    _ = _ := by dsimp only [p, q, D]; ring

/-- Montgomery and Vaughan 1974 pages 77 and 78 Lemma 5 on the real line.
The weighted mixed inverse square row is bounded by the sum of the reciprocal
local gaps at its two omitted centers, divided by the squared center gap. -/
theorem weighted_mixed_inverse_gap_bound (S : Finset ι) (lam δ : ι → ℝ) (s t : ι)
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ u ∈ S, r ≠ u → δ r ≤ |lam r - lam u|) :
    (∑ r ∈ (S.erase s).erase t, δ r / ((lam r - lam s) ^ 2 * (lam r - lam t) ^ 2)) ≤
      4 * (1 / δ s + 1 / δ t) / (lam s - lam t) ^ 2 := by
  have hne : lam s ≠ lam t := by
    intro he
    have h := hgap s hs t ht hst
    rw [he, sub_self, abs_zero] at h
    exact (not_lt_of_ge h) (hδ s hs)
  rcases lt_or_gt_of_ne hne with h | h
  · exact weighted_mixed_gap_of_lt S lam δ s t hs ht h hδ hgap
  · have h' := weighted_mixed_gap_of_lt S lam δ t s ht hs h hδ hgap
    have he : (S.erase t).erase s = (S.erase s).erase t := by
      ext r
      simp [and_left_comm]
    rw [show (lam t - lam s) ^ 2 = (lam s - lam t) ^ 2 by ring, add_comm (1 / δ t), he] at h'
    simpa only [mul_comm] using h'

end LeanLab.BHP1997.Task795

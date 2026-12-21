/-
P0069 Baker Harman Pintz 1997, Section 5, page 53, with 5.17 on page 51.
Burst burst-20261129, session S2, unit S2-23: a split of the LEAF `upslack_deleted_density` of
SPLIT_upslack_raw_local_density along the two steps behind the second summand of the page 53
constant v1, the integral over the deleted set E.

The deleted part of k_m, the terms p1 p2 p3 n4 = m with psi(n4, p3) whose exponents fail the
Lemma 33 test, has at an integer m of J the density F(log m / log Y) / log Y, where F(u) is the
page 53 integral over E with the total exponent u in place of 1:
  F(u) = integral over E of w((u - a - b - c)/c) / (a b c^2) da db dc.
At u = 1 this is the lab's conservative deleted integral upperDeletedIntegral. The split is
1. upslack_deleted_profile_lipschitz, MEDIUM: F is Lipschitz on [1, 2]. Pure real analysis, no
   primes: the Buchstab function is Lipschitz on [1, infinity) and the cut a + b + 2c = u moves
   through a set of measure O(|u - u'|) on which the integrand is bounded.
2. upslack_deleted_profile_prefix, HARD: the prefix sums of the deleted part minus
   F(log m / log Y) / log Y over J are O(Y L^-A) for every A. The prime number theorem with error
   term for the three primes and 5.17 for psi(n4, p3).
upslack_deleted_density_of_leaves has the exact statement of upslack_deleted_density and is PROVED
from the two LEAFs: nonnegativity of F, the transfer of the Lipschitz bound through
u = log m / log Y to a bound K |m - m'| / Y on J, the cap F(u) <= F(1) + K log 2 / log Y, and the
handling of small and negative x are done here.

New file. Two new definitions, upperDeletedProfileIntegrand and upperDeletedProfile, both the
page 53 integral over E with the exponent u. No existing statement changed. AI wrote the Lean
code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperSlackDensityCore
import LeanLab.BHP1997.UpperDeletedIntegrable
import LeanLab.BHP1997.Decomp514a

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 page 53, the integrand of the integral over the deleted set E in the display for v1,
with the total exponent `u = log m / log Y` in place of 1: the Buchstab density of the terms
p1 p2 p3 n4 = m with p_i = Y^a, Y^b, Y^c and psi(n4, p3). At `u = 1` it is
`upperDeletedIntegrand`. -/
noncomputable def upperDeletedProfileIntegrand (ω : ℝ → ℝ) (ε u a b c : ℝ) : ℝ :=
  if (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      a ≤ 1/4+(2*(1/16-1/10^5))/8-ε ∧ ¬upperPrimeCovered ε a b c then
    if (u-a-b-c)/c < 1 then 0 else ω ((u-a-b-c)/c)/(a*b*c^2)
  else 0

/-- P0069 page 53, the integral over the deleted set E in the display for v1, with the total
exponent `u = log m / log Y` in place of 1, on the same rational box as `upperDeletedIntegral`.
It is the local density profile of the deleted part of k_m at an integer m of J. -/
noncomputable def upperDeletedProfile (ω : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  ∫ a in upperGridReal 0..upperGridReal 64,
    ∫ b in upperGridReal 0..upperGridReal 64,
      ∫ c in upperGridReal 0..upperGridReal 64, upperDeletedProfileIntegrand ω ε u a b c

/-- P0069 page 53. At the exponent 1 the profile integrand is the conservative deleted
integrand. PROVED. -/
theorem upperDeletedProfileIntegrand_one (ω : ℝ → ℝ) (ε a b c : ℝ) :
    upperDeletedProfileIntegrand ω ε 1 a b c = upperDeletedIntegrand ω ε a b c := rfl

/-- P0069 page 53. At the exponent 1 the profile is the conservative deleted integral, the second
summand of v1. PROVED. -/
theorem upperDeletedProfile_one (ω : ℝ → ℝ) (ε : ℝ) :
    upperDeletedProfile ω ε 1 = upperDeletedIntegral ω ε := rfl

/-- P0069 page 53. The profile integrand is nonnegative everywhere. PROVED. -/
theorem upperDeletedProfileIntegrand_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/10^8) (u a b c : ℝ) :
    0 ≤ upperDeletedProfileIntegrand ω ε u a b c := by
  unfold upperDeletedProfileIntegrand
  split_ifs with hdom hu
  · exact le_rfl
  · obtain ⟨hcc, hcb, hba, hac4, hnot⟩ := hdom
    have hp := upper_grid_parameters hε hε'
    have hc0 : 0 < c := by linarith [hp.1]
    have hb0 : 0 < b := lt_of_lt_of_le hc0 hcb
    have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
    exact div_nonneg (buchstab_nonneg hω (le_of_not_gt hu)) (by positivity)
  · exact le_rfl

/-- P0069 page 53. The profile is nonnegative at every exponent. PROVED. -/
theorem upperDeletedProfile_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) (u : ℝ) :
    0 ≤ upperDeletedProfile ω ε u := by
  have hle : upperGridReal 0 ≤ upperGridReal 64 := by
    norm_num [upperGridReal, upperGridPoint]
  unfold upperDeletedProfile
  refine intervalIntegral.integral_nonneg_of_forall hle (fun a => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun b => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun c => ?_)
  exact upperDeletedProfileIntegrand_nonneg hω hε hε8 u a b c

section

open MeasureTheory Set
open LeanLab.ChenDoubleSieve.Wu04Functional

/-- P0069 page 53. Joint measurability of the deleted integrand at a fixed
total exponent. -/
private theorem deleted_profile_measurable_task794 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) (ε u : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε u p.1 p.2.1 p.2.2) := by
  have hm : Measurable ω := by
    have h : ω = (Set.Ici (1 : ℝ)).piecewise ω (fun _ => 0) := by
      funext t
      by_cases ht : t ∈ Set.Ici (1 : ℝ)
      · rw [Set.piecewise_eq_of_mem _ _ _ ht]
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
        exact hz t (not_le.mp ht)
    rw [h]
    exact hω.1.measurable_piecewise continuousOn_const measurableSet_Ici
  unfold upperDeletedProfileIntegrand
  refine Measurable.ite (measurableSet_setOfPred.mpr (upper_deleted_region_measurable ε)) ?_
    measurable_const
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const ?_
  fun_prop

/-- P0069 page 53. The denominator of the deleted integrand is bounded away
from zero throughout its support. -/
private theorem deleted_profile_denom_task794 {ε a b c : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hc : upperC1 ε ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (1 / 10 : ℝ) ≤ c ∧ (1 / 10 : ℝ) ^ (4 : ℕ) ≤ a * b * c ^ 2 := by
  have h0 : (1 / 10 : ℝ) ≤ c := by
    unfold upperC1 at hc
    linarith
  refine ⟨h0, ?_⟩
  rw [show (1/10 : ℝ) ^ (4 : ℕ) = (1/10) * (1/10) * (1/10)^2 by ring]
  have ha := h0.trans (hcb.trans hba)
  have hb := h0.trans hcb
  gcongr

/-- P0069 page 53. The extended Buchstab bound gives a uniform bound for
the variable exponent integrand. -/
private theorem deleted_profile_bound_task794 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (u a b c : ℝ) : ‖upperDeletedProfileIntegrand ω ε u a b c‖ ≤ 10000 := by
  unfold upperDeletedProfileIntegrand
  split_ifs with hdom hu
  · norm_num
  · obtain ⟨hc, hcb, hba, _, _⟩ := hdom
    obtain ⟨_, hd⟩ := deleted_profile_denom_task794 hε hε8 hc hcb hba
    have hd0 : 0 < a * b * c ^ 2 := by norm_num at hd; linarith
    have hw : 0 ≤ ω ((u - a - b - c) / c) := buchstab_nonneg hω (le_of_not_gt hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw hd0.le)]
    apply (div_le_iff₀ hd0).mpr
    have h1 := extended_buchstab_le_one hω hz ((u - a - b - c) / c)
    norm_num at hd
    linarith
  · norm_num

/-- P0069 page 53. Below both cutoffs the Buchstab argument varies
Lipschitzly. Across the cutoff in the last variable the jump has bounded size. -/
private theorem deleted_profile_difference_task794 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {u v : ℝ} (huv : u ≤ v) (a b c : ℝ) :
    ‖upperDeletedProfileIntegrand ω ε u a b c - upperDeletedProfileIntegrand ω ε v a b c‖ ≤
      100000 * (v - u) + (Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)).indicator
        (fun _ => (10000 : ℝ)) c := by
  have hsum : 0 ≤ 100000 * (v - u) +
      (Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)).indicator (fun _ => (10000 : ℝ)) c :=
    add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr huv)) (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  by_cases hdom : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬upperPrimeCovered ε a b c
  · obtain ⟨hc, hd⟩ := deleted_profile_denom_task794 hε hε8 hdom.1 hdom.2.1 hdom.2.2.1
    have hc0 : 0 < c := by linarith
    have hd0 : 0 < a * b * c ^ 2 := by norm_num at hd; linarith
    let z := fun t : ℝ => (t - a - b - c) / c
    have hzv : z u ≤ z v := div_le_div_of_nonneg_right (by linarith) hc0.le
    have hcut (t : ℝ) : z t < 1 ↔ (t - a - b) / 2 < c := by
      dsimp [z]
      rw [div_lt_iff₀ hc0]
      constructor <;> intro h <;> linarith
    change ‖upperDeletedProfileIntegrand ω ε u a b c - upperDeletedProfileIntegrand ω ε v a b c‖ ≤ _
    unfold upperC1 upperC4 at hdom
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_left hdom, ite_eq_left hdom]
    change ‖(if z u < 1 then 0 else ω (z u) / _) - (if z v < 1 then 0 else ω (z v) / _)‖ ≤ _
    by_cases h₁ : z u < 1
    · by_cases h₂ : z v < 1
      · simpa only [h₁, h₂, ↓reduceIte, sub_self, norm_zero] using hsum
      · have hstrip : c ∈ Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2) :=
          ⟨(hcut u).mp h₁, le_of_not_gt (fun h => h₂ ((hcut v).mpr h))⟩
        rw [ite_eq_left h₁, ite_eq_right h₂, zero_sub, norm_neg, Set.indicator_of_mem hstrip]
        have hb := deleted_profile_bound_task794 hω hz hε hε8 v a b c
        unfold upperDeletedProfileIntegrand at hb
        rw [ite_eq_left hdom] at hb
        change ‖if z v < 1 then 0 else ω (z v) / _‖ ≤ 10000 at hb
        rw [ite_eq_right h₂] at hb
        linarith
    · have h₂ : ¬ z v < 1 := fun h => h₁ (hzv.trans_lt h)
      rw [ite_eq_right h₁, ite_eq_right h₂, ← sub_div, norm_div]
      simp only [Real.norm_eq_abs, abs_of_pos hd0]
      have hωd := Decomp514a.two_density_buchstab_lipschitz hω hz (le_of_not_gt h₁) hzv
      have hzD : z v - z u = (v - u) / c := by dsimp [z]; rw [← sub_div]; congr 1; ring
      rw [hzD] at hωd
      have hcD : (1 / 10 : ℝ) * (1 / 10) ^ (4 : ℕ) ≤ c * (a * b * c ^ 2) := by gcongr
      have hfirst : |ω (z u) - ω (z v)| / (a * b * c ^ 2) ≤ 100000 * (v - u) := calc
        _ ≤ ((v - u) / c) / (a * b * c ^ 2) := div_le_div_of_nonneg_right hωd hd0.le
        _ = (v - u) / (c * (a * b * c ^ 2)) := by rw [div_div]
        _ ≤ (v - u) / ((1 / 10 : ℝ) * (1 / 10) ^ (4 : ℕ)) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by norm_num) hcD
        _ = _ := by norm_num; ring
      exact hfirst.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by norm_num) _))
  · unfold upperC1 upperC4 at hdom
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_right hdom, ite_eq_right hdom, sub_self, norm_zero]
    exact hsum

/-- Page 53, the deleted density at a variable total exponent. The ordered
iterated integral equals an integral over the product box. The integrand is
integrable for the product of three copies of the restricted length measure. -/
theorem upper_deleted_profile_integral_prod {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (s : ℝ) :
    let ν : Measure ℝ := volume.restrict upperBoxSide
    let f := fun p : ℝ × ℝ × ℝ =>
      upperDeletedProfileIntegrand ω ε s p.1 p.2.1 p.2.2
    Integrable f (ν.prod (ν.prod ν)) ∧
      upperDeletedProfile ω ε s = ∫ p, f p ∂(ν.prod (ν.prod ν)) := by
  classical
  dsimp only
  let ν : Measure ℝ := volume.restrict upperBoxSide
  let f := fun p : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε s p.1 p.2.1 p.2.2
  have : IsFiniteMeasure ν := by
    constructor
    simpa only [ν, Measure.restrict_apply_univ, upperBoxSide] using
      (measure_Ioc_lt_top : volume (Set.Ioc (upperGridReal 0) (upperGridReal 64)) < ⊤)
  have hf : Measurable f := deleted_profile_measurable_task794 hω hz ε s
  have hb (p : ℝ × ℝ × ℝ) : ‖f p‖ ≤ 10000 :=
    deleted_profile_bound_task794 hω hz hε hε8 s p.1 p.2.1 p.2.2
  have hi : Integrable f (ν.prod (ν.prod ν)) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  have hs (a : ℝ) : Integrable (fun bc : ℝ × ℝ => f (a, bc)) (ν.prod ν) :=
    Integrable.of_bound (hf.comp (measurable_prodMk_left (x := a))).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun bc => hb (a, bc))
  refine ⟨hi, ?_⟩
  unfold upperDeletedProfile
  simp_rw [intervalIntegral.integral_of_le upper_grid_box_le]
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [integral_prod _ (hs a)]
  rfl

/-- LEAF: P0069 page 53, the integral over the deleted set E in the display for v1, as a function
of the total exponent: the profile `upperDeletedProfile` is Lipschitz on `[1, 2]`. The Buchstab
function is Lipschitz on `[1, infinity)`, the weight `1 / (a b c^2)` is bounded on the box, and
the cut `(u - a - b - c) / c = 1` moves through a set of measure `O(|u - u'|)`. Real analysis
only, no primes. MEDIUM. -/
theorem upslack_deleted_profile_lipschitz {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u → u ≤ 2 → ∀ u' : ℝ, 1 ≤ u' → u' ≤ 2 →
      |upperDeletedProfile ω ε u - upperDeletedProfile ω ε u'| ≤ K * |u - u'| := by
  let ν : Measure ℝ := volume.restrict upperBoxSide
  have hν_def : ν.real Set.univ = upperGridReal 64 - upperGridReal 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    simp [upperBoxSide, Real.volume_Ioc, sub_nonneg.mpr upper_grid_box_le]
  have hν_le : ν.real Set.univ ≤ 1 := by
    rw [hν_def]
    norm_num [upperGridReal, upperGridPoint]
  have : IsFiniteMeasure ν := by
    constructor
    simpa only [ν, Measure.restrict_apply_univ, upperBoxSide] using
      (measure_Ioc_lt_top : volume (Set.Ioc (upperGridReal 0) (upperGridReal 64)) < ⊤)
  let f (t : ℝ) := fun p : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε t p.1 p.2.1 p.2.2
  have hf (t : ℝ) : Measurable (f t) := deleted_profile_measurable_task794 hω hz ε t
  have hb (t : ℝ) (p : ℝ × ℝ × ℝ) : ‖f t p‖ ≤ 10000 :=
    deleted_profile_bound_task794 hω hz hε hε8 t p.1 p.2.1 p.2.2
  have hInt (t : ℝ) : Integrable (f t) (ν.prod (ν.prod ν)) :=
    Integrable.of_bound (hf t).aestronglyMeasurable _ (Filter.Eventually.of_forall (hb t))
  have hSlice (t a : ℝ) : Integrable (fun bc : ℝ × ℝ => f t (a, bc)) (ν.prod ν) :=
    Integrable.of_bound ((hf t).comp (measurable_prodMk_left (x := a))).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun bc => hb t (a, bc))
  have hLine (t a b : ℝ) : Integrable (fun c : ℝ => f t (a, b, c)) ν :=
    Integrable.of_bound ((hf t).comp (by fun_prop :
      Measurable fun c : ℝ => (a, b, c))).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun c => hb t (a, b, c))
  have hForm (t : ℝ) : upperDeletedProfile ω ε t = ∫ p, f t p ∂(ν.prod (ν.prod ν)) := by
    unfold upperDeletedProfile
    simp_rw [intervalIntegral.integral_of_le upper_grid_box_le]
    rw [integral_prod _ (hInt t)]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [integral_prod _ (hSlice t a)]
    rfl
  have horder {u v : ℝ} (huv : u ≤ v) :
      |upperDeletedProfile ω ε u - upperDeletedProfile ω ε v| ≤ 105000 * (v - u) := by
    let F := fun p => ‖f u p - f v p‖
    have hF : Integrable F (ν.prod (ν.prod ν)) := ((hInt u).sub (hInt v)).norm
    have hFslice (a : ℝ) : Integrable (fun bc : ℝ × ℝ => F (a, bc)) (ν.prod ν) :=
      ((hSlice u a).sub (hSlice v a)).norm
    have hFline (a b : ℝ) : Integrable (fun c : ℝ => F (a, b, c)) ν :=
      ((hLine u a b).sub (hLine v a b)).norm
    have hLineBound (a b : ℝ) : (∫ c, F (a, b, c) ∂ν) ≤ 105000 * (v - u) := by
      let E := Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)
      have hE : MeasurableSet E := measurableSet_Ioc
      let g := E.indicator (fun _ => (10000 : ℝ))
      have hEfin : volume E ≠ ⊤ :=
        (measure_Ioc_lt_top : volume (Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)) < ⊤).ne
      have hgi : Integrable g volume := by
        dsimp only [g]
        rw [integrable_indicator_iff hE]
        exact integrableOn_const hEfin
      have hg₀ : 0 ≤ᵐ[volume] g :=
        Filter.Eventually.of_forall (Set.indicator_nonneg (fun _ _ => by norm_num))
      have hvol : volume.real E = (v - u) / 2 := by
        rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal]
        · ring
        · linarith
      calc
        _ ≤ ∫ c, (100000 * (v - u) + g c) ∂ν :=
          integral_mono (hFline a b) ((integrable_const _).add (hgi.mono_measure Measure.restrict_le_self))
            (fun c => deleted_profile_difference_task794 hω hz hε hε8 huv a b c)
        _ = ν.real Set.univ * (100000 * (v - u)) + (∫ c, g c ∂ν) := by
          rw [integral_add (integrable_const _) (hgi.mono_measure Measure.restrict_le_self), integral_const,
            smul_eq_mul]
        _ ≤ 1 * (100000 * (v - u)) + (∫ c, g c ∂volume) :=
          add_le_add (mul_le_mul_of_nonneg_right hν_le (by linarith))
            (integral_mono_measure Measure.restrict_le_self hg₀ hgi)
        _ = _ := by
          dsimp only [g]
          rw [integral_indicator_const _ hE, smul_eq_mul, hvol]
          ring
    have hFint : (∫ p, F p ∂(ν.prod (ν.prod ν))) ≤ 105000 * (v - u) := by
      rw [integral_prod _ hF]
      have hInner (a : ℝ) : (∫ bc, F (a, bc) ∂(ν.prod ν)) ≤ 105000 * (v - u) := by
        rw [integral_prod _ (hFslice a)]
        calc
          _ ≤ ∫ _ : ℝ, 105000 * (v - u) ∂ν :=
            integral_mono (hFslice a).integral_prod_left (integrable_const _) (hLineBound a)
          _ ≤ _ := by
            rw [integral_const, smul_eq_mul]
            exact mul_le_of_le_one_left (by linarith) hν_le
      calc
        _ ≤ ∫ _ : ℝ, 105000 * (v - u) ∂ν := integral_mono hF.integral_prod_left (integrable_const _) hInner
        _ ≤ _ := by
          rw [integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by linarith) hν_le
    rw [hForm, hForm, ← integral_sub (hInt u) (hInt v), ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hFint
  refine ⟨105000, by norm_num, fun u _ _ v _ _ => ?_⟩
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact horder h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact horder h

/-- P0069 page 53, the deleted density integral. The three equality faces
at the upper cutoff and the two order comparisons have zero volume.
The integral can therefore use the strict inequalities of the prime sums. -/
theorem upper_deleted_profile_strict_faces (ω : ℝ → ℝ) (ε u : ℝ) :
    upperDeletedProfile ω ε u =
      ∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            if a < upperC4 ε ∧ b < a ∧ c < b then
              upperDeletedProfileIntegrand ω ε u a b c
            else 0 := by
  have hne (d : ℝ) : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ d := by
    rw [ae_iff]
    simp
  unfold upperDeletedProfile
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hne (upperC4 ε)] with a ha
  intro _
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hne a] with b hb
  intro _
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hne b] with c hc
  intro _
  by_cases h : a ≤ upperC4 ε ∧ b ≤ a ∧ c ≤ b
  · rw [ite_eq_left ⟨h.1.lt_of_ne ha, h.2.1.lt_of_ne hb, h.2.2.lt_of_ne hc⟩]
  · have h' : ¬ (a < upperC4 ε ∧ b < a ∧ c < b) := fun hlt =>
      h ⟨hlt.1.le, hlt.2.1.le, hlt.2.2.le⟩
    rw [ite_eq_right h']
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_right]
    intro hr
    exact h ⟨hr.2.2.2.1, hr.2.2.1, hr.2.1⟩

/-- P0069 page 53, prime number theorem in the second variable of the deleted
region. With the second and third variables fixed, its indicator has a
uniform variation bound. The last prime fixes the roughness level. -/
theorem upper_deleted_prime_second_fibre {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L N : ℕ, C ≤ (L : ℝ) → L ≤ N →
      ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (ε Y m : ℝ) (p₁ p₃ : ℕ), 1 < Y → 0 < m → 1 ≤ p₁ → 2 ≤ p₃ →
      (∀ n : ℕ, n ≤ L → Real.log (n : ℝ) / Real.log Y < upperC1 ε) →
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      let P := fun n : ℕ => upperC1 ε ≤ e p₃ ∧ e p₃ < e n ∧ e n < e p₁ ∧
        e p₁ < upperC4 ε ∧ ¬upperPrimeCovered ε (e p₁) (e n) (e p₃)
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then
          ω (Real.log (m / ((p₁ : ℝ) * p₃ * n)) / Real.log (p₃ : ℝ)) /
            Real.log (p₃ : ℝ) / ((p₁ : ℝ) * p₃ * n)
         else 0)| ≤
        C * ((126 + Real.log (N : ℝ) / Real.log (p₃ : ℝ)) /
            (Real.log (p₃ : ℝ) * ((p₁ : ℝ) * p₃))) *
          (2 + Real.log (N : ℝ)) * Real.log (L : ℝ) ^ (-A) := by
  classical
  obtain ⟨C, hC, hFibre⟩ := LowerShortC165.four_fibre_fixed_level A hA
  refine ⟨C, hC, fun L N hCL hLN ω hω hz ε Y m p₁ p₃ hY hm hp₁ hp₃ hcut => ?_⟩
  dsimp only
  let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
  let P := fun n : ℕ => upperC1 ε ≤ e p₃ ∧ e p₃ < e n ∧ e n < e p₁ ∧
    e p₁ < upperC4 ε ∧ ¬upperPrimeCovered ε (e p₁) (e n) (e p₃)
  have he : Monotone e := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ (Real.log_pos hY).le
    obtain rfl | hi := Nat.eq_zero_or_pos i
    · simp only [Nat.cast_zero, Real.log_zero]
      by_cases hj : j = 0
      · simp [hj]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)
    · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hvar :
      ∑ i ∈ Finset.Ico (L + 1) N,
        |(if P (i + 1) then (1 : ℝ) else 0) - (if P i then (1 : ℝ) else 0)| ≤ 124 := by
    simpa only [P, zero_add, one_mul, mul_zero, add_zero] using
      upper_deleted_region_jumps_affine ε (e := e) he (fun _ => e p₁) e (fun _ => e p₃)
        (e p₁) 0 0 1 (e p₃) 0 (by simp) (by simp) (by simp) (L + 1) N
  have hp₃' : (1 : ℝ) < p₃ := by exact_mod_cast (show 1 < p₃ by omega)
  have hd : (0 : ℝ) < (p₁ : ℝ) * p₃ :=
    mul_pos (Nat.cast_pos.mpr hp₁) (by linarith)
  have hP : ∀ n : ℕ, n ≤ L → ¬ P n := by
    intro n hn h
    exact (not_lt_of_ge (h.1.trans h.2.1.le)) (hcut n hn)
  have hbound := hFibre L N hCL hLN ω hω hz P 124
    (Real.log (m / ((p₁ : ℝ) * p₃))) (Real.log (p₃ : ℝ)) ((p₁ : ℝ) * p₃)
      (Real.log_pos hp₃') hd hP hvar
  norm_num only [show (2 : ℝ) + 124 = 126 by norm_num] at hbound
  change |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then
          ω (Real.log (m / ((p₁ : ℝ) * p₃ * n)) / Real.log (p₃ : ℝ)) /
            Real.log (p₃ : ℝ) / ((p₁ : ℝ) * p₃ * n)
         else 0)| ≤ _
  have heq :
      (∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω (Real.log (m / ((p₁ : ℝ) * p₃ * n)) / Real.log (p₃ : ℝ)) /
            Real.log (p₃ : ℝ) / ((p₁ : ℝ) * p₃ * n) else 0)) =
      ∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω ((Real.log (m / ((p₁ : ℝ) * p₃)) - Real.log (n : ℝ)) /
            Real.log (p₃ : ℝ)) / Real.log (p₃ : ℝ) / ((p₁ : ℝ) * p₃ * n) else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlog : Real.log (m / ((p₁ : ℝ) * p₃ * n)) =
        Real.log (m / ((p₁ : ℝ) * p₃)) - Real.log (n : ℝ) := by
      rw [← div_div, Real.log_div (div_pos hm hd).ne' hn0.ne']
    rw [hlog]
  rw [heq]
  exact hbound

/-- P0069 page 53, prime number theorem in the third variable of the deleted
region. The moving prime is also the roughness level of the cofactor. -/
theorem upper_deleted_prime_level_fibre {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L N : ℕ, C ≤ (L : ℝ) → L ≤ N →
      ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (ε Y m : ℝ) (p₁ p₂ : ℕ), 1 < Y → 1 ≤ m → 1 ≤ p₁ → 1 ≤ p₂ →
      (∀ n : ℕ, n ≤ L → Real.log (n : ℝ) / Real.log Y < upperC1 ε) →
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      let P := fun n : ℕ => upperC1 ε ≤ e n ∧ e n < e p₂ ∧ e p₂ < e p₁ ∧
        e p₁ < upperC4 ε ∧ ¬upperPrimeCovered ε (e p₁) (e p₂) (e n)
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then
          ω (Real.log (m / ((p₁ : ℝ) * p₂ * n)) / Real.log (n : ℝ)) /
            Real.log (n : ℝ) / ((p₁ : ℝ) * p₂ * n)
         else 0)| ≤
        C * ((127 + (Real.log m + Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (L : ℝ)) /
            (Real.log (L : ℝ) * ((p₁ : ℝ) * p₂))) *
          (2 + Real.log (N : ℝ)) * Real.log (L : ℝ) ^ (-A) := by
  classical
  obtain ⟨C, hC, hFibre⟩ := LowerShortC165.four_fibre_level A hA
  refine ⟨C, hC, fun L N hCL hLN ω hω hz ε Y m p₁ p₂ hY hm hp₁ hp₂ hcut => ?_⟩
  dsimp only
  let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
  let P := fun n : ℕ => upperC1 ε ≤ e n ∧ e n < e p₂ ∧ e p₂ < e p₁ ∧
    e p₁ < upperC4 ε ∧ ¬upperPrimeCovered ε (e p₁) (e p₂) (e n)
  have he : Monotone e := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ (Real.log_pos hY).le
    obtain rfl | hi := Nat.eq_zero_or_pos i
    · simp only [Nat.cast_zero, Real.log_zero]
      by_cases hj : j = 0
      · simp [hj]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)
    · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hvar :
      ∑ i ∈ Finset.Ico (L + 1) N,
        |(if P (i + 1) then (1 : ℝ) else 0) - (if P i then 1 else 0)| ≤ 124 := by
    simpa only [P, zero_add, one_mul, mul_zero, add_zero] using
      upper_deleted_region_jumps_affine ε (e := e) he (fun _ => e p₁) (fun _ => e p₂) e
        (e p₁) 0 (e p₂) 0 0 1 (by simp) (by simp) (by simp) (L + 1) N
  have hp₁' : (1 : ℝ) ≤ p₁ := by exact_mod_cast hp₁
  have hp₂' : (1 : ℝ) ≤ p₂ := by exact_mod_cast hp₂
  have hp₁₀ := zero_lt_one.trans_le hp₁'
  have hp₂₀ := zero_lt_one.trans_le hp₂'
  have hm₀ := zero_lt_one.trans_le hm
  have hd := mul_pos hp₁₀ hp₂₀
  have hP : ∀ n : ℕ, n ≤ L → ¬ P n := fun n hn h => (not_lt_of_ge h.1) (hcut n hn)
  have hlogabs : |Real.log (m / ((p₁ : ℝ) * p₂))| ≤
      Real.log m + Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ) := by
    rw [Real.log_div hm₀.ne' hd.ne', Real.log_mul hp₁₀.ne' hp₂₀.ne']
    apply le_trans (abs_sub _ _)
    rw [abs_of_nonneg (Real.log_nonneg hm), abs_of_nonneg
      (add_nonneg (Real.log_nonneg hp₁') (Real.log_nonneg hp₂'))]
    ring_nf
    exact le_rfl
  have hbound := hFibre L N hCL hLN ω hω hz P 124
    (Real.log (m / ((p₁ : ℝ) * p₂))) (Real.log m + Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ))
      ((p₁ : ℝ) * p₂) hd hlogabs hP hvar
  norm_num only [show (3 : ℝ) + 124 = 127 by norm_num] at hbound
  change |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then
          ω (Real.log (m / ((p₁ : ℝ) * p₂ * n)) / Real.log (n : ℝ)) /
            Real.log (n : ℝ) / ((p₁ : ℝ) * p₂ * n)
         else 0)| ≤ _
  have heq :
      (∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω (Real.log (m / ((p₁ : ℝ) * p₂ * n)) / Real.log (n : ℝ)) /
            Real.log (n : ℝ) / ((p₁ : ℝ) * p₂ * n) else 0)) =
      ∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω ((Real.log (m / ((p₁ : ℝ) * p₂)) - Real.log (n : ℝ)) /
            Real.log (n : ℝ)) / Real.log (n : ℝ) / ((p₁ : ℝ) * p₂ * n) else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlog : Real.log (m / ((p₁ : ℝ) * p₂ * n)) =
        Real.log (m / ((p₁ : ℝ) * p₂)) - Real.log (n : ℝ) := by
      rw [← div_div, Real.log_div (div_pos hm₀ hd).ne' hn0.ne']
    rw [hlog]
  rw [heq]
  exact hbound

/-- P0069 page 53, the cutoffs used to apply the prime number theorem to the
deleted prime variables. An integer cutoff at the one twentieth power of the
base has logarithm comparable with that of the base. Exponents below the
cutoff lie below the first allowed prime exponent. -/
theorem upper_deleted_log_cutoff (K : ℝ) :
    ∃ C : ℝ, ∀ Y : ℝ, C ≤ Y →
      let L : ℕ := ⌊Y ^ (1 / 20 : ℝ)⌋₊
      let N : ℕ := ⌊Y⌋₊
      1 ≤ Real.log Y ∧ K ≤ (L : ℝ) ∧ 1 ≤ L ∧ L ≤ N ∧
        Real.log Y / 40 ≤ Real.log (L : ℝ) ∧ Real.log (N : ℝ) ≤ Real.log Y ∧
        ∀ n : ℕ, n ≤ L → Real.log (n : ℝ) / Real.log Y ≤ 1 / 20 := by
  have ht : Filter.Tendsto (fun Y : ℝ => Y ^ (1 / 40 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (ht.eventually (Filter.eventually_ge_atTop (max 2 K)))
  refine ⟨max X (Real.exp 1), fun Y hCY => ?_⟩
  let U := Y ^ (1 / 40 : ℝ)
  let V := Y ^ (1 / 20 : ℝ)
  let L := ⌊V⌋₊
  let N := ⌊Y⌋₊
  have hYexp : Real.exp 1 ≤ Y := (le_max_right _ _).trans hCY
  have hYpos := (Real.exp_pos 1).trans_le hYexp
  have hlog : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).mpr hYexp
  have hlogpos := zero_lt_one.trans_le hlog
  have hY1 : 1 ≤ Y := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hYexp
  have hU : max 2 K ≤ U := hX Y ((le_max_left _ _).trans hCY)
  have hU₂ : 2 ≤ U := (le_max_left _ _).trans hU
  have hV : V = U ^ 2 := by
    change Y ^ (1 / 20 : ℝ) = (Y ^ (1 / 40 : ℝ)) ^ (2 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hLU : U ≤ (L : ℝ) := by
    have hfloor := Nat.lt_floor_add_one V
    have hsq : U + 1 ≤ U ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ U - 2 by linarith) (show 0 ≤ U by linarith)]
    change V < (L : ℝ) + 1 at hfloor
    rw [hV] at hfloor
    linarith
  have hL1 : 1 ≤ L := by
    exact_mod_cast (show (1 : ℝ) ≤ L by linarith [hU₂.trans hLU])
  have hLN : L ≤ N := by
    apply Nat.floor_mono
    calc V ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = _ := Real.rpow_one _
  refine ⟨hlog, (le_max_right _ _).trans (hU.trans hLU), hL1, hLN, ?_, ?_, ?_⟩
  · have hv : Real.log U = Real.log Y / 40 := by
      rw [show U = Y ^ (1 / 40 : ℝ) from rfl, Real.log_rpow hYpos]
      ring
    rw [← hv]
    exact Real.log_le_log (by linarith) hLU
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hL1.trans hLN)
    exact Real.log_le_log hNpos (Nat.floor_le hYpos.le)
  · intro n hn
    apply (div_le_iff₀ hlogpos).mpr
    have hφ : Real.log V = (1 / 20 : ℝ) * Real.log Y := Real.log_rpow hYpos _
    rw [← hφ]
    obtain rfl | hnpos := Nat.eq_zero_or_pos n
    · simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (Real.one_le_rpow hY1 (by norm_num))
    · refine Real.log_le_log (by exact_mod_cast hnpos) ?_
      exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.rpow_nonneg hYpos.le _))

/-- P0069 page 53, summing the deleted prime fibres over the two fixed
variables. Two bounded outer weights cost at most four times the square
of the harmonic bound. -/
theorem upper_deleted_prime_fibre_sum (N : ℕ) (a b : ℕ → ℝ) (r : ℕ → ℕ → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (ha : ∀ j ∈ Finset.Icc 1 N, |a j| ≤ 2) (hb : ∀ k ∈ Finset.Icc 1 N, |b k| ≤ 2)
    (hr : ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
      |r j k| ≤ E / ((j : ℝ) * (k : ℝ))) :
    |∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, a j * b k * r j k| ≤
      4 * E * (1 + Real.log (N : ℝ)) ^ 2 := by
  let B := Finset.Icc 1 N
  let H : ℝ := ∑ n ∈ B, 1 / (n : ℝ)
  have hH : H ≤ 1 + Real.log (N : ℝ) := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [H, B, one_div] using h
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun n _ => by positivity
  have hpoint : ∀ j ∈ B, ∀ k ∈ B, |a j * b k * r j k| ≤
      4 * E * (1 / (j : ℝ)) * (1 / (k : ℝ)) := by
    intro j hj k hk
    rw [abs_mul, abs_mul]
    have hab : |a j| * |b k| ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) * 2 := mul_le_mul (ha j hj) (hb k hk) (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    calc
      _ ≤ 4 * (E / ((j : ℝ) * k)) :=
        mul_le_mul hab (hr j hj k hk) (abs_nonneg _) (by norm_num)
      _ = _ := by
        rw [mul_assoc, one_div_mul_one_div]
        simp only [div_eq_mul_inv, one_mul, mul_assoc]
  calc
    _ ≤ ∑ j ∈ B, ∑ k ∈ B, |a j * b k * r j k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j ∈ B, ∑ k ∈ B, 4 * E * (1 / (j : ℝ)) * (1 / (k : ℝ)) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hpoint j hj)
    _ = 4 * E * H ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, H, pow_two, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 2) (by positivity)

/-- P0069 page 53, the error from replacing the prime indicator in any one
deleted prime variable. Each fibre saves every fixed power of the logarithm,
with the reciprocal product of the two fixed variables. -/
theorem upper_deleted_prime_fibres_log_saving {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, C ≤ Y → ∀ m : ℝ, Y ≤ m → m ≤ 2 * Y →
      let B := Finset.Icc 1 ⌊Y⌋₊
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      let F := fun i j k : ℕ =>
        if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
            ¬upperPrimeCovered ε (e i) (e j) (e k) then
          ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
            Real.log (k : ℝ) / ((i : ℝ) * j * k)
        else 0
      ∀ p ∈ B, ∀ q ∈ B,
        |∑ n ∈ B, (primeWeight n - 1 / Real.log (n : ℝ)) * F n p q| ≤
          C * Real.log Y ^ (-A) / ((p : ℝ) * q) ∧
        |∑ n ∈ B, (primeWeight n - 1 / Real.log (n : ℝ)) * F p n q| ≤
          C * Real.log Y ^ (-A) / ((p : ℝ) * q) ∧
        |∑ n ∈ B, (primeWeight n - 1 / Real.log (n : ℝ)) * F p q n| ≤
          C * Real.log Y ^ (-A) / ((p : ℝ) * q) := by
  obtain ⟨K₁, hK₁, f₁⟩ := upper_deleted_prime_first_fibre hA
  obtain ⟨K₂, hK₂, f₂⟩ := upper_deleted_prime_second_fibre hA
  obtain ⟨K₃, hK₃, f₃⟩ := upper_deleted_prime_level_fibre hA
  let K := max K₁ (max K₂ K₃)
  have h₁K : K₁ ≤ K := le_max_left _ _
  have h₂K : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃K : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨X, hX⟩ := upper_deleted_log_cutoff K
  let C := max (max X (Real.exp 1)) (36000 * K * (40 : ℝ) ^ A)
  refine ⟨C, (Real.exp_pos 1).le.trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun Y hCY m hm h₂m => ?_⟩
  dsimp only
  let B := Finset.Icc 1 ⌊Y⌋₊
  let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
  let F := fun i j k : ℕ =>
    if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
        ¬upperPrimeCovered ε (e i) (e j) (e k) then
      ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
        Real.log (k : ℝ) / ((i : ℝ) * j * k)
    else 0
  let L := Real.log Y
  let L₀ := ⌊Y ^ (1 / 20 : ℝ)⌋₊
  let N := ⌊Y⌋₊
  let l₀ := Real.log (L₀ : ℝ)
  obtain ⟨hL, hKL₀, _, hL₀N, hl₀, hlN, he⟩ := hX Y
    (((le_max_left _ _).trans (le_max_left _ _)).trans hCY)
  have hYexp : Real.exp 1 ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hCY
  have hY : 1 < Y := (by simp : (1 : ℝ) < Real.exp 1).trans_le hYexp
  have hm₁ : 1 ≤ m := hY.le.trans hm
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hL40 : 0 < L / 40 := by positivity
  have hc : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  have hcut : ∀ n : ℕ, n ≤ L₀ → e n < upperC1 ε :=
    fun n hn => ((he n hn).trans_lt (by norm_num : (1 / 20 : ℝ) < 1 / 10)).trans_le hc
  have hlogm : Real.log m ≤ 2 * L := by
    have hlog₂ : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc
      _ ≤ Real.log (2 * Y) := Real.log_le_log (zero_lt_one.trans_le hm₁) h₂m
      _ = Real.log 2 + L := Real.log_mul (by norm_num) (zero_lt_one.trans hY).ne'
      _ ≤ _ := by linarith
  have hsaving : l₀ ^ (-A) ≤ (40 : ℝ) ^ A * L ^ (-A) := by
    calc
      _ ≤ (L / 40) ^ (-A) := Real.rpow_le_rpow_of_nonpos hL40 hl₀ (by linarith)
      _ = _ := by
        rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 40),
          div_inv_eq_mul, mul_comm]
  intro p hp q hq
  change p ∈ B at hp
  change q ∈ B at hq
  have hp₁ : 1 ≤ p := (Finset.mem_Icc.mp hp).1
  have hq₁ : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp₁
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq₁
  let d := (p : ℝ) * q
  have hd : 0 < d := mul_pos hp0 hq0
  have hlp : Real.log (p : ℝ) ≤ L :=
    (Real.log_le_log hp0 (Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2)).trans hlN
  have hlq : Real.log (q : ℝ) ≤ L :=
    (Real.log_le_log hq0 (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2)).trans hlN
  have hbound {k s l R : ℝ} (hk : 0 ≤ k) (hkK : k ≤ K)
      (hs0 : 0 ≤ s) (hs : s ≤ 300) (hl : L / 40 ≤ l)
      (hR : R ≤ k * (s / (l * d)) * (2 + Real.log (N : ℝ)) * l₀ ^ (-A)) :
      R ≤ C * L ^ (-A) / d := by
    have hl0 := hL40.trans_le hl
    have hdiv : s / (l * d) ≤ 300 / (L / 40 * d) :=
      (div_le_div_of_nonneg_left hs0 (mul_pos hL40 hd) (mul_le_mul_of_nonneg_right hl hd.le)).trans
        (div_le_div_of_nonneg_right hs (mul_nonneg hL40.le hd.le))
    have hlogN : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hq₁.trans (Finset.mem_Icc.mp hq).2)
    have hC : 36000 * K * (40 : ℝ) ^ A ≤ C := le_max_right _ _
    calc
      _ ≤ k * (s / (l * d)) * (2 + Real.log (N : ℝ)) * l₀ ^ (-A) := hR
      _ ≤ K * (300 / (L / 40 * d)) * (3 * L) * ((40 : ℝ) ^ A * L ^ (-A)) := by
        gcongr
        linarith
      _ = (36000 * K * (40 : ℝ) ^ A) * L ^ (-A) / d := by
        field_simp [hL0.ne', hd.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hL0.le _)) hd.le
  have hbudget : 0 ≤ C * L ^ (-A) / d :=
    div_nonneg (mul_nonneg ((Real.exp_pos 1).le.trans
      ((le_max_right _ _).trans (le_max_left _ _))) (Real.rpow_nonneg hL0.le _)) hd.le
  change
    |∑ n ∈ B, (primeWeight n - 1 / Real.log (n : ℝ)) * F n p q| ≤ C * L ^ (-A) / d ∧
    |∑ n ∈ B, (primeWeight n - 1 / Real.log (n : ℝ)) * F p n q| ≤ C * L ^ (-A) / d ∧
    |∑ n ∈ B, (primeWeight n - 1 / Real.log (n : ℝ)) * F p q n| ≤ C * L ^ (-A) / d
  refine ⟨?_, ?_, ?_⟩
  · by_cases hqL : L / 40 ≤ Real.log (q : ℝ)
    · have hq₂ : 2 ≤ q := by
        have hpos := hL40.trans_le hqL
        by_contra! hlt
        have heq : q = 1 := by omega
        simp [heq] at hpos
      have hs : Real.log (N : ℝ) / Real.log (q : ℝ) ≤ 40 := by
        apply (div_le_iff₀ (hL40.trans_le hqL)).mpr
        linarith
      have h := f₁ L₀ N (h₁K.trans hKL₀) hL₀N ω hω hz ε Y m p q hY
        (zero_lt_one.trans_le hm₁) hp₁ hq₂ hcut
      refine hbound (s := 126 + Real.log (N : ℝ) / Real.log (q : ℝ)) hK₁ h₁K ?_ ?_ hqL ?_
      · positivity
      · linarith
      · simpa only [B, L₀, N, e, F, d, mul_comm, mul_left_comm, mul_assoc] using h
    · have hnP (n : ℕ) : ¬ (upperC1 ε ≤ e q ∧ e q < e p ∧ e p < e n ∧
           e n < upperC4 ε ∧ ¬upperPrimeCovered ε (e n) (e p) (e q)) := fun h =>
          hqL (by have := (le_div_iff₀ hL0).mp (hc.trans h.1); linarith)
      simp only [F, hnP, ite_false, mul_zero, Finset.sum_const_zero, abs_zero]
      exact hbudget
  · by_cases hqL : L / 40 ≤ Real.log (q : ℝ)
    · have hq₂ : 2 ≤ q := by
        have hpos := hL40.trans_le hqL
        by_contra! hlt
        have heq : q = 1 := by omega
        simp [heq] at hpos
      have hs : Real.log (N : ℝ) / Real.log (q : ℝ) ≤ 40 := by
        apply (div_le_iff₀ (hL40.trans_le hqL)).mpr
        linarith
      have h := f₂ L₀ N (h₂K.trans hKL₀) hL₀N ω hω hz ε Y m p q hY
        (zero_lt_one.trans_le hm₁) hp₁ hq₂ hcut
      refine hbound (s := 126 + Real.log (N : ℝ) / Real.log (q : ℝ)) hK₂ h₂K ?_ ?_ hqL ?_
      · positivity
      · linarith
      · simpa only [B, L₀, N, e, F, d, mul_comm, mul_left_comm, mul_assoc] using h
    · have hnP (n : ℕ) : ¬ (upperC1 ε ≤ e q ∧ e q < e n ∧ e n < e p ∧
           e p < upperC4 ε ∧ ¬upperPrimeCovered ε (e p) (e n) (e q)) := fun h =>
          hqL (by have := (le_div_iff₀ hL0).mp (hc.trans h.1); linarith)
      simp only [F, hnP, ite_false, mul_zero, Finset.sum_const_zero, abs_zero]
      exact hbudget
  · have h := f₃ L₀ N (h₃K.trans hKL₀) hL₀N ω hω hz ε Y m p q hY hm₁ hp₁ hq₁ hcut
    have hs : (Real.log m + Real.log (p : ℝ) + Real.log (q : ℝ)) / l₀ ≤ 160 := by
      apply (div_le_iff₀ (hL40.trans_le hl₀)).mpr
      linarith
    refine hbound (s := 127 + (Real.log m + Real.log (p : ℝ) + Real.log (q : ℝ)) / l₀) hK₃ h₃K ?_ ?_ hl₀ ?_
    · have hl₀pos := hL40.trans_le hl₀
      have hlm0 := Real.log_nonneg hm₁
      have hlp0 := Real.log_nonneg (by exact_mod_cast hp₁ : (1 : ℝ) ≤ p)
      have hlq0 := Real.log_nonneg (by exact_mod_cast hq₁ : (1 : ℝ) ≤ q)
      positivity
    · linarith
    · simpa only [B, L₀, N, e, F, d] using h

/-- P0069 page 53, the prime number theorem for the three outer primes in
the deleted density. Replacing all three prime indicators by their
logarithmic densities costs every fixed inverse logarithmic power. -/
theorem upper_deleted_prime_product_replacement {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, C ≤ Y → ∀ m : ℝ, Y ≤ m → m ≤ 2 * Y →
      let B := Finset.Icc 1 ⌊Y⌋₊
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      let F := fun i j k : ℕ =>
        if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
            ¬upperPrimeCovered ε (e i) (e j) (e k) then
          ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
            Real.log (k : ℝ) / ((i : ℝ) * j * k)
        else 0
      |(∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, primeWeight i * primeWeight j * primeWeight k * F i j k) -
        ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
          (1 / Real.log (i : ℝ)) * (1 / Real.log (j : ℝ)) * (1 / Real.log (k : ℝ)) * F i j k| ≤
        C * Real.log Y ^ (-A) := by
  obtain ⟨K, hK, h⟩ := upper_deleted_prime_fibres_log_saving hω hz hε hε8
    (A := A + 2) (by linarith)
  let C := max (max K (Real.exp 1)) (48 * K)
  refine ⟨C, ((le_max_left _ _).trans (le_max_left _ _)).trans' hK,
    fun Y hCY m hm h₂m => ?_⟩
  dsimp only
  let L := Real.log Y
  let N := ⌊Y⌋₊
  let B := Finset.Icc 1 N
  let e := fun n : ℕ => Real.log (n : ℝ) / L
  let F := fun i j k : ℕ =>
    if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
        ¬upperPrimeCovered ε (e i) (e j) (e k) then
      ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
        Real.log (k : ℝ) / ((i : ℝ) * j * k)
    else 0
  let p := primeWeight
  let w := fun n : ℕ => 1 / Real.log (n : ℝ)
  let E := K * L ^ (-(A + 2))
  let D := 4 * E * (1 + Real.log (N : ℝ)) ^ 2
  have hYexp : Real.exp 1 ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hCY
  have hY0 := (Real.exp_pos 1).trans_le hYexp
  have hY1 : 1 ≤ Y := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hYexp
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hY0).mpr hYexp
  have hL0 := zero_lt_one.trans_le hL
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hY1)
  have hlogN : Real.log (N : ℝ) ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hY0.le)
  have hE : 0 ≤ E := mul_nonneg hK (Real.rpow_nonneg hL0.le _)
  have hbP : ∀ n ∈ B, |p n| ≤ 2 := by
    intro n _
    unfold p primeWeight
    split_ifs <;> norm_num
  have hbW : ∀ n ∈ B, |w n| ≤ 2 := fun n _ => LowerShortC165.four_inv_log_le_two n
  have hFibre := h Y (((le_max_left _ _).trans (le_max_left _ _)).trans hCY) m hm h₂m
  have h₁ : |∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, (p i - w i) * p j * p k * F i j k| ≤ D := by
    have hsum := upper_deleted_prime_fibre_sum N p p
      (fun j k => ∑ i ∈ B, (p i - w i) * F i j k)
      hE hbP hbP (fun j hj k hk => (hFibre j hj k hk).1)
    change |∑ _ ∈ B, ∑ _ ∈ B, _| ≤ D at hsum
    rw [Finset.sum_comm]
    have heq (j : ℕ) :
        (∑ i ∈ B, ∑ k ∈ B, (p i - w i) * p j * p k * F i j k) =
          ∑ k ∈ B, p j * p k * ∑ i ∈ B, (p i - w i) * F i j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa only [heq] using hsum
  have h₂ : |∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, w i * (p j - w j) * p k * F i j k| ≤ D := by
    have hsum := upper_deleted_prime_fibre_sum N w p
      (fun i k => ∑ j ∈ B, (p j - w j) * F i j k)
      hE hbW hbP (fun i hi k hk => (hFibre i hi k hk).2.1)
    change |∑ _ ∈ B, ∑ _ ∈ B, _| ≤ D at hsum
    have heq (i : ℕ) :
        (∑ j ∈ B, ∑ k ∈ B, w i * (p j - w j) * p k * F i j k) =
          ∑ k ∈ B, w i * p k * ∑ j ∈ B, (p j - w j) * F i j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simpa only [heq] using hsum
  have h₃ : |∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, w i * w j * (p k - w k) * F i j k| ≤ D := by
    have hsum := upper_deleted_prime_fibre_sum N w w
      (fun i j => ∑ k ∈ B, (p k - w k) * F i j k)
      hE hbW hbW (fun i hi j hj => (hFibre i hi j hj).2.2)
    change |∑ _ ∈ B, ∑ _ ∈ B, _| ≤ D at hsum
    have heq (i j : ℕ) :
        (∑ k ∈ B, w i * w j * (p k - w k) * F i j k) =
          w i * w j * ∑ k ∈ B, (p k - w k) * F i j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simpa only [heq] using hsum
  let S := B ×ˢ B ×ˢ B
  have htel := LowerShortC165.four_hybrid_telescope S
    (fun v => p v.1) (fun v => p v.2.1) (fun v => p v.2.2) (fun _ => 1)
    (fun v => w v.1) (fun v => w v.2.1) (fun v => w v.2.2) (fun _ => 1)
    (fun v => F v.1 v.2.1 v.2.2)
  simp only [S, Finset.sum_product, mul_one, sub_self, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero] at htel
  change |(∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, p i * p j * p k * F i j k) -
      ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, w i * w j * w k * F i j k| ≤ C * L ^ (-A)
  rw [htel]
  have hsum : |(∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, (p i - w i) * p j * p k * F i j k) +
      (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, w i * (p j - w j) * p k * F i j k) +
      (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, w i * w j * (p k - w k) * F i j k)| ≤ 3 * D := by
    apply (abs_add_le _ _).trans
    linarith [(abs_add_le
      (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, (p i - w i) * p j * p k * F i j k)
      (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, w i * (p j - w j) * p k * F i j k)).trans
        (add_le_add h₁ h₂)]
  refine hsum.trans ?_
  have hlogNN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    3 * D ≤ 3 * (4 * E * (2 * L) ^ 2) := by
      dsimp only [D]
      gcongr
      linarith
    _ = (48 * K) * L ^ (-A) := by
      rw [show (2 * L) ^ 2 = 4 * L ^ (2 : ℝ) by
        rw [show L ^ (2 : ℝ) = L ^ (2 : ℕ) from Real.rpow_natCast _ 2]; ring]
      change 3 * (4 * (K * L ^ (-(A + 2))) * (4 * L ^ (2 : ℝ))) = _
      rw [show 3 * (4 * (K * L ^ (-(A + 2))) * (4 * L ^ (2 : ℝ))) =
        (48 * K) * (L ^ (-(A + 2)) * L ^ (2 : ℝ)) by ring, ← Real.rpow_add hL0]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0.le _)

/-- P0069 page 53, the exponent integral of the deleted term. In the third
variable the strict integrand has bounded variation from its smooth change
and at most 125 changes of the active indicator. -/
theorem upper_deleted_profile_level_variation {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε u : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hu₀ : 0 ≤ u) (hu₂ : u ≤ 2) (a b : ℝ)
    (e : ℕ → ℝ) (he : Monotone e) {lo hi : ℕ} (hlo : lo ≤ hi) :
    ∑ i ∈ Finset.Ico lo hi,
      |(if a < upperC4 ε ∧ b < a ∧ e (i+1) < b then
          upperDeletedProfileIntegrand ω ε u a b (e (i+1)) else 0) -
        (if a < upperC4 ε ∧ b < a ∧ e i < b then
          upperDeletedProfileIntegrand ω ε u a b (e i) else 0)| ≤
      60000000 * (e hi - e lo) + 1250000 := by
  classical
  let R := fun c : ℝ => upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
    ¬upperPrimeCovered ε a b c
  let P := fun c : ℝ => R c ∧ 2 * c ≤ u - a - b
  let f := fun c : ℝ => if a < upperC4 ε ∧ b < a ∧ c < b then
    upperDeletedProfileIntegrand ω ε u a b c else 0
  have hc₁ : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  have hc₄ : upperC4 ε ≤ 1 / 2 := (upper_grid_parameters hε.le hε8).2.2.2.2.2
  have hEq (c : ℝ) : f c =
      if P c then ω ((u - a - b - c) / c) / (a * b * c ^ 2) else 0 := by
    by_cases hR : R c
    · have hc : 0 < c := by linarith [hc₁, hR.1]
      have hstrict : a < upperC4 ε ∧ b < a ∧ c < b := ⟨hR.2.2.2.1, hR.2.2.1, hR.2.1⟩
      have hclosed : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
          ¬upperPrimeCovered ε a b c := ⟨hR.1, hstrict.2.2.le, hstrict.2.1.le, hstrict.1.le, hR.2.2.2.2⟩
      have hArg : (u - a - b - c) / c < 1 ↔ ¬ 2 * c ≤ u - a - b := by
        rw [div_lt_iff₀ hc, one_mul, not_le]
        constructor <;> intro h <;> linarith
      have hclosed' : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
          a ≤ 1/4+(2*(1/16-1/10^5))/8-ε ∧ ¬upperPrimeCovered ε a b c := hclosed
      rw [show f c = upperDeletedProfileIntegrand ω ε u a b c from ite_eq_left hstrict]
      unfold upperDeletedProfileIntegrand
      rw [ite_eq_left hclosed']
      by_cases hCut : 2 * c ≤ u - a - b
      · rw [ite_eq_right (fun ht => (hArg.mp ht) hCut),
          ite_eq_left (show P c from ⟨hR, hCut⟩)]
      · rw [ite_eq_left (hArg.mpr hCut), ite_eq_right (fun hP : P c => hCut hP.2)]
    · have hp : ¬ P c := fun h => hR h.1
      rw [ite_eq_right hp]
      by_cases hs : a < upperC4 ε ∧ b < a ∧ c < b
      · rw [show f c = upperDeletedProfileIntegrand ω ε u a b c from ite_eq_left hs]
        unfold upperDeletedProfileIntegrand
        rw [ite_eq_right]
        intro hclosed
        exact hR ⟨hclosed.1, hs.2.2, hs.2.1, hs.1, hclosed.2.2.2.2⟩
      · exact ite_eq_right hs
  have hM (c : ℝ) : |f c| ≤ 10000 := by
    dsimp only [f]
    split_ifs
    · simpa only [Real.norm_eq_abs] using deleted_profile_bound_task794 hω hz hε hε8 u a b c
    · norm_num
  have hLip : ∀ v w, P v → P w → |f w - f v| ≤ 60000000 * |w - v| := by
    intro v w hv hw
    have hv₀ := hc₁.trans hv.1.1
    have hw₀ := hc₁.trans hw.1.1
    have hb := hw₀.trans hw.1.2.1.le
    have ha := hb.trans hw.1.2.2.1.le
    have ha₁ := hw.1.2.2.2.1.le.trans hc₄
    have hb₁ := hw.1.2.2.1.le.trans ha₁
    have hv₁ : v ≤ 1 := by linarith [hv.1.2.1]
    have hw₁ : w ≤ 1 := by linarith [hw.1.2.1]
    have hvarg : 1 ≤ (u - a - b - v) / v :=
      (le_div_iff₀ (by linarith)).mpr (by linarith [hv.2])
    have hwarg : 1 ≤ (u - a - b - w) / w :=
      (le_div_iff₀ (by linarith)).mpr (by linarith [hw.2])
    have hT : |u - a - b| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hEq w, hEq v, ite_eq_left hw, ite_eq_left hv]
    simpa only [mul_one] using LowerShortC165.four_exponent_density_coordinate_d hω hz
      hT ha hb (by norm_num : (1 / 10 : ℝ) ≤ 1) hw₀ hv₀ hw₁ hv₁ hwarg hvarg
  have hRvar := upper_deleted_region_jumps_affine ε he
    (fun _ => a) (fun _ => b) e a 0 b 0 0 1 (by simp) (by simp) (by simp) lo hi
  have hQvar := LowerShortC165.four_atom_jump he (fun n => 2 * e n)
    (fun _ => u - a - b) (-2) (u - a - b) (fun n => by ring) lo hi
  have hJ :
      ∑ i ∈ Finset.Ico lo hi,
        |(if P (e (i + 1)) then (1 : ℝ) else 0) -
          (if P (e i) then 1 else 0)| ≤ 125 := by
    refine (LowerShortC165.indicator_variation_and_le (fun n => R (e n))
      (fun n => 2 * e n ≤ u - a - b) (Finset.Ico lo hi)).trans ?_
    exact (add_le_add hRvar hQvar).trans (by norm_num)
  have h := LowerShortC165.four_exponent_piecewise_variation f P
      (by norm_num : (0 : ℝ) ≤ 60000000) (by norm_num : (0 : ℝ) ≤ 10000)
      hM (fun c hc => by rw [hEq c, ite_eq_right hc]) hLip e he hlo (J := 125) (by
        convert hJ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h₁ : P (e (i + 1)) <;> by_cases h₀ : P (e i) <;> simp [h₁, h₀])
  simpa only [f, show (10000 : ℝ) * 125 = 1250000 by norm_num] using h

/-- P0069 page 53, the deleted product sum written on the integer grid.
The three prime indicators enforce the same filter as the deleted triples,
and the remaining inequalities are invariant under taking logarithms. -/
theorem upper_deleted_prime_model_eq_product {ω : ℝ → ℝ} {ε Y m : ℝ}
    (hY : 1 < Y) :
    (∑ p ∈ upperDeletedTriples ε Y ⌊Y⌋₊,
      ω (Real.log (m / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) / Real.log (p.2.2 : ℝ)) /
        Real.log (p.2.2 : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) =
      let B := Finset.Icc 1 ⌊Y⌋₊
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
        primeWeight i * primeWeight j * primeWeight k *
          (if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
              ¬upperPrimeCovered ε (e i) (e j) (e k) then
            ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
              Real.log (k : ℝ) / ((i : ℝ) * j * k)
          else 0) := by
  classical
  let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
  have hY0 := zero_lt_one.trans hY
  have hL := Real.log_pos hY
  have hexp₁ (k : ℕ) (hk : 0 < (k : ℝ)) :
      Y ^ upperC1 ε ≤ (k : ℝ) ↔ upperC1 ε ≤ e k := by
    change Y ^ upperC1 ε ≤ (k : ℝ) ↔ upperC1 ε ≤ Real.log (k : ℝ) / Real.log Y
    rw [le_div_iff₀ hL, ← Real.log_rpow hY0, Real.log_le_log_iff (Real.rpow_pos_of_pos hY0 _) hk]
  have hexp₄ (i : ℕ) (hi : 0 < (i : ℝ)) :
      (i : ℝ) < Y ^ upperC4 ε ↔ e i < upperC4 ε := by
    change (i : ℝ) < Y ^ upperC4 ε ↔ Real.log (i : ℝ) / Real.log Y < upperC4 ε
    rw [div_lt_iff₀ hL, ← Real.log_rpow hY0, Real.log_lt_log_iff hi (Real.rpow_pos_of_pos hY0 _)]
  have horder (i j : ℕ) (hi : 0 < (i : ℝ)) (hj : 0 < (j : ℝ)) :
      i < j ↔ e i < e j := by
    change i < j ↔ Real.log (i : ℝ) / Real.log Y < Real.log (j : ℝ) / Real.log Y
    rw [div_lt_div_iff_of_pos_right hL, Real.log_lt_log_iff hi hj, Nat.cast_lt]
  unfold upperDeletedTriples
  rw [Finset.sum_filter]
  simp only [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => ?_
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  simp only [hexp₁ k hk0, horder k j hk0 hj0, horder j i hj0 hi0, hexp₄ i hi0]
  set P := upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
    ¬upperPrimeCovered ε (e i) (e j) (e k)
  change (if Nat.Prime i ∧ Nat.Prime j ∧ Nat.Prime k ∧ P then
      ω (Real.log (m / ((i * j * k : ℕ) : ℝ)) / Real.log (k : ℝ)) /
        Real.log (k : ℝ) / ((i * j * k : ℕ) : ℝ) else 0) =
      primeWeight i * primeWeight j * primeWeight k *
        (if P then ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
          Real.log (k : ℝ) / ((i : ℝ) * j * k) else 0)
  by_cases hiP : i.Prime <;> by_cases hjP : j.Prime <;> by_cases hkP : k.Prime <;>
    by_cases hP : P <;> simp [primeWeight, hiP, hjP, hkP, hP, Nat.cast_mul]

/-- P0069 page 53, the logarithmic change of variables in the deleted
density. The logarithmic prime weights give the mesh widths and a single
factor of the inverse logarithm of the base. -/
theorem upper_deleted_log_weighted_kernel {ω : ℝ → ℝ}
    (hz : ZeroBelowOne ω) {ε Y m : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 1 < Y) (hm : 0 < m) {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    let L := Real.log Y
    let e := fun n : ℕ => Real.log (n : ℝ) / L
    (1 / Real.log (i : ℝ)) * (1 / Real.log (j : ℝ)) * (1 / Real.log (k : ℝ)) *
      (if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
          ¬upperPrimeCovered ε (e i) (e j) (e k) then
        ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
          Real.log (k : ℝ) / ((i : ℝ) * j * k)
      else 0) =
      (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
        upperDeletedProfileIntegrand ω ε (Real.log m / L) (e i) (e j) (e k)
      else 0) * (1 / ((i : ℝ) * L) * (1 / ((j : ℝ) * L)) * (1 / ((k : ℝ) * L))) / L := by
  dsimp only
  let L := Real.log Y
  let e := fun n : ℕ => Real.log (n : ℝ) / L
  let P := upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
    ¬upperPrimeCovered ε (e i) (e j) (e k)
  have hL := Real.log_pos hY
  change (1 / Real.log (i : ℝ)) * (1 / Real.log (j : ℝ)) * (1 / Real.log (k : ℝ)) *
      (if P then ω (Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
        Real.log (k : ℝ) / ((i : ℝ) * j * k) else 0) = _
  by_cases hP : P
  · have hstrict : e i < upperC4 ε ∧ e j < e i ∧ e k < e j :=
      ⟨hP.2.2.2.1, hP.2.2.1, hP.2.1⟩
    have hclosed : upperC1 ε ≤ e k ∧ e k ≤ e j ∧ e j ≤ e i ∧ e i ≤ upperC4 ε ∧
        ¬upperPrimeCovered ε (e i) (e j) (e k) :=
      ⟨hP.1, hstrict.2.2.le, hstrict.2.1.le, hstrict.1.le, hP.2.2.2.2⟩
    have hcle : 0 < upperC1 ε := by unfold upperC1; linarith
    have hek := hcle.trans_le hP.1
    have hej := hek.trans hstrict.2.2
    have hei := hej.trans hstrict.2.1
    have hlk := (div_pos_iff_of_pos_right hL).mp hek
    have hlj := (div_pos_iff_of_pos_right hL).mp hej
    have hli := (div_pos_iff_of_pos_right hL).mp hei
    have hi₀ : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog : Real.log (m / ((i : ℝ) * j * k)) =
        Real.log m - Real.log (i : ℝ) - Real.log (j : ℝ) - Real.log (k : ℝ) := by
      rw [Real.log_div hm.ne' (mul_pos (mul_pos hi₀ hj₀) hk₀).ne',
        Real.log_mul (mul_pos hi₀ hj₀).ne' hk₀.ne', Real.log_mul hi₀.ne' hj₀.ne']
      ring
    have harg : Real.log (m / ((i : ℝ) * j * k)) / Real.log (k : ℝ) =
        (Real.log m / L - e i - e j - e k) / e k := by
      rw [hlog]
      dsimp only [e]
      field_simp [L, hL.ne', hlk.ne']
    change _ = (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
        upperDeletedProfileIntegrand ω ε (Real.log m / L) (e i) (e j) (e k) else 0) * _ / L
    rw [ite_eq_left hP, ite_eq_left hstrict, harg]
    unfold upperDeletedProfileIntegrand
    simp only [upperC1, upperC4] at hclosed
    rw [ite_eq_left hclosed]
    by_cases h : (Real.log m / L - e i - e j - e k) / e k < 1
    · rw [ite_eq_left h, hz _ h]
      simp
    · rw [ite_eq_right h]
      dsimp only [e]
      field_simp [L, hL.ne', hlk.ne', hlj.ne', hli.ne', hi₀.ne', hj₀.ne', hk₀.ne']
      simp only [L, mul_comm]
  · rw [ite_eq_right hP, mul_zero]
    change 0 = (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
        upperDeletedProfileIntegrand ω ε (Real.log m / L) (e i) (e j) (e k) else 0) * _ / L
    by_cases hstrict : e i < upperC4 ε ∧ e j < e i ∧ e k < e j
    · have hclosed : ¬(upperC1 ε ≤ e k ∧ e k ≤ e j ∧ e j ≤ e i ∧ e i ≤ upperC4 ε ∧
          ¬upperPrimeCovered ε (e i) (e j) (e k)) := fun h =>
        hP ⟨h.1, hstrict.2.2, hstrict.2.1, hstrict.1, h.2.2.2.2⟩
      rw [ite_eq_left hstrict]
      unfold upperDeletedProfileIntegrand
      simp only [upperC1, upperC4] at hclosed
      rw [ite_eq_right hclosed, zero_mul, zero_div]
    · rw [ite_eq_right hstrict, zero_mul, zero_div]

/-- P0069 page 53 with display 5.17 on page 51. The deleted prefix is
approximated by the logarithmic grid sum before replacing that sum by the
integral over the deleted region. -/
theorem upper_deleted_prefix_mesh {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, C ≤ Y → ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      let L := Real.log Y
      let B := Finset.Icc 1 ⌊Y⌋₊
      let e := fun n : ℕ => Real.log (n : ℝ) / L
      let w := fun n : ℕ => 1 / ((n : ℝ) * L)
      |∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊, ((upperK ε Y m - upperKept ε Y m) -
        (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
          (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
            upperDeletedProfileIntegrand ω ε (e m) (e i) (e j) (e k)
          else 0) * (w i * w j * w k)) / L)| ≤ C * Y * L ^ (-A) := by
  obtain ⟨H, hH, hraw⟩ := upper_deleted_prefix_prime_model hω hz hε hε8 hA
  obtain ⟨K, hK, hmesh⟩ := upper_deleted_prime_product_replacement hω hz hε hε8 hA
  let C := max (max H K) (max 2 (H + 2 * K))
  refine ⟨C, (by norm_num : (0 : ℝ) ≤ 2).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun Y hCY t htY h₂t => ?_⟩
  dsimp only
  let L := Real.log Y
  let N := ⌊Y⌋₊
  let T := ⌊t⌋₊
  let R := Finset.Ioc N T
  let B := Finset.Icc 1 N
  let e := fun n : ℕ => Real.log (n : ℝ) / L
  let w := fun n : ℕ => 1 / ((n : ℝ) * L)
  let f := fun m => upperK ε Y m - upperKept ε Y m
  let g := fun m : ℕ =>
    ∑ p ∈ upperDeletedTriples ε Y ⌊Y⌋₊,
      ω (Real.log ((m : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) / Real.log (p.2.2 : ℝ)) /
        Real.log (p.2.2 : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)
  let G := fun m : ℕ =>
    (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
      (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
        upperDeletedProfileIntegrand ω ε (e m) (e i) (e j) (e k)
      else 0) * (w i * w j * w k)) / L
  have hY₂ : 2 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hCY
  have hY : 1 < Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hlog : 0 ≤ L := Real.log_nonneg hY.le
  have hHK : H + 2 * K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hHC : H ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hKC : K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hfirst : |∑ m ∈ R, (f m - g m)| ≤ H * Y * L ^ (-A) :=
    hraw Y (hHC.trans hCY) t htY h₂t
  have hpoint : ∀ m ∈ R, |g m - G m| ≤ K * L ^ (-A) := by
    intro m hm
    have hmm := Finset.mem_Ioc.mp hm
    have hY_m : Y ≤ (m : ℝ) := by
      have h₁ := Nat.lt_floor_add_one Y
      have h₂ : ((N : ℝ) + 1) ≤ m := by exact_mod_cast hmm.1
      linarith
    have hm₀ : 0 < (m : ℝ) := by linarith
    have hm₂ : (m : ℝ) ≤ 2 * Y := ((Nat.cast_le.mpr hmm.2).trans
      (Nat.floor_le (hY0.trans htY))).trans h₂t
    have h := hmesh Y (hKC.trans hCY) m hY_m hm₂
    change |g m - G m| ≤ _
    have hg := upper_deleted_prime_model_eq_product (ω := ω) (ε := ε)
      (m := (m : ℝ)) hY
    change g m = _ at hg
    rw [hg]
    have hG :
        G m = ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
          (1 / Real.log (i : ℝ)) * (1 / Real.log (j : ℝ)) * (1 / Real.log (k : ℝ)) *
            (if upperC1 ε ≤ e k ∧ e k < e j ∧ e j < e i ∧ e i < upperC4 ε ∧
                ¬upperPrimeCovered ε (e i) (e j) (e k) then
              ω (Real.log ((m : ℝ) / ((i : ℝ) * j * k)) / Real.log (k : ℝ)) /
                Real.log (k : ℝ) / ((i : ℝ) * j * k) else 0) := by
      simp only [G, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun k hk => ?_
      exact (upper_deleted_log_weighted_kernel hz hε8 hY hm₀
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1).symm
    rw [hG]
    exact h
  have hcard : (R.card : ℝ) ≤ 2 * Y := by
    have hR : R.card ≤ T := by
      dsimp only [R]
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    exact ((Nat.cast_le.mpr hR).trans (Nat.floor_le (hY0.trans htY))).trans h₂t
  have hsecond : |∑ m ∈ R, (g m - G m)| ≤ (2 * K) * Y * L ^ (-A) := by
    calc
      _ ≤ ∑ m ∈ R, |g m - G m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ R, K * L ^ (-A) := Finset.sum_le_sum hpoint
      _ = (R.card : ℝ) * (K * L ^ (-A)) := by simp [nsmul_eq_mul]
      _ ≤ (2 * Y) * (K * L ^ (-A)) := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hK (Real.rpow_nonneg hlog _))
      _ = _ := by ring
  change |∑ m ∈ R, (f m - G m)| ≤ _
  have heq (m : ℕ) : f m - G m = (f m - g m) + (g m - G m) := by ring
  simp only [heq, Finset.sum_add_distrib]
  calc
    _ ≤ |∑ m ∈ R, (f m - g m)| + |∑ m ∈ R, (g m - G m)| := abs_add_le _ _
    _ ≤ H * Y * L ^ (-A) + (2 * K) * Y * L ^ (-A) := add_le_add hfirst hsecond
    _ = (H + 2 * K) * Y * L ^ (-A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHK hY0)
      (Real.rpow_nonneg hlog _)

/-- P0069 page 53, quadrature in the third exponent of the deleted density.
The logarithmic grid error is bounded by its maximal width times the
uniform bound and the variation of the strict integrand. -/
theorem upper_deleted_profile_level_quadrature {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε u Y : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hu₀ : 0 ≤ u) (hu₂ : u ≤ 2) (hY : 1 < Y) (a b : ℝ)
    (J N : ℕ) (hJ : 1 ≤ J) :
    let e := fun i : ℕ => Real.log ((J : ℝ) + (i : ℝ) + 1) / Real.log Y
    let f := fun c : ℝ =>
      if a < upperC4 ε ∧ b < a ∧ c < b then upperDeletedProfileIntegrand ω ε u a b c else 0
    |(∑ i ∈ Finset.range N, f (e i) / (((J : ℝ) + (i : ℝ) + 1) * Real.log Y)) -
        ∫ c in (e 0)..(e N), f c| ≤
      (1260000 + 60000000 * (e N - e 0)) / ((J : ℝ) * Real.log Y) := by
  dsimp only
  let e := fun i : ℕ => Real.log ((J : ℝ) + (i : ℝ) + 1) / Real.log Y
  let f := fun c : ℝ =>
    if a < upperC4 ε ∧ b < a ∧ c < b then upperDeletedProfileIntegrand ω ε u a b c else 0
  have hL := Real.log_pos hY
  have hJ₀ : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have he : Monotone e := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ hL.le
    apply Real.log_le_log (by positivity)
    gcongr
  have hMeas0 : Measurable (fun c : ℝ => upperDeletedProfileIntegrand ω ε u a b c) :=
    (deleted_profile_measurable_task794 hω hz ε u).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hMeas : Measurable f := by
    by_cases h : a < upperC4 ε ∧ b < a
    · have heq : f = (Set.Iio b).indicator (fun c => upperDeletedProfileIntegrand ω ε u a b c) := by
        funext c
        by_cases hc : c < b <;> simp [f, h.1, h.2, hc, Set.indicator]
      rw [heq]
      exact hMeas0.indicator measurableSet_Iio
    · have heq : f = fun _ => 0 := by
        funext c
        exact ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)
      rw [heq]
      exact measurable_const
  have hf (c : ℝ) : |f c| ≤ 10000 := by
    dsimp only [f]
    split_ifs
    · simpa only [Real.norm_eq_abs] using deleted_profile_bound_task794 hω hz hε hε8 u a b c
    · norm_num
  have hInt : IntervalIntegrable f volume (e 0) (e N) :=
    LowerShortC165.four_exponent_bounded_integrable f hMeas
      (fun x => (hf x).trans (by norm_num)) _ _
  let V := 60000000 * (e N - e 0) + 1250000
  have hV0 : 0 ≤ V :=
    add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (he (Nat.zero_le _)))) (by norm_num)
  have hV : eVariationOn f (Set.Icc (e 0) (e N)) ≤ ENNReal.ofReal V := by
    apply LowerShortC165.four_exponent_evariation_of_partition_bound
    intro z hzMono hzbox n
    have h := upper_deleted_profile_level_variation hω hz hε hε8 hu₀ hu₂ a b z hzMono
      (Nat.zero_le n)
    rw [Nat.Ico_zero_eq_range] at h
    exact h.trans (by dsimp only [V]; linarith [(hzbox 0).1, (hzbox n).2])
  have hBV : BoundedVariationOn f (Set.Icc (e 0) (e N)) :=
    (hV.trans_lt ENNReal.ofReal_lt_top).ne
  have hV' : (eVariationOn f (Set.Icc (e 0) (e N))).toReal ≤ V := by
    simpa only [ENNReal.toReal_ofReal hV0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
  have hB : 10000 + (eVariationOn f (Set.Icc (e 0) (e N))).toReal ≤
      1260000 + 60000000 * (e N - e 0) := by
    dsimp only [V] at hV'
    linarith
  have h := LowerShortC165.four_exponent_log_bv_quadrature f (M := 10000) hY (by norm_num)
    J N hJ (fun i _ => hf (e i))
    (by simpa only [e, Nat.cast_zero, add_zero] using hInt)
    (by simpa only [e, Nat.cast_zero, add_zero] using hBV)
  have hs := div_le_div_of_nonneg_right hB (mul_nonneg hJ₀.le hL.le)
  simp only [e, Nat.cast_zero, add_zero] at hs ⊢
  exact h.trans hs

/-- P0069 page 53, variation in either outer exponent when the roughness
exponent is fixed. The two outer variables share the same smooth bound
and the active region has at most 125 jumps. -/
theorem upper_deleted_profile_fixed_variation {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (u fixed c : ℝ) (varyFirst : Bool) (e : ℕ → ℝ) (he : Monotone e)
    {lo hi : ℕ} (hlo : lo ≤ hi) :
    let a := fun v : ℝ => if varyFirst then v else fixed
    let b := fun v : ℝ => if varyFirst then fixed else v
    let f := fun v : ℝ =>
      if a v < upperC4 ε ∧ b v < a v ∧ c < b v then
        upperDeletedProfileIntegrand ω ε u (a v) (b v) c else 0
    ∑ i ∈ Finset.Ico lo hi, |f (e (i + 1)) - f (e i)| ≤
      2000000 * (e hi - e lo) + 1250000 := by
  classical
  dsimp only
  let a := fun v : ℝ => if varyFirst then v else fixed
  let b := fun v : ℝ => if varyFirst then fixed else v
  let f := fun v : ℝ =>
    if a v < upperC4 ε ∧ b v < a v ∧ c < b v then
      upperDeletedProfileIntegrand ω ε u (a v) (b v) c else 0
  let R := fun v : ℝ => upperC1 ε ≤ c ∧ c < b v ∧ b v < a v ∧ a v < upperC4 ε ∧
    ¬upperPrimeCovered ε (a v) (b v) c
  let P := fun v : ℝ => R v ∧ 2 * c ≤ u - fixed - v
  have hc₁ : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  have hsum (v : ℝ) : a v + b v = fixed + v := by
    cases varyFirst <;> simp [a, b, add_comm]
  have hprod (v : ℝ) : a v * b v = v * fixed := by
    cases varyFirst <;> simp [a, b, mul_comm]
  have hArg (v : ℝ) : (u - a v - b v - c) / c = (u - fixed - c - v) / c := by
    rw [show u - a v - b v - c = u - fixed - c - v by linarith [hsum v]]
  have hEq (v : ℝ) : f v =
      if P v then ω ((u - fixed - c - v) / c) / (v * fixed * c ^ 2) else 0 := by
    by_cases hR : R v
    · have hc0 : 0 < c := by linarith [hc₁, hR.1]
      have hstrict : a v < upperC4 ε ∧ b v < a v ∧ c < b v :=
        ⟨hR.2.2.2.1, hR.2.2.1, hR.2.1⟩
      have hclosed : upperC1 ε ≤ c ∧ c ≤ b v ∧ b v ≤ a v ∧ a v ≤ upperC4 ε ∧
          ¬upperPrimeCovered ε (a v) (b v) c :=
        ⟨hR.1, hstrict.2.2.le, hstrict.2.1.le, hstrict.1.le, hR.2.2.2.2⟩
      have hcut : (u - fixed - c - v) / c < 1 ↔ ¬ 2 * c ≤ u - fixed - v := by
        rw [div_lt_iff₀ hc0, one_mul, not_le]
        constructor <;> intro ht <;> linarith
      rw [show f v = upperDeletedProfileIntegrand ω ε u (a v) (b v) c from ite_eq_left hstrict]
      unfold upperDeletedProfileIntegrand
      simp only [upperC1, upperC4] at hclosed
      rw [ite_eq_left hclosed, hArg v, hprod v]
      by_cases h : 2 * c ≤ u - fixed - v
      · rw [ite_eq_right (fun ht => (hcut.mp ht) h), ite_eq_left (show P v from ⟨hR, h⟩)]
      · rw [ite_eq_left (hcut.mpr h), ite_eq_right (fun hv : P v => h hv.2)]
    · have hp : ¬ P v := fun h => hR h.1
      rw [ite_eq_right hp]
      by_cases hs : a v < upperC4 ε ∧ b v < a v ∧ c < b v
      · rw [show f v = upperDeletedProfileIntegrand ω ε u (a v) (b v) c from ite_eq_left hs]
        unfold upperDeletedProfileIntegrand
        rw [ite_eq_right]
        intro hclosed
        exact hR ⟨hclosed.1, hs.2.2, hs.2.1, hs.1, hclosed.2.2.2.2⟩
      · exact ite_eq_right hs
  have hM (v : ℝ) : |f v| ≤ 10000 := by
    dsimp only [f]
    split_ifs
    · simpa only [Real.norm_eq_abs] using
        deleted_profile_bound_task794 hω hz hε hε8 u (a v) (b v) c
    · norm_num
  have hlow (v : ℝ) (h : R v) : (1 / 10 : ℝ) ≤ v ∧ (1 / 10 : ℝ) ≤ fixed := by
    have hb := hc₁.trans (h.1.trans h.2.1.le)
    have ha := hb.trans h.2.2.1.le
    cases varyFirst <;> simp [a, b] at ha hb
    · simpa only [one_div] using And.intro hb ha
    · simpa only [one_div] using And.intro ha hb
  have hLip : ∀ v w, P v → P w → |f w - f v| ≤ 2000000 * |w - v| := by
    intro v w hv hw
    have hcl := hc₁.trans hv.1.1
    have hc0 : 0 < c := by linarith
    have hvarg : 1 ≤ (u - fixed - c - v) / c :=
      (le_div_iff₀ hc0).mpr (by linarith [hv.2])
    have hwarg : 1 ≤ (u - fixed - c - w) / c :=
      (le_div_iff₀ hc0).mpr (by linarith [hw.2])
    rw [hEq w, hEq v, ite_eq_left hw, ite_eq_left hv]
    simpa only [mul_one] using LowerShortC165.four_exponent_density_coordinate_outer
      hω hz (hlow w hw.1).1 (hlow v hv.1).1 (hlow w hw.1).2
      (by norm_num : (1 / 10 : ℝ) ≤ 1) hcl hwarg hvarg
  have hRvar := upper_deleted_region_jumps_affine ε he
    (fun n => a (e n)) (fun n => b (e n)) (fun _ => c)
    (if varyFirst then 0 else fixed) (if varyFirst then 1 else 0)
    (if varyFirst then fixed else 0) (if varyFirst then 0 else 1) c 0
    (fun n => by cases varyFirst <;> simp [a]) (fun n => by cases varyFirst <;> simp [b])
    (by simp) lo hi
  have hQvar := LowerShortC165.four_atom_jump he (fun _ => 2 * c)
    (fun n => u - fixed - e n) (-1) (u - fixed - 2 * c) (fun n => by ring) lo hi
  have hJ :
      ∑ i ∈ Finset.Ico lo hi, |(if P (e (i + 1)) then (1 : ℝ) else 0) -
        (if P (e i) then 1 else 0)| ≤ 125 := by
    refine (LowerShortC165.indicator_variation_and_le (fun n => R (e n))
      (fun n => 2 * c ≤ u - fixed - e n) (Finset.Ico lo hi)).trans ?_
    exact (add_le_add hRvar hQvar).trans (by norm_num)
  have h := LowerShortC165.four_exponent_piecewise_variation f P
    (by norm_num : (0 : ℝ) ≤ 2000000) (by norm_num : (0 : ℝ) ≤ 10000) hM
    (fun v hv => by rw [hEq v, ite_eq_right hv]) hLip e he hlo (J := 125) (by
      convert hJ using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h₁ : P (e (i + 1)) <;> by_cases h₀ : P (e i) <;> simp [h₁, h₀])
  simpa only [f, a, b, show (10000 : ℝ) * 125 = 1250000 by norm_num] using h


/-- P0069 page 53, full-grid quadrature for a supported section of the
deleted integrand. The cutoff saves a fixed power of the base. -/
theorem upper_deleted_function_full_grid :
    ∃ X : ℝ, ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ (10 : ℝ) ^ 5) →
      (∀ l r, IntervalIntegrable f volume l r) →
      eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal 120100000 →
      (∀ t, t ≤ upperGridReal 0 ∨ upperGridReal 64 ≤ t → f t = 0) →
      ∀ Y : ℝ, X ≤ Y →
      |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f (Real.log (n : ℝ) / Real.log Y) /
          ((n : ℝ) * Real.log Y)) -
        ∫ t in upperGridReal 0..upperGridReal 64, f t| ≤ 200000000 * Y ^ (-(1 / 40) : ℝ) := by
  obtain ⟨X, hX⟩ := upper_deleted_log_cutoff 2
  refine ⟨max (max X (Real.exp 20)) 4, fun f hf hi hv hz Y hY => ?_⟩
  let L := Real.log Y
  let J := ⌊Y ^ (1 / 20 : ℝ)⌋₊
  let N := ⌊Y / 2⌋₊
  let M := ⌊Y⌋₊
  have hY4 : 4 ≤ Y := (le_max_right _ _).trans hY
  have hY₀ : 0 < Y := by linarith
  have hY₁ : 1 < Y := by linarith
  have hL20 : 20 ≤ L := (Real.le_log_iff_exp_le hY₀).mpr
    (((le_max_right _ _).trans (le_max_left _ _)).trans hY)
  have hL : 0 < L := Real.log_pos hY₁
  obtain ⟨_, _, hJ, _, hLJ, _, _⟩ := hX Y
    (((le_max_left _ _).trans (le_max_left _ _)).trans hY)
  have hJ₀ : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hhalf : Y ^ (1 / 2 : ℝ) ≤ Y / 2 := by
    have hYsq : Y ≤ (Y / 2) ^ (2 : ℕ) := by
      nlinarith [mul_nonneg hY₀.le (show 0 ≤ Y - 4 by linarith)]
    calc _ ≤ ((Y / 2) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hY₀.le hYsq (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hJN : J ≤ N := Nat.floor_mono
    ((Real.rpow_le_rpow_of_exponent_le hY₁.le (by norm_num : (1 / 20 : ℝ) ≤ 1 / 2)).trans hhalf)
  have hN : (N : ℝ) + 1 ≤ Y := by linarith [Nat.floor_le (by positivity : 0 ≤ Y / 2)]
  have hlo : Real.log ((J : ℝ) + 1) / Real.log Y ≤ lowerFourGridReal 0 := by
    have hpow : 1 ≤ Y ^ (1 / 20 : ℝ) := Real.one_le_rpow hY₁.le (by norm_num)
    have hJup : (J : ℝ) + 1 ≤ 2 * Y ^ (1 / 20 : ℝ) := by
      linarith [Nat.floor_le (Real.rpow_nonneg hY₀.le (1 / 20 : ℝ))]
    have hlog₂ : Real.log 2 ≤ 1 := by
      have q := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hJlog := Real.log_le_log (by positivity : 0 < (J : ℝ) + 1) hJup
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hY₀ _).ne',
      Real.log_rpow hY₀] at hJlog
    refine ((div_le_iff₀ hL).mpr (show Real.log ((J : ℝ) + 1) ≤ (1 / 10 : ℝ) * L by
      linarith)).trans ?_
    norm_num [lowerFourGridReal, lowerFourGridPoint]
  have h_end : (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) + 1) / L := by
    have hn := Nat.lt_floor_add_one (Y / 2)
    apply (le_div_iff₀ hL).mpr
    rw [← Real.log_rpow hY₀]
    exact Real.log_le_log (Real.rpow_pos_of_pos hY₀ _) (hhalf.trans hn.le)
  have hhi : lowerFourGridReal 128 ≤ Real.log ((N : ℝ) + 1) / Real.log Y := by
    exact (by norm_num [lowerFourGridReal, lowerFourGridPoint] : lowerFourGridReal 128 ≤ 1 / 2).trans h_end
  have hlow : lowerFourGridReal 0 = upperGridReal 0 := by
    norm_num [lowerFourGridReal, lowerFourGridPoint, upperGridReal, upperGridPoint]
  have hhigh : upperGridReal 64 ≤ lowerFourGridReal 128 := by
    norm_num [lowerFourGridReal, lowerFourGridPoint, upperGridReal, upperGridPoint]
  have hzero t : t ≤ lowerFourGridReal 0 ∨ lowerFourGridReal 128 ≤ t → f t = 0 := by
    rintro (ht | ht)
    · exact hz t (Or.inl (by rwa [← hlow]))
    · exact hz t (Or.inr (hhigh.trans ht))
  have h := LowerShortC165.four_exponent_function_full_grid f hf hi hv hzero hY₁ J N hJ hJN hN hlo hhi
  have htail : (∫ t in upperGridReal 64..lowerFourGridReal 128, f t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply Filter.Eventually.of_forall
    intro t ht
    rw [Set.uIoc_of_le hhigh] at ht
    exact hz t (Or.inr ht.1.le)
  have hint := intervalIntegral.integral_add_adjacent_intervals
    (hi (upperGridReal 0) (upperGridReal 64)) (hi (upperGridReal 64) (lowerFourGridReal 128))
  rw [htail, add_zero] at hint
  rw [hlow, ← hint] at h
  have hNM : N ≤ M := Nat.floor_mono (by linarith)
  have hs :
      (∑ n ∈ Finset.Icc 1 N, f (Real.log (n : ℝ) / L) / ((n : ℝ) * L)) =
        ∑ n ∈ Finset.Icc 1 M, f (Real.log (n : ℝ) / L) / ((n : ℝ) * L) := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right hNM)
    intro n hn hnot
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN : N < n := by
      by_contra! hle
      exact hnot (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
    have hnR : (N : ℝ) + 1 ≤ n := by exact_mod_cast hnN
    have hnL : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) / L :=
      h_end.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hnR) hL.le)
    rw [hz _ (Or.inr ((by norm_num [upperGridReal, upperGridPoint] :
      upperGridReal 64 ≤ 1 / 2).trans hnL)), zero_div]
  rw [hs] at h
  have hpowJ : Y ^ (1 / 40 : ℝ) ≤ (J : ℝ) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hY₀ _) hJ₀).mp
    rw [Real.log_rpow hY₀]
    linarith
  refine h.trans ?_
  calc
    200000000 / ((J : ℝ) * L) ≤ 200000000 / Y ^ (1 / 40 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hY₀ _)
        (hpowJ.trans (le_mul_of_one_le_right hJ₀.le (by linarith)))
    _ = _ := by rw [Real.rpow_neg hY₀.le, div_eq_mul_inv]


/-- P0069 page 53, section quadrature for the three exponents of the
deleted region. The bounds are uniform in the other two exponents. -/
theorem upper_deleted_profile_sections_full_grid {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ X : ℝ, ∀ Y : ℝ, X ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ 2 → ∀ a b c : ℝ,
      let F := fun i j k : ℝ =>
        if i < upperC4 ε ∧ j < i ∧ k < j then upperDeletedProfileIntegrand ω ε u i j k else 0
      let S := fun f : ℝ → ℝ => ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        f (Real.log (n : ℝ) / Real.log Y) / ((n : ℝ) * Real.log Y)
      let I := fun f : ℝ → ℝ => ∫ t in upperGridReal 0..upperGridReal 64, f t
      let E := 200000000 * Y ^ (-(1 / 40) : ℝ)
      |S (fun v => F v b c) - I (fun v => F v b c)| ≤ E ∧
      |S (fun v => F a v c) - I (fun v => F a v c)| ≤ E ∧
      |S (fun v => F a b v) - I (fun v => F a b v)| ≤ E := by
  obtain ⟨X, hX⟩ := upper_deleted_function_full_grid
  refine ⟨X, fun Y hYX u hu₀ hu₂ a b c => ?_⟩
  dsimp only
  let F := fun i j k : ℝ =>
    if i < upperC4 ε ∧ j < i ∧ k < j then upperDeletedProfileIntegrand ω ε u i j k else 0
  have hF (i j k : ℝ) : |F i j k| ≤ (10 : ℝ) ^ 5 := by
    dsimp only [F]
    split_ifs
    · exact (by simpa only [Real.norm_eq_abs] using
        deleted_profile_bound_task794 hω hz hε hε8 u i j k : |_| ≤ (10000 : ℝ)).trans (by norm_num)
    · norm_num
  have hM : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := by
    dsimp only [F]
    apply Measurable.ite _ (deleted_profile_measurable_task794 hω hz ε u) measurable_const
    exact (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)))
  have hlow : upperGridReal 0 < upperC1 ε := by
    have h := (upper_grid_parameters hε.le hε8).1
    exact h
  have hhigh : upperC4 ε < upperGridReal 64 := by
    have h := (upper_grid_parameters hε.le hε8).2.1
    exact h
  have hout (i j k : ℝ) (h : F i j k ≠ 0) :
      i ∈ Set.Ioo (upperGridReal 0) (upperGridReal 64) ∧
      j ∈ Set.Ioo (upperGridReal 0) (upperGridReal 64) ∧
      k ∈ Set.Ioo (upperGridReal 0) (upperGridReal 64) := by
    have hs : i < upperC4 ε ∧ j < i ∧ k < j := by
      by_contra hn
      exact h (ite_eq_right hn)
    have hk : upperC1 ε ≤ k := by
      by_contra! hn
      apply h
      rw [show F i j k = upperDeletedProfileIntegrand ω ε u i j k from ite_eq_left hs]
      unfold upperDeletedProfileIntegrand
      rw [ite_eq_right]
      intro hdom
      exact (not_le_of_gt hn) hdom.1
    have hk₀ := hlow.trans_le hk
    have hi₁ := hs.1.trans hhigh
    exact ⟨⟨(hk₀.trans hs.2.2).trans hs.2.1, hi₁⟩,
      ⟨hk₀.trans hs.2.2, hs.2.1.trans hi₁⟩, ⟨hk₀, hs.2.2.trans (hs.2.1.trans hi₁)⟩⟩
  have hOutside (v : ℝ) (hv : v ≤ upperGridReal 0 ∨ upperGridReal 64 ≤ v) :
      v ∉ Set.Ioo (upperGridReal 0) (upperGridReal 64) := by
    intro hin
    rcases hv with h | h
    · exact (not_lt_of_ge h) hin.1
    · exact (not_lt_of_ge h) hin.2
  have aux (f : ℝ → ℝ) (hBound : ∀ t, |f t| ≤ (10 : ℝ) ^ 5)
      (hMeas : Measurable f)
      (hZero : ∀ t, t ≤ upperGridReal 0 ∨ upperGridReal 64 ≤ t → f t = 0)
      (hVar : ∀ e : ℕ → ℝ, Monotone e → (∀ i, e i ∈ Set.Icc 0 1) → ∀ n : ℕ,
        (∑ i ∈ Finset.range n, |f (e (i + 1)) - f (e i)|) ≤ 120100000) :=
    hX f hBound (LowerShortC165.four_exponent_bounded_integrable f hMeas hBound)
      (LowerShortC165.four_exponent_evariation_of_partition_bound f 0 1 _ hVar) hZero Y hYX
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · refine aux (fun v => F v b c) (fun v => hF v b c)
      (hM.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
      (fun v hv => by by_contra hn; exact hOutside v hv (hout v b c hn).1) ?_
    intro e he hbox n
    have h := upper_deleted_profile_fixed_variation hω hz hε hε8 u b c true e he (Nat.zero_le n)
    simp only [Nat.Ico_zero_eq_range, ite_true] at h
    refine h.trans ?_
    linarith [(hbox n).2, (hbox 0).1]
  · refine aux (fun v => F a v c) (fun v => hF a v c)
      (hM.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      (fun v hv => by by_contra hn; exact hOutside v hv (hout a v c hn).2.1) ?_
    intro e he hbox n
    have h := upper_deleted_profile_fixed_variation hω hz hε hε8 u a c false e he (Nat.zero_le n)
    simp only [Nat.Ico_zero_eq_range, Bool.false_eq_true, ite_false] at h
    refine h.trans ?_
    linarith [(hbox n).2, (hbox 0).1]
  · refine aux (fun v => F a b v) (fun v => hF a b v)
      (hM.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun v hv => by by_contra hn; exact hOutside v hv (hout a b v hn).2.2) ?_
    intro e he hbox n
    have h := upper_deleted_profile_level_variation hω hz hε hε8 hu₀ hu₂ a b e he (Nat.zero_le n)
    rw [Nat.Ico_zero_eq_range] at h
    refine h.trans ?_
    linarith [(hbox n).2, (hbox 0).1]


set_option maxHeartbeats 1000000 in
/-- P0069 page 53, accumulating the section quadrature errors.
One interval integration has mass at most one and one grid summation has
mass at most two. The three consecutive errors add to at most seven times
the uniform section error. -/
theorem upper_deleted_grid_product_bound
    (B : Finset ℕ) (e w : ℕ → ℝ) (hew : ∀ n, 0 ≤ w n)
    (hW : ∑ n ∈ B, w n ≤ 2) (lo hi : ℝ) (hlen : |hi - lo| ≤ 1)
    (F : ℝ → ℝ → ℝ → ℝ) (hM : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    {M E : ℝ} (hM₀ : 0 ≤ M) (hF : ∀ a b c, |F a b c| ≤ M) (hE : 0 ≤ E)
    (hSect : let S := fun f : ℝ → ℝ => ∑ n ∈ B, w n * f (e n)
      let I := fun f : ℝ → ℝ => ∫ t in lo..hi, f t
      ∀ a b c,
        |S (fun v => F v b c) - I (fun v => F v b c)| ≤ E ∧
        |S (fun v => F a v c) - I (fun v => F a v c)| ≤ E ∧
        |S (fun v => F a b v) - I (fun v => F a b v)| ≤ E) :
    let S := fun f : ℝ → ℝ => ∑ n ∈ B, w n * f (e n)
    let I := fun f : ℝ → ℝ => ∫ t in lo..hi, f t
    |S (fun a => S (fun b => S (F a b))) - I (fun a => I (fun b => I (F a b)))| ≤ 7 * E := by
  let S := fun f : ℝ → ℝ => ∑ n ∈ B, w n * f (e n)
  let I := fun f : ℝ → ℝ => ∫ t in lo..hi, f t
  have hSbound (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) :
      |S f| ≤ 2 * C := by
    calc
      _ ≤ ∑ n ∈ B, |w n * f (e n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ B, w n * C := Finset.sum_le_sum fun n _ => by
        rw [abs_mul, abs_of_nonneg (hew n)]
        exact mul_le_mul_of_nonneg_left (hf _) (hew n)
      _ = (∑ n ∈ B, w n) * C := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hW hC
  have hSdiff (f g : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ a, |f a - g a| ≤ C) :
      |S f - S g| ≤ 2 * C := by
    change |(∑ n ∈ B, w n * f (e n)) - ∑ n ∈ B, w n * g (e n)| ≤ _
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    exact hSbound (fun a => f a - g a) hC hfg
  have hInt (f : ℝ → ℝ) (hm : Measurable f) {C : ℝ} (hb : ∀ a, |f a| ≤ C) :
      IntervalIntegrable f volume lo hi := by
    constructor
    all_goals
      refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
      simpa only [Real.norm_eq_abs] using hb a
  have hIdiff (f g : ℝ → ℝ) (hf : IntervalIntegrable f volume lo hi)
      (hg : IntervalIntegrable g volume lo hi) {C : ℝ} (hC : 0 ≤ C)
      (hfg : ∀ a, |f a - g a| ≤ C) : |I f - I g| ≤ C := by
    change |(∫ a in lo..hi, f a) - ∫ a in lo..hi, g a| ≤ C
    rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t _ =>
      by simpa only [Real.norm_eq_abs] using hfg t).trans
      (by simpa using mul_le_mul_of_nonneg_left hlen hC)
  have hSInt (g : ℝ → ℝ → ℝ) (hg : ∀ n ∈ B, IntervalIntegrable (g (e n)) volume lo hi) :
      IntervalIntegrable (fun t => S (fun v => g v t)) volume lo hi := by
    have heq : (fun t => S (fun v => g v t)) = ∑ n ∈ B, fun t => w n * g (e n) t := by
      funext t
      simp only [S, Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum B (fun n hn => (hg n hn).const_mul (w n))
  have hIS (g : ℝ → ℝ → ℝ) (hg : ∀ n ∈ B, IntervalIntegrable (g (e n)) volume lo hi) :
      I (fun t => S (fun v => g v t)) = S (fun v => I (g v)) := by
    dsimp only [I, S]
    rw [intervalIntegral.integral_finsetSum (fun n hn => (hg n hn).const_mul (w n))]
    exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  have hSS (g : ℝ → ℝ → ℝ) :
      S (fun t => S (fun v => g t v)) = S (fun v => S (fun t => g t v)) := by
    dsimp only [S]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hF₁ (b c : ℝ) : IntervalIntegrable (fun a => F a b c) volume lo hi :=
    hInt _ (hM.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))) (fun a => hF a b c)
  have hF₂ (a c : ℝ) : IntervalIntegrable (fun b => F a b c) volume lo hi :=
    hInt _ (hM.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))) (fun b => hF a b c)
  have hF₃ (a b : ℝ) : IntervalIntegrable (F a b) volume lo hi :=
    hInt _ (hM.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (hF a b)
  let G₀ := S (fun a => S (fun b => S (F a b)))
  let G₁ := I (fun a => S (fun b => S (F a b)))
  let G₂ := I (fun a => I (fun b => S (F a b)))
  let G₃ := I (fun a => I (fun b => I (F a b)))
  have hG₀ : G₀ = S (fun b => S (fun c => S (fun a => F a b c))) := by
    change S (fun a => S (fun b => S (F a b))) = _
    rw [hSS (fun a b => S (F a b))]
    have he : (fun b => S (fun a => S (F a b))) =
        fun b => S (fun c => S (fun a => F a b c)) := by
      funext b
      exact hSS (fun a c => F a b c)
    rw [he]
  have hG₁ : G₁ = S (fun b => S (fun c => I (fun a => F a b c))) := by
    change I (fun a => S (fun b => S (F a b))) = _
    rw [hIS (fun b a => S (F a b)) (fun n _ => hSInt (fun c a => F a (e n) c)
      (fun k _ => hF₁ _ _))]
    have he : (fun b => I (fun a => S (F a b))) =
        fun b => S (fun c => I (fun a => F a b c)) := by
      funext b
      exact hIS (fun c a => F a b c) (fun _ _ => hF₁ _ _)
    rw [he]
  have h01 : |G₀ - G₁| ≤ 4 * E := by
    rw [hG₀, hG₁]
    have h := hSdiff (fun b => S (fun c => S (fun a => F a b c)))
      (fun b => S (fun c => I (fun a => F a b c))) (show 0 ≤ 2 * E by positivity)
      (fun b => hSdiff _ _ hE (fun c => (hSect 0 b c).1))
    simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hMS : Measurable (fun p : ℝ × ℝ => S (F p.1 p.2)) := by
    dsimp only [S]
    exact Finset.measurable_sum _ fun n _ => measurable_const.mul
      (hM.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hBS (a b : ℝ) : |S (F a b)| ≤ 2 * M :=
    hSbound _ hM₀ (hF a b)
  have hML := Decomp514a.four_density_level (fun a b => S (F a b)) hMS hBS lo hi
  have h12 : |G₁ - G₂| ≤ 2 * E := by
    refine hIdiff (fun a => S (fun b => S (F a b))) (fun a => I (fun b => S (F a b)))
      (hSInt (fun b a => S (F a b)) (fun n _ => hSInt (fun c a => F a (e n) c)
        (fun _ _ => hF₁ _ _)))
      (hInt _ hML.1 hML.2) (by positivity) ?_
    intro a
    rw [hSS (fun b c => F a b c), hIS (fun c b => F a b c) (fun _ _ => hF₂ _ _)]
    exact hSdiff _ _ hE (fun c => (hSect a 0 c).2.1)
  have hMI := Decomp514a.four_density_level (fun (p : ℝ × ℝ) c => F p.1 p.2 c)
    (hM.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    (fun p c => hF p.1 p.2 c) lo hi
  have hMII := Decomp514a.four_density_level (fun a b => I (F a b)) hMI.1
    (fun a b => hMI.2 (a,b)) lo hi
  have h23 : |G₂ - G₃| ≤ E := by
    refine hIdiff (fun a => I (fun b => S (F a b))) (fun a => I (fun b => I (F a b)))
      (hInt _ hML.1 hML.2) (hInt _ hMII.1 hMII.2) hE ?_
    intro a
    exact hIdiff _ _
      (hInt _ (hMS.comp measurable_prodMk_left) (hBS a))
      (hInt _ (hMI.1.comp measurable_prodMk_left) (fun b => hMI.2 (a,b)))
      hE (fun b => (hSect a b 0).2.2)
  change |G₀ - G₃| ≤ 7 * E
  calc
    _ ≤ |G₀ - G₂| + |G₂ - G₃| := abs_sub_le G₀ G₂ G₃
    _ ≤ (|G₀ - G₁| + |G₁ - G₂|) + |G₂ - G₃| :=
      add_le_add (abs_sub_le G₀ G₁ G₂) le_rfl
    _ ≤ (4 * E + 2 * E) + E := add_le_add (add_le_add h01 h12) h23
    _ = _ := by ring


set_option maxHeartbeats 1200000 in
/-- P0069 page 53, the three-dimensional exponent quadrature. Successive
section replacements turn the discrete logarithmic grid into the deleted
profile integral with a power saving. -/
theorem upper_deleted_profile_grid {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ X : ℝ, ∀ Y : ℝ, X ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ 2 →
      let B := Finset.Icc 1 ⌊Y⌋₊
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      let w := fun n : ℕ => 1 / ((n : ℝ) * Real.log Y)
      |(∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
        (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
          upperDeletedProfileIntegrand ω ε u (e i) (e j) (e k) else 0) *
            (w i * w j * w k)) - upperDeletedProfile ω ε u| ≤
        1400000000 * Y ^ (-(1 / 40) : ℝ) := by
  obtain ⟨X, hX⟩ := upper_deleted_profile_sections_full_grid hω hz hε hε8
  refine ⟨max X (Real.exp 1), fun Y hY u hu₀ hu₂ => ?_⟩
  let B := Finset.Icc 1 ⌊Y⌋₊
  let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
  let w := fun n : ℕ => 1 / ((n : ℝ) * Real.log Y)
  let S := fun f : ℝ → ℝ => ∑ n ∈ B, w n * f (e n)
  let lo := upperGridReal 0
  let hi := upperGridReal 64
  let I := fun f : ℝ → ℝ => ∫ t in lo..hi, f t
  let F := fun i j k : ℝ =>
    if i < upperC4 ε ∧ j < i ∧ k < j then upperDeletedProfileIntegrand ω ε u i j k else 0
  let E := 200000000 * Y ^ (-(1 / 40) : ℝ)
  have hY₁ : 1 < Y := (by simp : (1 : ℝ) < Real.exp 1).trans_le ((le_max_right _ _).trans hY)
  have hL₁ : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le (zero_lt_one.trans hY₁)).mpr
    ((le_max_right _ _).trans hY)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hlohi : lo ≤ hi := upper_grid_box_le
  have hlen : |hi - lo| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlohi)]
    norm_num [hi, lo, upperGridReal, upperGridPoint]
  have hew (n : ℕ) : 0 ≤ w n := by dsimp only [w]; positivity
  have hW : ∑ n ∈ B, w n ≤ 2 := LowerShortC165.four_exponent_weight_mass hY₁ hL₁ _
    (Nat.floor_le (zero_lt_one.trans hY₁).le)
  have hM : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := by
    dsimp only [F]
    apply Measurable.ite _ (deleted_profile_measurable_task794 hω hz ε u) measurable_const
    exact (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)))
  have hF (a b c : ℝ) : |F a b c| ≤ 10000 := by
    dsimp only [F]
    split_ifs
    · simpa only [Real.norm_eq_abs] using deleted_profile_bound_task794 hω hz hε hε8 u a b c
    · norm_num
  have hSect (a b c : ℝ) :
      |S (fun v => F v b c) - I (fun v => F v b c)| ≤ E ∧
      |S (fun v => F a v c) - I (fun v => F a v c)| ≤ E ∧
      |S (fun v => F a b v) - I (fun v => F a b v)| ≤ E := by
    simpa only [F, e, w, S, B, I, lo, hi, E, div_eq_mul_inv, one_mul, mul_comm] using
      hX Y ((le_max_left _ _).trans hY) u hu₀ hu₂ a b c
  let G₀ := S (fun a => S (fun b => S (F a b)))
  let G₃ := I (fun a => I (fun b => I (F a b)))
  have hsum := upper_deleted_grid_product_bound B e w hew hW lo hi hlen F hM
    (M := 10000) (E := E) (by norm_num) hF hE hSect
  change |G₀ - G₃| ≤ 7 * E at hsum
  have hG₀' : G₀ = ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, F (e i) (e j) (e k) * (w i * w j * w k) := by
    dsimp only [G₀, S]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hG₃' : upperDeletedProfile ω ε u = G₃ := upper_deleted_profile_strict_faces ω ε u
  rw [hG₀', ← hG₃'] at hsum
  change _ ≤ _
  simpa only [F, e, w, B, E, ← mul_assoc, show (7 : ℝ) * 200000000 = 1400000000 by norm_num]
    using hsum


end

/-- LEAF: P0069 page 53, the display for v1 "from the prime number theorem", its second summand,
with 5.17 on page 51: the prefix sums over J of the deleted part k_m minus the kept part of k_m,
minus the profile `upperDeletedProfile` at `log m / log Y` over `log Y`, are `O(Y L^-A)` for
every `A`. The prime number theorem with error term for the three primes p1, p2, p3 and 5.17,
Buchstab's theorem, for psi(n4, p3), then the substitution p_i = Y^a, Y^b, Y^c. HARD. -/
theorem upslack_deleted_profile_prefix {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
          upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
            Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Xg, hGrid⟩ := upper_deleted_profile_grid hω hz hε hε8
  obtain ⟨K, hK, hMesh⟩ := upper_deleted_prefix_mesh hω hz hε hε8 hA
  have hs := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 40)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp hs
  let D := max (max Xg K) (max Xs (Real.exp 1))
  let C := max (max (D ^ 2) (Real.exp 1)) ((K + 2 * 1400000000) * (2 : ℝ) ^ A)
  refine ⟨C, fun x hx t ht => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log Y
  have hxexp : Real.exp 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx0 := (Real.exp_pos 1).trans_le hxexp
  have hx₁ : 1 ≤ x := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hxexp
  have hxL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
  have hDY : D ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx₁
    (((le_max_left _ _).trans (le_max_left _ _)).trans hx)
  have hYexp : Real.exp 1 ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hDY
  have hY₀ := (Real.exp_pos 1).trans_le hYexp
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hY₀).mpr hYexp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hYsave : Y ^ (-(1 / 40) : ℝ) ≤ L ^ (-A) := by
    have h := hXs Y (((le_max_left _ _).trans (le_max_right _ _)).trans hDY)
    change ‖L ^ A‖ ≤ 1 * ‖Y ^ (1 / 40 : ℝ)‖ at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL₀.le _),
      abs_of_nonneg (Real.rpow_nonneg hY₀.le _), one_mul] at h
    rw [Real.rpow_neg hY₀.le, Real.rpow_neg hL₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL₀ _) h
  have hlogScale : Real.log x / 2 ≤ L := by
    change Real.log x / 2 ≤ Real.log (x ^ (11 / 20 + ε))
    rw [Real.log_rpow hx0]
    nlinarith [mul_nonneg hε.le (show 0 ≤ Real.log x by linarith)]
  have hLA : L ^ (-A) ≤ (2 : ℝ) ^ A * Real.log x ^ (-A) := by
    have hlx : 0 < Real.log x := zero_lt_one.trans_le hxL
    calc
      _ ≤ (Real.log x / 2) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogScale (by linarith)
      _ = _ := by
        rw [Real.div_rpow hlx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
  have hmy (m : ℕ) (hm : ⌊Y⌋₊ < m) : Y < (m : ℝ) := by
    have h₁ := Nat.lt_floor_add_one Y
    have h₂ : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
    exact h₁.trans_le h₂
  by_cases htY : Y ≤ t
  · have ht₀ := hY₀.le.trans htY
    rw [Decomp514a.rightInterval_filter_eq ε x t ht₀, min_eq_right (Nat.floor_mono ht)]
    let R := Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊
    let B := Finset.Icc 1 ⌊Y⌋₊
    let e := fun n : ℕ => Real.log (n : ℝ) / L
    let w := fun n : ℕ => 1 / ((n : ℝ) * L)
    let f := fun m => upperK ε Y m - upperKept ε Y m
    let G := fun m : ℕ =>
      (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
        (if e i < upperC4 ε ∧ e j < e i ∧ e k < e j then
          upperDeletedProfileIntegrand ω ε (e m) (e i) (e j) (e k)
        else 0) * (w i * w j * w k)) / L
    let Q := fun m : ℕ => upperDeletedProfile ω ε (e m) / L
    have hfirst : |∑ m ∈ R, (f m - G m)| ≤ K * Y * L ^ (-A) :=
      hMesh Y (((le_max_right _ _).trans (le_max_left _ _)).trans hDY) t htY ht
    have hpoint : ∀ m ∈ R, |G m - Q m| ≤ 1400000000 * L ^ (-A) := by
      intro m hm
      have hmlo := hmy m (Finset.mem_Ioc.mp hm).1
      have hmhi : (m : ℝ) ≤ 2 * Y := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans
        (Nat.floor_le ht₀)).trans ht
      have hu₀ : 0 ≤ e m := by
        have hY₁ : 1 ≤ Y := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hYexp
        exact div_nonneg (Real.log_nonneg (hY₁.trans hmlo.le)) hL₀.le
      have hu₂ : e m ≤ 2 := by
        apply (div_le_iff₀ hL₀).mpr
        have hlm := Real.log_le_log (hY₀.trans hmlo) hmhi
        rw [Real.log_mul (by norm_num) hY₀.ne'] at hlm
        have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h := hGrid Y (((le_max_left _ _).trans (le_max_left _ _)).trans hDY) (e m) hu₀ hu₂
      change |(_ / L) - (_ / L)| ≤ _
      rw [← sub_div, abs_div, abs_of_pos hL₀]
      exact ((div_le_div_of_nonneg_right h hL₀.le).trans
        (div_le_self (by positivity) hL)).trans (mul_le_mul_of_nonneg_left hYsave (by norm_num))
    have hcard : (R.card : ℝ) ≤ 2 * Y := by
      have hR : R.card ≤ ⌊t⌋₊ := by
        dsimp only [R]
        rw [Nat.card_Ioc]
        exact Nat.sub_le _ _
      exact ((Nat.cast_le.mpr hR).trans (Nat.floor_le ht₀)).trans ht
    have hsecond : |∑ m ∈ R, (G m - Q m)| ≤ (2 * 1400000000) * Y * L ^ (-A) := by
      calc
        _ ≤ ∑ m ∈ R, |G m - Q m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ R, 1400000000 * L ^ (-A) := Finset.sum_le_sum hpoint
        _ = (R.card : ℝ) * (1400000000 * L ^ (-A)) := by simp [nsmul_eq_mul]
        _ ≤ (2 * Y) * (1400000000 * L ^ (-A)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    change |∑ m ∈ R, (f m - Q m)| ≤ C * Y * Real.log x ^ (-A)
    have heq (m : ℕ) : f m - Q m = (f m - G m) + (G m - Q m) := by ring
    simp only [heq, Finset.sum_add_distrib]
    calc
      _ ≤ |∑ m ∈ R, (f m - G m)| + |∑ m ∈ R, (G m - Q m)| := abs_add_le _ _
      _ ≤ K * Y * L ^ (-A) + (2 * 1400000000) * Y * L ^ (-A) := add_le_add hfirst hsecond
      _ = (K + 2 * 1400000000) * Y * L ^ (-A) := by ring
      _ ≤ (K + 2 * 1400000000) * Y * ((2 : ℝ) ^ A * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hLA (by positivity)
      _ = ((K + 2 * 1400000000) * (2 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hY₀.le)
        (Real.rpow_nonneg (Real.log_nonneg hx₁) _)
  · have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hJ, hnt⟩ := Finset.mem_filter.mp hn
      exact htY ((hmy n (Finset.mem_Ioc.mp hJ).1).le.trans hnt)
    rw [hempty, Finset.sum_empty, abs_zero]
    have hC : 0 ≤ C := (Real.exp_pos 1).le.trans
      ((le_max_right _ _).trans (le_max_left _ _))
    exact mul_nonneg (mul_nonneg hC hY₀.le) (Real.rpow_nonneg (Real.log_nonneg hx₁) _)


/-- An integer of J lies in `(Y, 2Y]`, and `1/2 <= Y`. -/
theorem upslack_del_mem_bounds {ε x : ℝ} {m : ℕ} (hm : m ∈ rightInterval ε x) :
    x ^ (11 / 20 + ε) < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) ∧
      (1 / 2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
  rw [rightInterval] at hm
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
  have hpos : 0 < ⌊2 * x ^ (11 / 20 + ε)⌋₊ := by omega
  have h2Y : (1 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := Nat.floor_pos.mp hpos
  refine ⟨Nat.lt_of_floor_lt h1, ?_, by linarith⟩
  exact (Nat.le_floor_iff (by linarith)).mp h2

/-- The logarithm varies by at most `(b - a) / Y` between `Y <= a <= b`. -/
theorem upslack_del_log_sub_le {Y a b : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) / Y := by
  have ha0 : 0 < a := lt_of_lt_of_le hY ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb0.ne' ha0.ne'
  have h3 : b / a - 1 = (b - a) / a := by field_simp
  have h4 : (b - a) / a ≤ (b - a) / Y := div_le_div_of_nonneg_left (by linarith) hY ha
  linarith

/-- The absolute form of `upslack_del_log_sub_le`. -/
theorem upslack_del_abs_log_sub_le {Y a b : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : Y ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / Y := by
  rcases le_total a b with hle | hle
  · have h := upslack_del_log_sub_le hY ha hle
    have hlog : Real.log a ≤ Real.log b := Real.log_le_log (lt_of_lt_of_le hY ha) hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    simpa using h
  · have h := upslack_del_log_sub_le hY hb hle
    have hlog : Real.log b ≤ Real.log a := Real.log_le_log (lt_of_lt_of_le hY hb) hle
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h

/-- For `x >= exp 2` the length `Y = x^(11/20+eps)` has `log Y >= 1` and `log Y >= log x / 2`. -/
theorem upslack_logY_bounds {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp 2 ≤ x) :
    0 < x ∧ 1 ≤ Real.log (x ^ (11 / 20 + ε)) ∧
      Real.log x / 2 ≤ Real.log (x ^ (11 / 20 + ε)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hlogY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x := Real.log_rpow hx0 _
  refine ⟨hx0, ?_, ?_⟩
  · rw [hlogY]; nlinarith
  · rw [hlogY]; nlinarith

/-- The exponent `u = log m / log Y` of an integer of J lies in `[1, 1 + 1 / log Y]`, inside
`[1, 2]`, as soon as `log Y >= 1`. -/
theorem upslack_exponent_bounds {ε x : ℝ} {m : ℕ} (hm : m ∈ rightInterval ε x)
    (hL : 1 ≤ Real.log (x ^ (11 / 20 + ε))) :
    1 ≤ Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ∧
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ≤
        1 + 1 / Real.log (x ^ (11 / 20 + ε)) ∧
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ≤ 2 := by
  obtain ⟨hlo, hhi, hhalf⟩ := upslack_del_mem_bounds hm
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < Real.log Y := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h1 : Real.log Y ≤ Real.log (m : ℝ) := Real.log_le_log hY0 hlo.le
  have h2 : Real.log (m : ℝ) ≤ Real.log 2 + Real.log Y := by
    calc Real.log (m : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) hhi
      _ = Real.log 2 + Real.log Y := Real.log_mul (by norm_num) hY0.ne'
  have hupper : Real.log (m : ℝ) / Real.log Y ≤ 1 + 1 / Real.log Y := by
    rw [div_le_iff₀ hL0]
    have : (1 + 1 / Real.log Y) * Real.log Y = Real.log Y + 1 := by field_simp
    rw [this]; linarith
  refine ⟨?_, hupper, ?_⟩
  · rw [le_div_iff₀ hL0]; linarith
  · have : 1 / Real.log Y ≤ 1 := by
      rw [div_le_iff₀ hL0]; linarith
    linarith

/-- P0069 page 53: the exact statement of the LEAF `upslack_deleted_density` of
SPLIT_upslack_raw_local_density, from the two LEAFs of this file. The density profile is
`upperDeletedProfile` at `log m / log Y` for `x >= exp 2` and zero below. PROVED from those
LEAFs. -/
theorem upslack_deleted_density_of_leaves {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ), (∀ x m, 0 ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨K, hK0, hLip⟩ := upslack_deleted_profile_lipschitz hω hz hε hε8
  have hpre := upslack_deleted_profile_prefix hω hz hε hε8
  let Df : ℝ → ℕ → ℝ := fun x m =>
    if Real.exp 2 ≤ x then
      upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)))
    else 0
  have hDpos : ∀ x : ℝ, Real.exp 2 ≤ x → ∀ m : ℕ, Df x m =
      upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) :=
    fun x hx m => if_pos hx
  have hDneg : ∀ x : ℝ, ¬ Real.exp 2 ≤ x → ∀ m : ℕ, Df x m = 0 :=
    fun x hx m => if_neg hx
  refine ⟨Df, K, ?_, ?_, ?_, ?_⟩
  · -- nonnegativity
    intro x m
    by_cases hx : Real.exp 2 ≤ x
    · rw [hDpos x hx m]; exact upperDeletedProfile_nonneg hω hε.le hε8 _
    · rw [hDneg x hx m]
  · -- local constancy in `m`
    intro x m hm m' hm'
    obtain ⟨hlo, hhi, hhalf⟩ := upslack_del_mem_bounds hm
    obtain ⟨hlo', hhi', -⟩ := upslack_del_mem_bounds hm'
    have hY0 : 0 < x ^ (11 / 20 + ε) := by linarith
    have hrhs : 0 ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) :=
      div_nonneg (mul_nonneg hK0 (abs_nonneg _)) hY0.le
    by_cases hx : Real.exp 2 ≤ x
    · rw [hDpos x hx m, hDpos x hx m']
      obtain ⟨-, hL1, -⟩ := upslack_logY_bounds hε hx
      obtain ⟨hu1, -, hu2⟩ := upslack_exponent_bounds hm hL1
      obtain ⟨hu1', -, hu2'⟩ := upslack_exponent_bounds hm' hL1
      have hL0 : 0 < Real.log (x ^ (11 / 20 + ε)) := by linarith
      have h1 := hLip _ hu1 hu2 _ hu1' hu2'
      have hdiff : |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) -
          Real.log (m' : ℝ) / Real.log (x ^ (11 / 20 + ε))| ≤
          |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
        rw [div_sub_div_same, abs_div, abs_of_pos hL0]
        have h2 := upslack_del_abs_log_sub_le hY0 hlo.le hlo'.le
        have h3 : |Real.log (m : ℝ) - Real.log (m' : ℝ)| / Real.log (x ^ (11 / 20 + ε)) ≤
            |Real.log (m : ℝ) - Real.log (m' : ℝ)| := by
          rw [div_le_iff₀ hL0]
          nlinarith [abs_nonneg (Real.log (m : ℝ) - Real.log (m' : ℝ))]
        linarith
      calc _ ≤ K * |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) -
              Real.log (m' : ℝ) / Real.log (x ^ (11 / 20 + ε))| := h1
        _ ≤ K * (|(m : ℝ) - m'| / x ^ (11 / 20 + ε)) := mul_le_mul_of_nonneg_left hdiff hK0
        _ = K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by ring
    · rw [hDneg x hx m, hDneg x hx m', sub_zero, abs_zero]
      exact hrhs
  · -- the cap by the deleted integral
    intro η hη
    refine ⟨max (Real.exp 2) (Real.exp (2 * K / η)), fun x hx m hm => ?_⟩
    have hx2 : Real.exp 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxK : Real.exp (2 * K / η) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨hx0, hL1, hLhalf⟩ := upslack_logY_bounds hε hx2
    obtain ⟨hu1, hu1L, hu2⟩ := upslack_exponent_bounds hm hL1
    have hL0 : 0 < Real.log (x ^ (11 / 20 + ε)) := by linarith
    have hlogx : 2 * K / η ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxK
    have hKL : K / Real.log (x ^ (11 / 20 + ε)) ≤ η := by
      rw [div_le_iff₀ hL0]
      have h1 : 2 * K ≤ Real.log x * η := (div_le_iff₀ hη).mp hlogx
      nlinarith
    rw [hDpos x hx2 m]
    have h1 := hLip _ hu1 hu2 1 le_rfl (by norm_num)
    rw [upperDeletedProfile_one] at h1
    have h2 : |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) - 1| ≤
        1 / Real.log (x ^ (11 / 20 + ε)) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h3 : K * |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) - 1| ≤
        K * (1 / Real.log (x ^ (11 / 20 + ε))) := mul_le_mul_of_nonneg_left h2 hK0
    have h4 : K * (1 / Real.log (x ^ (11 / 20 + ε))) = K / Real.log (x ^ (11 / 20 + ε)) := by
      ring
    have h5 := (abs_le.mp h1).2
    linarith
  · -- the prefix sums
    intro A hA
    obtain ⟨C, hC⟩ := hpre A hA
    refine ⟨max C (Real.exp 2), fun x hx t ht => ?_⟩
    have hx2 : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
    have hxC : C ≤ x := le_trans (le_max_left _ _) hx
    obtain ⟨hx0, -, -⟩ := upslack_logY_bounds hε hx2
    have hlogx : 0 ≤ Real.log x := by
      have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      exact Real.log_nonneg (by linarith)
    have hb := hC x hxC t ht
    have hsum : ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            Df x m / Real.log (x ^ (11 / 20 + ε))) =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
              Real.log (x ^ (11 / 20 + ε))) :=
      Finset.sum_congr rfl (fun m _ => by rw [hDpos x hx2 m])
    rw [hsum]
    refine hb.trans ?_
    have hZ : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hlogx _)
    calc C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
      _ ≤ max C (Real.exp 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hZ
      _ = max C (Real.exp 2) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompC165d

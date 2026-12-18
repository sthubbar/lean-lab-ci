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
import LeanLab.BHP1997.SPLIT_upslack_raw_local_density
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
  sorry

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

/-- Statement check: `upslack_deleted_density_of_leaves` has exactly the type of the LEAF
`upslack_deleted_density`. -/
example : @upslack_deleted_density = @upslack_deleted_density_of_leaves := rfl

end LeanLab.BHP1997.DecompC165d

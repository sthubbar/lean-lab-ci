import LeanLab.BHP1997.Route1129DeletedDensitySplit
import LeanLab.BHP1997.UpperBuchstabGrowth

/-!
P0069 page 53. The moving roughness boundary adds a positive contribution to the
deleted density. The region below is inside the ordered deleted set.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open LeanLab.ChenDoubleSieve.Wu04Functional
open intervalIntegral MeasureTheory

/-- Page 53, the integral over the deleted set. On the stated high-prime region,
the new slice of the moving cutoff has integrand gain at least 250. -/
theorem upper_deleted_cutoff_pointwise_gain {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {ε s a b c : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000))
    (ha : a ∈ Set.Icc (10001 / 40000 : ℝ) (166 / 625))
    (hb : b ∈ Set.Icc ((10001 / 10000 - a) / 3) a)
    (hc : c ∈ Set.Ioc ((1 - a - b) / 2) ((s - a - b) / 2)) :
    250 ≤ upperDeletedProfileIntegrand ω ε s a b c -
      upperDeletedProfileIntegrand ω ε 1 a b c := by
  have haLo : (234 / 1000 : ℝ) ≤ a := by linarith [ha.1]
  have hbLo : (234 / 1000 : ℝ) ≤ b := by linarith [ha.2, hb.1]
  have hcLo : (234 / 1000 : ℝ) ≤ c := by linarith [ha.2, hb.2, hc.1]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hnot (m n : ℝ) (hn : (234 / 1000 : ℝ) ≤ n) :
      ¬ upperPairRegion ε m n := by
    intro h
    exact (by linarith only [h.2.2.2.1, hn, hε] : False)
  have hcover : ¬ upperPrimeCovered ε a b c := by
    unfold upperPrimeCovered
    push Not
    refine ⟨hnot _ _ hbLo, hnot _ _ haLo, hnot _ _ hcLo, hnot _ _ haLo,
      hnot _ _ hcLo, hnot _ _ hbLo, hnot _ _ hcLo, hnot _ _ ?_,
      hnot _ _ hbLo, hnot _ _ ?_, hnot _ _ haLo, hnot _ _ ?_⟩ <;>
      linarith only [haLo, hbLo, hcLo]
  have hdom : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧
      c ≤ b ∧ b ≤ a ∧ a ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε ∧
        ¬ upperPrimeCovered ε a b c :=
    ⟨by linarith only [hcLo, hε], by linarith only [hs.2, hb.1, hc.2],
      hb.2, by linarith only [ha.2, hε8], hcover⟩
  have hOld : (1 - a - b - c) / c < 1 := by
    rw [div_lt_iff₀ hc0]
    linarith only [hc.1]
  have hNew : 1 ≤ (s - a - b - c) / c := by
    rw [le_div_iff₀ hc0]
    linarith only [hc.2]
  have hArg : (s - a - b - c) / c ≤ (1001 / 1000 : ℝ) := by
    rw [div_le_iff₀ hc0]
    linarith only [hc.1, hcLo, hs.2]
  have hωlo : (99 / 100 : ℝ) ≤ ω ((s - a - b - c) / c) := by
    rw [hω.2.1 _ hNew (hArg.trans (by norm_num))]
    rw [le_div_iff₀ (by linarith only [hNew])]
    linarith only [hArg]
  have hsum : a + b + 2 * c ≤ (10001 / 10000 : ℝ) := by
    linarith only [hc.2, hs.2]
  have hsumSq : (a + b + 2 * c) ^ 2 ≤ (10001 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  have hprod : (a + b) * c ≤ (10001 / 10000 : ℝ) ^ 2 / 8 := by
    nlinarith only [hsumSq, sq_nonneg (a + b - 2 * c)]
  have hprodSq : ((a + b) * c) ^ 2 ≤ ((10001 / 10000 : ℝ) ^ 2 / 8) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod 2
  have hden : a * b * c ^ 2 ≤ (10001 / 40000 : ℝ) ^ 4 := by
    calc
      _ ≤ ((a + b) / 2) ^ 2 * c ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (a - b)]) (sq_nonneg c)
      _ = ((a + b) * c) ^ 2 / 4 := by ring
      _ ≤ _ := by norm_num at hprodSq ⊢; linarith only [hprodSq]
  unfold upperDeletedProfileIntegrand
  rw [ite_eq_left hdom, ite_eq_left hdom, ite_eq_right (not_lt.mpr hNew),
    ite_eq_left hOld, sub_zero]
  apply (le_div_iff₀ (by positivity)).2
  norm_num at hden
  linarith only [hden, hωlo]

/-- Page 48 Lemma 33 and page 53 deleted density. When the second prime
exponent exceeds the pair cutoff, exactly the grouping with first exponent
a plus b and second exponent c can cover the term. Its test is affine. -/
theorem upper_covered_of_high_pair_iff {ε a b c : ℝ} (hε : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (hlo : upperC1 ε ≤ c) (hcb : c ≤ b)
    (hba : b ≤ a) (hhi : a ≤ upperC4 ε)
    (hb : (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε < b) :
    upperPrimeCovered ε a b c ↔
      a + b ≤ 1 / 2 ∧ c ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∧
        4 * (a + b) + c ≤ 2 + 2 * (1 / 16 - 1 / 10 ^ 5) - ε := by
  let T : ℝ := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε
  change T < b at hb
  change _ ↔ a + b ≤ 1 / 2 ∧ c ≤ T ∧ _
  have hTlo : (2272 / 10000 : ℝ) ≤ T := by dsimp [T]; linarith
  have hThi : T ≤ (2273 / 10000 : ℝ) := by dsimp [T]; linarith
  have hbnum := hTlo.trans_lt hb
  have hcnum : (1249 / 10000 : ℝ) ≤ c := by unfold upperC1 at hlo; linarith
  have hC4 : upperC4 ε ≤ (266 / 1000 : ℝ) := by unfold upperC4; linarith
  have haT : T < a := hb.trans_le hba
  have ha0 : 0 ≤ a := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hnot (p q : ℝ) (hq : T < q) : ¬ upperPairRegion ε p q :=
    fun h => (not_lt_of_ge h.2.2.2.1) hq
  have hsingle (p : ℝ) (hp : T < p) (hpm : p ≤ upperC4 ε) :
      ¬ upperPairRegion ε p c := by
    rintro ⟨_, _, _, hcT, hR | hP1 | hP2⟩
    · exact (not_lt_of_ge hR.2) hp
    · have h := (abs_le.mp hP1).1
      have hcB : c ≤ (2273 / 10000 : ℝ) := (show c ≤ T from hcT).trans hThi
      linarith only [h, hpm, hC4, hcB, hε]
    · have h := (abs_le.mp hP2).1
      have hcB : c ≤ (2273 / 10000 : ℝ) := (show c ≤ T from hcT).trans hThi
      linarith only [h, hpm, hC4, hcB, hε]
  have hgroup : upperPairRegion ε (a + b) c ↔
      a + b ≤ 1 / 2 ∧ c ≤ T ∧ 4 * (a + b) + c ≤ 2 + 2 * (1 / 16 - 1 / 10 ^ 5) - ε := by
    constructor
    · rintro ⟨_, hhalf, _, hcT, hTest⟩
      refine ⟨hhalf, hcT, ?_⟩
      rcases hTest with hR | hP1 | hP2
      · have h : a + b ≤ T := hR.2
        linarith only [h, hb, ha0]
      · linarith only [(abs_le.mp hP1).2, hbnum, hba, hcnum, hε]
      · linarith only [(abs_le.mp hP2).2]
    · rintro ⟨hhalf, hcT, hsum⟩
      refine ⟨by linarith only [hcb, ha0], hhalf, hlo, hcT, Or.inr (Or.inr ?_)⟩
      apply abs_le.mpr
      exact ⟨by linarith only [hbnum, hba, hcnum, hε8], by linarith only [hsum]⟩
  have habT : T < a + b := by linarith only [hb, ha0]
  have hacT : T < a + c := by linarith only [haT, hc0]
  have hbcT : T < b + c := by linarith only [hb, hc0]
  unfold upperPrimeCovered
  simpa only [hnot a b hb, hnot b a haT, hsingle a haT hhi, hnot c a haT,
    hsingle b hb (hba.trans hhi), hnot c b hb, hnot c (a + b) habT,
    hnot (a + c) b hb, hnot b (a + c) hacT, hnot (b + c) a haT,
    hnot a (b + c) hbcT, false_or, or_false] using hgroup

/-- Page 53, the positive cutoff contribution. Integrating the constant
pointwise lower bound over the stated slice gives at least one fiftieth
of the exponent increment. -/
theorem upper_deleted_cutoff_lower_envelope_integral {s : ℝ} (hs : 1 ≤ s) :
    (1 / 50 : ℝ) * (s - 1) ≤
      ∫ a in (10001 / 40000 : ℝ)..(166 / 625),
        ∫ b in ((10001 / 10000 - a) / 3)..a,
          ∫ _c in ((1 - a - b) / 2)..((s - a - b) / 2), (250 : ℝ) := by
  have hinner (a b : ℝ) :
      (∫ _c in ((1 - a - b) / 2)..((s - a - b) / 2), (250 : ℝ)) =
        125 * (s - 1) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  simp_rw [show ∀ a : ℝ, a - (10001 / 10000 - a) / 3 =
    (4 / 3 : ℝ) * a - 10001 / 30000 from fun a => by ring]
  have hlin : IntervalIntegrable (fun a : ℝ => (4 / 3 : ℝ) * a) MeasureTheory.volume
      (10001 / 40000) (166 / 625) :=
    (show Continuous (fun a : ℝ => (4 / 3 : ℝ) * a) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hlin intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  nlinarith only [sub_nonneg.mpr hs]

/-- Page 53. In the old reciprocal part of the deleted integral, the
integrand loss is bounded by the old reciprocal derivative. -/
theorem upper_deleted_reciprocal_loss {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {ε s a b c : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hs : 1 ≤ s)
    (hc : upperC1 ε ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ upperC4 ε)
    (hu1 : 1 ≤ (1 - a - b - c) / c) (hu2 : (1 - a - b - c) / c ≤ 2) :
    -(s - 1) / (a * b * c * (1 - a - b - c) ^ 2) ≤
      upperDeletedProfileIntegrand ω ε s a b c -
        upperDeletedProfileIntegrand ω ε 1 a b c := by
  have hg := upper_grid_parameters hε hε8
  have hc0 : 0 < c := by
    unfold upperC1 at hc
    linarith only [hc, hg.1]
  have hb0 : 0 < b := hc0.trans_le hcb
  have ha0 : 0 < a := hb0.trans_le hba
  have hrest : 0 < 1 - a - b - c := by
    have h := (le_div_iff₀ hc0).mp hu1
    linarith only [h, hc0]
  let u := (1 - a - b - c) / c
  let v := (s - a - b - c) / c
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith only [hs]) hc0.le
  have hv1 : 1 ≤ v := hu1.trans huv
  by_cases hcov : upperPrimeCovered ε a b c
  · have hnot : ¬ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧
        c ≤ b ∧ b ≤ a ∧ a ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε ∧
        ¬ upperPrimeCovered ε a b c) := fun h => h.2.2.2.2 hcov
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_right hnot, ite_eq_right hnot, sub_self]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) (by positivity)
  · have hdom : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧
        c ≤ b ∧ b ≤ a ∧ a ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε ∧
        ¬ upperPrimeCovered ε a b c := ⟨hc, hcb, hba, ha, hcov⟩
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_left hdom, ite_eq_left hdom, ite_eq_right hv1.not_gt, ite_eq_right hu1.not_gt, ← sub_div]
    have h := div_le_div_of_nonneg_right
      (upper_buchstab_increment_from_reciprocal hω hu1 hu2 huv)
      (show 0 ≤ a * b * c ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) h
    dsimp [u, v]
    field_simp <;> ring

/-- Page 53. The increment from the newly active part of the deleted region
is at least one fiftieth of the total exponent increment. -/
theorem upper_deleted_cutoff_gain_integral {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε s : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000)) :
    let ν : Measure ℝ := volume.restrict upperBoxSide
    (1 / 50 : ℝ) * (s - 1) ≤
      ∫ p : ℝ × ℝ × ℝ in {p | 1 < p.1 + p.2.1 + 2 * p.2.2},
        (upperDeletedProfileIntegrand ω ε s p.1 p.2.1 p.2.2 -
          upperDeletedProfileIntegrand ω ε 1 p.1 p.2.1 p.2.2) ∂(ν.prod (ν.prod ν)) := by
  classical
  dsimp only
  let ν : Measure ℝ := volume.restrict upperBoxSide
  let μ := ν.prod (ν.prod ν)
  let Δ := fun p : ℝ × ℝ × ℝ =>
    upperDeletedProfileIntegrand ω ε s p.1 p.2.1 p.2.2 -
      upperDeletedProfileIntegrand ω ε 1 p.1 p.2.1 p.2.2
  let N : Set (ℝ × ℝ × ℝ) := {p | 1 < p.1 + p.2.1 + 2 * p.2.2}
  let A := Set.Ioc (10001 / 40000 : ℝ) (166 / 625)
  let B := fun a : ℝ => Set.Ioc ((10001 / 10000 - a) / 3) a
  let C := fun a b : ℝ => Set.Ioc ((1 - a - b) / 2) ((s - a - b) / 2)
  let S : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ A ∧ p.2.1 ∈ B p.1 ∧ p.2.2 ∈ C p.1 p.2.1}
  let g := S.indicator (fun _ => (250 : ℝ))
  change (1 / 50 : ℝ) * (s - 1) ≤ ∫ p in N, Δ p ∂μ
  have : IsFiniteMeasure ν := by
    constructor
    simpa only [ν, Measure.restrict_apply_univ, upperBoxSide] using
      (measure_Ioc_lt_top : volume (Set.Ioc (upperGridReal 0) (upperGridReal 64)) < ⊤)
  have hN : MeasurableSet N := measurableSet_lt measurable_const (by fun_prop)
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ A ∧ p.2.1 ∈ B p.1 ∧
      p.2.2 ∈ C p.1 p.2.1}
    have hA : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ A} :=
      measurable_fst measurableSet_Ioc
    have hB : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ B p.1} := by
      change MeasurableSet ({p : ℝ × ℝ × ℝ | (10001 / 10000 - p.1) / 3 < p.2.1} ∩
        {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1})
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
    have hC : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ∈ C p.1 p.2.1} := by
      change MeasurableSet ({p : ℝ × ℝ × ℝ | (1 - p.1 - p.2.1) / 2 < p.2.2} ∩
        {p : ℝ × ℝ × ℝ | p.2.2 ≤ (s - p.1 - p.2.1) / 2})
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
    exact hA.inter (hB.inter hC)
  have hg : Integrable g μ := (integrable_const (250 : ℝ)).indicator hS
  have hΔ : Integrable Δ μ :=
    (upper_deleted_profile_integral_prod hω hz hε hε8 s).1.sub
      (upper_deleted_profile_integral_prod hω hz hε hε8 1).1
  have hpoint (p : ℝ × ℝ × ℝ) : g p ≤ N.indicator Δ p := by
    dsimp only [g]
    by_cases hp : p ∈ S
    · have hmem : p ∈ N := by
        change 1 < p.1 + p.2.1 + 2 * p.2.2
        have hc : (1 - p.1 - p.2.1) / 2 < p.2.2 := hp.2.2.1
        linarith only [hc]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
      exact upper_deleted_cutoff_pointwise_gain hω hε.le hε8 hs
        (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2.1) hp.2.2
    · rw [Set.indicator_of_notMem hp]
      apply Set.indicator_nonneg
      intro q hq
      have hOld : upperDeletedProfileIntegrand ω ε 1 q.1 q.2.1 q.2.2 = 0 := by
        unfold upperDeletedProfileIntegrand
        split_ifs with hdom harg
        · rfl
        · have hc : upperC1 ε ≤ q.2.2 := hdom.1
          have hg := upper_grid_parameters hε.le hε8
          have hc0 : 0 < q.2.2 := by
            unfold upperC1 at hc
            linarith only [hc, hg.1]
          have hcut : 1 < q.1 + q.2.1 + 2 * q.2.2 := hq
          exact False.elim (harg ((div_lt_iff₀ hc0).2 (by linarith only [hcut])))
        · rfl
      dsimp only [Δ]
      rw [hOld, sub_zero]
      exact upperDeletedProfileIntegrand_nonneg hω hε.le hε8 _ _ _ _
  have hcompare : (∫ p, g p ∂μ) ≤ ∫ p in N, Δ p ∂μ := by
    rw [← MeasureTheory.integral_indicator hN]
    exact integral_mono hg (hΔ.indicator hN) hpoint
  apply le_trans _ hcompare
  have hAbox : A ⊆ upperBoxSide := by
    intro a ha
    norm_num [A, upperBoxSide, upperGridReal, upperGridPoint] at ha ⊢
    constructor <;> linarith only [ha.1, ha.2]
  have hBbox {a : ℝ} (ha : a ∈ A) : B a ⊆ upperBoxSide := by
    intro b hb
    norm_num [A, B, upperBoxSide, upperGridReal, upperGridPoint] at ha hb ⊢
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  have hCbox {a b : ℝ} (ha : a ∈ A) (hb : b ∈ B a) : C a b ⊆ upperBoxSide := by
    intro c hc
    norm_num [A, B, C, upperBoxSide, upperGridReal, upperGridPoint] at ha hb hc ⊢
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hs.2]
  have hslice (a : ℝ) : Integrable (fun bc : ℝ × ℝ => g (a, bc)) (ν.prod ν) := by
    have hm : MeasurableSet {bc : ℝ × ℝ | (a, bc) ∈ S} :=
      (measurable_prodMk_left (x := a)) hS
    exact (integrable_const (250 : ℝ)).indicator hm
  have hcInt {a b : ℝ} (ha : a ∈ A) (hb : b ∈ B a) :
      (∫ c, g (a, b, c) ∂ν) = ∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), 250 := by
    have heq : (fun c => g (a, b, c)) = (C a b).indicator (fun _ => 250) := by
      funext c
      simp [g, S, ha, hb, Set.indicator]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc]
    change ∫ _ : ℝ, (250 : ℝ) ∂((volume.restrict upperBoxSide).restrict (C a b)) = _
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr (hCbox ha hb)]
    rw [intervalIntegral.integral_of_le (by linarith only [hs.1] :
      (1 - a - b) / 2 ≤ (s - a - b) / 2)]
  have hbInt {a : ℝ} (ha : a ∈ A) :
      (∫ bc, g (a, bc) ∂(ν.prod ν)) =
        ∫ b in ((10001 / 10000 - a) / 3)..a,
          ∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), 250 := by
    have heq : (fun b => ∫ c, g (a, b, c) ∂ν) =
        (B a).indicator (fun b => ∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), 250) := by
      funext b
      by_cases hb : b ∈ B a
      · rw [Set.indicator_of_mem hb, hcInt ha hb]
      · rw [Set.indicator_of_notMem hb]
        simp [g, S, hb]
    rw [integral_prod _ (hslice a), heq, MeasureTheory.integral_indicator measurableSet_Ioc]
    change (∫ b, (∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), (250 : ℝ))
      ∂((volume.restrict upperBoxSide).restrict (B a))) = _
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr (hBbox ha)]
    rw [intervalIntegral.integral_of_le (by
      have hal : (10001 / 40000 : ℝ) < a := ha.1
      linarith only [hal] : (10001 / 10000 - a) / 3 ≤ a)]
  have haInt : (∫ bc, g bc ∂μ) =
      ∫ a in (10001 / 40000 : ℝ)..(166 / 625),
        ∫ b in ((10001 / 10000 - a) / 3)..a,
          ∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), 250 := by
    have heq : (fun a => ∫ bc, g (a, bc) ∂(ν.prod ν)) =
        A.indicator (fun a => ∫ b in ((10001 / 10000 - a) / 3)..a,
          ∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), 250) := by
      funext a
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha, hbInt ha]
      · rw [Set.indicator_of_notMem ha]
        simp [g, S, ha]
    rw [integral_prod _ hg, heq, MeasureTheory.integral_indicator measurableSet_Ioc]
    change (∫ a, (∫ b in ((10001 / 10000 - a) / 3)..a,
      ∫ _ : ℝ in ((1 - a - b) / 2)..((s - a - b) / 2), (250 : ℝ))
      ∂((volume.restrict upperBoxSide).restrict A)) = _
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hAbox]
    rw [intervalIntegral.integral_of_le (by norm_num : (10001 / 40000 : ℝ) ≤ 166 / 625)]
  rw [haInt]
  exact upper_deleted_cutoff_lower_envelope_integral hs.1

/-- Page 53. A lower bound for the increment over the old active region gains
one fiftieth of the exponent increment when the new region is included. -/
theorem upper_deleted_profile_increment_of_active {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε s B : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000))
    (hOld :
      let ν : Measure ℝ := volume.restrict upperBoxSide
      B ≤ ∫ p : ℝ × ℝ × ℝ in {p | p.1 + p.2.1 + 2 * p.2.2 ≤ 1},
        (upperDeletedProfileIntegrand ω ε s p.1 p.2.1 p.2.2 -
          upperDeletedProfileIntegrand ω ε 1 p.1 p.2.1 p.2.2) ∂(ν.prod (ν.prod ν))) :
    B + (1 / 50 : ℝ) * (s - 1) ≤ upperDeletedProfile ω ε s - upperDeletedProfile ω ε 1 := by
  let ν : Measure ℝ := volume.restrict upperBoxSide
  let μ := ν.prod (ν.prod ν)
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 + p.2.1 + 2 * p.2.2 ≤ 1}
  let f (v : ℝ) := fun p : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε v p.1 p.2.1 p.2.2
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hi (v : ℝ) : Integrable (f v) μ :=
    (upper_deleted_profile_integral_prod hω hz hε hε8 v).1
  have hf (v : ℝ) : upperDeletedProfile ω ε v = ∫ p, f v p ∂μ :=
    (upper_deleted_profile_integral_prod hω hz hε hε8 v).2
  have hnew := upper_deleted_cutoff_gain_integral hω hz hε hε8 hs
  have hAc : Aᶜ = {p : ℝ × ℝ × ℝ | 1 < p.1 + p.2.1 + 2 * p.2.2} := by
    ext p
    simp [A, not_le]
  change B ≤ ∫ p in A, (f s p - f 1 p) ∂μ at hOld
  change (1 / 50 : ℝ) * (s - 1) ≤
    ∫ p in {p : ℝ × ℝ × ℝ | 1 < p.1 + p.2.1 + 2 * p.2.2},
      (f s p - f 1 p) ∂μ at hnew
  rw [hf s, hf 1, ← integral_sub (hi s) (hi 1)]
  change _ ≤ ∫ p, (f s - f 1) p ∂μ
  rw [← integral_add_compl hA ((hi s).sub (hi 1)), hAc]
  exact add_le_add hOld hnew

end LeanLab.BHP1997.DecompC165d

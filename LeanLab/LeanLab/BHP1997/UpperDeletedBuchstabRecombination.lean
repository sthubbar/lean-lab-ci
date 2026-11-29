/-
Proof of the leaf `upper_deleted_integral_sub_prime_eq_sum_buchstab_terms` of
SPLIT_upper_self_scaled_deleted_composite_cofactor_omega, the recombination of the centres.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53, the Buchstab function ω in the
deleted integral, and Buchstab's equation as the lab states it in
`LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab`: ω continuous on u ≥ 1, ω(u) = 1/u on
1 ≤ u ≤ 2 and (u ω(u))' = ω(u - 1) for u > 2.

Steps, all PROVED here with no open goal.
1. Each term upperBuchstabTerm k is measurable, lies between 0 and 1 and vanishes below k.
2. For u ≥ 2, u times term k + 2 at u is the integral of term k + 1 from 1 to u - 1, so the sum
   T of the terms 1 to 5 obeys u T(u) = 1 + ∫_1^{u-1} T for 2 ≤ u < 6.
3. Under IsBuchstab, u ω(u) = 1 + ∫_1^{u-1} ω for u ≥ 2, by the fundamental theorem of calculus.
4. Method of steps: ω = T on 1 ≤ u < 6.
5. On the deleted set (1 - a - b - c) / c is below 6 since 9 c1 > 1, so the deleted integrand is
   the sum of the five term integrands pointwise; each is measurable and bounded, so the
   threefold integral over the grid box is additive.

One private abbreviation, upperTermIntegrand. No existing statement is changed. AI wrote the Lean
code. Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_composite_cofactor_omega

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d MeasureTheory

/-- P0069 page 53: the integrand of the deleted integral with a general function g in place of
the Buchstab function, exactly the expression in the centres of the leaves. Abbreviation only. -/
private noncomputable def upperTermIntegrand (g : ℝ → ℝ) (ε a b c : ℝ) : ℝ :=
  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c then
    if (1 - a - b - c) / c < 1 then 0 else g ((1 - a - b - c) / c) / (a * b * c ^ 2)
  else 0

/-! ### The terms of the Buchstab function -/

private lemma term_succ_succ (k : ℕ) (u : ℝ) :
    upperBuchstabTerm (k + 2) u =
      if ((k : ℝ) + 2) ≤ u then (1 / u) * ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t
      else 0 := by
  rw [upperBuchstabTerm]

private lemma intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) ?_ hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top.ne
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hb u).1, (hb u).2]

/-- Each term with positive index is measurable and lies between 0 and 1. -/
private lemma term_props (k : ℕ) :
    Measurable (upperBuchstabTerm (k + 1)) ∧
      ∀ u, 0 ≤ upperBuchstabTerm (k + 1) u ∧ upperBuchstabTerm (k + 1) u ≤ 1 := by
  induction k with
  | zero =>
    have h : upperBuchstabTerm (0 + 1) = fun u : ℝ => if 1 ≤ u then 1 / u else 0 := by
      funext u
      simp [upperBuchstabTerm]
    rw [h]
    refine ⟨Measurable.ite measurableSet_Ici (by fun_prop) measurable_const, fun u => ?_⟩
    dsimp only
    split_ifs with hu
    · exact ⟨by positivity, (div_le_one (by linarith)).mpr hu⟩
    · norm_num
  | succ k ih =>
    obtain ⟨hm, hb⟩ := ih
    have hint := intervalIntegrable_of_measurable_bounded hm hb
    have h : upperBuchstabTerm (k + 1 + 1) = fun u : ℝ =>
        if ((k : ℝ) + 2) ≤ u then
          (1 / u) * ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t else 0 := by
      funext u
      exact term_succ_succ k u
    rw [h]
    constructor
    · have hc : Continuous fun u : ℝ => ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t :=
        (intervalIntegral.continuous_primitive hint 1).comp (by fun_prop)
      exact Measurable.ite measurableSet_Ici
        ((by fun_prop : Measurable fun u : ℝ => 1 / u).mul hc.measurable) measurable_const
    · intro u
      dsimp only
      split_ifs with hu
      · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hu2 : 2 ≤ u := by linarith
        have h0 : 0 ≤ ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => (hb t).1)
        have h1 : ‖∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t‖ ≤ 1 * |u - 1 - 1| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => by
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [(hb t).1, (hb t).2])
        rw [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by linarith)] at h1
        refine ⟨by positivity, ?_⟩
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
        linarith
      · norm_num

private lemma term_measurable (k : ℕ) : Measurable (upperBuchstabTerm k) := by
  cases k with
  | zero =>
    have h : upperBuchstabTerm 0 = fun _ : ℝ => (0 : ℝ) := by
      funext u
      simp [upperBuchstabTerm]
    rw [h]
    exact measurable_const
  | succ k => exact (term_props k).1

private lemma term_bound (k : ℕ) (u : ℝ) :
    0 ≤ upperBuchstabTerm k u ∧ upperBuchstabTerm k u ≤ 1 := by
  cases k with
  | zero => simp [upperBuchstabTerm]
  | succ k => exact (term_props k).2 u

private lemma term_integrable (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (upperBuchstabTerm k) volume a b :=
  intervalIntegrable_of_measurable_bounded (term_measurable k) (term_bound k) a b

/-- The term of index k vanishes below k. -/
private lemma term_zero_below (k : ℕ) {u : ℝ} (hu : u < k) : upperBuchstabTerm k u = 0 := by
  match k with
  | 0 => simp [upperBuchstabTerm]
  | 1 =>
    have : ¬ (1 : ℝ) ≤ u := by
      push_cast at hu
      linarith
    simp [upperBuchstabTerm, this]
  | (k + 2) =>
    rw [term_succ_succ, ite_eq_right]
    push_cast at hu
    linarith

/-- For u ≥ 2, u times the term k + 2 is the integral of the term k + 1 from 1 to u - 1. -/
private lemma term_recurrence (k : ℕ) {u : ℝ} (hu : 2 ≤ u) :
    u * upperBuchstabTerm (k + 2) u = ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t := by
  rw [term_succ_succ]
  split_ifs with h
  · field_simp
  · rw [mul_zero]
    symm
    have e : ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t =
        ∫ t in (1 : ℝ)..(u - 1), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      apply term_zero_below
      push_cast
      linarith [ht.2]
    rw [e]
    simp

/-- The sum of the first five terms. -/
private noncomputable def termSum (u : ℝ) : ℝ :=
  upperBuchstabTerm 1 u + upperBuchstabTerm 2 u + upperBuchstabTerm 3 u +
    upperBuchstabTerm 4 u + upperBuchstabTerm 5 u

private lemma termSum_recurrence {u : ℝ} (hu : 2 ≤ u) (hu6 : u < 6) :
    u * termSum u = 1 + ∫ t in (1 : ℝ)..(u - 1), termSum t := by
  have e : ∫ t in (1 : ℝ)..(u - 1), termSum t =
      ∫ t in (1 : ℝ)..(u - 1), (upperBuchstabTerm 1 t + upperBuchstabTerm 2 t +
        upperBuchstabTerm 3 t + upperBuchstabTerm 4 t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have : upperBuchstabTerm 5 t = 0 := term_zero_below 5 (by push_cast; linarith [ht.2])
    simp only [termSum, this, add_zero]
  have i1 := term_integrable 1 1 (u - 1)
  have i2 := term_integrable 2 1 (u - 1)
  have i3 := term_integrable 3 1 (u - 1)
  have i4 := term_integrable 4 1 (u - 1)
  rw [e, intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    ← term_recurrence 0 hu, ← term_recurrence 1 hu, ← term_recurrence 2 hu,
    ← term_recurrence 3 hu]
  have h1 : upperBuchstabTerm 1 u = 1 / u := by
    simp [upperBuchstabTerm, (by linarith : (1 : ℝ) ≤ u)]
  have hu0 : u ≠ 0 := by linarith
  simp only [termSum, h1, zero_add]
  field_simp
  ring

/-! ### The Buchstab function is the sum of its terms below 6 -/

/-- Buchstab's equation in integral form, from IsBuchstab by the fundamental theorem. -/
private lemma buchstab_integral_form {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) {u : ℝ} (hu : 2 ≤ u) :
    u * ω u = 1 + ∫ t in (1 : ℝ)..(u - 1), ω t := by
  obtain ⟨hc, h12, hd⟩ := hω
  have hcont : ContinuousOn (fun v : ℝ => v * ω v) (Set.Icc 2 u) :=
    continuousOn_id.mul (hc.mono (fun v hv => by
      rw [Set.mem_Ici]
      linarith [hv.1]))
  have hcont' : ContinuousOn (fun v : ℝ => ω (v - 1)) (Set.Icc 2 u) :=
    hc.comp (by fun_prop) (fun v hv => by
      rw [Set.mem_Ici]
      linarith [hv.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hcont
    (fun v hv => hd v hv.1) (hcont'.intervalIntegrable_of_Icc hu)
  have hshift : ∫ v in (2 : ℝ)..u, ω (v - 1) = ∫ t in (1 : ℝ)..(u - 1), ω t := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => ω t) 1]
    norm_num
  have h2 : ω 2 = 1 / 2 := h12 2 (by norm_num) le_rfl
  rw [hshift] at hftc
  rw [hftc, h2]
  ring

private lemma buchstab_eq_termSum_lt_two {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) {u : ℝ} (h1 : 1 ≤ u)
    (h2 : u < 2) : ω u = termSum u := by
  rw [hω.2.1 u h1 h2.le]
  have e2 : upperBuchstabTerm 2 u = 0 := term_zero_below 2 (by push_cast; linarith)
  have e3 : upperBuchstabTerm 3 u = 0 := term_zero_below 3 (by push_cast; linarith)
  have e4 : upperBuchstabTerm 4 u = 0 := term_zero_below 4 (by push_cast; linarith)
  have e5 : upperBuchstabTerm 5 u = 0 := term_zero_below 5 (by push_cast; linarith)
  have e1 : upperBuchstabTerm 1 u = 1 / u := by
    simp [upperBuchstabTerm, h1]
  rw [termSum, e1, e2, e3, e4, e5]
  ring

/-- P0069 page 53, PROVED by the method of steps: under Buchstab's equations ω is the sum of
its first five terms on 1 ≤ u < 6. -/
theorem buchstab_eq_sum_five_terms {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) {u : ℝ} (h1 : 1 ≤ u)
    (h6 : u < 6) :
    ω u = upperBuchstabTerm 1 u + upperBuchstabTerm 2 u + upperBuchstabTerm 3 u +
      upperBuchstabTerm 4 u + upperBuchstabTerm 5 u := by
  have key : ∀ n : ℕ, ∀ v : ℝ, 1 ≤ v → v < n + 2 → v < 6 → ω v = termSum v := by
    intro n
    induction n with
    | zero =>
      intro v hv1 hv2 _
      exact buchstab_eq_termSum_lt_two hω hv1 (by simpa using hv2)
    | succ n ih =>
      intro v hv1 hvn hv6
      by_cases hv2 : v < 2
      · exact buchstab_eq_termSum_lt_two hω hv1 hv2
      · push Not at hv2
        have e : ∫ t in (1 : ℝ)..(v - 1), ω t = ∫ t in (1 : ℝ)..(v - 1), termSum t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          push_cast at hvn
          exact ih t ht.1 (by linarith [ht.2]) (by linarith [ht.2])
        have h := buchstab_integral_form hω hv2
        rw [e, ← termSum_recurrence hv2 hv6] at h
        exact mul_left_cancel₀ (by linarith : v ≠ 0) h
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact key n u h1 (by linarith) h6

/-! ### Measurability, bounds and additivity on the grid box -/

private lemma upperC1_ge {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : (1 : ℝ) / 9 < upperC1 ε := by
  unfold upperC1
  norm_num at hε8 ⊢
  linarith

private lemma region_measurable (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ =>
      upperC1 ε ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧
        p.1 ≤ upperC4 ε ∧ ¬upperPrimeCovered ε p.1 p.2.1 p.2.2) := by
  have hle : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      Measurable (fun p => f p ≤ g p) := fun f g hf hg =>
    measurableSet_setOfPred.mp (isClosed_le hf hg).measurableSet
  unfold upperPrimeCovered upperPairRegion
  repeat' first
    | apply Measurable.and
    | apply Measurable.or
    | apply Measurable.not
    | (apply hle <;> fun_prop)

private lemma integrand_measurable {g : ℝ → ℝ} (hg : Measurable g) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => upperTermIntegrand g ε p.1 p.2.1 p.2.2) := by
  unfold upperTermIntegrand
  refine Measurable.ite (measurableSet_setOfPred.mpr (region_measurable ε)) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const ?_
  exact (hg.comp (by fun_prop)).div (by fun_prop)

private lemma integrand_bound {g : ℝ → ℝ} (hb : ∀ u, 0 ≤ g u ∧ g u ≤ 1) {ε : ℝ}
    (hε8 : ε ≤ 1 / 10 ^ 8) (a b c : ℝ) : ‖upperTermIntegrand g ε a b c‖ ≤ 6561 := by
  unfold upperTermIntegrand
  split_ifs with hdom hu
  · norm_num
  · obtain ⟨hcc, hcb, hba, _, _⟩ := hdom
    have hc0 : (1 : ℝ) / 9 ≤ c := le_trans (upperC1_ge hε8).le hcc
    have hb0 : (1 : ℝ) / 9 ≤ b := hc0.trans hcb
    have ha0 : (1 : ℝ) / 9 ≤ a := hb0.trans hba
    have hd : ((1 : ℝ) / 9) ^ 4 ≤ a * b * c ^ 2 := by
      have : ((1 : ℝ) / 9) ^ 4 = (1 / 9) * (1 / 9) * (1 / 9) ^ 2 := by ring
      rw [this]
      gcongr
    have hdpos : 0 < a * b * c ^ 2 := lt_of_lt_of_le (by positivity) hd
    have h0 := (hb ((1 - a - b - c) / c)).1
    have h1 := (hb ((1 - a - b - c) / c)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hdpos.le)]
    calc g ((1 - a - b - c) / c) / (a * b * c ^ 2) ≤ 1 / (a * b * c ^ 2) :=
          div_le_div_of_nonneg_right h1 hdpos.le
      _ ≤ 1 / ((1 : ℝ) / 9) ^ 4 := div_le_div_of_nonneg_left zero_le_one (by positivity) hd
      _ = 6561 := by norm_num
  · norm_num

/-- A measurable bounded function on three space has interval integrable inner, middle and
outer integrals over any box with sides from lo to hi. -/
private lemma box_integrable {H : ℝ × ℝ × ℝ → ℝ} (hm : Measurable H) {M : ℝ}
    (hb : ∀ p, ‖H p‖ ≤ M) {lo hi : ℝ} (hle : lo ≤ hi) :
    (∀ a b, IntervalIntegrable (fun c => H (a, b, c)) volume lo hi) ∧
    (∀ a, IntervalIntegrable (fun b => ∫ c in lo..hi, H (a, b, c)) volume lo hi) ∧
    IntervalIntegrable (fun a => ∫ b in lo..hi, ∫ c in lo..hi, H (a, b, c)) volume lo hi := by
  refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
  · have hm1 : Measurable (fun c : ℝ => H (a, b, c)) := hm.comp (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne
      hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun c => hb _)
  · have hG : (fun b => ∫ c in lo..hi, H (a, b, c)) =
        fun b => ∫ c in Set.Ioc lo hi, H (a, b, c) :=
      funext fun b => intervalIntegral.integral_of_le hle
    have hm2 : Measurable (fun q : ℝ × ℝ => H (a, q.1, q.2)) := hm.comp (by fun_prop)
    have hsm : StronglyMeasurable (fun b => ∫ c in Set.Ioc lo hi, H (a, b, c)) :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc lo hi))
        (f := fun q : ℝ × ℝ => H (a, q.1, q.2)) hm2.stronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, hG]
    refine Measure.integrableOn_of_bounded (M := M * |hi - lo|) measure_Ioc_lt_top.ne
      hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
    rw [← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun c _ => hb _
  · have hG : (fun a => ∫ b in lo..hi, ∫ c in lo..hi, H (a, b, c)) =
        fun a => ∫ b in Set.Ioc lo hi, ∫ c in Set.Ioc lo hi, H (a, b, c) := by
      funext a
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun b _ => ?_
      exact intervalIntegral.integral_of_le hle
    have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ => H (q.1.1, q.1.2, q.2)) :=
      hm.comp (by fun_prop)
    have hsm2 : StronglyMeasurable
        (fun ab : ℝ × ℝ => ∫ c in Set.Ioc lo hi, H (ab.1, ab.2, c)) :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc lo hi))
        (f := fun q : (ℝ × ℝ) × ℝ => H (q.1.1, q.1.2, q.2)) hm3.stronglyMeasurable
    have hsm : StronglyMeasurable
        (fun a => ∫ b in Set.Ioc lo hi, ∫ c in Set.Ioc lo hi, H (a, b, c)) :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc lo hi))
        (f := fun ab : ℝ × ℝ => ∫ c in Set.Ioc lo hi, H (ab.1, ab.2, c)) hsm2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, hG]
    refine Measure.integrableOn_of_bounded (M := M * |hi - lo| * |hi - lo|)
      measure_Ioc_lt_top.ne hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
    simp_rw [← intervalIntegral.integral_of_le hle]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun b _ => ?_
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun c _ => hb _

/-- Additivity of the threefold box integral over a finite family of measurable bounded
integrands. -/
private lemma box_integral_finset_sum (S : Finset ℕ) (H : ℕ → ℝ × ℝ × ℝ → ℝ)
    (hm : ∀ k, Measurable (H k)) {M : ℝ} (hb : ∀ k p, ‖H k p‖ ≤ M) {lo hi : ℝ}
    (hle : lo ≤ hi) :
    (∫ a in lo..hi, ∫ b in lo..hi, ∫ c in lo..hi, ∑ k ∈ S, H k (a, b, c)) =
      ∑ k ∈ S, ∫ a in lo..hi, ∫ b in lo..hi, ∫ c in lo..hi, H k (a, b, c) := by
  have hI := fun k => box_integrable (hm k) (hb k) hle
  have e1 : ∀ a b : ℝ, (∫ c in lo..hi, ∑ k ∈ S, H k (a, b, c)) =
      ∑ k ∈ S, ∫ c in lo..hi, H k (a, b, c) := fun a b =>
    intervalIntegral.integral_finsetSum (fun k _ => (hI k).1 a b)
  have e2 : ∀ a : ℝ, (∫ b in lo..hi, ∑ k ∈ S, ∫ c in lo..hi, H k (a, b, c)) =
      ∑ k ∈ S, ∫ b in lo..hi, ∫ c in lo..hi, H k (a, b, c) := fun a =>
    intervalIntegral.integral_finsetSum (fun k _ => (hI k).2.1 a)
  simp only [e1, e2]
  exact intervalIntegral.integral_finsetSum (fun k _ => (hI k).2.2)

private lemma triple_congr (f g : ℝ → ℝ → ℝ → ℝ) (lo hi : ℝ) (h : ∀ a b c, f a b c = g a b c) :
    (∫ a in lo..hi, ∫ b in lo..hi, ∫ c in lo..hi, f a b c) =
      ∫ a in lo..hi, ∫ b in lo..hi, ∫ c in lo..hi, g a b c := by
  have : f = g := by
    funext a b c
    exact h a b c
  rw [this]

/-! ### Pointwise identities of the integrands -/

/-- The prime cofactor centre is the term integrand of the first term. -/
private lemma prime_integrand_eq {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (a b c : ℝ) :
    (if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c then
        if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
      else 0) = upperTermIntegrand (upperBuchstabTerm 1) ε a b c := by
  unfold upperTermIntegrand
  split_ifs with hdom hu
  · rfl
  · obtain ⟨hcc, hcb, hba, _, _⟩ := hdom
    push Not at hu
    have hc0 : 0 < c := lt_of_lt_of_le (by linarith [upperC1_ge hε8]) hcc
    have hb0 : 0 < b := lt_of_lt_of_le hc0 hcb
    have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
    have hr : 0 < 1 - a - b - c := by
      by_contra hneg
      push Not at hneg
      have : (1 - a - b - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hc0.le
      linarith
    have h1 : upperBuchstabTerm 1 ((1 - a - b - c) / c) = 1 / ((1 - a - b - c) / c) := by
      simp [upperBuchstabTerm, hu]
    rw [h1]
    field_simp
  · rfl

/-- On the deleted set the Buchstab integrand is the sum of the five term integrands. -/
private lemma deleted_integrand_eq_sum {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) {ε : ℝ}
    (hε8 : ε ≤ 1 / 10 ^ 8) (a b c : ℝ) :
    upperTermIntegrand ω ε a b c =
      ∑ k ∈ Finset.Icc 1 5, upperTermIntegrand (upperBuchstabTerm k) ε a b c := by
  have hS : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [hS]
  unfold upperTermIntegrand
  split_ifs with hdom hu
  · simp
  · obtain ⟨hcc, hcb, hba, _, _⟩ := hdom
    push Not at hu
    have hc9 : (1 : ℝ) / 9 < c := lt_of_lt_of_le (upperC1_ge hε8) hcc
    have hc0 : 0 < c := by linarith
    have h6 : (1 - a - b - c) / c < 6 := by
      rw [div_lt_iff₀ hc0]
      linarith
    rw [buchstab_eq_sum_five_terms hω hu h6]
    simp
    ring
  · simp

/-- P0069 page 53, the recombination of the centres, PROVED: the statement of the leaf
`upper_deleted_integral_sub_prime_eq_sum_buchstab_terms`, verbatim. CONDITIONAL on the Buchstab
function hypotheses IsBuchstab and ZeroBelowOne exactly as the leaf is; ZeroBelowOne is not
used, since the integrand is cut at u < 1 already. -/
theorem upper_deleted_integral_sub_prime_eq_sum_buchstab_terms_proved :
    type_of% @upper_deleted_integral_sub_prime_eq_sum_buchstab_terms := by
  intro ω hω _ ε _ hε8
  have hle : upperGridReal 0 ≤ upperGridReal 64 := by
    unfold upperGridReal upperGridPoint
    gcongr
    norm_num
  have hprime := triple_congr _ _ (upperGridReal 0) (upperGridReal 64)
    (prime_integrand_eq (ε := ε) hε8)
  have hdel : upperDeletedIntegral ω ε =
      ∫ a in upperGridReal 0..upperGridReal 64, ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64, upperTermIntegrand ω ε a b c := rfl
  have hsum := box_integral_finset_sum (Finset.Icc 1 5)
    (fun k p => upperTermIntegrand (upperBuchstabTerm k) ε p.1 p.2.1 p.2.2)
    (fun k => integrand_measurable (term_measurable k) ε)
    (fun k p => integrand_bound (term_bound k) hε8 p.1 p.2.1 p.2.2) hle
  have hI : Finset.Icc 1 5 = insert 1 (Finset.Icc 2 5) := by decide
  rw [hprime, hdel, triple_congr _ _ (upperGridReal 0) (upperGridReal 64)
    (deleted_integrand_eq_sum hω hε8)]
  dsimp only at hsum
  rw [hsum, hI, Finset.sum_insert (by decide), add_sub_cancel_left]
  rfl

end LeanLab.BHP1997.Upper312Route

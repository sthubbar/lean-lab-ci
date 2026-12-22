import LeanLab.GoldbachAverage.Decomp124
import LeanLab.GoldbachAverage.Sampling124

/-!
Granville 2007, P0098 pages 166 and 167, sampling proof of Proposition 3.1.
The finitely many saturated probabilities make the selector law defined at small primes.
The two analytic sampling estimates remain OPEN.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp287a
open Finset Set MeasureTheory ProbabilityTheory
open Decomp124

/-- The selector probability on P0098 page 166, with saturation at one. -/
def selectorProbability (γ : ℝ) (p : ℕ) : unitInterval :=
  ⟨if Nat.Prime p then
    min 1 (2 * Real.sqrt (Real.log p ^ 3 / γ) / Real.sqrt p) else 0, by
    split_ifs
    · exact ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩⟩

/-- The independent prime selectors of P0098 page 166. -/
def selectorMeasure (γ : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun p => bernoulliMeasure true false (selectorProbability γ p))

/-- Finite joint success probabilities for the independent selectors on P0098 page 166. -/
theorem selector_joint (γ : ℝ) (s : Finset ℕ) :
    selectorMeasure γ {ω | ∀ p ∈ s, ω p = true} =
      ∏ p ∈ s, ENNReal.ofReal (selectorProbability γ p : ℝ) := by
  change Measure.infinitePi _ (Set.pi (s : Set ℕ) (fun _ => {true})) = _
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    (by simp) (by simp)]
  exact ENNReal.ofReal_coe_nnreal.symm


private lemma selectorProbability_coe_z4m8p (γ : ℝ) (p : ℕ) :
    (selectorProbability γ p : ℝ) =
      if Nat.Prime p then
        min 1 (2 * Real.sqrt (Real.log p ^ 3 / γ) / Real.sqrt p) else 0 := by
  simp [selectorProbability]

private lemma selectorProbability_nonneg_z4m8p (γ : ℝ) (p : ℕ) :
    0 ≤ (selectorProbability γ p : ℝ) :=
  unitInterval.nonneg (selectorProbability γ p)

private lemma selectorProbability_le_one_z4m8p (γ : ℝ) (p : ℕ) :
    (selectorProbability γ p : ℝ) ≤ 1 :=
  unitInterval.le_one (selectorProbability γ p)

private lemma selector_measure_box_z4m8p (γ : ℝ) (s : Finset ℕ) (T : ℕ → Set Bool) :
    selectorMeasure γ {ω : ℕ → Bool | ∀ p ∈ s, ω p ∈ T p} =
      ∏ p ∈ s, bernoulliMeasure true false (selectorProbability γ p) (T p) := by
  have hset : {ω : ℕ → Bool | ∀ p ∈ s, ω p ∈ T p} = Set.pi (s : Set ℕ) T := by
    ext ω
    simp [Set.pi]
  unfold selectorMeasure
  rw [hset, Measure.infinitePi_pi _ (fun p hp => MeasurableSet.of_discrete)]

private lemma selector_measure_true_singleton_z4m8p (γ : ℝ) (n : ℕ) :
    selectorMeasure γ {ω : ℕ → Bool | ω n = true} =
      ENNReal.ofReal (selectorProbability γ n : ℝ) := by
  have h := selector_joint γ {n}
  simpa using h

private lemma selector_measure_real_true_z4m8p (γ : ℝ) (n : ℕ) :
    (selectorMeasure γ).real {ω : ℕ → Bool | ω n = true} =
      (selectorProbability γ n : ℝ) := by
  rw [measureReal_def, selector_measure_true_singleton_z4m8p γ n,
    ENNReal.toReal_ofReal (selectorProbability_nonneg_z4m8p γ n)]

private lemma iIndepFun_eval_infinitePi_z4m8p {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    ProbabilityTheory.iIndepFun
      (fun (i : ι) (ω : (j : ι) → X j) => ω i) (Measure.infinitePi μ) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hset : (⋂ i ∈ S, (fun (ω : (j : ι) → X j) => ω i) ⁻¹' sets i)
      = Set.pi (S : Set ι) sets := by
    ext ω
    simp [Set.pi]
  rw [hset, Measure.infinitePi_pi _ (fun i hi => hsets i hi)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Measure.map_apply (measurable_pi_apply i) (hsets i hi)]
  exact (congrArg (fun ν : Measure (X i) => ν (sets i))
    (Measure.infinitePi_map_eval μ i)).symm

private lemma iIndepFun_coordOne_z4m8p (γ : ℝ) :
    ProbabilityTheory.iIndepFun
      (fun (n : ℕ) (ω : ℕ → Bool) => if ω n then (1 : ℝ) else 0)
      (selectorMeasure γ) := by
  unfold selectorMeasure
  have hcoord := iIndepFun_eval_infinitePi_z4m8p
    (fun p : ℕ => bernoulliMeasure true false (selectorProbability γ p))
  exact hcoord.comp (fun (_n : ℕ) (b : Bool) => if b then (1 : ℝ) else 0)
    (fun _ => measurable_of_finite _)

private lemma integral_coordOne_z4m8p (γ : ℝ) (n : ℕ) :
    ∫ ω : ℕ → Bool, (if ω n then (1 : ℝ) else 0) ∂selectorMeasure γ =
      (selectorProbability γ n : ℝ) := by
  have hmeas : MeasurableSet {ω : ℕ → Bool | ω n = true} := by
    change MeasurableSet ((fun f : ℕ → Bool => f n) ⁻¹' ({true} : Set Bool))
    exact measurable_pi_apply n MeasurableSet.of_discrete
  have heq : (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0)
      = {ω : ℕ → Bool | ω n = true}.indicator (fun _ : ℕ → Bool => (1 : ℝ)) := by
    funext ω
    by_cases h : ω n = true
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [heq]
  have hint := integral_indicator_one (μ := selectorMeasure γ)
    (s := {ω : ℕ → Bool | ω n = true}) hmeas
  have hone : (1 : (ℕ → Bool) → ℝ) = (fun _ : ℕ → Bool => (1 : ℝ)) := by
    funext x
    simp
  rw [hone] at hint
  exact hint.trans (selector_measure_real_true_z4m8p γ n)

private lemma memLp_coordOne_z4m8p (γ : ℝ) (n : ℕ) :
    MeasureTheory.MemLp (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0)
      2 (selectorMeasure γ) := by
  haveI : IsProbabilityMeasure (selectorMeasure γ) := by
    unfold selectorMeasure
    infer_instance
  refine MeasureTheory.MemLp.of_bound
    (f := fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    exact (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply n)
  · filter_upwards with ω
    by_cases h : ω n = true <;> simp [h]

private lemma variance_coordOne_le_z4m8p (γ : ℝ) (n : ℕ) :
    ProbabilityTheory.variance (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0)
      (selectorMeasure γ) ≤ (selectorProbability γ n : ℝ) := by
  haveI : IsProbabilityMeasure (selectorMeasure γ) := by
    unfold selectorMeasure
    infer_instance
  have hmem := memLp_coordOne_z4m8p γ n
  have h01 : ∀ᵐ ω ∂selectorMeasure γ,
      (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) ω = 0 ∨
        (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) ω = 1 := by
    filter_upwards with ω
    by_cases h : ω n = true <;> simp [h]
  have hv := Sampling124.bernoulli_variance_le_mean (selectorMeasure γ)
    (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) hmem h01
  rwa [integral_coordOne_z4m8p γ n] at hv



private lemma sqrt_two_pow_z4m8p (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k), ih,
        pow_succ]

private lemma sqrt_two_pow_sq_z4m8p (k : ℕ) :
    (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k = (2 : ℝ) ^ k := by
  rw [← pow_add, show k + k = 2 * k by omega, pow_mul, Real.sq_sqrt (by norm_num)]

private lemma two_pow_succ_eq_two_mul_sqrt_two_pow_sq_z4m8p (k : ℕ) :
    (2 : ℝ) ^ (k + 1) = 2 * ((Real.sqrt 2) ^ k) ^ 2 := by
  rw [pow_succ, pow_two, sqrt_two_pow_sq_z4m8p]
  ring

private lemma sqrt_log_cube_z4m8p {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ 3) = x * Real.sqrt x := by
  rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x) x,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hx]

private lemma selectorProbability_le_block_qmax_z4m8p (γ : ℝ) (hγ : 0 < γ)
    {k p : ℕ} (hk : 1 ≤ k) (hp : p ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1))) :
    (selectorProbability γ p : ℝ) ≤
      2 * ((((k + 1 : ℕ) : ℝ) * Real.log 2) *
        Real.sqrt ((((k + 1 : ℕ) : ℝ) * Real.log 2))) /
        (Real.sqrt γ * (Real.sqrt 2) ^ k) := by
  have hpI := Finset.mem_Ioc.mp hp
  have hp_gt : 2 ^ k < p := hpI.1
  have hp_le : p ≤ 2 ^ (k + 1) := hpI.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_two : 1 < p := by
    have h2k : 2 ≤ 2 ^ k := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hlogp_nonneg : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hp_two.le)
  have hlog_le : Real.log p ≤ (((k + 1 : ℕ) : ℝ)) * Real.log 2 := by
    have hcast_le : (p : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hp_le
    have hposp : (0 : ℝ) < p := by exact_mod_cast (lt_trans zero_lt_one hp_two)
    have h1 : Real.log (p : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
      Real.log_le_log hposp hcast_le
    have h2 : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  have hsqr_le : (Real.sqrt 2) ^ k ≤ Real.sqrt p := by
    have h2k_le_p : (2 : ℝ) ^ k ≤ (p : ℝ) := by
      exact_mod_cast (le_of_lt hp_gt)
    calc (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := (sqrt_two_pow_z4m8p k).symm
      _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h2k_le_p
  have hlog2_pos : 0 < Real.log 2 := hlog2
  have hx_nonneg : 0 ≤ ((((k + 1 : ℕ) : ℝ) * Real.log 2)) := by positivity
  rw [selectorProbability_coe_z4m8p]
  by_cases hprime : Nat.Prime p
  · rw [if_pos hprime]
    refine (min_le_right _ _).trans ?_
    have hsqrt_div : Real.sqrt (Real.log p ^ 3 / γ) =
        (Real.log p * Real.sqrt (Real.log p)) / Real.sqrt γ := by
      rw [Real.sqrt_div (pow_nonneg hlogp_nonneg 3) γ, sqrt_log_cube_z4m8p hlogp_nonneg]
    rw [hsqrt_div]
    have hsqrt_log_le : Real.sqrt (Real.log p) ≤
        Real.sqrt ((((k + 1 : ℕ) : ℝ) * Real.log 2)) :=
      Real.sqrt_le_sqrt hlog_le
    have hnum_le : Real.log p * Real.sqrt (Real.log p) ≤
        ((((k + 1 : ℕ) : ℝ) * Real.log 2) *
          Real.sqrt ((((k + 1 : ℕ) : ℝ) * Real.log 2))) :=
      mul_le_mul hlog_le hsqrt_log_le (Real.sqrt_nonneg _) hx_nonneg
    have hnum_nonneg : 0 ≤ 2 * (Real.log p * Real.sqrt (Real.log p)) := by positivity
    have hc_nonneg : 0 ≤ 2 * ((((k + 1 : ℕ) : ℝ) * Real.log 2) *
        Real.sqrt ((((k + 1 : ℕ) : ℝ) * Real.log 2))) := by positivity
    have hfrac : 2 * (Real.log p * Real.sqrt (Real.log p) / Real.sqrt γ) / Real.sqrt p
        = 2 * (Real.log p * Real.sqrt (Real.log p)) / (Real.sqrt γ * Real.sqrt p) := by
      field_simp
    rw [hfrac]
    refine div_le_div₀ hc_nonneg ?_
      (mul_pos (Real.sqrt_pos.mpr hγ) (pow_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) k))
      (mul_le_mul_of_nonneg_left hsqr_le (Real.sqrt_nonneg γ))
    nlinarith [hnum_le]
  · rw [if_neg hprime]
    have hx_nonneg' : 0 ≤ ((((k + 1 : ℕ) : ℝ) * Real.log 2)) := hx_nonneg
    positivity

private lemma sq_le_two_pow_z4m8p {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  refine Nat.le_induction ?_ ?_ n hn
  · norm_num
  · intro m hm ih
    have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := hsq
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

private lemma le_sqrt_two_pow_z4m8p {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ≤ (Real.sqrt 2) ^ n := by
  have hnat := sq_le_two_pow_z4m8p hn
  have hR : ((n : ℝ) ^ 2) ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat
  have hsqrt := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ)), sqrt_two_pow_z4m8p] at hsqrt
  exact hsqrt

private lemma primeCounting_le_succ_z4m8p (n : ℕ) :
    Nat.primeCounting n ≤ n + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE n).card ≤ (Finset.range (n + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Nat.mem_primesLE] at hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.1)
    _ = n + 1 := Finset.card_range (n + 1)

private lemma primeCounting_two_pow_le_z4m8p {k : ℕ} (hk : 1 ≤ k) :
    (Nat.primeCounting (2 ^ (k + 1)) : ℝ) ≤
      5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  by_cases hk3 : 3 ≤ k
  · have hN_ge : 2 ≤ 2 ^ (k + 1) := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hx_gt : (1 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 < 2 ^ (k + 1))
    have hpi := Chebyshev.pi_le_log4_mul_div (x := ((2 ^ (k + 1) : ℕ) : ℝ)) hx_gt
    rw [Nat.floor_natCast] at hpi
    have hNcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    have hlogN : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hNcast, Real.log_pow]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlogsqrt : Real.log (Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) * Real.log 2 / 2 := by
      rw [Real.log_sqrt (by positivity), hlogN]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfirst : Real.log (4 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) /
        Real.log (Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ)) =
        4 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [hlog4, hlogsqrt, hNcast]
      field_simp [hlog2pos.ne', hk1pos.ne']
      ring
    have hsqrtN : Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) =
        (Real.sqrt 2) ^ (k + 1) := by
      rw [hNcast, sqrt_two_pow_z4m8p]
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (Real.sqrt 2) ^ (k + 1) :=
      le_sqrt_two_pow_z4m8p (n := k + 1) (by omega)
    have hsq : (Real.sqrt 2) ^ (k + 1) * (Real.sqrt 2) ^ (k + 1) =
        (2 : ℝ) ^ (k + 1) := by
      have := sqrt_two_pow_sq_z4m8p (k + 1)
      simpa [pow_two] using this
    have hmul : ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) := by
      calc ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (k + 1)
          ≤ (Real.sqrt 2) ^ (k + 1) * (Real.sqrt 2) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ (k + 1) := hsq
    have hadd : (Real.sqrt 2) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hk1pos).2 (by simpa [mul_comm] using hmul)
    have hpi' : (Nat.primeCounting (2 ^ (k + 1)) : ℝ) ≤
        4 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
          (Real.sqrt 2) ^ (k + 1) := by
      rw [hfirst, hsqrtN] at hpi
      exact hpi
    calc (Nat.primeCounting (2 ^ (k + 1)) : ℝ)
        ≤ 4 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
            (Real.sqrt 2) ^ (k + 1) := hpi'
      _ ≤ 4 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
            (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by linarith
      _ = 5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by ring
  · have hk12 : k = 1 ∨ k = 2 := by omega
    have hle_succ := primeCounting_le_succ_z4m8p (2 ^ (k + 1))
    have hreal : (Nat.primeCounting (2 ^ (k + 1)) : ℝ) ≤
        ((2 ^ (k + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hle_succ
    rcases hk12 with rfl | rfl
    · have hnat : Nat.primeCounting (2 ^ (1 + 1)) ≤ 5 := by
        simpa using hle_succ
      have hreal' : (Nat.primeCounting (2 ^ (1 + 1)) : ℝ) ≤ (5 : ℝ) := by
        exact_mod_cast hnat
      have hgoal : (5 : ℝ) ≤ 5 * (2 : ℝ) ^ (1 + 1) / ((1 + 1 : ℕ) : ℝ) := by
        norm_num
      exact hreal'.trans hgoal
    · have hnat : Nat.primeCounting (2 ^ (2 + 1)) ≤ 9 := by
        simpa using hle_succ
      have hreal' : (Nat.primeCounting (2 ^ (2 + 1)) : ℝ) ≤ (9 : ℝ) := by
        exact_mod_cast hnat
      have hgoal : (9 : ℝ) ≤ 5 * (2 : ℝ) ^ (2 + 1) / ((2 + 1 : ℕ) : ℝ) := by
        norm_num
      exact hreal'.trans hgoal

private lemma selector_block_sum_le_z4m8p (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (selectorProbability γ p : ℝ)) ≤
      (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
  set B := Finset.Ioc (2 ^ k) (2 ^ (k + 1)) with hB
  set u : ℝ := ((k + 1 : ℕ) : ℝ) with hu
  set x : ℝ := u * Real.log 2 with hx
  set qmax : ℝ := 2 * (x * Real.sqrt x) / (Real.sqrt γ * (Real.sqrt 2) ^ k) with hqmax
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_nonneg : 0 ≤ x := by rw [hx, hu]; positivity
  have hqmax_nonneg : 0 ≤ qmax := by
    rw [hqmax]
    refine div_nonneg (by positivity) ?_
    exact mul_nonneg (Real.sqrt_nonneg γ) (pow_nonneg (Real.sqrt_nonneg 2) k)
  have hsum_prime :
      ∑ p ∈ B, (selectorProbability γ p : ℝ) =
        ∑ p ∈ B.filter Nat.Prime, (selectorProbability γ p : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hpB hpnot
    have hnp : ¬ Nat.Prime p := fun hpr => hpnot (Finset.mem_filter.mpr ⟨hpB, hpr⟩)
    rw [selectorProbability_coe_z4m8p, if_neg hnp]
  have hsum_le_qmax :
      ∑ p ∈ B.filter Nat.Prime, (selectorProbability γ p : ℝ) ≤
        (B.filter Nat.Prime).card * qmax := by
    calc ∑ p ∈ B.filter Nat.Prime, (selectorProbability γ p : ℝ)
        ≤ ∑ _p ∈ B.filter Nat.Prime, qmax := by
          apply Finset.sum_le_sum
          intro p hp
          have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
          have hle := selectorProbability_le_block_qmax_z4m8p γ hγ hk hpB
          simpa [hqmax, hx, hu] using hle
      _ = (B.filter Nat.Prime).card * qmax := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_nat : (B.filter Nat.Prime).card ≤ Nat.primeCounting (2 ^ (k + 1)) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primesLE]
    have hpI := Finset.mem_Ioc.mp hp.1
    exact ⟨hpI.2, hp.2⟩
  have hcard_le : ((B.filter Nat.Prime).card : ℝ) ≤
      5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hreal : ((B.filter Nat.Prime).card : ℝ) ≤
        (Nat.primeCounting (2 ^ (k + 1)) : ℝ) := by exact_mod_cast hcard_nat
    exact hreal.trans (primeCounting_two_pow_le_z4m8p hk)
  have hmul_le :
      ((B.filter Nat.Prime).card : ℝ) * qmax ≤
        (5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * qmax :=
    mul_le_mul_of_nonneg_right hcard_le hqmax_nonneg
  have hqmax_eq : qmax =
      2 * ((u * Real.log 2) * (Real.sqrt u * Real.sqrt (Real.log 2))) /
        (Real.sqrt γ * (Real.sqrt 2) ^ k) := by
    rw [hqmax, hx, Real.sqrt_mul (by rw [hu]; positivity)]
  have hkey :
      (5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * qmax ≤
        (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    have hu_pos : 0 < u := by rw [hu]; positivity
    have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hgpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hsqrtu_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hprod_le : Real.log 2 * Real.sqrt (Real.log 2) ≤ 1 := by
      have hl1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hsqr : Real.sqrt (Real.log 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hl1
      calc Real.log 2 * Real.sqrt (Real.log 2) ≤ 1 * 1 :=
            mul_le_mul hl1 hsqr (Real.sqrt_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hEq :
        (5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * qmax =
          20 * (Real.sqrt 2) ^ k * (Real.log 2 * Real.sqrt (Real.log 2)) *
            Real.sqrt u / Real.sqrt γ := by
      rw [hqmax_eq]
      rw [two_pow_succ_eq_two_mul_sqrt_two_pow_sq_z4m8p k]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hpow_ne : (Real.sqrt 2) ^ k ≠ 0 := pow_ne_zero k hsqrt2pos.ne'
      field_simp [hu_ne, hpow_ne, hgpos.ne']
      ring
    calc
      (5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * qmax
          = 20 * (Real.sqrt 2) ^ k * (Real.log 2 * Real.sqrt (Real.log 2)) *
              Real.sqrt u / Real.sqrt γ := hEq
      _ ≤ 20 * (Real.sqrt 2) ^ k * 1 * Real.sqrt u / Real.sqrt γ := by
            gcongr
      _ = 20 * (Real.sqrt 2) ^ k * Real.sqrt u / Real.sqrt γ := by ring
      _ ≤ 1000 * (Real.sqrt 2) ^ k * Real.sqrt u / Real.sqrt γ := by
            gcongr
            norm_num
      _ = (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            rw [hu]
            ring
  calc
    ∑ p ∈ B, (selectorProbability γ p : ℝ)
        = ∑ p ∈ B.filter Nat.Prime, (selectorProbability γ p : ℝ) := hsum_prime
    _ ≤ (B.filter Nat.Prime).card * qmax := hsum_le_qmax
    _ ≤ (5 * (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * qmax := hmul_le
    _ ≤ (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := hkey



private lemma ennreal_tsum_ofReal_eq_top_of_not_summable_z4m8p
    {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k) (hnot : ¬ Summable f) :
    (∑' k : ℕ, ENNReal.ofReal (f k)) = ⊤ := by
  change (∑' k : ℕ, ((Real.toNNReal (f k) : NNReal) : ENNReal)) = ⊤
  rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  intro hs
  exact hnot (hs.congr fun k => Real.coe_toNNReal (f k) (hf_nonneg k))

private lemma selectorProbability_prime_ge_z4m8p (γ : ℝ) (hγ : 0 < γ)
    {p : ℕ} (hp : Nat.Prime p) :
    (min 1 (2 * ((Real.log 2) * Real.sqrt (Real.log 2)) / Real.sqrt γ)) *
        (1 / (p : ℝ)) ≤ (selectorProbability γ p : ℝ) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_two : 2 ≤ p := hp.two_le
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp_two)
  have hlogp_ge : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp_two)
  have hlogp_nonneg : 0 ≤ Real.log p := le_trans hlog2pos.le hlogp_ge
  have hsqrtlog_ge : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log p) :=
    Real.sqrt_le_sqrt hlogp_ge
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hp_two)
  have hsqrtp_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
    have hsq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (p : ℝ) := Real.sqrt_sq hp_pos.le
  have hlog_term : Real.log 2 * Real.sqrt (Real.log 2) ≤
      Real.log p * Real.sqrt (Real.log p) :=
    mul_le_mul hlogp_ge hsqrtlog_ge (Real.sqrt_nonneg _) hlogp_nonneg
  rw [selectorProbability_coe_z4m8p, if_pos hp]
  set B : ℝ := 2 * ((Real.log 2) * Real.sqrt (Real.log 2)) / Real.sqrt γ with hB
  have hsqrt_div : Real.sqrt (Real.log p ^ 3 / γ) =
      (Real.log p * Real.sqrt (Real.log p)) / Real.sqrt γ := by
    rw [Real.sqrt_div (pow_nonneg hlogp_nonneg 3) γ, sqrt_log_cube_z4m8p hlogp_nonneg]
  have hX_ge : B / (p : ℝ) ≤
      2 * Real.sqrt (Real.log p ^ 3 / γ) / Real.sqrt p := by
    rw [hsqrt_div, hB]
    have hnum_le : 2 * (Real.log 2 * Real.sqrt (Real.log 2)) / Real.sqrt γ ≤
        2 * ((Real.log p * Real.sqrt (Real.log p)) / Real.sqrt γ) := by
      have hA : 2 * (Real.log 2 * Real.sqrt (Real.log 2)) / Real.sqrt γ =
          2 * ((Real.log 2 * Real.sqrt (Real.log 2)) / Real.sqrt γ) := by ring
      rw [hA]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog_term (Real.sqrt_nonneg γ)) (by norm_num)
    have hnum_nn : 0 ≤ 2 * ((Real.log p * Real.sqrt (Real.log p)) / Real.sqrt γ) := by
      apply mul_nonneg (by norm_num)
      exact div_nonneg (mul_nonneg hlogp_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg γ)
    exact div_le_div₀ hnum_nn hnum_le (Real.sqrt_pos.mpr hp_pos) hsqrtp_le_p
  have hBpos : 0 < B := by
    rw [hB]
    apply div_pos (mul_pos (by norm_num) (mul_pos hlog2pos (Real.sqrt_pos.mpr hlog2pos)))
    exact Real.sqrt_pos.mpr hγ
  have hmin1 : min 1 (B / (p : ℝ)) ≤
      min 1 (2 * Real.sqrt (Real.log p ^ 3 / γ) / Real.sqrt p) :=
    min_le_min le_rfl hX_ge
  have hmin2 : (min 1 B) * (1 / (p : ℝ)) ≤ min 1 (B / (p : ℝ)) := by
    by_cases hBp : B ≤ (p : ℝ)
    · have hdiv_le_one : B / (p : ℝ) ≤ 1 := (div_le_one hp_pos).2 hBp
      rw [min_eq_right hdiv_le_one]
      have hC_le_B : min 1 B ≤ B := min_le_right _ _
      have h1 : (min 1 B) * (1 / (p : ℝ)) ≤ B * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_le_B (by positivity)
      have h2 : B * (1 / (p : ℝ)) = B / (p : ℝ) := by ring
      linarith
    · have hBp_ge : 1 ≤ B / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        linarith
      rw [min_eq_left hBp_ge]
      have hmin_le_one : min 1 B ≤ 1 := min_le_left _ _
      have hinvle : 1 / (p : ℝ) ≤ 1 := by
        rw [div_le_one hp_pos]
        exact hp1
      have hnonneg : 0 ≤ 1 / (p : ℝ) := by positivity
      calc (min 1 B) * (1 / (p : ℝ)) ≤ 1 * (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hmin_le_one hnonneg
        _ ≤ 1 := by simpa using hinvle
  have := hmin2.trans hmin1
  simpa [hB] using this

private lemma integral_blockSum_z4m8p (γ : ℝ) (k : ℕ) :
    ∫ ω : ℕ → Bool, (∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
      (if ω n then (1 : ℝ) else 0)) ∂selectorMeasure γ =
      ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (selectorProbability γ n : ℝ) := by
  haveI : IsProbabilityMeasure (selectorMeasure γ) := by
    unfold selectorMeasure
    infer_instance
  have hsum := MeasureTheory.integral_finsetSum (μ := selectorMeasure γ)
    (s := Finset.Ioc (2 ^ k) (2 ^ (k + 1)))
    (f := fun (n : ℕ) (ω : ℕ → Bool) => if ω n then (1 : ℝ) else 0)
    (fun n hn => (memLp_coordOne_z4m8p γ n).integrable (by norm_num))
  rw [hsum]
  apply Finset.sum_congr rfl
  intro n hn
  exact integral_coordOne_z4m8p γ n

private lemma variance_blockSum_le_z4m8p (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k) :
    variance (fun ω : ℕ → Bool => ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
      (if ω n then (1 : ℝ) else 0)) (selectorMeasure γ) ≤
      (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
  haveI : IsProbabilityMeasure (selectorMeasure γ) := by
    unfold selectorMeasure
    infer_instance
  have hvar_raw := ProbabilityTheory.IndepFun.variance_sum (μ := selectorMeasure γ)
    (X := fun (n : ℕ) (ω : ℕ → Bool) => if ω n then (1 : ℝ) else 0)
    (s := Finset.Ioc (2 ^ k) (2 ^ (k + 1)))
    (fun n hn => memLp_coordOne_z4m8p γ n)
    (by
      intro n hn m hm hnm
      exact (iIndepFun_coordOne_z4m8p γ).indepFun hnm)
  have hfun : (fun ω : ℕ → Bool => ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
        (if ω n then (1 : ℝ) else 0)) =
      (∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
        fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) := by
    funext ω
    rw [Finset.sum_apply]
  have hvar : variance (fun ω : ℕ → Bool => ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
        (if ω n then (1 : ℝ) else 0)) (selectorMeasure γ) =
      ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
        variance (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) (selectorMeasure γ) := by
    rw [hfun]
    exact hvar_raw
  rw [hvar]
  exact (Finset.sum_le_sum fun n hn => variance_coordOne_le_z4m8p γ n).trans
    (selector_block_sum_le_z4m8p γ hγ k hk)

private lemma block_bad_measure_le_z4m8p (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k) :
    selectorMeasure γ {ω : ℕ → Bool |
      2 * ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (if ω n then (1 : ℝ) else 0)} ≤
      ENNReal.ofReal (1 / ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k *
        Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
  haveI : IsProbabilityMeasure (selectorMeasure γ) := by
    unfold selectorMeasure
    infer_instance
  set Bk : ℝ := (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k *
      Real.sqrt ((k + 1 : ℕ) : ℝ) with hBk
  set S : (ℕ → Bool) → ℝ := fun ω => ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
      (if ω n then (1 : ℝ) else 0) with hS
  have hBpos : 0 < Bk := by
    rw [hBk]
    have hg : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos (mul_pos (div_pos (by norm_num) hg) (pow_pos (Real.sqrt_pos.mpr (by norm_num)) k))
      (Real.sqrt_pos.mpr hk1)
  have hS_mem : MeasureTheory.MemLp S 2 (selectorMeasure γ) := by
    rw [hS]
    exact MeasureTheory.memLp_finsetSum _ (fun n hn => memLp_coordOne_z4m8p γ n)
  have hmean_le : ∫ ω : ℕ → Bool, S ω ∂selectorMeasure γ ≤ Bk := by
    rw [hS, hBk, integral_blockSum_z4m8p γ k]
    exact selector_block_sum_le_z4m8p γ hγ k hk
  have hvar_le : variance S (selectorMeasure γ) ≤ Bk := by
    rw [hS, hBk]
    exact variance_blockSum_le_z4m8p γ hγ k hk
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := selectorMeasure γ) (X := S) hS_mem hBpos
  have hsub : {ω : ℕ → Bool | 2 * Bk ≤ S ω} ⊆
      {ω : ℕ → Bool | Bk ≤ |S ω - (∫ ω : ℕ → Bool, S ω ∂selectorMeasure γ)|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hnonneg : 0 ≤ S ω - (∫ ω : ℕ → Bool, S ω ∂selectorMeasure γ) := by
      linarith
    rw [abs_of_nonneg hnonneg]
    linarith
  have hle_meas : selectorMeasure γ {ω : ℕ → Bool | 2 * Bk ≤ S ω} ≤
      ENNReal.ofReal (variance S (selectorMeasure γ) / Bk ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hquot_le : variance S (selectorMeasure γ) / Bk ^ 2 ≤ 1 / Bk := by
    have hB2 : 0 < Bk ^ 2 := pow_pos hBpos 2
    calc variance S (selectorMeasure γ) / Bk ^ 2 ≤ Bk / Bk ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (le_of_lt hB2)
      _ = 1 / Bk := by field_simp [hBpos.ne']
  calc selectorMeasure γ {ω : ℕ → Bool | 2 * Bk ≤ S ω}
      ≤ ENNReal.ofReal (variance S (selectorMeasure γ) / Bk ^ 2) := hle_meas
    _ ≤ ENNReal.ofReal (1 / Bk) := ENNReal.ofReal_le_ofReal hquot_le
    _ = ENNReal.ofReal (1 / ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k *
          Real.sqrt ((k + 1 : ℕ) : ℝ))) := by rw [hBk]

private lemma exists_ioc_pow_two_z4m8p {k p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 2 ^ (k + 1)) :
    ∃ j ≤ k, p ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)) := by
  set q := p - 1 with hq
  have hq_ne : q ≠ 0 := by omega
  have hj_le : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hq_ne
  have hj_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hjk : Nat.log 2 q ≤ k := by
    by_contra h
    have hklt : k < Nat.log 2 q := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ (Nat.log 2 q) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨Nat.log 2 q, hjk, ?_⟩
  rw [Finset.mem_Ioc]
  constructor <;> omega

private lemma card_filter_bool_eq_sum_z4m8p (s : Finset ℕ) (ω : ℕ → Bool) :
    (((s.filter (fun n => ω n = true)).card : ℕ) : ℝ) =
      ∑ n ∈ s, (if ω n then (1 : ℝ) else 0) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : ω n = true <;> simp [h]

private lemma geom_sum_sqrt_two_le_z4m8p (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (Real.sqrt 2) ^ j) ≤
      (Real.sqrt 2) ^ k * (Real.sqrt 2 / (Real.sqrt 2 - 1)) := by
  have hx1 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hxm1 : 0 < Real.sqrt 2 - 1 := by linarith
  have hmul := geom_sum_mul_neg (Real.sqrt 2) (k + 1)
  have hEq : (∑ j ∈ Finset.range (k + 1), (Real.sqrt 2) ^ j) * (Real.sqrt 2 - 1) =
      (Real.sqrt 2) ^ (k + 1) - 1 := by
    rw [show (1 : ℝ) - Real.sqrt 2 = -(Real.sqrt 2 - 1) by ring] at hmul
    linarith
  have hle_mul : (∑ j ∈ Finset.range (k + 1), (Real.sqrt 2) ^ j) * (Real.sqrt 2 - 1) ≤
      (Real.sqrt 2) ^ (k + 1) := by
    rw [hEq]
    linarith
  have hdiv : (∑ j ∈ Finset.range (k + 1), (Real.sqrt 2) ^ j) ≤
      (Real.sqrt 2) ^ (k + 1) / (Real.sqrt 2 - 1) :=
    (le_div_iff₀ hxm1).2 hle_mul
  have hrhs : (Real.sqrt 2) ^ (k + 1) / (Real.sqrt 2 - 1) =
      (Real.sqrt 2) ^ k * (Real.sqrt 2 / (Real.sqrt 2 - 1)) := by
    rw [pow_succ, mul_div_assoc]
  exact hdiv.trans_eq hrhs



private lemma sparse_of_eventual_blocks_z4m8p (γ : ℝ) (hγ : 0 < γ) (ω : ℕ → Bool)
    (hblocks : ∃ J : ℕ, 1 ≤ J ∧ ∀ k ≥ J,
      (∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (if ω n then (1 : ℝ) else 0)) ≤
        2 * ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ))) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 2 ≤ x →
      (count (coinSet ω) x : ℝ) ≤ η * Real.sqrt (x * Real.log x) := by
  classical
  obtain ⟨J, hJ1, hJ⟩ := hblocks
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2gt1 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hCgeo_pos : 0 < Real.sqrt 2 / (Real.sqrt 2 - 1) := by
    apply div_pos hsqrt2pos
    linarith
  let S : ℕ → ℝ := fun j =>
    ∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), (if ω n then (1 : ℝ) else 0)
  have hS_nonneg : ∀ j, 0 ≤ S j := by
    intro j
    apply Finset.sum_nonneg
    intro n hn
    split_ifs <;> norm_num
  let F0 : ℝ := ∑ j ∈ Finset.range J, S j
  have hF0_nonneg : 0 ≤ F0 := Finset.sum_nonneg fun j hj => hS_nonneg j
  let Cblock : ℝ := 2000 / Real.sqrt γ
  have hCblock_pos : 0 < Cblock := by
    dsimp only [Cblock]
    exact div_pos (by norm_num) (Real.sqrt_pos.mpr hγ)
  let eta : ℝ := F0 / Real.sqrt (2 * Real.log 2) +
      Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt (2 / Real.log 2)
  have heta_pos : 0 < eta := by
    dsimp only [eta]
    have h1 : 0 < Real.sqrt (2 * Real.log 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (2 / Real.log 2) :=
      Real.sqrt_pos.mpr (div_pos (by norm_num) hlog2pos)
    have h3 : 0 ≤ F0 / Real.sqrt (2 * Real.log 2) := div_nonneg hF0_nonneg h1.le
    have h4 : 0 < Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt (2 / Real.log 2) :=
      mul_pos (mul_pos hCblock_pos hCgeo_pos) h2
    linarith
  refine ⟨eta, heta_pos, ?_⟩
  intro x hx
  set m := ⌊x⌋₊ with hmdef
  have hm2 : 2 ≤ m := Nat.le_floor hx
  have hm_ne : m ≠ 0 := by omega
  set k := Nat.log 2 m with hkdef
  have hk_ge1 : 1 ≤ k := by
    have hpos : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) hm2
    omega
  have hpow_le_m : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm_ne
  have hm_lt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hlogx_ge : ((k : ℝ) * Real.log 2) ≤ Real.log x := by
    have hxpos : 0 < x := by linarith
    have h2km_cast : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpow_le_m
    have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h2kpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (pow_pos (by norm_num : 0 < 2) k)
    have hlog1 : Real.log (((2 ^ k : ℕ) : ℝ)) ≤ Real.log x :=
      Real.log_le_log h2kpos (le_trans h2km_cast hm_le_x)
    have hlog2k : Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  have hcount_le : (count (coinSet ω) x : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), S j := by
    set A := (Finset.range (m + 1)).filter (fun p => p ∈ coinSet ω) with hA
    have hcount_eq : count (coinSet ω) x = A.card := by
      rw [count, ← hmdef]
    set Bfun : ℕ → Finset ℕ := fun j =>
      (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun p => p ∈ coinSet ω) with hBfun
    have hsub : A ⊆ (Finset.range (k + 1)).biUnion Bfun := by
      intro p hp
      rw [hA, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨hple, hpcoin⟩ := hp
      have hpprime : Nat.Prime p := hpcoin.1
      have hp2 : 2 ≤ p := hpprime.two_le
      have hplt : p < 2 ^ (k + 1) := by omega
      obtain ⟨j, hjk, hpj⟩ := exists_ioc_pow_two_z4m8p hp2 hplt
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), by
        rw [hBfun]
        exact Finset.mem_filter.mpr ⟨hpj, hpcoin⟩⟩
    have hcard_le : A.card ≤ ∑ j ∈ Finset.range (k + 1), (Bfun j).card := by
      calc A.card ≤ ((Finset.range (k + 1)).biUnion Bfun).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range (k + 1), (Bfun j).card := Finset.card_biUnion_le
    have hterm : ∀ j ∈ Finset.range (k + 1), ((Bfun j).card : ℝ) ≤ S j := by
      intro j hj
      have hsub2 : Bfun j ⊆
          (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => ω n = true) := by
        intro p hp
        rw [hBfun, Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr ⟨hp.1, hp.2.2⟩
      have hcard2 : (Bfun j).card ≤
          ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => ω n = true)).card :=
        Finset.card_le_card hsub2
      have hcast : ((Bfun j).card : ℝ) ≤
          ((((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter
            (fun n => ω n = true)).card : ℕ) : ℝ) := by
        exact_mod_cast hcard2
      have heq := card_filter_bool_eq_sum_z4m8p
        (Finset.Ioc (2 ^ j) (2 ^ (j + 1))) ω
      calc ((Bfun j).card : ℝ)
          ≤ ((((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter
              (fun n => ω n = true)).card : ℕ) : ℝ) := hcast
        _ = ∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), (if ω n then (1 : ℝ) else 0) := heq
        _ = S j := rfl
    calc (count (coinSet ω) x : ℝ) = (A.card : ℝ) := by rw [hcount_eq]
      _ ≤ ∑ j ∈ Finset.range (k + 1), ((Bfun j).card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ ∑ j ∈ Finset.range (k + 1), S j := Finset.sum_le_sum hterm
  have hsplit :
      ∑ j ∈ Finset.range (k + 1), S j =
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j < J), S j +
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J), S j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
      (fun j => j < J) S).symm
  have hpart1 : ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j < J), S j ≤ F0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hj).2
    · intro j hj1 hj2
      exact hS_nonneg j
  have hpart2 :
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J), S j ≤
        Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
          (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    have hpt : ∀ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J),
        S j ≤ Cblock * Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j := by
      intro j hj
      obtain ⟨hjrange, hjnot⟩ := Finset.mem_filter.mp hj
      have hjlt : j < k + 1 := Finset.mem_range.mp hjrange
      have hjgeJ : J ≤ j := by omega
      have h1 := hJ j hjgeJ
      have hCeq : 2 * ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ j *
            Real.sqrt ((j + 1 : ℕ) : ℝ)) =
          Cblock * (Real.sqrt 2) ^ j * Real.sqrt ((j + 1 : ℕ) : ℝ) := by
        dsimp only [Cblock]
        ring
      have hsqrt_jk : Real.sqrt ((j + 1 : ℕ) : ℝ) ≤
          Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast (by omega : j + 1 ≤ k + 1)
      have hpj_nn : 0 ≤ (Real.sqrt 2) ^ j := pow_nonneg (Real.sqrt_nonneg 2) j
      calc S j ≤ Cblock * (Real.sqrt 2) ^ j * Real.sqrt ((j + 1 : ℕ) : ℝ) := by
            have := h1.trans_eq hCeq
            simpa [S] using this
        _ ≤ Cblock * (Real.sqrt 2) ^ j * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            gcongr
        _ = Cblock * Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j := by ring
    calc ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J), S j
        ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J),
            (Cblock * Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j) :=
          Finset.sum_le_sum hpt
      _ = Cblock * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J),
              (Real.sqrt 2) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ Cblock * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (k + 1), (Real.sqrt 2) ^ j := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hCblock_pos.le (Real.sqrt_nonneg _))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j hj hnot => pow_nonneg (Real.sqrt_nonneg 2) j)
      _ ≤ Cblock * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            ((Real.sqrt 2) ^ k * (Real.sqrt 2 / (Real.sqrt 2 - 1))) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_sqrt_two_le_z4m8p k) ?_
          exact mul_nonneg hCblock_pos.le (Real.sqrt_nonneg _)
      _ = Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
            (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
  have htotal_le : (count (coinSet ω) x : ℝ) ≤
      F0 + Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
        (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    calc (count (coinSet ω) x : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), S j := hcount_le
      _ = (∑ j ∈ (Finset.range (k + 1)).filter (fun j => j < J), S j) +
          (∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ j < J), S j) := hsplit
      _ ≤ F0 + Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
            (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          add_le_add hpart1 hpart2
  have hlogx_ge_log2 : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hxnonneg : 0 ≤ x := by linarith
  have hlogx_nonneg : 0 ≤ Real.log x := le_trans hlog2pos.le hlogx_ge_log2
  have hxlog_ge : 2 * Real.log 2 ≤ x * Real.log x :=
    mul_le_mul hx hlogx_ge_log2 hlog2pos.le hxnonneg
  have hsqrt_ge_const : Real.sqrt (2 * Real.log 2) ≤ Real.sqrt (x * Real.log x) :=
    Real.sqrt_le_sqrt hxlog_ge
  have hpos_const : 0 < Real.sqrt (2 * Real.log 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hconst_le : F0 ≤
      (F0 / Real.sqrt (2 * Real.log 2)) * Real.sqrt (x * Real.log x) := by
    have hEq : F0 = (F0 / Real.sqrt (2 * Real.log 2)) * Real.sqrt (2 * Real.log 2) := by
      field_simp [hpos_const.ne']
    conv_lhs => rw [hEq]
    exact mul_le_mul_of_nonneg_left hsqrt_ge_const
      (div_nonneg hF0_nonneg hpos_const.le)
  have hkNN : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2k_nn : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have hx_ge_real : (2 : ℝ) ^ k ≤ x := by
    have h2km_cast : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpow_le_m
    have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hklog_nn : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg hkNN hlog2pos.le
  have hprod_ge : (2 : ℝ) ^ k * ((k : ℝ) * Real.log 2) ≤ x * Real.log x :=
    mul_le_mul hx_ge_real hlogx_ge hklog_nn hxnonneg
  have hpowlog_le : (Real.sqrt 2) ^ k * Real.sqrt ((k : ℝ) * Real.log 2) ≤
      Real.sqrt (x * Real.log x) := by
    have hsqrt := Real.sqrt_le_sqrt hprod_ge
    rw [Real.sqrt_mul h2k_nn ((k : ℝ) * Real.log 2), sqrt_two_pow_z4m8p k] at hsqrt
    exact hsqrt
  have hsqrt_cast_le : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
      Real.sqrt (2 / Real.log 2) * Real.sqrt ((k : ℝ) * Real.log 2) := by
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    have hrhs : (2 / Real.log 2) * ((k : ℝ) * Real.log 2) = 2 * (k : ℝ) := by
      field_simp [hlog2pos.ne']
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * ((k : ℝ) * Real.log 2) := by
      linarith
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (div_nonneg (by norm_num) hlog2pos.le)] at hsqrt
    exact hsqrt
  have hpow_sqrt_le : (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
      Real.sqrt (2 / Real.log 2) * Real.sqrt (x * Real.log x) := by
    have h1 : (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        (Real.sqrt 2) ^ k *
          (Real.sqrt (2 / Real.log 2) * Real.sqrt ((k : ℝ) * Real.log 2)) := by
      exact mul_le_mul_of_nonneg_left hsqrt_cast_le (pow_nonneg (Real.sqrt_nonneg 2) k)
    have h2 : (Real.sqrt 2) ^ k *
          (Real.sqrt (2 / Real.log 2) * Real.sqrt ((k : ℝ) * Real.log 2)) =
        Real.sqrt (2 / Real.log 2) *
          ((Real.sqrt 2) ^ k * Real.sqrt ((k : ℝ) * Real.log 2)) := by ring
    have h3 : Real.sqrt (2 / Real.log 2) *
          ((Real.sqrt 2) ^ k * Real.sqrt ((k : ℝ) * Real.log 2)) ≤
        Real.sqrt (2 / Real.log 2) * Real.sqrt (x * Real.log x) :=
      mul_le_mul_of_nonneg_left hpowlog_le (Real.sqrt_nonneg _)
    exact (h1.trans_eq h2).trans h3
  have hCgeo_nn : 0 ≤ Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) :=
    mul_nonneg hCblock_pos.le hCgeo_pos.le
  have htotal2 : (count (coinSet ω) x : ℝ) ≤
      F0 + (Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1))) *
        ((Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    have hEq : F0 + Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
          (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) =
        F0 + (Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1))) *
          ((Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
    rwa [hEq] at htotal_le
  have htotal3 : (count (coinSet ω) x : ℝ) ≤
      (F0 / Real.sqrt (2 * Real.log 2)) * Real.sqrt (x * Real.log x) +
        (Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1))) *
          (Real.sqrt (2 / Real.log 2) * Real.sqrt (x * Real.log x)) :=
    htotal2.trans (add_le_add hconst_le
      (mul_le_mul_of_nonneg_left hpow_sqrt_le hCgeo_nn))
  have heta_eq :
      (F0 / Real.sqrt (2 * Real.log 2)) * Real.sqrt (x * Real.log x) +
        (Cblock * (Real.sqrt 2 / (Real.sqrt 2 - 1))) *
          (Real.sqrt (2 / Real.log 2) * Real.sqrt (x * Real.log x)) =
      eta * Real.sqrt (x * Real.log x) := by
    dsimp only [eta]
    ring
  exact htotal3.trans_eq heta_eq


/-- LEAF. P0098 page 167, the displays for E W x and W x following eq. 3.3.
The PNT estimate and Chernoff concentration give simultaneous sparse growth.
The positive divergent expected count also gives an infinite selected prime set.
A geometric grid and monotonicity extend the eventual bound to every real cutoff. -/
theorem selector_sparse (γ : ℝ) (hγ : 0 < γ) :
    ∀ᵐ ω ∂selectorMeasure γ, (coinSet ω).Infinite ∧ ∃ η : ℝ, 0 < η ∧
      ∀ x : ℝ, 2 ≤ x → (count (coinSet ω) x : ℝ) ≤
        η * Real.sqrt (x * Real.log x) := by
  classical
  let μ : Measure (ℕ → Bool) := selectorMeasure γ
  change ∀ᵐ ω ∂μ, (coinSet ω).Infinite ∧ ∃ η : ℝ, 0 < η ∧
      ∀ x : ℝ, 2 ≤ x → (count (coinSet ω) x : ℝ) ≤
        η * Real.sqrt (x * Real.log x)
  haveI : IsProbabilityMeasure μ := by
    dsimp only [μ]
    unfold selectorMeasure
    infer_instance
  let Sfun : ℕ → (ℕ → Bool) → ℝ := fun k ω =>
    ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (if ω n then (1 : ℝ) else 0)
  let Bfun : ℕ → ℝ := fun k =>
    (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)
  let bad : ℕ → Set (ℕ → Bool) := fun k =>
    {ω | 2 * Bfun (k + 1) ≤ Sfun (k + 1) ω}
  have hbad_bound : ∀ k : ℕ, μ (bad k) ≤ ENNReal.ofReal (1 / Bfun (k + 1)) := by
    intro k
    have h := block_bad_measure_le_z4m8p γ hγ (k + 1) (by omega)
    simpa [bad, Bfun, Sfun, μ] using h
  have hr_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hr_lt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    exact Real.one_lt_sqrt_two
  have hgeom_summable : Summable (fun k : ℕ =>
      (Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ k) :=
    Summable.mul_left (Real.sqrt γ / 1000)
      (summable_geometric_of_lt_one hr_nonneg hr_lt)
  have hgeom_lt_top : (∑' k : ℕ, ENNReal.ofReal
      ((Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ k)) < ⊤ :=
    hgeom_summable.tsum_ofReal_lt_top
  have hbad_le_geom : ∀ k : ℕ, μ (bad k) ≤ ENNReal.ofReal
      ((Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ k) := by
    intro k
    refine (hbad_bound k).trans (ENNReal.ofReal_le_ofReal ?_)
    have hBge : (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1) ≤ Bfun (k + 1) := by
      dsimp only [Bfun]
      have hs1 : 1 ≤ Real.sqrt (((k + 1) + 1 : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (by omega : 1 ≤ (k + 1) + 1)
      have hbase : 0 ≤ (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1) := by
        apply mul_nonneg
        · exact div_nonneg (by norm_num) (Real.sqrt_nonneg γ)
        · exact pow_nonneg (Real.sqrt_nonneg 2) _
      calc (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1)
          = ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1)) * 1 := by ring
        _ ≤ ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1)) *
              Real.sqrt (((k + 1) + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hs1 hbase
    have hBpos0 : 0 < (1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1) := by
      apply mul_pos
      · exact div_pos (by norm_num) (Real.sqrt_pos.mpr hγ)
      · exact pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
    have hrec1 : 1 / Bfun (k + 1) ≤
        1 / ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1)) :=
      one_div_le_one_div_of_le hBpos0 hBge
    have hrec_eq : 1 / ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1)) =
        (Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ (k + 1) := by
      have hg_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
      have hs_ne : Real.sqrt 2 ≠ 0 :=
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      rw [one_div, one_div, mul_inv, inv_pow]
      field_simp [hg_ne, hs_ne]
    have hrle : 1 / Real.sqrt 2 ≤ 1 := le_of_lt hr_lt
    have hpowle : (1 / Real.sqrt 2) ^ (k + 1) ≤ (1 / Real.sqrt 2) ^ k := by
      rw [pow_succ]
      calc (1 / Real.sqrt 2) ^ k * (1 / Real.sqrt 2)
          ≤ (1 / Real.sqrt 2) ^ k * 1 :=
            mul_le_mul_of_nonneg_left hrle (pow_nonneg hr_nonneg k)
        _ = (1 / Real.sqrt 2) ^ k := by rw [mul_one]
    have hcoef_nn : 0 ≤ Real.sqrt γ / 1000 := by positivity
    calc 1 / Bfun (k + 1)
        ≤ 1 / ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ (k + 1)) := hrec1
      _ = (Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ (k + 1) := hrec_eq
      _ ≤ (Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ k :=
          mul_le_mul_of_nonneg_left hpowle hcoef_nn
  have htsum_bad_ne : (∑' k : ℕ, μ (bad k)) ≠ ⊤ := by
    have hle : (∑' k, μ (bad k)) ≤ ∑' k, ENNReal.ofReal
        ((Real.sqrt γ / 1000) * (1 / Real.sqrt 2) ^ k) :=
      ENNReal.tsum_le_tsum hbad_le_geom
    exact (lt_of_le_of_lt hle hgeom_lt_top).ne
  have hae_blocks : ∀ᵐ ω ∂μ, ∃ J : ℕ, 1 ≤ J ∧ ∀ k ≥ J,
      (∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (if ω n then (1 : ℝ) else 0)) ≤
        2 * ((1000 / Real.sqrt γ) * (Real.sqrt 2) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    have hfin_ae := MeasureTheory.ae_finite_setOfPred_mem htsum_bad_ne
    filter_upwards [hfin_ae] with ω hfin
    obtain ⟨K, hK⟩ := Set.Finite.bddAbove hfin
    refine ⟨K + 2, by omega, ?_⟩
    intro k hk
    have hkmem : k - 1 ∉ {i : ℕ | ω ∈ bad i} := by
      intro hmem
      have := hK hmem
      omega
    have hnot : ω ∉ bad (k - 1) := hkmem
    have hk_eq : k - 1 + 1 = k := by omega
    have hnot' : ¬ (2 * Bfun k ≤
        ∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), (if ω n then (1 : ℝ) else 0)) := by
      simpa [bad, Sfun, hk_eq] using hnot
    have hlelt : (∑ n ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)),
        (if ω n then (1 : ℝ) else 0)) ≤ 2 * Bfun k :=
      le_of_lt (lt_of_not_ge hnot')
    simpa [Bfun] using hlelt
  have hae_sparse : ∀ᵐ ω ∂μ, ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 2 ≤ x →
      (count (coinSet ω) x : ℝ) ≤ η * Real.sqrt (x * Real.log x) := by
    filter_upwards [hae_blocks] with ω hblocks
    exact sparse_of_eventual_blocks_z4m8p γ hγ ω hblocks
  let p : ℕ → ℕ := fun k => Nat.nth Nat.Prime k
  have hp_prime : ∀ k, Nat.Prime (p k) := fun k => Nat.prime_nth_prime k
  have hp_inj : Function.Injective p := Nat.nth_injective Nat.infinite_setOfPred_prime
  let s : ℕ → Set (ℕ → Bool) := fun k => {ω | ω (p k) = true}
  have hs_meas : ∀ k, MeasurableSet (s k) := by
    intro k
    change MeasurableSet ((fun f : ℕ → Bool => f (p k)) ⁻¹' ({true} : Set Bool))
    exact measurable_pi_apply (p k) MeasurableSet.of_discrete
  have hs_measure : ∀ k, μ (s k) =
      ENNReal.ofReal (selectorProbability γ (p k) : ℝ) := by
    intro k
    have h := selector_measure_true_singleton_z4m8p γ (p k)
    simpa [s, μ] using h
  have h_indepSet : ProbabilityTheory.iIndepSet s μ := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hs_meas]
    intro S
    have hset : (⋂ k ∈ S, s k) =
        {ω : ℕ → Bool | ∀ t ∈ S.image p, ω t = true} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_coe, s]
      constructor
      · intro hω t ht
        obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp ht
        exact hω k hkS
      · intro hω k hkS
        exact hω (p k) (Finset.mem_image.mpr ⟨k, hkS, rfl⟩)
    rw [hset, selector_joint γ (S.image p)]
    symm
    rw [Finset.prod_image (fun a ha b hb hab => hp_inj hab)]
    apply Finset.prod_congr rfl
    intro k hk
    have h := hs_measure k
    simpa [s, μ] using h
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun k => ⟨p k, hp_prime k⟩
      invFun := fun r => Nat.count Nat.Prime (r : ℕ)
      left_inv := fun k => by
        change Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k
        exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
      right_inv := fun r => by
        apply Subtype.ext
        change Nat.nth Nat.Prime (Nat.count Nat.Prime (r : ℕ)) = (r : ℕ)
        exact Nat.nth_count r.2 }
  have hnot_summable_one : ¬ Summable (fun k : ℕ => (1 : ℝ) / (p k : ℝ)) := by
    intro hs
    let f : Nat.Primes → ℝ := fun r => (1 : ℝ) / (r : ℝ)
    have hcomp : Summable (f ∘ e) := by
      refine hs.congr ?_
      intro k
      dsimp only [f, e, p, Function.comp_def]
      rfl
    exact Nat.Primes.not_summable_one_div ((Equiv.summable_iff e).mp hcomp)
  have hq_not_summable :
      ¬ Summable (fun k : ℕ => (selectorProbability γ (p k) : ℝ)) := by
    intro hs
    set C : ℝ := min 1 (2 * ((Real.log 2) * Real.sqrt (Real.log 2)) / Real.sqrt γ) with hC
    have hCpos : 0 < C := by
      rw [hC]
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hgpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
      have hsq : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2pos
      have hBpos : 0 < 2 * ((Real.log 2) * Real.sqrt (Real.log 2)) / Real.sqrt γ := by
        apply div_pos (mul_pos (by norm_num) (mul_pos hlog2pos hsq)) hgpos
      exact lt_min zero_lt_one hBpos
    have hlow_nn : ∀ k, 0 ≤ C * (1 / (p k : ℝ)) := by
      intro k
      apply mul_nonneg hCpos.le
      positivity
    have hlow_le : ∀ k, C * (1 / (p k : ℝ)) ≤
        (selectorProbability γ (p k) : ℝ) := by
      intro k
      rw [hC]
      exact selectorProbability_prime_ge_z4m8p γ hγ (hp_prime k)
    have hsC : Summable (fun k : ℕ => C * (1 / (p k : ℝ))) :=
      Summable.of_nonneg_of_le hlow_nn hlow_le hs
    have hs1 : Summable (fun k : ℕ => (1 : ℝ) / (p k : ℝ)) := by
      have htmp := Summable.mul_left (1 / C) hsC
      refine htmp.congr ?_
      intro k
      field_simp [hCpos.ne']
    exact hnot_summable_one hs1
  have htsum_mu : (∑' k : ℕ, μ (s k)) = ⊤ := by
    calc (∑' k : ℕ, μ (s k))
        = ∑' k : ℕ, ENNReal.ofReal (selectorProbability γ (p k) : ℝ) :=
          tsum_congr hs_measure
      _ = ⊤ := ennreal_tsum_ofReal_eq_top_of_not_summable_z4m8p
          (fun k => selectorProbability_nonneg_z4m8p γ (p k)) hq_not_summable
  have hbc := ProbabilityTheory.measure_limsup_eq_one (μ := μ) hs_meas h_indepSet htsum_mu
  have hinf_ae : ∀ᵐ ω ∂μ, (coinSet ω).Infinite := by
    rw [MeasureTheory.ae_iff]
    have hsub : {ω : ℕ → Bool | ¬ (coinSet ω).Infinite} ⊆
        (Filter.limsup s Filter.atTop)ᶜ := by
      intro ω hω hlim
      apply hω
      rw [Set.infinite_iff_exists_gt]
      intro n
      have hfreq : ∃ᶠ k in Filter.atTop, ω ∈ s k :=
        (Filter.mem_limsup_iff_frequently_mem).1 hlim
      obtain ⟨k, hk, hmem⟩ := Filter.frequently_atTop.1 hfreq (n + 1)
      refine ⟨p k, ?_, ?_⟩
      · refine ⟨hp_prime k, ?_⟩
        change ω (p k) = true at hmem
        exact hmem
      · have hlt := Nat.add_two_le_nth_prime k
        dsimp [p]
        omega
    have hlim_meas : MeasurableSet (Filter.limsup s Filter.atTop) :=
      MeasurableSet.measurableSet_limsup hs_meas
    have hcompl_zero : μ (Filter.limsup s Filter.atTop)ᶜ = 0 := by
      rw [measure_compl hlim_meas (measure_ne_top μ _), hbc, measure_univ]
      simp
    exact measure_mono_null hsub hcompl_zero
  filter_upwards [hinf_ae, hae_sparse] with ω hinf hsparse
  exact ⟨hinf, hsparse⟩

private lemma log_cube_div_antitone_z4m8p {p n : ℝ} (hp : 23 ≤ p) (hpn : p ≤ n) :
    (Real.log n) ^ 3 / n ≤ (Real.log p) ^ 3 / p := by
  have hp_pos : 0 < p := by linarith
  have hn_pos : 0 < n := lt_of_lt_of_le hp_pos hpn
  have hexp3_lt : Real.exp 3 < 23 := by
    have hcube : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      ring
    rw [hcube]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    calc (Real.exp 1) ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by
          gcongr
      _ < 23 := by norm_num
  have hlog23_gt : 3 < Real.log 23 := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) hexp3_lt
  have hlogp_ge3 : 3 ≤ Real.log p := by
    have hlog_le : Real.log 23 ≤ Real.log p :=
      Real.log_le_log (by norm_num) hp
    linarith [hlog23_gt]
  have hlogp_pos : 0 < Real.log p := by linarith
  have hlog_n_ge : Real.log p ≤ Real.log n := Real.log_le_log hp_pos hpn
  have hlog_n_pos : 0 < Real.log n := lt_of_lt_of_le hlogp_pos hlog_n_ge
  set x : ℝ := Real.log n / Real.log p with hx
  have hx_ge1 : 1 ≤ x := (one_le_div hlogp_pos).2 hlog_n_ge
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hlogx_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have hx_minus_nonneg : 0 ≤ x - 1 := by linarith
  have hmul_log : (x - 1) * Real.log p = Real.log n - Real.log p := by
    rw [hx]
    field_simp [hlogp_pos.ne']
  have hlog_x3_le : Real.log (x ^ 3) ≤ Real.log (n / p) := by
    rw [Real.log_pow, Real.log_div hn_pos.ne' hp_pos.ne']
    push_cast
    have h1 : 3 * Real.log x ≤ 3 * (x - 1) :=
      mul_le_mul_of_nonneg_left hlogx_le (by norm_num)
    have h2 : 3 * (x - 1) ≤ (x - 1) * Real.log p := by
      calc 3 * (x - 1) = (x - 1) * 3 := by ring
        _ ≤ (x - 1) * Real.log p := mul_le_mul_of_nonneg_left hlogp_ge3 hx_minus_nonneg
    linarith
  have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3
  have hnp_pos : 0 < n / p := div_pos hn_pos hp_pos
  have hx3_le : x ^ 3 ≤ n / p := by
    calc x ^ 3 = Real.exp (Real.log (x ^ 3)) := (Real.exp_log hx3_pos).symm
      _ ≤ Real.exp (Real.log (n / p)) := Real.exp_le_exp.mpr hlog_x3_le
      _ = n / p := Real.exp_log hnp_pos
  rw [div_pow] at hx3_le
  have hlp3_pos : 0 < (Real.log p) ^ 3 := pow_pos hlogp_pos 3
  have htmp : (Real.log n) ^ 3 * p ≤ (Real.log p) ^ 3 * n := by
    have hmulpos : 0 < (Real.log p) ^ 3 * p := mul_pos hlp3_pos hp_pos
    have h := mul_le_mul_of_nonneg_right hx3_le (le_of_lt hmulpos)
    have hL : ((Real.log n) ^ 3 / (Real.log p) ^ 3) * ((Real.log p) ^ 3 * p) =
        (Real.log n) ^ 3 * p := by field_simp [hlp3_pos.ne']
    have hR : (n / p) * ((Real.log p) ^ 3 * p) = (Real.log p) ^ 3 * n := by
      field_simp [hp_pos.ne']
    rwa [hL, hR] at h
  have hmulgoal : ((Real.log n) ^ 3 / n) * (n * p) ≤
      ((Real.log p) ^ 3 / p) * (n * p) := by
    rw [show (Real.log n) ^ 3 / n * (n * p) = (Real.log n) ^ 3 * p by
          field_simp [hn_pos.ne'],
        show (Real.log p) ^ 3 / p * (n * p) = (Real.log p) ^ 3 * n by
          field_simp [hp_pos.ne']]
    exact htmp
  exact le_of_mul_le_mul_right hmulgoal (mul_pos hn_pos hp_pos)

private lemma selectorProbability_prime_eq_z4m8p (γ : ℝ) (hγ : 0 < γ)
    {p : ℕ} (hp : Nat.Prime p) :
    (selectorProbability γ p : ℝ) =
      min 1 ((2 / Real.sqrt γ) * Real.sqrt ((Real.log (p : ℝ)) ^ 3 / (p : ℝ))) := by
  have hp_two : 2 ≤ p := hp.two_le
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp_two)
  have hp1 : 1 ≤ p := le_trans (by norm_num : 1 ≤ 2) hp_two
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp1)
  have hgpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  rw [selectorProbability_coe_z4m8p]
  rw [if_pos hp]
  congr 1
  rw [Real.sqrt_div (pow_nonneg hlogp_nonneg 3) γ,
      Real.sqrt_div (pow_nonneg hlogp_nonneg 3) (p : ℝ)]
  field_simp [hgpos.ne', hspos.ne']

private lemma selector_measure_pair_z4m8p (γ : ℝ) {p q : ℕ} (hpq : p ≠ q) :
    selectorMeasure γ {ω : ℕ → Bool | ω p = true ∧ ω q = true} =
      ENNReal.ofReal ((selectorProbability γ p : ℝ) * (selectorProbability γ q : ℝ)) := by
  have hset : {ω : ℕ → Bool | ω p = true ∧ ω q = true}
      = {ω : ℕ → Bool | ∀ t ∈ ({p, q} : Finset ℕ), ω t = true} := by
    ext ω
    constructor
    · rintro ⟨hp, hq⟩ t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro h
      exact ⟨h p (by simp), h q (by simp)⟩
  rw [hset, selector_joint γ ({p, q} : Finset ℕ)]
  rw [Finset.prod_pair hpq]
  rw [← ENNReal.ofReal_mul (selectorProbability_nonneg_z4m8p γ p)]

private lemma selector_measure_disjoint_pairs_z4m8p (γ : ℝ) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 2 * p < n) :
    selectorMeasure γ {ω : ℕ → Bool | ∀ p ∈ S, ω p = true ∧ ω (n - p) = true} =
      ∏ p ∈ S, ENNReal.ofReal ((selectorProbability γ p : ℝ) *
        (selectorProbability γ (n - p) : ℝ)) := by
  classical
  set T := S.biUnion (fun p => ({p, n - p} : Finset ℕ)) with hT
  have hdisj : Set.PairwiseDisjoint (↑S) (fun p => ({p, n - p} : Finset ℕ)) := by
    intro p hp q hq hpq
    change Disjoint ({p, n - p} : Finset ℕ) ({q, n - q} : Finset ℕ)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    have hp_lt := hS p hp
    have hq_lt := hS q hq
    rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2 <;> omega
  have hset : {ω : ℕ → Bool | ∀ p ∈ S, ω p = true ∧ ω (n - p) = true}
      = {ω : ℕ → Bool | ∀ t ∈ T, ω t = true} := by
    ext ω
    constructor
    · intro hω t ht
      rw [hT, Finset.mem_biUnion] at ht
      obtain ⟨p, hpS, ht⟩ := ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht
      · rw [ht]; exact (hω p hpS).1
      · rw [ht]; exact (hω p hpS).2
    · intro hω p hpS
      exact ⟨hω p (by rw [hT]; exact Finset.mem_biUnion.mpr ⟨p, hpS, by simp⟩),
        hω (n - p) (by rw [hT]; exact Finset.mem_biUnion.mpr ⟨p, hpS, by simp⟩)⟩
  rw [hset, selector_joint γ T]
  rw [hT, Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro p hpS
  have hp_ne : p ≠ n - p := by have := hS p hpS; omega
  rw [Finset.prod_pair hp_ne]
  exact (ENNReal.ofReal_mul (selectorProbability_nonneg_z4m8p γ p)).symm

private lemma selector_measure_no_pair_real_z4m8p (γ : ℝ) (n : ℕ) (E : Finset ℕ)
    (hE2 : ∀ p ∈ E, 2 * p < n) :
    (selectorMeasure γ).real {ω : ℕ → Bool |
      ∀ p ∈ E, ¬ (ω p = true ∧ ω (n - p) = true)} =
      ∏ p ∈ E, (1 - (selectorProbability γ p : ℝ) *
        (selectorProbability γ (n - p) : ℝ)) := by
  classical
  let μ := selectorMeasure γ
  haveI : IsProbabilityMeasure μ := by
    dsimp only [μ]
    unfold selectorMeasure
    infer_instance
  let U : ↥E → Set (ℕ → Bool) := fun p =>
    {ω : ℕ → Bool | ω (p : ℕ) = true ∧ ω (n - (p : ℕ)) = true}
  have hsingle_meas : ∀ q : ℕ, MeasurableSet {ω : ℕ → Bool | ω q = true} := by
    intro q
    change MeasurableSet ((fun f : ℕ → Bool => f q) ⁻¹' ({true} : Set Bool))
    exact measurable_pi_apply q MeasurableSet.of_discrete
  have hU_meas : ∀ p : ↥E, MeasurableSet (U p) := by
    intro p
    exact (hsingle_meas (p : ℕ)).inter (hsingle_meas (n - (p : ℕ)))
  have hpair_meas : ∀ p : ↥E, μ (U p) =
      ENNReal.ofReal ((selectorProbability γ (p : ℕ) : ℝ) *
        (selectorProbability γ (n - (p : ℕ)) : ℝ)) := by
    intro p
    have hpne : (p : ℕ) ≠ n - (p : ℕ) := by
      have := hE2 (p : ℕ) p.2
      omega
    have h := selector_measure_pair_z4m8p γ hpne
    dsimp only [μ, U]
    exact h
  have h_indep : ProbabilityTheory.iIndepSet U μ := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hU_meas]
    intro S
    have hset : (⋂ p ∈ S, U p) =
        {ω : ℕ → Bool | ∀ p ∈ S.image (fun p : ↥E => (p : ℕ)),
          ω p = true ∧ ω (n - p) = true} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_setOf_eq, U]
      constructor
      · intro hω p hp
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
        exact hω q hqS
      · intro hω q hqS
        exact hω (q : ℕ) (Finset.mem_image.mpr ⟨q, hqS, rfl⟩)
    rw [hset, selector_measure_disjoint_pairs_z4m8p γ n
      (S.image (fun p : ↥E => (p : ℕ))) ?_]
    · symm
      rw [Finset.prod_image (fun a ha b hb hab => Subtype.ext hab)]
      apply Finset.prod_congr rfl
      intro p hpS
      exact hpair_meas p
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hqS, rfl⟩ := hp
      exact hE2 (q : ℕ) q.2
  have hIndep := (ProbabilityTheory.iIndepSet_iff_iIndep U μ).1 h_indep
  have hcomp_meas : ∀ p : ↥E,
      @MeasurableSet (ℕ → Bool) (MeasurableSpace.generateFrom {U p}) (U p)ᶜ := by
    intro p
    exact (MeasurableSpace.measurableSet_generateFrom (s := {U p}) (Set.mem_singleton (U p))).compl
  have hcomp := hIndep.meas_iInter (s := fun p : ↥E => (U p)ᶜ) hcomp_meas
  have hset_compl : {ω : ℕ → Bool |
      ∀ p ∈ E, ¬ (ω p = true ∧ ω (n - p) = true)} =
      ⋂ p : ↥E, (U p)ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, U]
    constructor
    · intro h p
      exact h (p : ℕ) p.2
    · intro h p hp
      exact h ⟨p, hp⟩
  rw [hset_compl, measureReal_def, hcomp, ENNReal.toReal_prod]
  rw [← Finset.prod_coe_sort (s := E) (f := fun p : ℕ =>
    (1 - (selectorProbability γ p : ℝ) * (selectorProbability γ (n - p) : ℝ)))]
  apply Finset.prod_congr rfl
  intro p hp
  have hreal_U : μ.real (U p) =
      (selectorProbability γ (p : ℕ) : ℝ) *
        (selectorProbability γ (n - (p : ℕ)) : ℝ) := by
    rw [measureReal_def, hpair_meas p]
    exact ENNReal.toReal_ofReal (mul_nonneg
      (selectorProbability_nonneg_z4m8p γ (p : ℕ))
      (selectorProbability_nonneg_z4m8p γ (n - (p : ℕ))))
  have hc : (μ ((U p)ᶜ)).toReal =
      1 - (selectorProbability γ (p : ℕ) : ℝ) *
        (selectorProbability γ (n - (p : ℕ)) : ℝ) := by
    rw [← measureReal_def, measureReal_compl (hU_meas p), probReal_univ, hreal_U]
  exact hc

private lemma richEven_edges_exists_z4m8p (γ : ℝ) (hγ : 0 < γ) {n : ℕ}
    (hn : n ∈ richEven γ) (hX : 100 ≤ γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    ∃ E : Finset ℕ, (∀ p ∈ E, Nat.Prime p ∧ Nat.Prime (n - p) ∧
      2 * p < n ∧ 23 ≤ p) ∧
      γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 / 2 ≤ (E.card : ℝ) := by
  classical
  set P : Finset ℕ := (Finset.range (n + 1)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) with hP
  have hPcard : P.card = primePairs n := by rw [primePairs, hP]
  let X : ℝ := γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
  have hPgtR : 2 * X < (P.card : ℝ) := by
    dsimp only [X]
    have hr := hn.2.2
    rw [← hPcard] at hr
    calc 2 * (γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
        = 2 * γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
      _ < (P.card : ℝ) := hr
  set L := P.filter (fun p => 2 * p < n) with hL
  set R := P.filter (fun p => n < 2 * p) with hR
  set D := P.filter (fun p => 2 * p = n) with hD
  have hP_union : P = L ∪ (R ∪ D) := by
    ext p
    rw [hL, hR, hD]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : 2 * p < n
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : 2 * p = n
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
        · exact Or.inr (Or.inl ⟨hp, lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint L (R ∪ D) := by
    rw [Finset.disjoint_left]
    intro p hpL hpRD
    rw [hL, Finset.mem_filter] at hpL
    rw [Finset.mem_union] at hpRD
    rcases hpRD with hpR | hpD
    · rw [hR, Finset.mem_filter] at hpR
      omega
    · rw [hD, Finset.mem_filter] at hpD
      omega
  have hdisj2 : Disjoint R D := by
    rw [Finset.disjoint_left]
    intro p hpR hpD
    rw [hR, Finset.mem_filter] at hpR
    rw [hD, Finset.mem_filter] at hpD
    omega
  have hLR : L.card = R.card := by
    refine Finset.card_nbij' (fun p => n - p) (fun p => n - p) ?_ ?_ ?_ ?_
    · intro p hpL
      have hpL' : p ∈ L := by simpa using hpL
      rw [hL, Finset.mem_filter] at hpL'
      obtain ⟨hpP, hplt⟩ := hpL'
      rw [Finset.mem_coe, hR, Finset.mem_filter]
      rw [hP, Finset.mem_filter] at hpP
      obtain ⟨hp_range, hprimep, hprimeq⟩ := hpP
      have hp_le_n : p ≤ n := by
        rw [Finset.mem_range] at hp_range
        omega
      refine ⟨?_, ?_⟩
      · rw [hP, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (by dsimp only; omega), hprimeq, ?_⟩
        rw [show n - (n - p) = p by omega]
        exact hprimep
      · dsimp only; omega
    · intro p hpR
      have hpR' : p ∈ R := by simpa using hpR
      rw [hR, Finset.mem_filter] at hpR'
      obtain ⟨hpP, hpgt⟩ := hpR'
      rw [Finset.mem_coe, hL, Finset.mem_filter]
      rw [hP, Finset.mem_filter] at hpP
      obtain ⟨hp_range, hprimep, hprimeq⟩ := hpP
      have hp_le_n : p ≤ n := by
        rw [Finset.mem_range] at hp_range
        omega
      refine ⟨?_, ?_⟩
      · rw [hP, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (by dsimp only; omega), hprimeq, ?_⟩
        rw [show n - (n - p) = p by omega]
        exact hprimep
      · dsimp only; omega
    · intro p hpL
      have hpL' : p ∈ L := by simpa using hpL
      rw [hL, Finset.mem_filter] at hpL'
      have hpP := hpL'.1
      rw [hP, Finset.mem_filter] at hpP
      have hp_le_n : p ≤ n := by
        rw [Finset.mem_range] at hpP
        omega
      dsimp only; omega
    · intro p hpR
      have hpR' : p ∈ R := by simpa using hpR
      rw [hR, Finset.mem_filter] at hpR'
      have hpP := hpR'.1
      rw [hP, Finset.mem_filter] at hpP
      have hp_le_n : p ≤ n := by
        rw [Finset.mem_range] at hpP
        omega
      dsimp only; omega
  have hDcard : D.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hD, Finset.mem_filter] at ha hb
    omega
  have hcardP : P.card = L.card + R.card + D.card := by
    conv_lhs => rw [hP_union]
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    omega
  have hP_le_L : P.card ≤ 2 * L.card + 1 := by
    omega
  set E := L.filter (fun p => 23 ≤ p) with hE
  have hL_sub : L ⊆ E ∪ Finset.range 23 := by
    intro p hpL
    by_cases h23 : 23 ≤ p
    · exact Finset.mem_union_left _ (by rw [hE, Finset.mem_filter]; exact ⟨hpL, h23⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hL_le : L.card ≤ E.card + 23 := by
    calc L.card ≤ (E ∪ Finset.range 23).card := Finset.card_le_card hL_sub
      _ ≤ E.card + (Finset.range 23).card := Finset.card_union_le _ _
      _ = E.card + 23 := by rw [Finset.card_range]
  have hX100 : 100 ≤ X := hX
  have hE_lower : X / 2 ≤ (E.card : ℝ) := by
    have hL_ge : X - 1 / 2 ≤ (L.card : ℝ) := by
      have h1 : (P.card : ℝ) ≤ 2 * (L.card : ℝ) + 1 := by exact_mod_cast hP_le_L
      linarith
    have hL_card_le : (L.card : ℝ) ≤ (E.card : ℝ) + 23 := by exact_mod_cast hL_le
    dsimp only [X] at hX100 hL_ge ⊢
    linarith
  refine ⟨E, ?_, ?_⟩
  · intro p hpE
    rw [hE, Finset.mem_filter] at hpE
    obtain ⟨hpL, hp23⟩ := hpE
    rw [hL, Finset.mem_filter] at hpL
    obtain ⟨hpP, hp2lt⟩ := hpL
    rw [hP, Finset.mem_filter] at hpP
    obtain ⟨_, hprimep, hprimeq⟩ := hpP
    exact ⟨hprimep, hprimeq, hp2lt, hp23⟩
  · dsimp only [X] at hE_lower ⊢
    exact hE_lower

private lemma edge_weight_lower_z4m8p (γ : ℝ) (hγ : 0 < γ) {n p : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime (n - p))
    (h2p : 2 * p < n) (hp23 : 23 ≤ p)
    (hth : (2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ≤ 1) :
    ((2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))) ^ 2 ≤
      (selectorProbability γ p : ℝ) * (selectorProbability γ (n - p) : ℝ) := by
  have hp_le_n : p ≤ n := by omega
  have hq_le_n : n - p ≤ n := Nat.sub_le n p
  have hp23_real : (23 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp23
  have hp_le_n_real : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp_le_n
  have hq23_nat : 23 ≤ n - p := by
    have hpq : p < n - p := by omega
    omega
  have hq23_real : (23 : ℝ) ≤ ((n - p : ℕ) : ℝ) := by exact_mod_cast hq23_nat
  have hq_le_n_real : ((n - p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_le_n
  have hcube_p := log_cube_div_antitone_z4m8p hp23_real hp_le_n_real
  have hcube_q := log_cube_div_antitone_z4m8p hq23_real hq_le_n_real
  have hsqrt_p : Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ≤
      Real.sqrt ((Real.log (p : ℝ)) ^ 3 / (p : ℝ)) := Real.sqrt_le_sqrt hcube_p
  have hsqrt_q : Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ≤
      Real.sqrt ((Real.log ((n - p : ℕ) : ℝ)) ^ 3 / ((n - p : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt hcube_q
  have hcoef_nonneg : 0 ≤ 2 / Real.sqrt γ := by positivity
  have hT_nonneg : 0 ≤ (2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by positivity
  have hqp_ge : (2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ≤
      (selectorProbability γ p : ℝ) := by
    rw [selectorProbability_prime_eq_z4m8p γ hγ hp]
    exact le_min hth (mul_le_mul_of_nonneg_left hsqrt_p hcoef_nonneg)
  have hqq_ge : (2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ≤
      (selectorProbability γ (n - p) : ℝ) := by
    rw [selectorProbability_prime_eq_z4m8p γ hγ hq]
    exact le_min hth (mul_le_mul_of_nonneg_left hsqrt_q hcoef_nonneg)
  have hT2 : ((2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))) ^ 2 =
      ((2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))) *
      ((2 / Real.sqrt γ) *
      Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))) := by ring
  rw [hT2]
  exact mul_le_mul hqp_ge hqq_ge hT_nonneg (le_trans hT_nonneg hqp_ge)

private lemma selector_eventually_small_z4m8p (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (4 / γ) * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) < 1 ∧
      (100 : ℝ) ≤ γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have ht3 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) Filter.atTop (nhds (0 : ℝ)) :=
    (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
  have ht2 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) Filter.atTop (nhds (0 : ℝ)) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, (4 / γ) * ((Real.log x) ^ 3 / x) < 1 := by
    have hlim : Filter.Tendsto (fun x : ℝ => (4 / γ) * ((Real.log x) ^ 3 / x))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using ht3.const_mul (4 / γ)
    exact hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 2 / x < γ / 100 :=
    ht2.eventually (Iio_mem_nhds (div_pos hγ (by norm_num : (0 : ℝ) < 100)))
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (3 : ℝ) ≤ x := Filter.eventually_ge_atTop 3
  have hreal : ∀ᶠ x : ℝ in Filter.atTop,
      (4 / γ) * ((Real.log x) ^ 3 / x) < 1 ∧
        (Real.log x) ^ 2 / x < γ / 100 ∧ (3 : ℝ) ≤ x :=
    h1.and (h2.and h3)
  have hnat := hreal.natCast_atTop
  filter_upwards [hnat] with n hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  refine ⟨hn1, ?_⟩
  have hn3_le : (3 : ℝ) ≤ (n : ℝ) := hn3
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn_gt1 : 1 < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hl2_pos : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos hlog_pos 2
  have h100 : 100 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < γ := by
    have hm := mul_lt_mul_of_pos_left hn2 (by norm_num : (0 : ℝ) < 100)
    have hR : 100 * (γ / 100) = γ := by ring
    rwa [hR] at hm
  have hγn : 100 * (Real.log (n : ℝ)) ^ 2 < γ * (n : ℝ) := by
    have hm := mul_lt_mul_of_pos_right h100 hn_pos
    have hL : (100 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) * (n : ℝ) =
        100 * (Real.log (n : ℝ)) ^ 2 := by
      field_simp [hn_pos.ne']
    rwa [hL] at hm
  rw [le_div_iff₀ hl2_pos]
  linarith

private lemma exp_neg_two_log_le_pow_z4m8p {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-2 * Real.log (n : ℝ)) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have h1 : Real.exp (-2 * Real.log (n : ℝ)) = (n : ℝ) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  rw [h1]
  have h2 : (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have h4 : (2 * (n : ℝ)) ^ (-(3 : ℝ) / 2) ≤
      ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_nonpos (x := (n : ℝ) + 1) (by positivity) ?_ (by norm_num)
    linarith
  have hmul : (2 * (n : ℝ)) ^ (-(3 : ℝ) / 2) =
      (2 : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos)]
  have hcoeff : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hzero : ((3 : ℝ) / 2) + (-(3 : ℝ) / 2) = 0 := by norm_num
    rw [hzero, Real.rpow_zero]
  calc (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := h2
    _ = (2 : ℝ) ^ ((3 : ℝ) / 2) *
          ((2 : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
          rw [← mul_assoc, hcoeff, one_mul]
    _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 * (n : ℝ)) ^ (-(3 : ℝ) / 2) := by rw [hmul]
    _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
          gcongr


/-- LEAF. P0098 page 166 eq. 3.3.
Disjoint off diagonal prime pairs give the power tail bound.
The constant absorbs the finite initial range and the shift of the index by one. -/
theorem selector_failure_bound (γ : ℝ) (hγ : 0 < γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      selectorMeasure γ {ω | n ∈ richEven γ ∧
        ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n} ≤
      ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2)) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (selector_eventually_small_z4m8p γ hγ)
  let N' := max N 1
  have hN'1 : 1 ≤ N' := le_max_right N 1
  have hN'all : ∀ n ≥ N', (4 / γ) * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) < 1 ∧
      (100 : ℝ) ≤ γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    intro n hn
    exact hN n (le_trans (le_max_left N 1) hn)
  let K : ℝ := max ((2 : ℝ) ^ ((3 : ℝ) / 2)) ((N' : ℝ) ^ ((3 : ℝ) / 2))
  have hKnonneg : 0 ≤ K :=
    le_trans (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2)) (le_max_left _ _)
  refine ⟨K, hKnonneg, ?_⟩
  intro n
  haveI : IsProbabilityMeasure (selectorMeasure γ) := by
    unfold selectorMeasure
    infer_instance
  by_cases hnrich : n ∈ richEven γ
  · by_cases hnN : N' ≤ n
    · obtain ⟨hn_small, hn_X⟩ := hN'all n hnN
      obtain ⟨E, hEgood, hEcard⟩ := richEven_edges_exists_z4m8p γ hγ hnrich hn_X
      have hn_gt2 : 2 < n := hnrich.2.1
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_gt1 : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := le_of_lt hlog_pos
      have harg_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
      let T : ℝ := (2 / Real.sqrt γ) *
        Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))
      have hT2_eq : T ^ 2 = (4 / γ) * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by
        dsimp only [T]
        rw [mul_pow, div_pow, Real.sq_sqrt harg_nonneg, Real.sq_sqrt hγ.le]
        norm_num
      have hT2_lt : T ^ 2 < 1 := by
        rw [hT2_eq]
        exact hn_small
      have hT_le_one : T ≤ 1 := by
        by_contra h
        have h1 : 1 < T := not_le.mp h
        have h2 : (1 : ℝ) ^ 2 < T ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (n := 2) (by norm_num)
        rw [one_pow] at h2
        linarith
      have hsubset : {ω : ℕ → Bool | n ∈ richEven γ ∧
          ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n} ⊆
          {ω : ℕ → Bool | ∀ p ∈ E, ¬ (ω p = true ∧ ω (n - p) = true)} := by
        intro ω hω p hpE
        obtain ⟨hpprime, hqprime, h2p, _hp23⟩ := hEgood p hpE
        intro hboth
        apply hω.2
        refine ⟨p, ⟨hpprime, hboth.1⟩, n - p, ⟨hqprime, hboth.2⟩, ?_⟩
        omega
      have hreal_meas := selector_measure_no_pair_real_z4m8p γ n E
        (fun p hp => (hEgood p hp).2.2.1)
      have hp_unit : ∀ p ∈ E,
          0 ≤ (selectorProbability γ p : ℝ) * (selectorProbability γ (n - p) : ℝ) ∧
            (selectorProbability γ p : ℝ) * (selectorProbability γ (n - p) : ℝ) ≤ 1 := by
        intro p hpE
        have h1n := selectorProbability_nonneg_z4m8p γ p
        have h1o := selectorProbability_le_one_z4m8p γ p
        have h2n := selectorProbability_nonneg_z4m8p γ (n - p)
        have h2o := selectorProbability_le_one_z4m8p γ (n - p)
        exact ⟨mul_nonneg h1n h2n, mul_le_one₀ h1o h2n h2o⟩
      have hcalc : (γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 / 2) * T ^ 2 =
          2 * Real.log (n : ℝ) := by
        rw [hT2_eq]
        have hl2ne : (Real.log (n : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hlog_pos.ne'
        field_simp [hγ.ne', hn_pos.ne', hlog_pos.ne', hl2ne]
        try ring
      have hprod_bound : ∏ p ∈ E, (1 - (selectorProbability γ p : ℝ) *
          (selectorProbability γ (n - p) : ℝ)) ≤
          Real.exp (-2 * Real.log (n : ℝ)) := by
        have hzero := Sampling124.zero_success_product E
          (fun p : ℕ => (selectorProbability γ p : ℝ) *
            (selectorProbability γ (n - p) : ℝ)) hp_unit
        refine hzero.trans (Real.exp_le_exp.mpr ?_)
        have hterm : ∀ p ∈ E, T ^ 2 ≤
            (selectorProbability γ p : ℝ) * (selectorProbability γ (n - p) : ℝ) := by
          intro p hpE
          obtain ⟨hpprime, hqprime, h2p, hp23⟩ := hEgood p hpE
          exact edge_weight_lower_z4m8p γ hγ hpprime hqprime h2p hp23
            (by simpa only [T] using hT_le_one)
        have hsum_ge : 2 * Real.log (n : ℝ) ≤
            ∑ p ∈ E, (selectorProbability γ p : ℝ) * (selectorProbability γ (n - p) : ℝ) := by
          calc 2 * Real.log (n : ℝ)
              = (γ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 / 2) * T ^ 2 := hcalc.symm
            _ ≤ (E.card : ℝ) * T ^ 2 :=
                mul_le_mul_of_nonneg_right hEcard (sq_nonneg T)
            _ = ∑ p ∈ E, T ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p ∈ E, (selectorProbability γ p : ℝ) *
                  (selectorProbability γ (n - p) : ℝ) :=
                Finset.sum_le_sum hterm
        linarith
      have hset_meas_bound : selectorMeasure γ {ω : ℕ → Bool | n ∈ richEven γ ∧
          ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n} ≤
          ENNReal.ofReal (Real.exp (-2 * Real.log (n : ℝ))) := by
        calc selectorMeasure γ {ω : ℕ → Bool | n ∈ richEven γ ∧
              ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n}
            ≤ selectorMeasure γ {ω : ℕ → Bool |
                ∀ p ∈ E, ¬ (ω p = true ∧ ω (n - p) = true)} := measure_mono hsubset
          _ = ENNReal.ofReal ((selectorMeasure γ).real {ω : ℕ → Bool |
                ∀ p ∈ E, ¬ (ω p = true ∧ ω (n - p) = true)}) := by
                rw [ofReal_measureReal]
          _ = ENNReal.ofReal (∏ p ∈ E, (1 - (selectorProbability γ p : ℝ) *
                (selectorProbability γ (n - p) : ℝ))) := by rw [hreal_meas]
          _ ≤ ENNReal.ofReal (Real.exp (-2 * Real.log (n : ℝ))) :=
                ENNReal.ofReal_le_ofReal hprod_bound
      refine hset_meas_bound.trans (ENNReal.ofReal_le_ofReal ?_)
      have hn1 : 1 ≤ n := by omega
      have hK_left : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ K := le_max_left _ _
      calc Real.exp (-2 * Real.log (n : ℝ))
          ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) :=
            exp_neg_two_log_le_pow_z4m8p hn1
        _ ≤ K * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right hK_left ?_
            positivity
    · have hn_lt : n < N' := lt_of_not_ge hnN
      have hmeasure_le_one : selectorMeasure γ {ω : ℕ → Bool | n ∈ richEven γ ∧
          ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n} ≤ 1 := by
        have hsub : selectorMeasure γ {ω : ℕ → Bool | n ∈ richEven γ ∧
            ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n} ≤
            selectorMeasure γ Set.univ :=
          measure_mono (subset_univ _)
        simpa using hsub
      refine hmeasure_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hn1_le_nat : n + 1 ≤ N' := by omega
      have hn1_le : ((n : ℝ) + 1) ≤ (N' : ℝ) := by exact_mod_cast hn1_le_nat
      have hNpos : 0 < (N' : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN'1)
      have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
      have hpow_le : (N' : ℝ) ^ (-(3 : ℝ) / 2) ≤ ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hn1_pos hn1_le (by norm_num)
      have hNpow : (N' : ℝ) ^ ((3 : ℝ) / 2) * (N' : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hNpos]
        have hzero : ((3 : ℝ) / 2) + (-(3 : ℝ) / 2) = 0 := by norm_num
        rw [hzero, Real.rpow_zero]
      have hK_right : (N' : ℝ) ^ ((3 : ℝ) / 2) ≤ K := le_max_right _ _
      have hone_le : (1 : ℝ) ≤ K * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
        calc 1 = (N' : ℝ) ^ ((3 : ℝ) / 2) * (N' : ℝ) ^ (-(3 : ℝ) / 2) := hNpow.symm
          _ ≤ K * ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
              gcongr
      exact hone_le
  · have hempty : {ω : ℕ → Bool | n ∈ richEven γ ∧
        ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n} = ∅ := by
      ext ω
      simp [hnrich]
    rw [hempty]
    simp

/-- P0098 page 166, the expectation display after eq. 3.3.
CONDITIONAL ON selector_failure_bound. The summation step reuses Sampling124. -/
theorem selector_misses (γ : ℝ) (hγ : 0 < γ) :
    (∑' n : ℕ, selectorMeasure γ {ω | n ∈ richEven γ ∧
      ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n}) ≠ ⊤ := by
  obtain ⟨K, _, hK⟩ := selector_failure_bound γ hγ
  exact Sampling124.failure_mass_finite _ _ K hK

/-- The exact random_model statement assembled from the two smaller sampling leaves.
CONDITIONAL ON selector_sparse and selector_misses. -/
theorem random_model_assembled (γ : ℝ) (hγ : 0 < γ) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂μ, (coinSet ω).Infinite ∧ ∃ η : ℝ, 0 < η ∧
        ∀ x : ℝ, 2 ≤ x → (count (coinSet ω) x : ℝ) ≤
          η * Real.sqrt (x * Real.log x)) ∧
      (∑' n : ℕ, μ {ω | n ∈ richEven γ ∧
        ¬ ∃ p ∈ coinSet ω, ∃ q ∈ coinSet ω, p + q = n}) ≠ ⊤ := by
  refine ⟨selectorMeasure γ, ?_, selector_sparse γ hγ, selector_misses γ hγ⟩
  unfold selectorMeasure
  infer_instance

example : type_of% random_model = type_of% random_model_assembled := rfl

end LeanLab.GoldbachAverage.Decomp287a

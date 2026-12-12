/-
P0069 pages 24, 41 and 42. Checked leaves for the upper sifted construction.
The three taper and cutoff declarations retain their original text here.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.Decomp529a
import LeanLab.BHP1997.T131DiscardedSplit1208
import LeanLab.BHP1997.T131SixPrimeChar1208
import Mathlib.NumberTheory.Harmonic.Bounds

namespace LeanLab.BHP1997.Decomp312bFeed1122
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- For large `x` the left end of I1 is at least 3x/4. PROVED. -/
theorem t131_eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- A prime at least the cutoff passes the basic sieve. PROVED. -/
theorem t131_siftedWeight_prime {k z : ℕ} (hk : k.Prime) (hz : z ≤ k) :
    siftedWeight k z = 1 := by
  unfold siftedWeight
  exact if_pos (Or.inr (by rw [hk.minFac_eq]; exact hz))

/-- For large `x` the sieve cutoff exp(log^(9/10) x), rounded up, is below 3x/4. PROVED. -/
theorem t131_eventually_cutoff_le :
    ∀ᶠ x : ℝ in atTop, (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) < 3 / 4 * x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1024 : ℝ),
    eventually_ge_atTop (4 : ℝ)] with x hL hx4
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by linarith
  have h10 : (2 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have h9 : 1 ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hsplit : L = L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hgap : L ^ (9 / 10 : ℝ) ≤ L - 1 := by
    have : L ^ (9 / 10 : ℝ) * 2 ≤ L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left h10 (by linarith)
    linarith
  have hexp : Real.exp (L ^ (9 / 10 : ℝ)) ≤ x / 2 := by
    calc Real.exp (L ^ (9 / 10 : ℝ)) ≤ Real.exp (L - 1) := Real.exp_le_exp.mpr hgap
      _ = x / Real.exp 1 := by rw [Real.exp_sub, hLdef, Real.exp_log hx0]
      _ ≤ x / 2 := by
          apply div_le_div_of_nonneg_left hx0.le (by norm_num)
          have := Real.add_one_le_exp (1 : ℝ); linarith
  have hc := Nat.ceil_lt_add_one (Real.exp_pos (L ^ (9 / 10 : ℝ))).le
  linarith

end LeanLab.BHP1997.Decomp312bFeed1122

namespace LeanLab.BHP1997.Task792UpperSupply

open Classical Complex Decomp529a DecompC165b Decomp312a Decomp312c Decomp132
open MinorantDefs1208 Task308 MeasureTheory Set T131DiscardedSplit1208 Filter
open scoped BigOperators Topology

/-- LEAF. P0069 page 42, the displayed discarded C5 integral.
The printed bound of one millionth fails for the literal region. Class EASY. -/
theorem page42_printed_bound_false : ¬ upperFiveIntegral < 1 / 10 ^ 6 := by
  exact not_lt_of_ge
    ((by norm_num : (1 : ℝ) / 10 ^ 6 ≤ 432 / 244140625).trans
      upper_five_integral_exact_volume_bounds.1)

/-- LEAF. P0069 page 42, the displayed discarded C5 integral.
The corrected bound of two millionths suffices for the upper density budget. Class MEDIUM. -/
theorem page42_integral_bound : upperFiveIntegral < 2 / 10 ^ 6 := by
  let good := upperFiveRegion ∩ {a : Fin 5 → ℝ | 1 - ∑ i, a i ≤ 0.175}
  let simplex := {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ ∑ i, g i ≤ 0.05}
  let shift : Fin 5 → ℝ := ![-0.03, 0, 0, 0, 0]
  have hs : (∑ i, shift i) = -0.03 := by norm_num [shift, Fin.sum_univ_succ]
  have hsimplex : MeasurableSet simplex := by
    simp only [simplex, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i : Fin 5 =>
      measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le
        (show Measurable (fun g : Fin 5 → ℝ => ∑ i, g i) by fun_prop) measurable_const)
  have hgap : Measurable upperFiveGaps := by unfold upperFiveGaps; fun_prop
  have hshift : Measurable (fun g : Fin 5 → ℝ => shift + g) := measurable_const.add measurable_id
  have hpre : good = upperFiveGaps ⁻¹' ((fun g => shift + g) ⁻¹' simplex) := by
    ext a
    change (a ∈ upperFiveRegion ∧ 1 - ∑ i, a i ≤ 0.175) ↔
      (∀ i, 0 ≤ (shift + upperFiveGaps a) i) ∧ ∑ i, (shift + upperFiveGaps a) i ≤ 0.05
    have h0 : upperFiveGaps a 0 = 6 * ((∑ i, a i) - 0.82) := rfl
    have hsum : (∑ i, (shift + upperFiveGaps a) i) = -0.03 + ∑ i, upperFiveGaps a i := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hs]
    rw [hsum]
    constructor
    · rintro ⟨ha, hcap⟩
      have ⟨hnonneg, hbudget, _, _⟩ := upper_five_geometry ha
      refine ⟨fun i => ?_, by linarith⟩
      fin_cases i
      · change 0 ≤ -0.03 + upperFiveGaps a 0
        linarith
      · simpa [shift, Pi.add_apply] using hnonneg (1 : Fin 5)
      · simpa [shift, Pi.add_apply] using hnonneg (2 : Fin 5)
      · simpa [shift, Pi.add_apply] using hnonneg (3 : Fin 5)
      · simpa [shift, Pi.add_apply] using hnonneg (4 : Fin 5)
    · rintro ⟨hnonneg, hbudget⟩
      have hfirst := hnonneg 0
      change 0 ≤ -0.03 + upperFiveGaps a 0 at hfirst
      have hg : ∀ i, 0 ≤ upperFiveGaps a i := by
        intro i
        fin_cases i
        · change 0 ≤ upperFiveGaps a 0
          linarith
        · simpa [shift, Pi.add_apply] using hnonneg (1 : Fin 5)
        · simpa [shift, Pi.add_apply] using hnonneg (2 : Fin 5)
        · simpa [shift, Pi.add_apply] using hnonneg (3 : Fin 5)
        · simpa [shift, Pi.add_apply] using hnonneg (4 : Fin 5)
      exact ⟨upper_five_geometry_converse a hg (by linarith) (by linarith), by linarith⟩
  have hmeas : MeasurableSet good := by
    rw [hpre]
    exact (hsimplex.preimage hshift).preimage hgap
  have hvGood : volume good = ENNReal.ofReal ((0.05 : ℝ) ^ 5 / 86400) := by
    rw [hpre, ← Measure.map_apply hgap (hsimplex.preimage hshift), upper_five_gap_map,
      Measure.smul_apply, smul_eq_mul, measure_preimage_add,
      nonnegative_simplex_five_volume _ (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hsub : good ⊆ upperFiveRegion := inter_subset_left
  have hvRegion := upper_five_region_volume_exact
  have hbRegion : volume upperFiveRegion < ⊤ := by rw [hvRegion]; exact ENNReal.ofReal_lt_top
  have hrealGood : volume.real good = (0.05 : ℝ) ^ 5 / 86400 := by
    rw [measureReal_def, hvGood, ENNReal.toReal_ofReal (by norm_num)]
  have hrealRegion : volume.real upperFiveRegion = (0.08 : ℝ) ^ 5 / 86400 := by
    rw [measureReal_def, hvRegion, ENNReal.toReal_ofReal (by norm_num)]
  have hfirm {a : Fin 5 → ℝ} (ha : a ∈ good) :
      ‖(∏ i, a i)⁻¹ * (1 - ∑ i, a i)⁻¹‖ ≤ (0.125 * 0.175 ^ 5 : ℝ)⁻¹ := by
    obtain ⟨_, _, hr, htail⟩ := upper_five_geometry ha.1
    let b : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) a (1 - ∑ i, a i)
    have hsum : ∑ i, b i = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [b, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hpos : ∀ i, 0 ≤ b i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [b, Fin.snoc_last] using (show 0 ≤ 1 - ∑ j, a j by linarith)
      · simpa only [b, Fin.snoc_castSucc] using (show 0 ≤ a j by linarith [(hr j).1])
    have hcap : ∀ i, b i ≤ 0.175 := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact ha.2
      · have horder : a j ≤ a 4 := by
          rcases ha.1 with ⟨h01, h12, h23, h34, _, _, _, _⟩
          fin_cases j
          · exact h01.trans (h12.trans (h23.trans h34))
          · exact h12.trans (h23.trans h34)
          · exact h23.trans h34
          · exact h34
          · exact le_rfl
        simpa only [b, Fin.snoc_castSucc] using horder.trans (ha.1.2.2.2.2.1.trans ha.2)
    have hp := one_sub_sum_le_prod Finset.univ (fun i => b i / 0.175)
      (fun i _ => div_nonneg (hpos i) (by norm_num))
      (fun i _ => (div_le_one (by norm_num)).2 (hcap i))
    have hdeficit : (∑ i : Fin 6, (1 - b i / 0.175)) = 6 - 1 / 0.175 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
      norm_num
    rw [hdeficit, Finset.prod_div_distrib] at hp
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    have hprod : (0.125 * 0.175 ^ 5 : ℝ) ≤ ∏ i, b i := by
      have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.175 ^ 6)).1 hp
      norm_num at h ⊢
      exact h
    rw [Fin.prod_univ_castSucc] at hprod
    simp only [b, Fin.snoc_castSucc, Fin.snoc_last] at hprod
    have hf : (0 : ℝ) < (∏ i, a i) * (1 - ∑ i, a i) :=
      lt_of_lt_of_le (by norm_num) hprod
    rw [← mul_inv, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hf.le)]
    exact inv_anti₀ (by norm_num) hprod
  have hgood := norm_setIntegral_le_of_norm_le_const
    ((measure_mono hsub).trans_lt hbRegion) (fun _ ha => hfirm ha)
  have hrest := norm_setIntegral_le_of_norm_le_const
    ((measure_mono (sdiff_subset : upperFiveRegion \ good ⊆ upperFiveRegion)).trans_lt hbRegion)
    (fun _ ha => upper_five_integrand_bound ha.1)
  rw [hrealGood] at hgood
  rw [measureReal_sdiff hsub hmeas hbRegion.ne, hrealRegion, hrealGood,
    setIntegral_sdiff hmeas upper_five_integrable hsub] at hrest
  have hgood' := (le_abs_self _).trans hgood
  have hrest' := (le_abs_self _).trans hrest
  unfold upperFiveIntegral
  norm_num at hgood' hrest' ⊢
  linarith

/-- LEAF. P0069 pages 41 and 42, Lemma 28 and display 4.25.
A discarded C5 sum is bounded by the divisor count. Class MEDIUM. -/
theorem discarded_c5_divisor_bound :
    type_of% T131DiscardedSplit1208.leaf_discarded_c5_divisor_bound := by
  classical
  intro D hD x k
  let cut : (Fin 6 → ℕ) → Fin 6 → ℝ := fun n i =>
    if i = Fin.last 5 then (n 4 : ℝ) else (n i : ℝ)
  let exponent (n : Fin 6 → ℕ) (i : Fin 5) := Real.log (n i.castSucc : ℝ) / Real.log x
  let weight (n : Fin 6 → ℕ) : ℝ :=
    (-1 : ℝ) ^ (5 : ℕ) * ∏ i, roughIndicator (n i) ⌈cut n i⌉₊
  let tuples := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => ∏ i, n i = k ∧ D (exponent n))
  let support := tuples.filter (fun n => weight n ≠ 0)
  let leadingProduct (n : Fin 6 → ℕ) := ∏ i : Fin 5, n i.castSucc
  have hsum : (∑ n ∈ support, weight n) = ∑ n ∈ tuples, weight n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro n hn hout
    by_contra hnonzero
    exact hout (Finset.mem_filter.mpr ⟨hn, hnonzero⟩)
  have hfact (n : Fin 6 → ℕ) (hn : n ∈ support) :
      leadingProduct n * n (Fin.last 5) = k ∧
      (∀ i : Fin 5, (n i.castSucc).Prime) ∧
      Monotone (fun i : Fin 5 => n i.castSucc) ∧ k ≠ 0 := by
    obtain ⟨ht, hw⟩ := Finset.mem_filter.mp hn
    obtain ⟨hdiv, hprod, hregion⟩ := Finset.mem_filter.mp ht
    have hdvd (i : Fin 6) := Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hdiv i)
    have hnpos (i : Fin 6) : 0 < n i :=
      Nat.pos_of_dvd_of_pos (hdvd i).1 (Nat.pos_of_ne_zero (hdvd i).2)
    have hr : exponent n ∈ upperFiveRegion := hD _ hregion
    have hlow (i : Fin 5) : 0.1 ≤ exponent n i := ((upper_five_geometry hr).2.2.1 i).1
    have hlog (i : Fin 5) : 0 ≤ Real.log (n i.castSucc : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hnpos i.castSucc)
    have hx : 0 < Real.log x := by
      by_contra! h
      have hbad : exponent n 0 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (hlog 0) h
      linarith [hlow 0]
    refine ⟨?_, ?_, ?_, (hdvd 0).2⟩
    · rwa [Fin.prod_univ_castSucc] at hprod
    · intro i
      have hne : n i.castSucc ≠ 1 := by
        intro heq
        have hi := hlow i
        simp [exponent, heq] at hi
        norm_num at hi
      have hh : roughIndicator (n i.castSucc) ⌈cut n i.castSucc⌉₊ ≠ 0 := by
        intro hz
        have hp : (∏ j : Fin 6, roughIndicator (n j) ⌈cut n j⌉₊) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i.castSucc) hz
        exact hw (by simp [weight, hp])
      have hcutValue : cut n i.castSucc = (n i.castSucc : ℝ) := by
        exact ite_eq_right (Fin.castSucc_ne_last i)
      have hcut : n i.castSucc ≤ (n i.castSucc).minFac := by
        by_contra hsmall
        apply hh
        rw [hcutValue, Nat.ceil_natCast, roughIndicator]
        exact ite_eq_right (not_or_intro hne hsmall)
      have hn2 : 2 ≤ n i.castSucc := by
        have hn1 := hnpos i.castSucc
        omega
      exact Nat.prime_def_minFac.mpr ⟨hn2, (Nat.minFac_le (hnpos i.castSucc)).antisymm hcut⟩
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hstep : exponent n i.castSucc ≤ exponent n i.succ := by
        rcases hr with ⟨h01, h12, h23, h34, _, _, _, _⟩
        fin_cases i
        · exact h01
        · exact h12
        · exact h23
        · exact h34
      have hle := (div_le_div_iff_of_pos_right hx).mp hstep
      exact_mod_cast (Real.log_le_log_iff
        (by exact_mod_cast hnpos i.castSucc.castSucc)
        (by exact_mod_cast hnpos i.succ.castSucc)).mp hle
  have hcanonical (n : Fin 6 → ℕ) (hn : n ∈ support) :
      List.ofFn (fun i : Fin 5 => n i.castSucc) = (leadingProduct n).primeFactorsList := by
    have ⟨_, hp, hmono, _⟩ := hfact n hn
    refine List.Perm.eq_of_pairwise (le := (· ≤ · : ℕ → ℕ → Prop))
      (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂) ?_ ?_
      (Nat.primeFactorsList_unique List.prod_ofFn ?_)
    · exact List.pairwise_ofFn.mpr (fun i j h => hmono h.le)
    · exact (Nat.primeFactorsList_sorted _).pairwise
    · intro p hp'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp'
      exact hp i
  have hcard : support.card ≤ k.divisors.card := by
    refine Finset.card_le_card_of_injOn leadingProduct ?_ ?_
    · intro n hn
      have ⟨heq, _, _, hk⟩ := hfact n hn
      exact Nat.mem_divisors.mpr ⟨⟨_, heq.symm⟩, hk⟩
    · intro n hn m hm heq
      have ⟨hnk, hnPrime, _, _⟩ := hfact n hn
      have ⟨hmk, _, _, _⟩ := hfact m hm
      have hlead : (fun i : Fin 5 => n i.castSucc) = (fun i : Fin 5 => m i.castSucc) := by
        apply List.ofFn_injective
        rw [hcanonical n hn, hcanonical m hm, heq]
      have hpos : 0 < leadingProduct n := Finset.prod_pos (fun i _ => (hnPrime i).pos)
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hlead j) i
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hnk, heq, hmk]
  change |∑ n ∈ tuples, weight n| ≤ (k.divisors.card : ℝ)
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ n ∈ support, |weight n|) ≤ ∑ _n ∈ support, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      dsimp only [weight]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      apply Finset.prod_le_one₀
      · intro i _
        positivity
      · intro i _
        rw [abs_of_nonneg (roughIndicator_mem _ _).1]
        exact (roughIndicator_mem _ _).2
    _ = (support.card : ℝ) := by simp
    _ ≤ (k.divisors.card : ℝ) := by exact_mod_cast hcard

/-- LEAF. P0069 pages 41 and 42, Lemma 28 and the five dimensional density
integral. On the discarded region the rough last factor is prime. Class MEDIUM. -/
theorem c5_last_factor_prime (x : ℝ) (k : ℕ) (n : Fin 6 → ℕ) (hx : 1 < x)
    (hkLo : x ^ (9 / 10 : ℝ) < (k : ℝ)) (hkHi : (k : ℝ) ≤ x)
    (hn : ∀ i, 0 < n i) (hprod : ∏ i, n i = k)
    (hregion : (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∈ upperFiveRegion)
    (hrough : roughIndicator (n (Fin.last 5)) (n 4) = 1) :
    (n (Fin.last 5)).Prime := by
  let a (i : Fin 5) := Real.log (n i.castSucc : ℝ) / Real.log x
  have ha : a ∈ upperFiveRegion := hregion
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hk0 : (0 : ℝ) < k := (Real.rpow_pos_of_pos hx0 _).trans hkLo
  have hlogLower : 9 / 10 * Real.log x < Real.log k := by
    have ht := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hkLo
    rwa [Real.log_rpow hx0] at ht
  have hlogUpper : Real.log k ≤ Real.log x := Real.log_le_log hk0 hkHi
  have hprodR : (∏ i, (n i : ℝ)) = (k : ℝ) := by exact_mod_cast hprod
  have hlogProd : Real.log (k : ℝ) =
      (∑ i : Fin 5, Real.log (n i.castSucc : ℝ)) + Real.log (n (Fin.last 5) : ℝ) := by
    rw [← hprodR, Real.log_prod, Fin.sum_univ_castSucc]
    intro i _
    exact_mod_cast (hn i).ne'
  have hsum : (∑ i, a i) * Real.log x = ∑ i : Fin 5, Real.log (n i.castSucc : ℝ) := by
    simp only [a, ← Finset.sum_div]
    exact div_mul_cancel₀ _ hL.ne'
  have hlast : Real.log (n (Fin.last 5) : ℝ) < 0.18 * Real.log x := by
    have hcut : 1 - ∑ i, a i < 0.18 := ha.2.2.2.2.2.1
    have hbound := mul_lt_mul_of_pos_right hcut hL
    rw [sub_mul, one_mul, hsum] at hbound
    linarith only [hbound, hlogProd, hlogUpper]
  have hnlast : n (Fin.last 5) ≠ 1 := by
    intro h1
    simp only [h1, Nat.cast_one, Real.log_one, add_zero] at hlogProd
    have hsumLe : (∑ i, a i) ≤ 0.9 := by
      linarith only [(upper_five_geometry ha).2.2.2]
    have hbound := mul_le_mul_of_nonneg_right hsumLe hL.le
    rw [hsum, ← hlogProd] at hbound
    linarith only [hlogLower, hbound]
  have hcut : n 4 ≤ (n (Fin.last 5)).minFac := by
    by_contra hsmall
    unfold roughIndicator at hrough
    rw [ite_eq_right (not_or_intro hnlast hsmall)] at hrough
    norm_num at hrough
  have h4 : 0.15 ≤ a 4 := by
    rcases ha with ⟨h01, h12, h23, h34, _, _, hs, _⟩
    linarith only [h01, h12, h23, h34, hs]
  have hlog4 := mul_le_mul_of_nonneg_right h4 hL.le
  change 0.15 * Real.log x ≤ Real.log (n 4 : ℝ) / Real.log x * Real.log x at hlog4
  rw [div_mul_cancel₀ _ hL.ne'] at hlog4
  by_contra hnotPrime
  have hsq : n 4 ^ 2 ≤ n (Fin.last 5) :=
    (pow_le_pow_left' hcut 2).trans (Nat.minFac_sq_le_self (hn _) hnotPrime)
  have hsqR : (n 4 : ℝ) ^ (2 : ℕ) ≤ n (Fin.last 5) := by exact_mod_cast hsq
  have h4pos : (0 : ℝ) < n 4 := by exact_mod_cast hn 4
  have hlogSq := Real.log_le_log (pow_pos h4pos _) hsqR
  rw [Real.log_pow] at hlogSq
  change (2 : ℝ) * Real.log (n 4 : ℝ) ≤ Real.log (n (Fin.last 5) : ℝ) at hlogSq
  linarith only [hlast, hlog4, hlogSq, hL]

/-- LEAF. P0069 page 42, auxiliary bound for one ordered seven dimensional
envelope. The input is a pointwise bound for the Buchstab ratio.
Class MEDIUM. -/
theorem c7_ordered_envelope_bound (ω : ℝ → ℝ) (M : ℝ)
    (hM : ∀ u ∈ Icc (1 : ℝ) 3, |u * ω u| ≤ M) :
    |∫ a in orderedSevenRegion,
      ω ((1 - ∑ i, a i) / a 6) / ((∏ i, a i) * a 6)| ≤ M / 158760 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 (by norm_num))
  have hvolume := ordered_seven_region_volume_exact
  have hfinite : volume orderedSevenRegion < ⊤ := by
    rw [hvolume]
    exact ENNReal.ofReal_lt_top
  have hreal : volume.real orderedSevenRegion = (0.2 : ℝ) ^ 7 / 203212800 := by
    rw [measureReal_def, hvolume, ENNReal.toReal_ofReal (by norm_num)]
  have hpoint (a : Fin 7 → ℝ) (ha : a ∈ orderedSevenRegion) :
      ‖ω ((1 - ∑ i, a i) / a 6) / ((∏ i, a i) * a 6)‖ ≤ M * (0.1 ^ 8 : ℝ)⁻¹ := by
    let r := 1 - ∑ i, a i
    obtain ⟨h0, h01, h12, h23, h34, h45, h56, h6⟩ := ha
    have hmono : Monotone a := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact h34
      · exact h45
      · exact h56
    have hlow (i : Fin 7) : 0.1 ≤ a i := h0.trans (hmono (Fin.zero_le i))
    have hrlo : 0.1 ≤ r := (hlow 6).trans h6
    have hrhi : r ≤ 0.3 := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlow i)
      norm_num [Finset.sum_const, Fintype.card_fin] at hsum
      dsimp [r]
      linarith only [hsum]
    have hpos : 0 < a 6 := by linarith [hlow 6]
    have hmempl : r / a 6 ∈ Icc (1 : ℝ) 3 := by
      constructor
      · rw [le_div_iff₀ hpos, one_mul]
        exact h6
      · rw [div_le_iff₀ hpos]
        linarith only [hrhi, hlow 6]
    have hprodLo : (0.1 : ℝ) ^ 7 ≤ ∏ i, a i := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 7 => (0.1 : ℝ))
          (fun _ _ => by norm_num) (fun i _ => hlow i))
    have hprod0 : 0 < ∏ i, a i := lt_of_lt_of_le (by norm_num) hprodLo
    have hdenom : (0.1 : ℝ) ^ 8 ≤ (∏ i, a i) * r := by
      rw [pow_succ]
      exact mul_le_mul hprodLo hrlo (by norm_num) hprod0.le
    change ‖ω (r / a 6) / ((∏ i, a i) * a 6)‖ ≤ _
    have heq : ω (r / a 6) / ((∏ i, a i) * a 6) =
        (r / a 6 * ω (r / a 6)) * ((∏ i, a i) * r)⁻¹ := by
      have hr0 : r ≠ 0 := by linarith only [hrlo]
      field_simp [hr0, hpos.ne', hprod0.ne']
    have hnorm : ‖((∏ i, a i) * r)⁻¹‖ ≤ (0.1 ^ 8 : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_trans (by norm_num) hdenom))]
      exact inv_anti₀ (by norm_num) hdenom
    rw [heq, norm_mul, Real.norm_eq_abs (r / a 6 * ω (r / a 6))]
    exact mul_le_mul (hM _ hmempl) hnorm (norm_nonneg _) hM0
  calc
    _ ≤ (M * (0.1 ^ 8 : ℝ)⁻¹) * volume.real orderedSevenRegion :=
      norm_setIntegral_le_of_norm_le_const hfinite hpoint
    _ = M / 158760 := by rw [hreal]; ring

private noncomputable abbrev c5Cut (n : Fin 6 → ℕ) (i : Fin 6) : ℝ :=
  if i = Fin.last 5 then (n 4 : ℝ) else (n i : ℝ)

private noncomputable abbrev sixPrime (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ)

/-- LEAF. P0069 pages 41 and 42, display 4.25 and the discarded C5 density.
Inside the stated product range the discarded weight counts six prime tuples.
Class MEDIUM. -/
theorem c5_buchstab_eq_six_prime_count (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ upperFiveRegion) (x : ℝ) (k : ℕ)
    (hx : 1 < x) (hkLo : x ^ (9 / 10 : ℝ) < (k : ℝ)) (hkHi : (k : ℝ) ≤ x) :
    -buchstabSum 5 D c5Cut x k = (sixPrime D) x k := by
  classical
  have hk : k ≠ 0 := by
    have hk0 : (0 : ℝ) < k := (Real.rpow_pos_of_pos (by linarith) _).trans hkLo
    exact_mod_cast hk0.ne'
  let s := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => ∏ i, n i = k ∧ D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
  let P (n : Fin 6 → ℕ) : Prop := (∀ i, (n i).Prime) ∧ n 4 ≤ n 5
  have hfilter : s.filter P = (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧ D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) /
        Real.log x) ∧ (∀ i, (n i).Prime) ∧ n 4 ≤ n 5) := by
    ext n
    simp only [s, P, Finset.mem_filter]
    tauto
  change -(∑ n ∈ s, (-1 : ℝ) ^ 5 * ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊) = _
  unfold sixPrime
  rw [← hfilter, Finset.sum_filter (s := s) P, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hdata := (Finset.mem_filter.mp hn).2
  have hregion := hD _ hdata.2
  have hnpos : ∀ i, 0 < n i := by
    intro i
    have hdiv := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1) i
    exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdiv) (Nat.pos_of_ne_zero hk)
  have hcut (i : Fin 5) : ⌈c5Cut n i.castSucc⌉₊ = n i.castSucc := by
    simp only [c5Cut, ite_eq_right (Fin.castSucc_ne_last i), Nat.ceil_natCast]
  have hlastCut : ⌈c5Cut n (Fin.last 5)⌉₊ = n 4 := by
    simp only [c5Cut, ↓reduceIte, Nat.ceil_natCast]
  have hnotOne (i : Fin 5) : n i.castSucc ≠ 1 := by
    intro h
    have hlo := ((upper_five_geometry hregion).2.2.1 i).1
    rw [h, Nat.cast_one, Real.log_one, zero_div] at hlo
    norm_num at hlo
  have hprim (i : Fin 5) (hr : roughIndicator (n i.castSucc) ⌈c5Cut n i.castSucc⌉₊ = 1) :
      (n i.castSucc).Prime := by
    rw [hcut] at hr
    unfold roughIndicator at hr
    split_ifs at hr with hh
    · rcases hh with h | h
      · exact (hnotOne i h).elim
      · have hn2 : 2 ≤ n i.castSucc := by
          have := hnpos i.castSucc
          have := hnotOne i
          omega
        exact Nat.prime_def_minFac.mpr ⟨hn2, (Nat.minFac_le (hnpos _)).antisymm h⟩
    · norm_num at hr
  have hrval (i : Fin 6) : roughIndicator (n i) ⌈c5Cut n i⌉₊ = 0 ∨
      roughIndicator (n i) ⌈c5Cut n i⌉₊ = 1 := by
    unfold roughIndicator
    split_ifs <;> simp
  simp only [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul, neg_neg]
  by_cases hp : P n
  · rw [ite_eq_left hp]
    apply Finset.prod_eq_one
    intro i _
    induction i using Fin.lastCases with
    | last =>
      rw [hlastCut]
      unfold roughIndicator
      exact ite_eq_left (Or.inr (by rw [(hp.1 (Fin.last 5)).minFac_eq]; exact hp.2))
    | cast i =>
      rw [hcut]
      unfold roughIndicator
      exact ite_eq_left (Or.inr (by rw [(hp.1 i.castSucc).minFac_eq]))
  · rw [ite_eq_right hp]
    by_contra hprod
    have hrough (i : Fin 6) : roughIndicator (n i) ⌈c5Cut n i⌉₊ = 1 := by
      rcases hrval i with h | h
      · exact (hprod (Finset.prod_eq_zero (Finset.mem_univ i) h)).elim
      · exact h
    have hroughLast := hrough (Fin.last 5)
    rw [hlastCut] at hroughLast
    have hlastPrime := c5_last_factor_prime x k n hx hkLo hkHi hnpos hdata.1 hregion hroughLast
    apply hp
    refine ⟨fun i => Fin.lastCases hlastPrime (fun j => hprim j (hrough j.castSucc)) i, ?_⟩
    unfold roughIndicator at hroughLast
    rw [hlastPrime.minFac_eq] at hroughLast
    split_ifs at hroughLast with h
    · exact h.resolve_left hlastPrime.ne_one
    · norm_num at hroughLast

/-- LEAF. P0069 pages 25 to 27 and 42, the reference interval use of the
six prime count. The basic sift leaves the discarded C5 count unchanged.
Class MEDIUM. -/
theorem c5_sifted_eq_six_prime_on_I1 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ upperFiveRegion) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k) x k = (sixPrime D) x k := by
  filter_upwards [Decomp312bFeed1122.t131_eventually_left_end_I1,
    Real.tendsto_log_atTop.eventually_ge_atTop ((10 : ℝ) ^ (10 : ℕ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop 2,
    eventually_gt_atTop (1 : ℝ)] with x hleft hL hpow hx
  intro k hk
  have hx0 : 0 < x := by linarith
  have hkHi : (k : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans
    (Nat.floor_le hx0.le)
  have hkleft := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
  have hmul : x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have htwice := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx0.le (9 / 10 : ℝ))
  rw [hmul] at htwice
  have hkLo : x ^ (9 / 10 : ℝ) < (k : ℝ) := by linarith
  unfold section4SiftedFamily
  simp only [c5_buchstab_eq_six_prime_count D hD x k hx hkLo hkHi]
  by_cases hs : (sixPrime D) x k = 0
  · rw [hs, zero_mul]
  unfold sixPrime at hs
  obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨hprod, hreg, hprime, hord⟩ := (Finset.mem_filter.mp hn).2
  have hrange := (upper_five_geometry (hD _ hreg)).2.2.1
  have hLogPos := Real.log_pos hx
  have hthreshold : (10 : ℝ) ≤ Real.log x ^ (1 / 10 : ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)] at hh
    norm_num at hh
    exact hh
  have hlogMul : Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hLogPos]
    norm_num
  have hten := mul_le_mul_of_nonneg_left hthreshold
    (Real.rpow_nonneg hLogPos.le (9 / 10 : ℝ))
  rw [hlogMul] at hten
  have hcut (j : Fin 5) : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n j.castSucc := by
    apply Nat.ceil_le.mpr
    have hlo := (le_div_iff₀ hLogPos).mp (hrange j).1
    have hnpos : (0 : ℝ) < n j.castSucc := by exact_mod_cast (hprime _).pos
    rw [← Real.exp_log hnpos]
    apply Real.exp_le_exp.mpr
    linarith
  have hcutAll (i : Fin 6) : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n i :=
    Fin.lastCases ((hcut 4).trans hord) hcut i
  have hk1 : k ≠ 1 := by
    intro heq
    have hd : n 0 ∣ k := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)
    rw [heq] at hd
    exact (hprime 0).ne_one (Nat.dvd_one.mp hd)
  have hmp := Nat.minFac_prime hk1
  have hdvd : k.minFac ∣ ∏ i, n i := hprod.symm ▸ Nat.minFac_dvd k
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hmp.prime _).mp hdvd
  have heq := (Nat.prime_dvd_prime_iff_eq hmp (hprime i)).mp hi
  have hsw : siftedWeight k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 1 := by
    unfold siftedWeight
    exact ite_eq_left (Or.inr (by rw [heq]; exact hcutAll i))
  rw [hsw, mul_one]

/-- P0069 pages 41 and 42 and page 24 display 4.2. The six prime density
supplies the discarded C5 density by equality on the reference interval.
CONDITIONAL ON the principal six prime count. -/
theorem discarded_c5_density_of_six_prime_count
    (hnonprincipal : type_of% T131SixPrimeChar1208.leaf_sixPrime_nonprincipal) :
    type_of% T131DiscardedSplit1208.leaf_discarded_c5_density := by
  intro D hD hpoly
  obtain ⟨v, hv0, hvI, hprincipal⟩ :=
    T131SixPrimeChar1208.leaf_sixPrime_principal D hD hpoly
  obtain ⟨X, hX⟩ := eventually_atTop.mp (c5_sifted_eq_six_prime_on_I1 D hD)
  refine ⟨v, hv0, hvI, fun A hA => ?_⟩
  obtain ⟨CP, XP, hP⟩ := hprincipal A hA
  obtain ⟨CN, XN, hN⟩ := hnonprincipal D hD A hA
  refine ⟨max CP CN, max X (max (max XP XN) 1), fun x hx q hq hqA χ => ?_⟩
  have hcut : max (max XP XN) 1 ≤ x := (le_max_right _ _).trans hx
  have hsmall : max XP XN ≤ x := (le_max_left _ _).trans hcut
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hcut
  have heq := hX x ((le_max_left _ _).trans hx)
  have haverage : referenceAverage (section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k)) x χ =
      referenceAverage (sixPrime D) x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq k hk]
  rw [haverage]
  have hpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  by_cases hχ : χ = 1
  · subst χ
    have hδ : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    rw [hδ, one_mul]
    exact (hP x ((le_max_left _ _).trans hsmall) q hq hqA).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · have hδ : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
    rw [hδ, zero_mul, zero_div, sub_zero]
    exact (hN x ((le_max_right _ _).trans hsmall) q hq hqA χ hχ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

/-- P0069 pages 41 and 42, with display 4.1 on page 24.
Assemble the discarded excess using the checked C5 bound and divisor estimate.
CONDITIONAL ON Theorem 4, the principal six prime count and the retained construction. -/
theorem discarded_excess_of_checked_leaves
    (hnonprincipal : type_of% T131SixPrimeChar1208.leaf_sixPrime_nonprincipal)
    (h4 : Thm4.Theorem4Paper) (ε : ℝ)
    (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∃ (v : ℝ) (D : ℝ → ℕ → ℝ),
      0 ≤ v ∧ v < 0.0001 ∧
      (∀ x k, 0 ≤ D x k) ∧
      (∃ C : ℝ, ∀ x k, |D x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      ReferenceDensity v (section4SiftedFamily D) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k + D x k) x k) := by
  obtain ⟨D5, D7, z7, hD5, ⟨C7, hC7⟩, ⟨v7, hv70, hv7, hd7⟩, hmv⟩ :=
    leaf_upper_kept_construction h4 ε hε hε10
  have hB := fun r => discarded_c5_density_of_six_prime_count hnonprincipal (D5 r) (hD5 r).1 (hD5 r).2
  choose v5 hv50 hv5I hv5d using hB
  set I5 := ∫ α in upperFiveRegion, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) with hI5
  have hI : I5 < 2 / 10 ^ 6 := by
    simpa only [hI5, upperFiveIntegral, one_div, mul_inv] using page42_integral_bound
  have hsum5 : ∑ r, v5 r ≤ 12 * I5 := by
    calc ∑ r, v5 r ≤ ∑ _r : Fin 12, I5 := Finset.sum_le_sum (fun r _ => hv5I r)
      _ = 12 * I5 := by simp
  have hsum50 : 0 ≤ ∑ r, v5 r := Finset.sum_nonneg (fun r _ => hv50 r)
  refine ⟨0 + ((∑ r, v5 r) + v7),
    fun x k => (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
      ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k),
    by linarith, by norm_num; linarith, ?_, ?_, ?_, hmv⟩
  · intro x k
    have h2 := (e2_bounds x k).1
    have h5 : 0 ≤ ∑ r, -buchstabSum 5 (D5 r) c5Cut x k := Finset.sum_nonneg (fun r _ =>
      neg_nonneg.mpr (buchstabSum_nonpos_of_odd ⟨2, rfl⟩ _ _ x k))
    have h7 : 0 ≤ -buchstabSum 7 D7 z7 x k :=
      neg_nonneg.mpr (buchstabSum_nonpos_of_odd ⟨3, rfl⟩ _ _ x k)
    linarith
  · refine ⟨1 + 12 + C7, fun x k => ?_⟩
    have h2 := (e2_bounds x k).2
    have h5 : |∑ r, -buchstabSum 5 (D5 r) c5Cut x k| ≤
        12 * ((k.divisors.card : ℕ) : ℝ) := by
      calc |∑ r, -buchstabSum 5 (D5 r) c5Cut x k|
          ≤ ∑ r, |-buchstabSum 5 (D5 r) c5Cut x k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin 12, ((k.divisors.card : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro r _
            rw [abs_neg]
            exact discarded_c5_divisor_bound (D5 r) (hD5 r).1 x k
        _ = 12 * ((k.divisors.card : ℕ) : ℝ) := by simp
    have h7 := hC7 x k
    rw [← abs_neg] at h7
    have t1 := abs_add_le (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)
      ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k)
    have t2 := abs_add_le (∑ r, -buchstabSum 5 (D5 r) c5Cut x k) (-buchstabSum 7 D7 z7 x k)
    show |(if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
          ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k)| ≤
        (1 + 12 + C7) * ((k.divisors.card : ℕ) : ℝ)
    rw [add_mul, add_mul, one_mul]
    linarith
  · have hd5 := referenceDensity_finset_sum Finset.univ v5
      (fun r => section4SiftedFamily (fun x k => -buchstabSum 5 (D5 r) c5Cut x k))
      (fun r _ => hv5d r)
    have hall := Decomp312aSupplyAdd.referenceDensity_add e2_density_zero
      (Decomp312aSupplyAdd.referenceDensity_add hd5 hd7)
    have e : section4SiftedFamily
        (fun x k => (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
          ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k)) =
        (fun x k => section4SiftedFamily
            (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) x k +
          ((∑ r, section4SiftedFamily
              (fun x k => -buchstabSum 5 (D5 r) c5Cut x k) x k) +
            section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k) x k)) := by
      funext x k
      simp only [section4SiftedFamily]
      rw [← Finset.sum_mul]
      ring
    rw [e]
    exact hall

/-- LEAF. P0069 page 24 display 4.2 and the constant on page 42.
The logarithmic reference estimate determines its density coefficient. Class EASY. -/
theorem referenceDensity_unique {a : ℝ → ℕ → ℝ} {v w : ℝ}
    (hv : ReferenceDensity v a) (hw : ReferenceDensity w a) : v = w := by
  obtain ⟨C, X, hv⟩ := hv 2 (by norm_num)
  obtain ⟨D, Y, hw⟩ := hw 2 (by norm_num)
  have hdiff : ∀ᶠ x : ℝ in atTop, |v - w| ≤ (C + D) / Real.log x := by
    filter_upwards [eventually_ge_atTop X, eventually_ge_atTop Y,
      eventually_ge_atTop (Real.exp 1)] with x hx hy hlarge
    have hx0 : 0 < x := (Real.exp_pos _).trans_le hlarge
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hlarge
    have hL : 0 < Real.log x := by linarith
    let χ : DirichletCharacter ℂ 1 := 1
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
      simpa using Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 2)
    have hδ : Thm2.delta χ = 1 := by simp [χ, Thm2.delta]
    have h₁ := hv x hx 1 (by norm_num) hq χ
    have h₂ := hw x hy 1 (by norm_num) hq χ
    simp only [hδ, one_mul] at h₁ h₂
    have heq : ((v - w : ℝ) : ℂ) / (Real.log x : ℂ) =
        (referenceAverage a x χ - (w : ℂ) / (Real.log x : ℂ)) -
        (referenceAverage a x χ - (v : ℂ) / (Real.log x : ℂ)) := by
      push_cast
      ring
    have hn := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
    rw [← heq, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hL, ← add_mul] at hn
    calc |v - w| = (|v - w| / Real.log x) * Real.log x := (div_mul_cancel₀ _ hL.ne').symm
      _ ≤ ((D + C) * Real.log x ^ (-2 : ℝ)) * Real.log x :=
        mul_le_mul_of_nonneg_right hn hL.le
      _ = (C + D) / Real.log x := by
        rw [Real.rpow_neg hL.le, Real.rpow_two]
        field_simp
        ring
  have hlim : Tendsto (fun x : ℝ => (C + D) / Real.log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (C + D)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hdiff) (abs_nonneg _)))

/-- LEAF. P0069 pages 25 to 27 and 42. The basic sieve makes the principal
reference average independent of the logarithmic modulus. Class EASY. -/
theorem referenceAverage_sifted_principal_eq_mod_one (a : ℝ → ℕ → ℝ) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (section4SiftedFamily a) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (section4SiftedFamily a) x (1 : DirichletCharacter ℂ 1) := by
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).const_mul_left A).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hs hL
  intro q hq hqA
  let L := Real.log x
  let z := Real.exp (L ^ (9 / 10 : ℝ))
  have hL0 : 0 < L := by linarith
  have hz : L ^ A < z := by
    have habs : A * Real.log L ≤ (1 / 2) * L ^ (9 / 10 : ℝ) := by
      change ‖A * Real.log L‖ ≤ (1 / 2 : ℝ) * ‖L ^ (9 / 10 : ℝ)‖ at hs
      have h₂ : 0 ≤ L ^ (9 / 10 : ℝ) := Real.rpow_nonneg hL0.le _
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg h₂] using hs)
    change L ^ A < Real.exp (L ^ (9 / 10 : ℝ))
    rw [Real.rpow_def_of_pos hL0]
    apply Real.exp_lt_exp.mpr
    linarith [Real.rpow_pos_of_pos hL0 (9 / 10 : ℝ), mul_comm (Real.log L) A]
  unfold referenceAverage
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hzero : section4SiftedFamily a x k = 0
  · simp [hzero]
  have hweight : siftedWeight k ⌈z⌉₊ = 1 := by
    unfold siftedWeight
    split_ifs with h
    · rfl
    · exfalso
      apply hzero
      change a x k * siftedWeight k ⌈z⌉₊ = 0
      rw [siftedWeight, ite_eq_right h, mul_zero]
  have hcop : Nat.Coprime k q := by
    by_contra hnc
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show k.gcd q ≠ 1 from hnc)
    have hpk := hpg.trans (Nat.gcd_dvd_left k q)
    have hpq := Nat.le_of_dvd (show 0 < q by omega) (hpg.trans (Nat.gcd_dvd_right k q))
    have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
    exact (sifted_weight_support_real k z).mp hweight p hp (hpqR.trans_lt (hqA.trans_lt hz)) hpk
  have hunit : (1 : DirichletCharacter ℂ q) (k : ZMod q) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hcop)
  have hone : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
    rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
  rw [hunit, hone]

/-- LEAF. P0069 pages 41 and 42, the discarded C5 character sum with
five prime variables fixed first. The last prime is restricted by the
product window and by its ordering after the fifth prime. Class MEDIUM. -/
theorem c5_sum_eq_prime_windows (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (L U q : ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ k ∈ Finset.Ioc L U, (sixPrime D x k : ℂ) * χ (k : ZMod q)) =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 U).filter
          (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime),
        χ ((∏ i, a i : ℕ) : ZMod q) *
          ∑ p ∈ (Finset.Ioc (max (L / ∏ i, a i) (a 4 - 1)) (U / ∏ i, a i)).filter Nat.Prime,
            χ (p : ZMod q) := by
  classical
  let S (k : ℕ) := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => ∏ i, n i = k ∧
      D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
      (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)
  let R := (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 U).filter
    (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime)
  let W (a : Fin 5 → ℕ) := (Finset.Ioc (max (L / ∏ i, a i) (a 4 - 1))
    (U / ∏ i, a i)).filter Nat.Prime
  change (∑ k ∈ Finset.Ioc L U, Complex.ofReal (∑ _n ∈ S k, (1 : ℝ)) * χ (k : ZMod q)) =
    ∑ a ∈ R, χ ((∏ i, a i : ℕ) : ZMod q) * ∑ p ∈ W a, χ (p : ZMod q)
  simp only [Complex.ofReal_sum, Complex.ofReal_one, Finset.sum_mul, one_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let f : (Σ _ : ℕ, Fin 6 → ℕ) → (Σ _ : Fin 5 → ℕ, ℕ) :=
    fun z => ⟨fun i => z.2 i.castSucc, z.2 (Fin.last 5)⟩
  let g : (Σ _ : Fin 5 → ℕ, ℕ) → (Σ _ : ℕ, Fin 6 → ℕ) :=
    fun z => ⟨(∏ i, z.1 i) * z.2, Fin.lastCases z.2 z.1⟩
  have hprod (n : Fin 6 → ℕ) : ∏ i, n i = (∏ i : Fin 5, n i.castSucc) * n (Fin.last 5) := by
    rw [Fin.prod_univ_castSucc]
  refine Finset.sum_nbij' f g ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, n⟩ hk
    obtain ⟨hLU, hn⟩ := Finset.mem_sigma.mp hk
    change k ∈ Finset.Ioc L U at hLU
    change n ∈ S k at hn
    obtain ⟨hndvd, hnk, hD, hp, horder⟩ := Finset.mem_filter.mp hn
    obtain ⟨hL, hU⟩ := Finset.mem_Ioc.mp hLU
    have haPos : 0 < ∏ i : Fin 5, n i.castSucc := Finset.prod_pos (fun i _ => (hp _).pos)
    have hkMul := hnk.symm.trans (hprod n)
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ⟨(hp _).pos, ?_⟩), hD, fun i => hp _⟩
      have hdvd := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hndvd i.castSucc)
      exact (Nat.le_of_dvd (by omega : 0 < k) hdvd).trans hU
    · change n (Fin.last 5) ∈ W (fun i => n i.castSucc)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨max_lt_iff.mpr ⟨?_, ?_⟩, ?_⟩, hp _⟩
      · apply (Nat.div_lt_iff_lt_mul haPos).mpr
        rw [mul_comm, ← hkMul]
        exact hL
      · have hp5 := (hp (Fin.last 5)).pos
        change n 4 - 1 < n (Fin.last 5)
        change n 4 ≤ n (Fin.last 5) at horder
        omega
      · apply (Nat.le_div_iff_mul_le haPos).mpr
        rw [mul_comm, ← hkMul]
        exact hU
  · rintro ⟨a, p⟩ hp
    obtain ⟨ha, hpW⟩ := Finset.mem_sigma.mp hp
    change a ∈ R at ha
    change p ∈ W a at hpW
    obtain ⟨_, hD, haPrime⟩ := Finset.mem_filter.mp ha
    obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpW
    obtain ⟨hpLo, hpHi⟩ := Finset.mem_Ioc.mp hpRange
    obtain ⟨hpL, hpOrder⟩ := max_lt_iff.mp hpLo
    have haPos : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => (haPrime i).pos)
    have hL := (Nat.div_lt_iff_lt_mul haPos).mp hpL
    have hU := (Nat.le_div_iff_mul_le haPos).mp hpHi
    let n : Fin 6 → ℕ := Fin.lastCases p a
    have hn (i : Fin 6) : (n i).Prime := by
      refine Fin.lastCases (motive := fun j => (n j).Prime) ?_ (fun j => ?_) i
      · simpa only [n, Fin.lastCases_last] using hpPrime
      · simpa only [n, Fin.lastCases_castSucc] using haPrime j
    have hk : 0 < (∏ i, a i) * p := Nat.mul_pos haPos hpPrime.pos
    have hkEq : ∏ i, n i = (∏ i, a i) * p := by
      rw [hprod]
      simp only [n, Fin.lastCases_castSucc, Fin.lastCases_last]
    apply Finset.mem_sigma.mpr
    constructor
    · change (∏ i, a i) * p ∈ Finset.Ioc L U
      exact Finset.mem_Ioc.mpr ⟨by simpa [mul_comm] using hL, by simpa [mul_comm] using hU⟩
    · change n ∈ S ((∏ i, a i) * p)
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_, hk.ne'⟩), hkEq, ?_, hn, ?_⟩
      · rw [← hkEq]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      · simpa only [n, Fin.lastCases_castSucc] using hD
      · have hp0 := hpPrime.pos
        have h : a 4 ≤ p := by omega
        change n ((4 : Fin 5).castSucc) ≤ n (Fin.last 5)
        simpa only [n, Fin.lastCases_castSucc, Fin.lastCases_last] using h
  · rintro ⟨k, n⟩ hkn
    have hnk := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkn).2).2.1
    change (⟨(∏ i : Fin 5, n i.castSucc) * n (Fin.last 5),
      Fin.lastCases (n (Fin.last 5)) (fun i => n i.castSucc)⟩ : Σ _ : ℕ, Fin 6 → ℕ) = ⟨k, n⟩
    rw [← hprod, hnk]
    congr 1
    funext i
    refine Fin.lastCases (motive := fun j =>
      Fin.lastCases (n (Fin.last 5)) (fun l => n l.castSucc) j = n j) ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
  · rintro ⟨a, p⟩ hp
    change (⟨fun i : Fin 5 => Fin.lastCases p a i.castSucc,
      Fin.lastCases p a (Fin.last 5)⟩ : Σ _ : Fin 5 → ℕ, ℕ) = ⟨a, p⟩
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  · rintro ⟨k, n⟩ hkn
    have hnk := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkn).2).2.1
    change χ (k : ZMod q) = χ ((∏ i : Fin 5, n i.castSucc : ℕ) : ZMod q) * χ (n (Fin.last 5) : ZMod q)
    rw [← map_mul, ← Nat.cast_mul, ← hprod, hnk]

/-- LEAF. P0069 page 42, summing the inner prime error over the other five
variables. Dropping the region and prime restrictions bounds the reciprocal
product sum by the fifth power of the harmonic sum. Class EASY. -/
theorem c5_reciprocal_product_sum_le (U : ℕ) (R : Finset (Fin 5 → ℕ))
    (hR : R ⊆ Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 U)) :
    ∑ a ∈ R, (∏ i, (a i : ℝ))⁻¹ ≤ (1 + Real.log U) ^ (5 : ℕ) := by
  classical
  have hsum : (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ≤ 1 + Real.log U := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log U
  calc
    _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 U), (∏ i, (a i : ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun a _ _ => by positivity)
    _ = (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ^ (5 : ℕ) := by
      simp only [← Finset.prod_inv_distrib]
      rw [Finset.sum_prod_piFinset (Finset.Icc 1 U) (fun _ : Fin 5 => fun d : ℕ => (d : ℝ)⁻¹)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun d _ => by positivity)) hsum 5

end LeanLab.BHP1997.Task792UpperSupply

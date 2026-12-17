import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_lemma23_1129

/-!
Jutila page 48, displays 2.1 to 2.3, and page 50, the finite factor in display 2.11.
Averaging the absolute coefficient mass uses the reciprocal divisor sum.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Nat Complex

/-- The Dirichlet series of a finite sum of divisor shifts, as in display 2.2. -/
private theorem jutila_finite_lseries_task855 {ι : Type*} (S : Finset ι) (k : ι → ℕ) (c : ι → ℂ)
    (hk : ∀ i ∈ S, k i ≠ 0) (g : ℕ → ℂ) (s : ℂ) (hg : LSeriesSummable g s) :
    LSeriesHasSum (fun n => ∑ i ∈ S, if k i ∣ n then c i * g (n / k i) else 0) s
      ((∑ i ∈ S, c i / (k i : ℂ) ^ s) * LSeries g s) := by
  classical
  let δ (i : ι) (n : ℕ) := if n = k i then c i else 0
  have hδ (i : ι) (hi : i ∈ S) : LSeriesHasSum (δ i) s (c i / (k i : ℂ) ^ s) := by
    change HasSum (LSeries.term (δ i) s) _
    have he (n : ℕ) :
        LSeries.term (δ i) s n = if n = k i then c i / (k i : ℂ) ^ s else 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Ne.symm (hk i hi)]
      · simp only [LSeries.term_of_ne_zero hn, δ]
        split_ifs with h
        · rw [h]
        · rw [zero_div]
    rw [show LSeries.term (δ i) s = _ from funext he]
    exact hasSum_ite_eq (k i) (c i / (k i : ℂ) ^ s) _
  have hδg (i : ι) (hi : i ∈ S) (n : ℕ) (hn : n ≠ 0) :
      LSeries.convolution (δ i) g n = if k i ∣ n then c i * g (n / k i) else 0 := by
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (fun d e => δ i d * g e)]
    simp only [δ, ite_mul, zero_mul, sum_ite_eq', Nat.mem_divisors]
    simp [hn]
  have hconv : LSeriesHasSum (∑ i ∈ S, LSeries.convolution (δ i) g) s
      (∑ i ∈ S, (c i / (k i : ℂ) ^ s) * LSeries g s) :=
    LSeriesHasSum.sum (fun i hi => (hδ i hi).convolution hg.LSeriesHasSum)
  rw [← Finset.sum_mul] at hconv
  refine (LSeriesHasSum_congr s _ (fun {n} hn => ?_)).mpr hconv
  simp only [Finset.sum_apply]
  exact sum_congr rfl (fun i hi => (hδg i hi n hn).symm)

/-- The mean reciprocal divisor sum that bounds the factor in display 2.11. -/
private theorem jutila_reciprocal_divisor_mass_task855 (N : ℕ)
    (hSq : ∑ e ∈ Icc 1 N, ((e : ℝ)^2)⁻¹ ≤ 2) :
    ∑ r ∈ Icc 1 N, ∑ e ∈ r.divisors, (e : ℝ)⁻¹ ≤ 2 * N := by
  have hd : ∀ r ∈ Icc 1 N, r.divisors = (Icc 1 N).filter (fun e => e ∣ r) := by
    intro r hr
    obtain ⟨hr1, hrN⟩ := mem_Icc.mp hr
    have hr0 : 0 < r := by omega
    ext e
    rw [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hr0, (Nat.le_of_dvd hr0 h.1).trans hrN⟩, h.1⟩
    · exact fun h => ⟨h.2, hr0.ne'⟩
  have hrewrite :
      ∑ r ∈ Icc 1 N, ∑ e ∈ r.divisors, (e : ℝ)⁻¹ =
        ∑ r ∈ Icc 1 N, ∑ e ∈ Icc 1 N, if e ∣ r then (e : ℝ)⁻¹ else 0 := by
    exact sum_congr rfl fun r hr => by rw [hd r hr, sum_filter]
  rw [hrewrite, sum_comm]
  have hIcc : Icc 1 N = (range N.succ).filter (fun r => r ≠ 0) := by
    ext r
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  have hpoint (e : ℕ) (he : e ∈ Icc 1 N) :
      ∑ r ∈ Icc 1 N, (if e ∣ r then (e : ℝ)⁻¹ else 0) ≤ (N : ℝ) * ((e : ℝ)^2)⁻¹ := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (mem_Icc.mp he).1
    have hcount : ((Icc 1 N).filter (fun r => e ∣ r)).card = N / e := by
      rw [hIcc, filter_filter, Nat.card_multiples']
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcount]
    have hdiv : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / e := by
      apply (le_div_iff₀ he0).mpr
      exact_mod_cast Nat.div_mul_le_self N e
    calc
      _ ≤ ((N : ℝ) / e) * (e : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ e ∈ Icc 1 N, (N : ℝ) * ((e : ℝ)^2)⁻¹ := sum_le_sum hpoint
    _ ≤ 2 * N := by
      rw [← mul_sum, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg _)

/-- Rewrite the Euler factor from page 48 as a sum over divisors of its squarefree level. -/
private theorem jutila_psi_divisors_task855 (t m : ℕ) (ht : Squarefree t) (hm : m ≠ 0) :
    jutPsi1129 t m = ∑ e ∈ t.divisors, if e ∣ m then ∏ p ∈ e.primeFactors, -(p : ℝ) else 0 := by
  classical
  rw [← sum_filter, jutPsi_expand1129 t m ht hm]
  have hfilter : t.divisors.filter (fun e => e ∣ m) = m.divisors.filter (fun e => e ∣ t) := by
    ext e
    simp only [mem_filter, mem_divisors]
    constructor
    · exact fun ⟨⟨het, _⟩, hem⟩ => ⟨⟨hem, hm⟩, het⟩
    · exact fun ⟨⟨hem, _⟩, het⟩ => ⟨⟨het, ht.ne_zero⟩, hem⟩
  rw [hfilter, ← sum_subset (filter_subset (fun e : ℕ => e ∣ t) m.divisors)]
  · refine sum_congr rfl fun e he => ?_
    have het := (mem_filter.mp he).2
    rw [ite_eq_left (ht.squarefree_of_dvd het)]
    exact prod_congr rfl fun p hp => ite_eq_left ((dvd_of_mem_primeFactors hp).trans het)
  · intro e hem he
    have hnt : ¬ e ∣ t := fun hd => he (mem_filter.mpr ⟨hem, hd⟩)
    by_cases hsq : Squarefree e
    · rw [ite_eq_left hsq]
      have hmiss : ∃ p ∈ e.primeFactors, ¬ p ∣ t := by
        by_contra! h
        have hsub : e.primeFactors ⊆ t.primeFactors := fun p hp =>
          mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp, h p hp, ht.ne_zero⟩
        apply hnt
        rw [← prod_primeFactors_of_squarefree hsq, ← prod_primeFactors_of_squarefree ht]
        exact prod_dvd_prod_of_subset _ _ _ hsub
      obtain ⟨p, hp, hpt⟩ := hmiss
      apply prod_eq_zero hp
      exact ite_eq_right hpt
    · simp [hsq]


/-- The absolute coefficient mass for a fixed auxiliary level and sieve divisor. -/
private theorem jutila_pseudocharacter_mass_task855 (r d : ℕ) (hr : r ≠ 0) :
    ∑ e ∈ (r / Nat.gcd r d).divisors, |jutPsi1129 r d| * (e : ℝ) / r ≤
      ∑ e ∈ r.divisors, (e : ℝ)⁻¹ := by
  let g := Nat.gcd r d
  let t := r / g
  have hgr : g ∣ r := Nat.gcd_dvd_left _ _
  have hrgt : g * t = r := Nat.mul_div_cancel' hgr
  have ht : t ∣ r := Nat.div_dvd_of_dvd hgr
  have ht0 : t ≠ 0 := fun h => hr (by simpa [h] using hrgt.symm)
  have hg0 : g ≠ 0 := gcd_ne_zero_left hr
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
  have hψ : |jutPsi1129 r d| ≤ g := by
    rw [jutPsi1129, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have hμ : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := g)
    change |(ArithmeticFunction.moebius g : ℝ)| * (Nat.totient g : ℝ) ≤ g
    calc
      _ ≤ 1 * (Nat.totient g : ℝ) :=
        mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact_mod_cast Nat.totient_le g
  change ∑ e ∈ t.divisors, |jutPsi1129 r d| * (e : ℝ) / r ≤ _
  calc
    _ ≤ ∑ e ∈ t.divisors, (g : ℝ) * (e : ℝ) / r :=
      sum_le_sum fun e _ => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hψ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = ∑ e ∈ t.divisors, ((t / e : ℕ) : ℝ)⁻¹ := by
      refine sum_congr rfl fun e he => ?_
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
      have hdiv : (e : ℝ) * (↑(t / e) : ℝ) = t := by
        exact_mod_cast Nat.mul_div_cancel' (dvd_of_mem_divisors he)
      have hrg : (g : ℝ) * (t : ℝ) = r := by exact_mod_cast hrgt
      have hd0 : ((t / e : ℕ) : ℝ) ≠ 0 := fun h => htR (by simpa [h] using hdiv.symm)
      rw [← hrg]
      field_simp
      rw [hdiv]
    _ = ∑ e ∈ t.divisors, (e : ℝ)⁻¹ := Nat.sum_div_divisors t (fun e : ℕ => (e : ℝ)⁻¹)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hr ht)
      (fun e _ _ => by positivity)

/-- Collect the finite coefficients in display 2.3 after inserting the Euler factor. -/
private theorem jutila_weighted_psi_task855 (r N : ℕ) (ξ : ℕ → ℝ)
    (hξ : ∀ d, N < d → ξ d = 0) (hr : Squarefree r) (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, ξ d) * jutPsi1129 r n / r =
      ∑ d ∈ Icc 1 N, ∑ e ∈ (r / Nat.gcd r d).divisors,
        if d * e ∣ n then ξ d * (jutPsi1129 r d * ∏ p ∈ e.primeFactors, -(p : ℝ)) / r else 0 := by
  classical
  rw [jutila_lemma1_coeff1129 _ _ _ hr]
  have hcut :
      ∑ d ∈ n.divisors, ξ d * (jutPsi1129 r d * jutPsi1129 (r / Nat.gcd r d) (n / d)) =
      ∑ d ∈ Icc 1 N, if d ∣ n then ξ d * (jutPsi1129 r d *
        jutPsi1129 (r / Nat.gcd r d) (n / d)) else 0 := by
    rw [← sum_filter]
    symm
    refine sum_subset ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩
    · intro d hd hnot
      have hd0 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hN : N < d := by
        by_contra! h
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, h⟩, Nat.dvd_of_mem_divisors hd⟩)
      rw [hξ d hN, zero_mul]
  rw [hcut, sum_div]
  refine sum_congr rfl fun d hd => ?_
  by_cases hdn : d ∣ n
  · have hdpos : 0 < d := (mem_Icc.mp hd).1
    have hnm : n / d ≠ 0 := (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos).ne'
    have htr : r / Nat.gcd r d ∣ r := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    rw [ite_eq_left hdn, jutila_psi_divisors_task855 _ _ (hr.squarefree_of_dvd htr) hnm]
    simp_rw [mul_sum, sum_div, Nat.dvd_div_iff_mul_dvd hdn, mul_ite, mul_zero, ite_div, zero_div]
  · rw [ite_eq_right hdn, zero_div]
    symm
    refine sum_eq_zero fun e _ => ite_eq_right ?_
    exact fun h => hdn ((dvd_mul_right d e).trans h)

set_option maxHeartbeats 800000 in
/-- Jutila pages 48 and 50. The detector series is a Dirichlet L function times an entire finite
factor. That factor has norm at most twice the product of the two sieve cutoffs. -/
theorem jutila_detector_dirichlet_factor_task855 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z₁ z₂ R : ℝ) (hz₁₂ : z₁ ≤ z₂) (hz₂ : 0 ≤ z₂) (hR : 0 ≤ R)
    (hWeight : ∀ d : ℕ, |jutLam1129 z₁ z₂ d| ≤ 1)
    (hSq : ∑ e ∈ Icc 1 ⌊R⌋₊, ((e : ℝ) ^ 2)⁻¹ ≤ 2) :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ (∀ s : ℂ, 0 ≤ s.re → ‖M s‖ ≤ 2 * R * z₂) ∧
      ∀ s : ℂ, 1 < s.re →
        LSeriesHasSum (fun n : ℕ => ((jutA1129 z₁ z₂ n * jutC1129 R q n : ℝ) : ℂ) * χ n) s
          (χ.LFunction s * M s) := by
  classical
  let ξ := jutLam1129 z₁ z₂
  let S := (Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q ∧ Squarefree r)
  let D := Icc 1 ⌊z₂⌋₊
  let E (r d : ℕ) := (r / Nat.gcd r d).divisors
  let U := S.sigma (fun r => D.sigma (E r))
  let k (i : Σ _ : ℕ, Σ _ : ℕ, ℕ) := i.2.1 * i.2.2
  let c₀ (r d e : ℕ) : ℝ := ξ d * (jutPsi1129 r d * ∏ p ∈ e.primeFactors, -(p : ℝ)) / r
  let c (i : Σ _ : ℕ, Σ _ : ℕ, ℕ) : ℂ := (c₀ i.1 i.2.1 i.2.2 : ℂ) * χ (k i)
  let M (s : ℂ) := ∑ i ∈ U, c i / (k i : ℂ) ^ s
  have hU (i : Σ _ : ℕ, Σ _ : ℕ, ℕ) (hi : i ∈ U) :
      i.1 ∈ S ∧ i.2.1 ∈ D ∧ i.2.2 ∈ E i.1 i.2.1 := by
    simpa only [U, mem_sigma] using hi
  have hk (i : Σ _ : ℕ, Σ _ : ℕ, ℕ) (hi : i ∈ U) : k i ≠ 0 := by
    have ⟨_, hd, he⟩ := hU i hi
    exact Nat.mul_ne_zero (Nat.pos_of_ne_zero (by have := (mem_Icc.mp hd).1; omega)).ne'
      (Nat.pos_of_mem_divisors he).ne'
  have hM : Differentiable ℂ M := by
    unfold M
    apply Differentiable.fun_sum
    intro i hi
    have hki : (k i : ℂ) ≠ 0 := by exact_mod_cast hk i hi
    exact (differentiable_const (c i)).div (differentiable_id.const_cpow (Or.inl hki))
      (fun _ => cpow_ne_zero_iff.mpr (Or.inl hki))
  have hcMass : (∑ i ∈ U, ‖c i‖) ≤ 2 * R * z₂ := by
    simp only [U, Finset.sum_sigma, c, k]
    have hrow (r : ℕ) (hr : r ∈ S) (d : ℕ) :
        ∑ e ∈ E r d, ‖(c₀ r d e : ℂ) * χ (d * e : ℕ)‖ ≤ ∑ e ∈ r.divisors, (e : ℝ)⁻¹ := by
      have hsq : Squarefree r := (mem_filter.mp hr).2.2
      have htr : r / Nat.gcd r d ∣ r := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      refine le_trans (sum_le_sum (fun e he => ?_)) (jutila_pseudocharacter_mass_task855 r d hsq.ne_zero)
      have heSq := hsq.squarefree_of_dvd ((Nat.dvd_of_mem_divisors he).trans htr)
      have heprod : |∏ p ∈ e.primeFactors, -(p : ℝ)| = e := by
        rw [Finset.abs_prod]
        simp only [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree heSq]
      dsimp only [c₀]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        heprod, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
      exact (mul_le_of_le_one_right (by positivity) (DirichletCharacter.norm_le_one χ _)).trans
        (div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) (hWeight d)) (Nat.cast_nonneg _))
    calc
      _ ≤ ∑ r ∈ S, ∑ _d ∈ D, ∑ e ∈ r.divisors, (e : ℝ)⁻¹ :=
        sum_le_sum fun r hr => sum_le_sum fun d _ => hrow r hr d
      _ = (⌊z₂⌋₊ : ℝ) * ∑ r ∈ S, ∑ e ∈ r.divisors, (e : ℝ)⁻¹ := by
        simp [D, Nat.card_Icc, ← mul_sum]
      _ ≤ _ := by
        have hSsub : S ⊆ Icc 1 ⌊R⌋₊ := filter_subset _ _
        have hS := sum_le_sum_of_subset_of_nonneg hSsub
          (fun r _ _ => sum_nonneg (fun e _ => by positivity : ∀ e ∈ r.divisors, 0 ≤ (e : ℝ)⁻¹))
        have htotal : ∑ r ∈ S, ∑ e ∈ r.divisors, (e : ℝ)⁻¹ ≤ 2 * R :=
          hS.trans ((jutila_reciprocal_divisor_mass_task855 _ hSq).trans (by
            exact mul_le_mul_of_nonneg_left (Nat.floor_le hR) (by norm_num)))
        have := mul_le_mul (Nat.floor_le hz₂) htotal
          (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))) hz₂
        rw [show 2 * R * z₂ = z₂ * (2 * R) by ring]
        exact this
  have hcoef (n : ℕ) (hn : n ≠ 0) :
      jutA1129 z₁ z₂ n * jutC1129 R q n = ∑ i ∈ U, if k i ∣ n then c₀ i.1 i.2.1 i.2.2 else 0 := by
    have hC : jutC1129 R q n = ∑ r ∈ S, jutPsi1129 r n / r := by
      unfold jutC1129
      have hS : S ⊆ (range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q) := by
        intro r hr
        have ⟨hrI, hrC, _⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hrI).2), hrC⟩
      rw [← sum_subset hS]
      · refine sum_congr rfl fun r hr => ?_
        have hsq : Squarefree r := (mem_filter.mp hr).2.2
        have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        rw [hμ, one_mul]
      · intro r hr hrS
        have ⟨hrN, hrC⟩ := mem_filter.mp hr
        have hnsq : ¬ Squarefree r := by
          intro hsq
          apply hrS
          exact mem_filter.mpr ⟨mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero hsq.ne_zero, Nat.le_of_lt_succ (mem_range.mp hrN)⟩, hrC, hsq⟩
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    have hξ (d : ℕ) (hd : ⌊z₂⌋₊ < d) : ξ d = 0 := by
      have hdz : z₂ < d := (Nat.floor_lt hz₂).mp hd
      simp [ξ, jutLam1129, not_lt.mpr (hz₁₂.trans hdz.le), not_le.mpr hdz]
    rw [hC, mul_sum]
    simp only [U, Finset.sum_sigma, k, c₀]
    refine sum_congr rfl fun r hr => ?_
    rw [← mul_div_assoc, jutA1129]
    exact jutila_weighted_psi_task855 r _ ξ hξ (mem_filter.mp hr).2.2 n hn
  refine ⟨M, hM, ?_, ?_⟩
  · intro s hs
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => ?_).trans hcMass)
    rw [norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (hk i hi))]
    exact div_le_self (norm_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast Nat.pos_of_ne_zero (hk i hi)) hs)
  · intro s hs
    rw [χ.LFunction_eq_LSeries hs, mul_comm]
    have hχsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) s :=
      χ.LSeriesSummable_of_one_lt_re hs
    have hsum := jutila_finite_lseries_task855 U k c hk _ s hχsum
    refine (LSeriesHasSum_congr s _ (fun {n} hn => ?_)).mpr hsum
    rw [hcoef n hn, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    by_cases hd : k i ∣ n
    · simp only [ite_eq_left hd, c, mul_assoc]
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    · simp [hd]

#print axioms jutila_finite_lseries_task855
#print axioms jutila_reciprocal_divisor_mass_task855
#print axioms jutila_psi_divisors_task855
#print axioms jutila_pseudocharacter_mass_task855
#print axioms jutila_weighted_psi_task855
#print axioms jutila_detector_dirichlet_factor_task855

end LeanLab.LPZ2007

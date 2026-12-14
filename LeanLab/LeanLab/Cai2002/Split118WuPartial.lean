/-
Second level split of the MEDIUM LEAF `leaf_split118_wu_theta_imp_thm2_bdd`, Split118WuPsi.lean:
partial summation in the passage from J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128,
display 1.5 to display 1.7, page 111. ROUTE BURST burst-20261209, session S4, KEEP GOING on
target Cai2002, part p5 of claude/Cai2002-S4-01.

The sum over primes of 1 equals the sum of log p times 1 / log p, and 1 / log (u / l) has the
derivative -1 / (u log^2 (u / l)) in u. Partial summation in the variable u = z + t, writing
Theta_H(z, t) = wuThetaH, therefore gives, for l < z and h at least zero,

  H1(z, h) = Theta_H(z, h) / log ((z + h) / l)
             + integral over t in [0, h] of Theta_H(z, t) / ((z + t) log^2 ((z + t) / l)) dt,

the main terms matching exactly because d/dt of t / log ((z + t) / l) is
1 / log - t / ((z + t) log^2). The split here is

* PROVED `wu_main_term_identity` and `wu_main_integrable`: the main terms of the identity, by the
  fundamental theorem of calculus and the substitution s = (z + t) / l.
* PROVED `wu_prime_abel_sum`, with `wuWSum_extend`, `wu_D_eq`, `wu_inv_log_ftc` and
  `wu_abel_prime`: the Abel summation formula over the primes p with z < l p at most z + h, the
  weight 1 / log (u / l) against the jumps log p, term by term over the primes.
* PROVED `wu_partial_sum_identity`: the displayed identity, pointwise, from the two.
* LEAF `leaf_split118_wu_theta_log_weight`, class MEDIUM: the first term satisfies the bound of
  display 1.5 for theta when theta does. The weight 1 / log ((z + h) / l) depends on q through
  z + h, so write log ((z + h) / l) = log (x / l) + c with |c| at most log 2 and expand in powers
  of c / log (x / l); the factors c^k leave the sum over l, and the coefficients
  g(l) / log (x / l)^(k + 1) are again bounded after scaling by (epsilon log x)^(k + 1).
* LEAF `leaf_split118_wu_theta_integral_kernel`, class MEDIUM: the integral term satisfies it
  too. The same expansion, then at each q the supremum over t is replaced by a nearly maximising
  t_q in [0, h q], which is an admissible choice of h at q for the theta bound, and the
  length of the t range, at most x^theta, against the weight 1 / (z + t) at most 2 / x.
* PROVED `wu_geom_inv_trunc` and `wu_geom_tail_le`: the exact truncated geometric series for the
  weight 1 / (log (x / l) + c) and its remainder bound, used by the two LEAFs above.
* PROVED `wuSumBound_add`: WuSumBound is closed under sums of kernels, with B the larger of the
  two, since a larger B only shrinks the range of q.
* PROVED `wuSumBound_congr`: WuSumBound transfers along a pointwise identity valid for
  1 at most l, l below z, h at least zero, because l is at most x^(1 - epsilon) below x / 2.
* PROVED `wuThm2_of_partial_split`: the exact statement of
  `leaf_split118_wu_theta_imp_thm2_bdd` from the two LEAFs and the identity.

No new definition is made. The falsifier review corrected the tail bound in the log weight LEAF. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPsi

open Filter Finset Real MeasureTheory
noncomputable section
namespace LeanLab.Cai2002

/-- The main terms of the partial summation: for l below z, h at least zero,
(h / l) / log ((z + h) / l) plus the integral over t in [0, h] of
(t / l) / ((z + t) log^2 ((z + t) / l)) is the integral of 1 / log s over [z / l, (z + h) / l].
By the fundamental theorem of calculus for d/dt [t / log ((z + t) / l)] = 1 / log - t / ((z + t)
log^2) and the substitution s = (z + t) / l. -/
theorem wu_main_term_identity (z h l : ℝ) (hl : 0 < l) (hz : l < z) (hh : 0 ≤ h) :
    (h / l) / Real.log ((z + h) / l) +
      ∫ t in (0 : ℝ)..h, (t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2) =
    ∫ s in z / l..(z + h) / l, 1 / Real.log s := by
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t => t / Real.log ((z + t) / l))
      (1 / Real.log ((z + t) / l) - t / ((z + t) * Real.log ((z + t) / l) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hh] at ht
    have h0 := ht.1
    have hg : HasDerivAt (fun t : ℝ => (z + t) / l) (1 / l) t := by
      simpa using ((hasDerivAt_id t).const_add z).div_const l
    have hlog := hg.log (by have := hgt t h0; linarith)
    have hd := (hasDerivAt_id' t).div hlog (hL t h0).ne'
    refine hd.congr_deriv ?_
    have : (z + t) ≠ 0 := (hzt t h0).ne'
    have : Real.log ((z + t) / l) ≠ 0 := (hL t h0).ne'
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log ((z + t) / l) -
      t / ((z + t) * Real.log ((z + t) / l) ^ 2)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.Icc 0 h) :=
      ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
    refine ContinuousOn.sub (continuousOn_const.div hlogc (fun t ht => (hL t ht.1).ne')) ?_
    refine continuousOn_id.div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
      (hlogc.pow 2)) (fun t ht => ?_)
    exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
  have hi1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log ((z + t) / l)) volume 0 h :=
    (continuousOn_const.div hlogc (fun t ht => by
      rw [Set.uIcc_of_le hh] at ht; exact (hL t ht.1).ne')).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ => t / ((z + t) * Real.log ((z + t) / l) ^ 2))
      volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
      (hlogc.pow 2)) (fun t ht => ?_)
    rw [Set.uIcc_of_le hh] at ht
    exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  simp only [zero_div, sub_zero] at hftc
  have hsub : ∫ t in (0 : ℝ)..h, 1 / Real.log ((z + t) / l) =
      l * ∫ s in z / l..(z + h) / l, 1 / Real.log s := by
    have := intervalIntegral.integral_comp_div_add (a := 0) (b := h) (fun s : ℝ => 1 / Real.log s)
      hl.ne' (z / l)
    simp only [zero_div, zero_add, smul_eq_mul] at this
    have e : ∀ t : ℝ, t / l + z / l = (z + t) / l := fun t => by ring
    simp only [e] at this
    rw [this, add_div]
  have hc : ∫ t in (0 : ℝ)..h, (t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      (1 / l) * ∫ t in (0 : ℝ)..h, t / ((z + t) * Real.log ((z + t) / l) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hc]
  have : (h / l) / Real.log ((z + h) / l) = (1 / l) * (h / Real.log ((z + h) / l)) := by ring
  rw [this, ← mul_add]
  have h3 : h / Real.log ((z + h) / l) + ∫ t in (0 : ℝ)..h,
      t / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      ∫ t in (0 : ℝ)..h, 1 / Real.log ((z + t) / l) := by linarith
  rw [h3, hsub]
  field_simp

/-- The weight of the main term of the partial summation is interval integrable, being
continuous on [0, h] for l below z. -/
theorem wu_main_integrable (z h l : ℝ) (hl : 0 < l) (hz : l < z) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t : ℝ => (t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2))
      MeasureTheory.volume 0 h := by
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuousOn_id.div_const l).div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
    (hlogc.pow 2)) (fun t ht => ?_)
  rw [Set.uIcc_of_le hh] at ht
  exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'

/-- `wuWSum` is unchanged when the range of n is extended to any N at least the floor of z, for 1 at most l, since l n at most z forces n at most z. -/
theorem wuWSum_extend (w : ℕ → ℝ) (z : ℝ) (q a l N : ℕ) (hl : 1 ≤ l)
    (hN : ⌊z⌋₊ ≤ N) :
    wuWSum w z q a l =
      ∑ n ∈ (range (N + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]), w n := by
  unfold wuWSum
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  · intro n hn hn'
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hn hn'
    exfalso
    have h1 : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hl
    have h2 : n ≤ ⌊z⌋₊ := Nat.le_floor (h1.trans hn.2.1)
    exact hn' (by omega) hn.2.1 hn.2.2


/-- The prime weighted count between z and z + t as a sum over the primes p with z < l p at most z + h and l p = a mod q of log p for those with l p at most z + t, for t in [0, h]. -/
theorem wu_D_eq (z h t : ℝ) (q a l : ℕ) (hl : 1 ≤ l) (ht0 : 0 ≤ t) (hth : t ≤ h) :
    wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
        wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l =
      ∑ p ∈ (range (⌊z + h⌋₊ + 1)).filter (fun p => p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧
          ((l * p : ℕ) : ℝ) ≤ z + h ∧ l * p ≡ a [MOD q]),
        if ((l * p : ℕ) : ℝ) ≤ z + t then Real.log p else 0 := by
  have hN1 : ⌊z + t⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hN0 : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_le_floor (by linarith)
  rw [wuWSum_extend _ (z + t) q a l _ hl hN1,
    wuWSum_extend _ z q a l _ hl hN0, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hp : n.Prime <;> by_cases hm : l * n ≡ a [MOD q] <;>
    by_cases h1 : (((l * n : ℕ) : ℝ)) ≤ z <;> by_cases h2 : (((l * n : ℕ) : ℝ)) ≤ z + t <;>
    by_cases h4 : (((l * n : ℕ) : ℝ)) ≤ z + h <;>
    simp only [hp, hm, h1, h2, h4, true_and, and_true, true_or, ite_true, ite_false, and_false,
      false_and, not_true, not_false_eq_true, sub_zero, zero_sub, sub_self, not_le, ite_self, neg_zero,
      lt_iff_not_ge] <;> first | rfl | (exfalso; linarith) | skip


/-- The integral of 1 / ((z + t) log^2 ((z + t) / l)) over [tp, h] is 1 / log at tp minus 1 / log at h, since d/dt [1 / log ((z + t) / l)] = -1 / ((z + t) log^2). -/
theorem wu_inv_log_ftc (z l tp h : ℝ) (hl : 0 < l) (hz : l < z) (h0 : 0 ≤ tp) (hth : tp ≤ h) :
    ∫ t in tp..h, 1 / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      1 / Real.log ((z + tp) / l) - 1 / Real.log ((z + h) / l) := by
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hderiv : ∀ t ∈ Set.uIcc tp h, HasDerivAt (fun t => (Real.log ((z + t) / l))⁻¹)
      (-(1 / ((z + t) * Real.log ((z + t) / l) ^ 2))) t := by
    intro t ht
    rw [Set.uIcc_of_le hth] at ht
    have h0' : 0 ≤ t := h0.trans ht.1
    have hg : HasDerivAt (fun t : ℝ => (z + t) / l) (1 / l) t := by
      simpa using ((hasDerivAt_id t).const_add z).div_const l
    have hlog := hg.log (by have := hgt t h0'; linarith)
    have hd := hlog.inv (hL t h0').ne'
    refine hd.congr_deriv ?_
    have : (z + t) ≠ 0 := (hzt t h0').ne'
    have : Real.log ((z + t) / l) ≠ 0 := (hL t h0').ne'
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => -(1 / ((z + t) * Real.log ((z + t) / l) ^ 2)))
      (Set.uIcc tp h) := by
    rw [Set.uIcc_of_le hth]
    have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.Icc tp h) :=
      ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t (h0.trans ht.1); linarith)
    refine ContinuousOn.neg (continuousOn_const.div ((by fun_prop : ContinuousOn
      (fun t : ℝ => z + t) _).mul (hlogc.pow 2)) (fun t ht => ?_))
    exact (mul_pos (hzt t (h0.trans ht.1)) (pow_pos (hL t (h0.trans ht.1)) 2)).ne'
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at this
  simp only [one_div] at this ⊢
  linarith


/-- Abel summation for one prime p with z < l p at most z + h: log p / log ((z + h) / l) plus the integral of the jump at t = l p - z against 1 / ((z + t) log^2) is 1, since log ((l p) / l) = log p. -/
theorem wu_abel_prime (z h : ℝ) (l p : ℕ) (hl : 1 ≤ l) (hlz : (l : ℝ) < z) (hp : p.Prime)
    (hc1 : z < ((l * p : ℕ) : ℝ)) (hc2 : ((l * p : ℕ) : ℝ) ≤ z + h) :
    Real.log p / Real.log ((z + h) / l) +
      ∫ t in (0 : ℝ)..h, (Set.Ici (((l * p : ℕ) : ℝ) - z)).indicator
        (fun t => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2)) t = 1 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hcast : (((l * p : ℕ)) : ℝ) = (l : ℝ) * p := by push_cast; ring
  set tp : ℝ := ((l * p : ℕ) : ℝ) - z with htp
  have htp0 : 0 < tp := by rw [htp]; linarith
  have htph : tp ≤ h := by rw [htp]; linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hLtp : Real.log ((z + tp) / l) = Real.log p := by
    have : (z + tp) / l = p := by
      rw [htp, hcast]; field_simp; ring
    rw [this]
  have hh : 0 ≤ h := by linarith
  rw [intervalIntegral.integral_of_le hh, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hs : Set.Ioc (0 : ℝ) h ∩ Set.Ici tp = Set.Icc tp h := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hs, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htph]
  have h1 : ∫ t in tp..h, Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      Real.log p * ∫ t in tp..h, 1 / ((z + t) * Real.log ((z + t) / l) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  rw [h1, wu_inv_log_ftc z l tp h hl0 hlz htp0.le htph, hLtp]
  field_simp
  ring


/-- The Abel summation formula for primes, Wu 1993 page 111: for 1 at most l, l below z and h at least zero, with D(t) the sum of log p over the primes p with z < l p at most z + t and l p = a mod q, the number of primes p with z < l p at most z + h is D(h) / log ((z + h) / l) plus the integral over t in [0, h] of D(t) / ((z + t) log^2 ((z + t) / l)) dt, and the integrand is interval integrable. By the per prime identity `wu_abel_prime` summed over the primes. -/
theorem wu_prime_abel_sum :
    ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
      IntervalIntegrable (fun t : ℝ =>
        (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          ((z + t) * Real.log ((z + t) / l) ^ 2)) MeasureTheory.volume 0 h ∧
      ((((range (⌊z + h⌋₊ + 1)).filter (fun p => p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧
          ((l * p : ℕ) : ℝ) ≤ z + h ∧ l * p ≡ a [MOD q])).card : ℕ) : ℝ) =
        (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          Real.log ((z + h) / l) +
        ∫ t in (0 : ℝ)..h,
          (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
            wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
            ((z + t) * Real.log ((z + t) / l) ^ 2) := by
  intro z h q a l hh hl hlz
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set S := (range (⌊z + h⌋₊ + 1)).filter (fun p => p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧
          ((l * p : ℕ) : ℝ) ≤ z + h ∧ l * p ≡ a [MOD q]) with hS
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl0).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hz0 : 0 ≤ z := by have : (0 : ℝ) ≤ l := hl0.le; linarith
  let f : ℕ → ℝ → ℝ := fun p t => (Set.Ici (((l * p : ℕ) : ℝ) - z)).indicator
    (fun t => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2)) t
  have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
  have hfi : ∀ p ∈ S, IntervalIntegrable (f p) volume 0 h := by
    intro p _
    have hg : IntervalIntegrable (fun t : ℝ => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2))
        volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
        (hlogc.pow 2)) (fun t ht => ?_)
      rw [Set.uIcc_of_le hh] at ht
      exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hg ⊢
    exact hg.indicator measurableSet_Ici
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) h,
      (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          ((z + t) * Real.log ((z + t) / l) ^ 2) = ∑ p ∈ S, f p t := by
    intro t ht
    rw [wu_D_eq z h t q a l hl ht.1 ht.2, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hiff : (((l * p : ℕ) : ℝ) - z ≤ t ↔ ((l * p : ℕ) : ℝ) ≤ z + t) := by
      constructor <;> intro h <;> linarith
    show _ = (Set.Ici (((l * p : ℕ) : ℝ) - z)).indicator
      (fun t => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2)) t
    by_cases hc : ((l * p : ℕ) : ℝ) ≤ z + t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.2 hc)), if_pos hc]
    · rw [Set.indicator_of_notMem (fun hm => hc (hiff.1 (Set.mem_Ici.mp hm))), if_neg hc, zero_div]
  have hsumint : IntervalIntegrable (fun t => ∑ p ∈ S, f p t) volume 0 h :=
    by convert IntervalIntegrable.sum S hfi using 1; ext t; simp [Finset.sum_apply]
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hsumint ⊢
    exact hsumint.congr_fun (fun t ht => (hpt t ⟨ht.1.le, ht.2⟩).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_congr (g := fun t => ∑ p ∈ S, f p t)
      (fun t ht => hpt t (by rwa [Set.uIcc_of_le hh] at ht)),
      intervalIntegral.integral_finset_sum hfi]
    have hDh : wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
        wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l =
        ∑ p ∈ S, Real.log p := by
      rw [wu_D_eq z h h q a l hl hh le_rfl]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [if_pos (Finset.mem_filter.mp hp).2.2.2.1]
    rw [hDh, Finset.sum_div, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hm := (Finset.mem_filter.mp hp).2
    push_cast
    exact (wu_abel_prime z h l p hl hlz hm.1 hm.2.1 hm.2.2.1).symm

/-- Partial summation, Wu 1993 page 111, "Le theoreme suivant est equivalent au Theoreme 1": the
exact statement of the identity for H1, from the Abel summation and the main term lemma. -/
theorem wu_partial_sum_identity :
    ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
      wuH1 z h q a l = wuThetaH z h q a l / Real.log ((z + h) / l) +
        ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2) := by
  intro z h q a l hh hl hlz
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hint, habel⟩ := wu_prime_abel_sum z h q a l hh hl hlz
  have hmain := wu_main_term_identity z h l hl0 hlz hh
  have hmint := wu_main_integrable z h l hl0 hlz hh
  have hpt : ∀ t : ℝ, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          ((z + t) * Real.log ((z + t) / l) ^ 2) -
        1 / (q.totient : ℝ) * ((t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
    intro t
    unfold wuThetaH
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_sub hint (hmint.const_mul _), intervalIntegral.integral_const_mul]
  unfold wuH1 wuThetaH
  rw [habel, ← hmain]
  ring

/-- On the range of `l` in the Wu sum the weight `log (x / l)` is at least one: for `x` at least
`exp (1 / ε)` the exponent `(5 θ - 3) / 2 - ε` is at most `1 - ε`, so `l` is at most `x ^ (1 - ε)`
and `log (x / l)` is at least `ε log x`, which is at least one. -/
private theorem wu_range_log_ge {θ ε x : ℝ} (hε : 0 < ε) (hθ1 : θ ≤ 1) (hx3 : 3 ≤ x)
    (hxe : Real.exp (1 / ε) ≤ x) :
    ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, 1 ≤ Real.log (x / (l : ℝ)) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hεlog : 1 ≤ ε * Real.log x := by
    have h1 : 1 / ε ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_one_div, div_self hε.ne'] at h2
  intro l hl
  rw [Finset.mem_Icc] at hl
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
  have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
  have hl2 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    (Nat.cast_le.mpr hl.2).trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
  have hmono : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlogl : Real.log (l : ℝ) ≤ (1 - ε) * Real.log x := by
    have h := Real.log_le_log hlpos (hl2.trans hmono)
    rwa [Real.log_rpow hxpos] at h
  rw [Real.log_div hxpos.ne' hlpos.ne']
  linarith

/-- The shift `c = log ((z + h) / x)` of the weight `log ((z + h) / l)` against `log (x / l)` is
at most `log 2` in absolute value, because `x / 2 < z ≤ x` and `0 ≤ h ≤ x ^ θ ≤ x`. -/
private theorem wu_shift_log_le {θ x z h : ℝ} (hθ1 : θ ≤ 1) (hx3 : 3 ≤ x)
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x ^ θ) :
    |Real.log ((z + h) / x)| ≤ Real.log 2 := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxθ : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    rwa [Real.rpow_one] at h
  have hle : (z + h) / x ≤ 2 := by
    rw [div_le_iff₀ hxpos]; linarith [hz.2, hh.2, hxθ]
  have hge : (1 : ℝ) / 2 ≤ (z + h) / x := by
    rw [le_div_iff₀ hxpos]; linarith [hz.1, hh.1]
  have h1 : Real.log ((z + h) / x) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
  have h2 : Real.log ((1 : ℝ) / 2) ≤ Real.log ((z + h) / x) :=
    Real.log_le_log (by norm_num) hge
  rw [one_div, Real.log_inv] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The algebraic split of the log weight `1 / (L + c) = 1 / L - c / (L (L + c))` at one term. -/
private theorem wu_log_split_term (G v L c : ℝ) (hL : L ≠ 0) (hLc : L + c ≠ 0) :
    G * (v / (L + c)) = (G / L) * v - c * ((G / L) * (v / (L + c))) := by
  field_simp
  ring

/-- Bootstrap for the log weight: if the theta sum over `q` with a coefficient function in the unit
ball is bounded by `Kb`, then the same sum with the extra weight `1 / log ((z q + h q) / l)` is
bounded by `Kb / (1 - log 2)`. The weight splits as `1 / (L + c) = 1 / L - c / (L (L + c))` with
`L = log (x / l)` independent of `q` and `c = log ((z q + h q) / x)` of absolute value at most
`log 2`; the first term is the theta sum for the rescaled coefficients `g / max (log (x / l)) 1`,
the second is a multiple of the same weighted sum, so the supremum `U` over the unit ball satisfies
`U ≤ Kb + (log 2) U`. -/
private theorem wu_log_weight_bootstrap {θ ε x : ℝ} (hε : 0 < ε) (hθ1 : θ ≤ 1) (hx3 : 3 ≤ x)
    (hxe : Real.exp (1 / ε) ≤ x) (Q : ℕ) (z h : ℕ → ℝ) (a : ℕ → ℕ) (Kb : ℝ)
    (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) (hh : ∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ)
    (hHb : ∀ g' : ℕ → ℝ, (∀ n, |g' n| ≤ 1) →
      ∑ q ∈ Icc 1 Q, |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
        g' l * wuThetaH (z q) (h q) q (a q) l| ≤ Kb)
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    ∑ q ∈ Icc 1 Q, |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| ≤
      Kb / (1 - Real.log 2) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlrange := wu_range_log_ge (θ := θ) (ε := ε) (x := x) hε hθ1 hx3 hxe
  have hcbd : ∀ q, |Real.log ((z q + h q) / x)| ≤ Real.log 2 :=
    fun q => wu_shift_log_le hθ1 hx3 (hz q) (hh q)
  set Lset : ℕ → Finset ℕ := fun q =>
    (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q) with hLset
  set S : Set ℝ := {y : ℝ | ∃ g' : ℕ → ℝ, (∀ n, |g' n| ≤ 1) ∧
    (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
      g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|) = y} with hS
  have hSne : S.Nonempty := by
    rw [hS]
    exact ⟨0, 0, fun n => by simp, by simp⟩
  have hSbdd : BddAbove S := by
    rw [hS]
    refine ⟨∑ q ∈ Icc 1 Q, ∑ l ∈ Lset q,
      |wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l)|, ?_⟩
    rintro y ⟨g', hg', rfl⟩
    refine Finset.sum_le_sum (fun q _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg' l)
  have hstep : ∀ g' : ℕ → ℝ, (∀ n, |g' n| ≤ 1) →
      (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
        g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|)
      ≤ Kb + Real.log 2 * sSup S := by
    intro g' hg'
    set gm : ℕ → ℝ := fun n => g' n / max (Real.log (x / n)) 1 with hgm
    have hgm_bd : ∀ n, |gm n| ≤ 1 := by
      intro n
      have h4 : (0 : ℝ) < max (Real.log (x / n)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hv : gm n = g' n / max (Real.log (x / n)) 1 := by rw [hgm]
      rw [hv, abs_div, abs_of_pos h4, div_le_iff₀ h4]
      nlinarith [hg' n, le_max_right (Real.log (x / n)) 1]
    have hH := hHb gm hgm_bd
    have hgml : ∀ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊),
        gm l = g' l / Real.log (x / (l : ℝ)) := by
      intro l hl
      have h1 : 1 ≤ Real.log (x / (l : ℝ)) := hlrange l hl
      have hv : gm l = g' l / max (Real.log (x / l)) 1 := by rw [hgm]
      rw [hv, max_eq_left h1]
    have hq : ∀ q ∈ Icc 1 Q,
        |∑ l ∈ Lset q, g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|
        ≤ |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
          + Real.log 2 * |∑ l ∈ Lset q,
              gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
      intro q _
      have hc : |Real.log ((z q + h q) / x)| ≤ Real.log 2 := hcbd q
      have hid : ∑ l ∈ Lset q,
            g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))
          = ∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l
            - Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hlin := hl
        rw [hLset, Finset.mem_filter, Finset.mem_Icc] at hl
        obtain ⟨⟨hl1, hl2⟩, _⟩ := hl
        have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
        have hLl : 1 ≤ Real.log (x / (l : ℝ)) :=
          hlrange l (by rw [Finset.mem_Icc]; exact ⟨hl1, hl2⟩)
        have hLlpos : (0 : ℝ) < Real.log (x / (l : ℝ)) := by linarith
        have hzh : (0 : ℝ) < z q + h q := by
          have h1 := (hz q).1
          have h2 := (hh q).1
          linarith
        have hW : Real.log ((z q + h q) / (l : ℝ)) =
            Real.log (x / (l : ℝ)) + Real.log ((z q + h q) / x) := by
          have h1 : (0 : ℝ) < x / (l : ℝ) := div_pos hxpos hlpos
          have h2 : (0 : ℝ) < (z q + h q) / x := div_pos hzh hxpos
          rw [← Real.log_mul h1.ne' h2.ne']
          congr 1
          field_simp
        have hgl := hgml l (by rw [Finset.mem_Icc]; exact ⟨hl1, hl2⟩)
        rw [hW, hgl]
        refine wu_log_split_term (g' l) (wuThetaH (z q) (h q) q (a q) l)
          (Real.log (x / (l : ℝ))) (Real.log ((z q + h q) / x)) (ne_of_gt hLlpos) ?_
        have hc' := abs_le.mp hc
        linarith [hc'.1, hLl, hlog2]
      rw [hid]
      have hB : (0 : ℝ) ≤ |∑ l ∈ Lset q,
          gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := abs_nonneg _
      calc |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l
              - Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|
          ≤ |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
              + |Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
            have hab := abs_add_le (∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l)
              (-(Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))))
            simpa [sub_eq_add_neg] using hab
        _ = |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
              + |Real.log ((z q + h q) / x)| * |∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
            rw [abs_mul]
        _ ≤ |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
              + Real.log 2 * |∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
            have h1 := mul_le_mul_of_nonneg_right hc hB
            linarith
    calc (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
          g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|)
        ≤ ∑ q ∈ Icc 1 Q, (|∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
            + Real.log 2 * |∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|) :=
          Finset.sum_le_sum hq
      _ = (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|)
            + Real.log 2 * (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ Kb + Real.log 2 * sSup S := by
          refine add_le_add hH ?_
          refine mul_le_mul_of_nonneg_left ?_ hlog2pos.le
          refine le_csSup hSbdd ?_
          rw [hS]
          exact ⟨gm, hgm_bd, rfl⟩
  have hSbound : sSup S ≤ Kb + Real.log 2 * sSup S := by
    refine csSup_le hSne ?_
    rintro y hy
    rw [hS] at hy
    obtain ⟨g', hg', rfl⟩ := hy
    exact hstep g' hg'
  have hfin : sSup S ≤ Kb / (1 - Real.log 2) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - Real.log 2)]
    linarith
  refine le_trans (le_csSup hSbdd ?_) hfin
  rw [hS]
  exact ⟨g, hg, rfl⟩

/-- LEAF: the term Theta_H(z, h) / log ((z + h) / l) of the partial summation, Wu 1993 page 111,
same B. Expand 1 / (log (x / l) + c) in powers of c = log ((z + h) / x), |c| at most log 2, which
depends on q only; the rescaled coefficients g(l) (epsilon log x)^(k+1) / log (x / l)^(k+1), zero
off the l range, are admissible; truncate at depth A + 3. Tail and details in the notes
file, notes/burst-20261209/Cai2002-S4-01-p5.md. Class MEDIUM. -/
theorem leaf_split118_wu_theta_log_weight :
    WuSumBound wuThetaH →
      WuSumBound (fun z h q a l => wuThetaH z h q a l / Real.log ((z + h) / l)) := by
  intro h0 θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K, hK, x0, H⟩ := h0 θ ε A hε hθ hθ1 hA
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨B, hB, K / (1 - Real.log 2), div_pos hK (by linarith),
    max x0 (max 3 (Real.exp (1 / ε))), ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := ((le_max_left _ (Real.exp (1 / ε))).trans (le_max_right x0 _)).trans hx
  have hxe : Real.exp (1 / ε) ≤ x :=
    ((le_max_right _ (Real.exp (1 / ε))).trans (le_max_right x0 _)).trans hx
  have hb := wu_log_weight_bootstrap (θ := θ) (ε := ε) (x := x) hε hθ1 hx3 hxe
    ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ z h a (K * x ^ θ / Real.log x ^ A) hz hh
    (fun g' hg' => H x hx0 g' hg' a h z ha hh hz) g hg
  refine hb.trans (le_of_eq ?_)
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : (0 : ℝ) < Real.log x := by
    have h3 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hxpos]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hxθ : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hxpos θ).ne'
  have hlogA : Real.log x ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogpos A).ne'
  have h1m : (1 - Real.log 2) ≠ 0 := by linarith
  field_simp

/-- LEAF: the integral term of the partial summation, Wu 1993 page 111, same B. Expand the weight
as in the log weight LEAF, the shift c(t) depending on t but not l; at each q replace the supremum
over t in [0, h q] by a nearly maximising t_q, an admissible choice of h at q; the t integral costs
at most h / (x / 2). Details in the notes file, notes/burst-20261209/Cai2002-S4-01-p5.md.
Class MEDIUM. -/
theorem leaf_split118_wu_theta_integral_kernel :
    WuSumBound wuThetaH →
      WuSumBound (fun z h q a l =>
        ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
  sorry

/-- The truncated geometric series for the weight 1 / (log (x / l) + c) of the log weight LEAF, exactly: 1 / (L + c) is the sum over k below m of (-c)^k / L^(k + 1) plus (-c)^m / (L^m (L + c)). -/
theorem wu_geom_inv_trunc (L c : ℝ) (hL : L ≠ 0) (hLc : L + c ≠ 0) (m : ℕ) :
    1 / (L + c) = (∑ k ∈ range m, (-c) ^ k / L ^ (k + 1)) + (-c) ^ m / (L ^ m * (L + c)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have : (-c) ^ m / (L ^ m * (L + c)) =
        (-c) ^ m / L ^ (m + 1) + (-c) ^ (m + 1) / (L ^ (m + 1) * (L + c)) := by
      field_simp
      ring
    linarith


/-- The remainder of the truncated geometric series is at most (|c| / L)^m / (L - |c|) for |c| below L, so for L at least epsilon log x and |c| at most log 2 it decays like log x to the minus m. -/
theorem wu_geom_tail_le (L c : ℝ) (hL : 0 < L) (hc : |c| < L) (m : ℕ) :
    |(-c) ^ m / (L ^ m * (L + c))| ≤ (|c| / L) ^ m / (L - |c|) := by
  have hLc : 0 < L + c := by have := neg_abs_le c; linarith
  have hpos : 0 < L - |c| := by linarith
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_pow, abs_of_pos hL, abs_of_pos hLc, div_pow,
    div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have := neg_abs_le c
  have h2 : 0 ≤ L ^ m := by positivity
  nlinarith [pow_pos hL m]

/-- `WuSumBound` is closed under sums of kernels: take B the larger of the two, since a larger B
shrinks the range of q and all terms are nonnegative. -/
theorem wuSumBound_add (F G : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ)
    (hF : WuSumBound F) (hG : WuSumBound G) :
    WuSumBound (fun z h q a l => F z h q a l + G z h q a l) := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, K1, hK1, x1, H1⟩ := hF θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, K2, hK2, x2, H2⟩ := hG θ ε A hε hθ hθ1 hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, K1 + K2, by positivity,
    max (max x1 x2) 3, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : x2 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hQ : ∀ B : ℝ, B ≤ max B1 B2 → ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊ ≤
      ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ := by
    intro B hB
    refine Nat.floor_le_floor ?_
    have h1 : Real.log x ^ B ≤ Real.log x ^ max B1 B2 :=
      Real.rpow_le_rpow_of_exponent_le hlog hB
    have h2 : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
    have h3 : 0 ≤ x ^ (θ - 1 / 2) := (Real.rpow_pos_of_pos (by linarith) _).le
    exact div_le_div_of_nonneg_left h3 h2 h1
  have e1 := H1 x hx1 g hg a h z ha hh hz
  have e2 := H2 x hx2 g hg a h z ha hh hz
  have hsub : ∀ B : ℝ, B ≤ max B1 B2 → ∀ T : ℕ → ℝ, (∀ q, 0 ≤ T q) →
      ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊, T q ≤
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊, T q := by
    intro B hB T hT
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hT q)
    exact Finset.Icc_subset_Icc le_rfl (hQ B hB)
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * (F (z q) (h q) q (a q) l + G (z q) (h q) q (a q) l)|
      ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
        (|∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * F (z q) (h q) q (a q) l| +
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * G (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        have : ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * (F (z q) (h q) q (a q) l + G (z q) (h q) q (a q) l) =
            (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * F (z q) (h q) q (a q) l) +
            ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * G (z q) (h q) q (a q) l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun l _ => by ring)
        rw [this]
        exact abs_add_le _ _
    _ = ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * F (z q) (h q) q (a q) l| +
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * G (z q) (h q) q (a q) l| := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / Real.log x ^ A + K2 * x ^ θ / Real.log x ^ A := by
        refine add_le_add ((hsub B1 (le_max_left _ _) _ (fun q => abs_nonneg _)).trans e1)
          ((hsub B2 (le_max_right _ _) _ (fun q => abs_nonneg _)).trans e2)
    _ = (K1 + K2) * x ^ θ / Real.log x ^ A := by ring

/-- `WuSumBound` transfers along a pointwise identity of kernels that holds for 1 at most l,
l below z and h at least zero: for x large and l at most x^((5 theta - 3)/2 - epsilon), which is
at most x^(1 - epsilon) below x / 2 below z, those conditions hold at every term. -/
theorem wuSumBound_congr (F F' : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ) (hF : WuSumBound F)
    (hid : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z → F' z h q a l = F z h q a l) :
    WuSumBound F' := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K, hK, x1, H1⟩ := hF θ ε A hε hθ hθ1 hA
  refine ⟨B, hB, K, hK, max (max x1 3) ((3 : ℝ) ^ (1 / ε)), fun x hx g hg a h z ha hh hz => ?_⟩
  have hx1 : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxe : (3 : ℝ) ^ (1 / ε) ≤ x := (le_max_right _ _).trans hx
  have hxe2 : 3 ≤ x ^ ε := by
    have h0 : (0 : ℝ) ≤ 3 ^ (1 / ε) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have := Real.rpow_le_rpow h0 hxe hε.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at this
  have hx0 : (0 : ℝ) < x := by linarith
  have hlt : ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, (l : ℝ) < x / 2 := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have h1 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      (Nat.cast_le.mpr hl.2).trans (Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le)
    have h2 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : x ^ (1 - ε) = x / x ^ ε := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
    have h4 : x / x ^ ε ≤ x / 3 := div_le_div_of_nonneg_left hx0.le (by norm_num) hxe2
    linarith
  have e1 := H1 x hx1 g hg a h z ha hh hz
  refine le_trans (le_of_eq ?_) e1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hl' := Finset.mem_filter.mp hl
  have hlz : (l : ℝ) < z q := by
    have := hlt l hl'.1
    have := (hz q).1
    linarith
  rw [hid (z q) (h q) q (a q) l (hh q).1 (Finset.mem_Icc.mp hl'.1).1 hlz]

/-- The bounded coefficient form of Wu 1993 display 1.7 from display 1.5 for theta, by the three
LEAFs of this file: the exact statement of `leaf_split118_wu_theta_imp_thm2_bdd`. CONDITIONAL
ON them. -/
theorem wuThm2_of_partial_split : type_of% leaf_split118_wu_theta_imp_thm2_bdd := fun hθ =>
  wuSumBound_congr _ _
    (wuSumBound_add _ _ (leaf_split118_wu_theta_log_weight hθ)
      (leaf_split118_wu_theta_integral_kernel hθ))
    (fun z h q a l hh hl hlz => wu_partial_sum_identity z h q a l hh hl hlz)

#print axioms wu_prime_abel_sum
#print axioms wu_main_term_identity
#print axioms wu_main_integrable
#print axioms wu_partial_sum_identity
#print axioms wu_geom_inv_trunc
#print axioms wu_geom_tail_le
#print axioms wuSumBound_add
#print axioms wuSumBound_congr
#print axioms wuThm2_of_partial_split

end LeanLab.Cai2002

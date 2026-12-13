/-
P0069, Baker Harman Pintz 1997, pages 41 and 42. ROUTE BURST S3 burst-20261208, unit S3-01.

Split of the HARD LEAF `Decomp312bFeed1122.t131_leaf_upper_discarded_excess` of
Decomp312bFeed1122T131Leaves.lean. The declaration `t131_leaf_upper_discarded_excess_of_leaves`
below has the exact statement of that leaf and is proved from four new LEAF pieces with no
other gap. The excess D is written out as the paper's c1 minus the prime indicator:
- E2, the rough part rho of k, psi of k and x to the power 1/2 on page 41, minus the prime
  indicator. It vanishes on I1 for large x, so its I1 density is 0. PROVED here.
- E5, the discarded C5 regions of Lemma 28 and page 42, at most a dozen of them, each with
  sign minus one in display 4.25, so minus the Buchstab sum is nonnegative. PROVED.
- E7, the discarded C7 regions of page 41, for which display 4.2 is unavailable, also with
  sign minus one. PROVED nonnegative.
The generic signed sum 4.25 is `MinorantDefs1208.buchstabSum`, reused, no new definition.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.Decomp312aSupplyAdd

namespace LeanLab.BHP1997.T131DiscardedSplit1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral for the discarded C5:
alpha1 at most alpha2 up to alpha5 at most 1 minus the sum, which is below 0.18, and
0.46 at most alpha1 plus alpha2 plus alpha3 at most 0.5. Index i is the paper's i plus 1. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, display 4.25 with j equal to 5: n1 to n5 carry psi of n i and
n i, so each is a prime or 1, and the last variable n6 carries psi of n6 and n5, so all its
prime factors are at least n5, as in the ordering n1 at most n6 of Lemma 28. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-! ### The four LEAF pieces -/

/-- LEAF: P0069 page 42, the integral display for the discarded C5 regions. Class MEDIUM,
a numerical integral over a compact polytope on which the integrand is bounded. The paper
states the bound 10 to the minus 6. Two independent numerical computations in this burst
give about 1.79 times 10 to the minus 6, so this leaf asks for 2 times 10 to the minus 6,
which is enough for the page 42 conclusion u1 below 1.0001; see the QUESTION in
notes/burst-20261208/BHP1997-S3-01.md. -/
theorem leaf_page42_integral_bound :
    ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) < 2 / 10 ^ 6 := by
  sorry

/-- LEAF: P0069 page 42, the density of one discarded C5 region, Lemma 28 and the sentence
before the integral display. Class HARD. On I1 the variables of a region inside Region42 are
six primes n1 at most n6 with n6 below x to the power 0.18, at most n5 squared, so the
I1 density is the integral of 1 over alpha1 to alpha5 times 1 minus their sum over the
region, by the prime number theorem with the Siegel Walfisz error in n6, at most the
integral over Region42. The region is a closed polytope, as the paper's regions are. -/
theorem leaf_discarded_c5_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k)) := by
  sorry

/-- LEAF: P0069 page 42, the divisor bound for one discarded C5 sum. Class MEDIUM. A nonzero
term has n1 to n5 prime, since Region42 forces every alpha i to be at least 0.10, and
ordered, so the term is fixed by the divisor of k that is the product of n1 to n5, by unique factorization. Each
term has absolute value at most 1, so the sum is at most the number of divisors of k. -/
theorem leaf_discarded_c5_divisor_bound (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ) (k : ℕ) :
    |buchstabSum 5 D c5Cut x k| ≤ ((k.divisors.card : ℕ) : ℝ) := by
  let α (n : Fin 6 → ℕ) (i : Fin 5) := Real.log (n i.castSucc : ℝ) / Real.log x
  let T := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ D (α n))
  let ψ (n : Fin 6 → ℕ) (i : Fin 6) := roughIndicator (n i) ⌈c5Cut n i⌉₊
  let U := T.filter (fun n => ∀ i : Fin 5, ψ n i.castSucc = 1)
  change |buchstabSum 5 D c5Cut x k| ≤ _
  have hsum : buchstabSum 5 D c5Cut x k = ∑ n ∈ U, (-1 : ℝ) ^ 5 * ∏ i, ψ n i := by
    unfold buchstabSum U
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : ∀ i : Fin 5, ψ n i.castSucc = 1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hzero : ψ n i.castSucc = 0 := by
        dsimp only [ψ, roughIndicator] at hi ⊢
        split_ifs at hi ⊢ <;> simp_all
      rw [Finset.prod_eq_zero (Finset.mem_univ i.castSucc) hzero, mul_zero]
  have hfacts (n : Fin 6 → ℕ) (hn : n ∈ U) :
      (∀ i, n i ∈ k.divisors) ∧ (∏ i, n i) = k ∧
      (∀ i : Fin 5, (n i.castSucc).Prime) ∧ Monotone (fun i : Fin 5 => n i.castSucc) := by
    have hh := Finset.mem_filter.mp hn
    have hh' := Finset.mem_filter.mp hh.1
    have hdiv (i : Fin 6) : n i ∈ k.divisors := Fintype.mem_piFinset.mp hh'.1 i
    have hpos (i : Fin 6) : 0 < n i := Nat.pos_of_mem_divisors (hdiv i)
    have hregion := hD (α n) hh'.2.2
    change α n 0 ≤ α n 1 ∧ α n 1 ≤ α n 2 ∧ α n 2 ≤ α n 3 ∧
      α n 3 ≤ α n 4 ∧ α n 4 ≤ 1 - ∑ i, α n i ∧ 1 - ∑ i, α n i < 0.18 ∧
      0.46 ≤ α n 0 + α n 1 + α n 2 ∧ α n 0 + α n 1 + α n 2 ≤ 0.5 at hregion
    obtain ⟨h01, h12, h23, h34, h4, hupper, hlower, _⟩ := hregion
    have hm : Monotone (α n) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact h34
    have hα (i : Fin 5) : 0 < α n i := by
      have hlow : 0 < α n 0 := by linarith only [h12, h23, h34, h4, hupper, hlower]
      exact hlow.trans_le (hm (Fin.zero_le _))
    have hlog (i : Fin 6) : 0 ≤ Real.log (n i : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpos i)
    have hx : 0 < Real.log x := by
      rcases div_pos_iff.mp (hα 0) with hpos' | hneg
      · exact hpos'.2
      · exact False.elim (not_lt_of_ge (hlog _) hneg.1)
    refine ⟨hdiv, hh'.2.1, ?_, ?_⟩
    · intro i
      have hnot : n i.castSucc ≠ 1 := by
        intro he
        have h := hα i
        simp [α, he] at h
      have htwo : 2 ≤ n i.castSucc := by have := hpos i.castSucc; omega
      have hψ := hh.2 i
      have hne : i.castSucc ≠ Fin.last 5 := Fin.castSucc_ne_last i
      have hz : c5Cut n i.castSucc = (n i.castSucc : ℝ) := ite_eq_right hne
      change roughIndicator (n i.castSucc) ⌈c5Cut n i.castSucc⌉₊ = 1 at hψ
      rw [hz, Nat.ceil_natCast] at hψ
      have hfac : n i.castSucc ≤ (n i.castSucc).minFac := by
        by_contra h
        simp [roughIndicator, hnot, h] at hψ
      exact Nat.prime_def_minFac.mpr ⟨htwo, le_antisymm (Nat.minFac_le (hpos _)) hfac⟩
    · intro i j hij
      have halpha := hm hij
      have hlog_le := (div_le_div_iff_of_pos_right hx).mp halpha
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hpos i.castSucc)
        (by exact_mod_cast hpos j.castSucc)).mp hlog_le
  let prod (n : Fin 6 → ℕ) := ∏ i : Fin 5, n i.castSucc
  have hprod (n : Fin 6 → ℕ) (hn : n ∈ U) : prod n * n (Fin.last 5) = k :=
    (Fin.prod_univ_castSucc n).symm.trans (hfacts n hn).2.1
  have hprefix (n : Fin 6 → ℕ) (hn : n ∈ U) :
      List.ofFn (fun i : Fin 5 => n i.castSucc) = (prod n).primeFactorsList := by
    apply List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr (hfacts n hn).2.2.2)
      (Nat.primeFactorsList_sorted _)
    apply Nat.primeFactorsList_unique List.prod_ofFn
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (hfacts n hn).2.2.1 i
  have hcard : U.card ≤ k.divisors.card := by
    apply Finset.card_le_card_of_injOn prod
    · intro n hn
      have hk : k ≠ 0 := (Nat.mem_divisors.mp ((hfacts n hn).1 0)).2
      exact Nat.mem_divisors.mpr ⟨⟨n (Fin.last 5), (hprod n hn).symm⟩, hk⟩
    · intro n hn m hm he
      have he' : (fun i : Fin 5 => n i.castSucc) = fun i : Fin 5 => m i.castSucc :=
        List.ofFn_injective (by rw [hprefix n hn, he, hprefix m hm])
      have hp : 0 < prod n := Finset.prod_pos fun i _ => Nat.pos_of_mem_divisors ((hfacts n hn).1 i.castSucc)
      have hlast : n (Fin.last 5) = m (Fin.last 5) :=
        Nat.eq_of_mul_eq_mul_left hp (by rw [hprod n hn, he, hprod m hm])
      funext i
      exact Fin.lastCases hlast (fun j => congrFun he' j) i
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      apply Finset.prod_le_one₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        exact (abs_of_nonneg (roughIndicator_mem _ _).1).trans_le (roughIndicator_mem _ _).2
    _ = (U.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

/-- LEAF: P0069 pages 41 and 42, the construction of c1: the final identity for rho of k on
page 41, Lemma 17 c to reach C5, Lemma 28 for the discarded C5, at most a dozen of them in
Region42, the discarded C7 where 4.2 is unavailable, and display 4.1 of page 24 for the
tapered kept family by Theorem 4 and Lemmas 10, 12 to 17. Class HARD. The budget 7 times
10 to the minus 5 for the seven dimensional integrals is the part of 0.0001 left after the
dozen C5 integrals of leaf_page42_integral_bound; the paper says only that they are so
small, see the QUESTION in the notes. -/
theorem leaf_upper_kept_construction (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ Region42) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∃ C : ℝ, ∀ x k, |buchstabSum 7 D7 z7 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k +
          ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
            ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k))) x k) := by
  sorry

/-! ### PROVED glue -/

/-- Display 4.25, a sum of odd depth is minus a sum of products of psi values, so it is at
most 0 and may be discarded in an upper bound. PROVED. -/
theorem buchstabSum_nonpos_of_odd {j : ℕ} (hj : Odd j) (R : (Fin j → ℝ) → Prop)
    (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) :
    buchstabSum j R z x k ≤ 0 := by
  unfold buchstabSum
  apply Finset.sum_nonpos
  intro n _
  rw [hj.neg_one_pow, neg_one_mul, neg_nonpos]
  exact Finset.prod_nonneg (fun i _ => (roughIndicator_mem _ _).1)

/-- The zero family has I1 density 0. PROVED. -/
theorem referenceDensity_zero : ReferenceDensity 0 (fun _ _ => 0) := by
  intro A _
  refine ⟨0, 0, fun x _ q _ _ χ => ?_⟩
  simp [referenceAverage]

/-- Reference densities add over a finite family. PROVED from
`Decomp312aSupplyAdd.referenceDensity_add`. -/
theorem referenceDensity_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (a : ι → ℝ → ℕ → ℝ) (h : ∀ i ∈ s, ReferenceDensity (u i) (a i)) :
    ReferenceDensity (∑ i ∈ s, u i) (fun x k => ∑ i ∈ s, a i x k) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using referenceDensity_zero
  | insert i s hi ih =>
      have h1 := h i (Finset.mem_insert_self i s)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have h3 := Decomp312aSupplyAdd.referenceDensity_add h1 h2
      rw [Finset.sum_insert hi]
      have e : (fun x k => ∑ j ∈ insert i s, a j x k) =
          (fun x k => a i x k + ∑ j ∈ s, a j x k) := by
        funext x k
        rw [Finset.sum_insert hi]
      rw [e]
      exact h3

/-- For large `x` the left end of I1 is at least 3x/4. PROVED, verbatim transplant of
`Decomp312bFeed1122.t131_eventually_left_end_I1`, whose file is not imported. -/
theorem eventually_left_end_I1 :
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
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- P0069 page 41, rho of k is the prime indicator on 2 at most k at most x, so the excess
E2 vanishes there. PROVED from `MinorantDefs1208.lowerRho_le_primeWeight`. -/
theorem e2_eq_zero {x : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) = 0 := by
  rw [if_neg (by omega)]
  by_cases hp : k.Prime
  · have : primeWeight k = 1 := by unfold primeWeight; simp [hp]
    rw [this, sub_self, zero_mul]
  · have h0 : primeWeight k = 0 := by unfold primeWeight; simp [hp]
    have hle := lowerRho_le_primeWeight hk2 hkx
    have hge := (roughIndicator_mem k (topCut x)).1
    have : lowerRho x k = 0 := by
      rw [h0] at hle
      unfold lowerRho at *
      linarith
    rw [this, mul_zero]

/-- P0069 page 41, the excess E2 of rho over the prime indicator has I1 density 0, since I1
lies in 2 at most k at most x for large x. PROVED. -/
theorem e2_density_zero :
    ReferenceDensity 0 (section4SiftedFamily
      (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) := by
  intro A _
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_left_end_I1.and (eventually_ge_atTop (4 : ℝ)))
  refine ⟨0, X, fun x hx q _ _ χ => ?_⟩
  obtain ⟨hI1, hx4⟩ := hX x hx
  have hzero : referenceAverage (section4SiftedFamily
      (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) x χ = 0 := by
    unfold referenceAverage
    rw [Finset.sum_eq_zero, zero_div]
    intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    have h3 : 3 ≤ ⌊x - referenceWidth x⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    have hk2 : 2 ≤ k := by omega
    have hkx : (k : ℝ) ≤ x := by
      have := Nat.floor_le (show (0 : ℝ) ≤ x by linarith)
      have hk3 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hk'.2
      linarith
    unfold section4SiftedFamily
    simp only []
    rw [e2_eq_zero hk2 hkx]
    simp
  rw [hzero]
  simp

/-- The page 41 excess E2 is nonnegative and at most the number of divisors. PROVED. -/
theorem e2_bounds (x : ℝ) (k : ℕ) :
    0 ≤ (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) ∧
      |(if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)| ≤
        ((k.divisors.card : ℕ) : ℝ) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hpw : 0 ≤ primeWeight k ∧ primeWeight k ≤ 1 := by
      unfold primeWeight; split_ifs <;> norm_num
    have hr := roughIndicator_mem k (topCut x)
    have hnn : 0 ≤ (1 - primeWeight k) * lowerRho x k :=
      mul_nonneg (by linarith) (by unfold lowerRho; exact hr.1)
    refine ⟨hnn, ?_⟩
    rw [abs_of_nonneg hnn]
    have hle1 : (1 - primeWeight k) * lowerRho x k ≤ 1 := by
      have : lowerRho x k ≤ 1 := by unfold lowerRho; exact hr.2
      have h0 : 0 ≤ lowerRho x k := by unfold lowerRho; exact hr.1
      nlinarith
    have hd : 1 ≤ k.divisors.card :=
      Finset.card_pos.mpr ⟨k, Nat.mem_divisors_self k hk⟩
    have hd' : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by exact_mod_cast hd
    linarith

/-! ### Assembly -/

/-- The exact statement of `Decomp312bFeed1122.t131_leaf_upper_discarded_excess`, PROVED from
the four LEAF pieces above, with D equal to E2 plus the dozen discarded C5 sums plus the
discarded C7 sum, v equal to the sum of their densities, below
0 plus 12 times 2 times 10 to the minus 6 plus 7 times 10 to the minus 5. -/
theorem t131_leaf_upper_discarded_excess_of_leaves (h4 : Thm4.Theorem4Paper) (ε : ℝ)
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
  have hB := fun r => leaf_discarded_c5_density (D5 r) (hD5 r).1 (hD5 r).2
  choose v5 hv50 hv5I hv5d using hB
  set I5 := ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) with hI5
  have hI := leaf_page42_integral_bound
  rw [← hI5] at hI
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
            exact leaf_discarded_c5_divisor_bound (D5 r) (hD5 r).1 x k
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

end LeanLab.BHP1997.T131DiscardedSplit1208

#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.buchstabSum_nonpos_of_odd
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.referenceDensity_zero
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.referenceDensity_finset_sum
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.eventually_left_end_I1
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.e2_eq_zero
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.e2_density_zero
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.e2_bounds
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.t131_leaf_upper_discarded_excess_of_leaves

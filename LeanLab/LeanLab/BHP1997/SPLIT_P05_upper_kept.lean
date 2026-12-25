/-
P0069, Baker Harman Pintz 1997, pages 24, 32, 33, 41 and 42. Job P05, 2026-12-25.

Split of `T131DiscardedSplit1208.leaf_upper_kept_construction`, the page 41 construction of
the upper weight c1. The paper decomposes rho of k, which is psi of k and x to the power 1/2,
by display 4.14 as on page 32, Lemma 17 c always reaches C5, certain C5 and any C7 for which
display 4.2 is unavailable are discarded with their sign minus one, and the kept terms, the
initial rough term psi of k and x to the power 11 over 90 together with the kept signed
Buchstab sums 4.25 of depths 1 to 7, each satisfy display 4.1 by Theorem 4 and Lemmas 10 and
12 to 17. Lemma 28 and the page 42 count place every discarded C5 in Region42.

The old proof route of the target in T131DiscardedSplit1208 took the discarded data empty
and left display 4.1 for the taper times the sifted rough count rho itself. That statement
is stronger than what the paper proves: the paper discards exactly those regions for which
4.1 cannot be shown, so it never asserts 4.1 for rho. The split below states the paper's
claim instead. One LEAF carries the schedule: the discarded C5 and C7 data, the kept family
with its depths, regions and cutoffs, the exact signed identity on the dyadic window, the
prefix multiplicity of the discarded C7 term, its reference density, and display 4.1 for each
kept term. Everything else, the seed identity above the square root cutoff, the transfer of
display 4.1 along eventual equality on the window, additivity over the kept family and the
divisor bound of the C7 term, is PROVED here, and the target follows with no sorry of its own.
The schedule leaf has the same shape as `Recut884_T131DiscardedSplit1208.leaf_upper_terminal_schedule`,
which cannot be imported here because that file imports the target's file; the initial rough
term is the depth 0 member of the kept family here, so there is one leaf, not two.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.Decomp312aSupplyAdd

namespace LeanLab.BHP1997.SplitP05UpperKept
open Classical Filter
open LeanLab.BHP1997.Decomp312c LeanLab.BHP1997.DecompC165b LeanLab.BHP1997.Decomp132
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.Task308
open scoped BigOperators

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral for the discarded C5, as in
T131DiscardedSplit1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoff data of display 4.25 with j equal to 5, as in
T131DiscardedSplit1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

local notation "bump" => (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
local notation "dyadic" => (fun x : ℝ => Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
local notation "taperSift" => (fun (a : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) =>
  bump ((k : ℝ) / x) * section4SiftedFamily a x k)

local notation "depthSevenTuples" => (fun (D : (Fin 7 → ℝ) → Prop) (x : ℝ) (k : ℕ) =>
  (Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ D (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x)))
local notation "roughProduct" => (fun (z : (Fin 8 → ℕ) → Fin 8 → ℝ) (n : Fin 8 → ℕ) =>
  ∏ i, roughIndicator (n i) ⌈z n i⌉₊)
local notation "prefixProduct" => (fun n : Fin 8 → ℕ => ∏ i : Fin 7, n i.castSucc)

/-! ### PROVED glue -/

/-- P0069 pages 32 and 41. Above the square root cutoff the prime weight plus its rough
composite excess is the rough count rho. Transplant of
`T131UpperMellin866.upper_rough_seed_eq`. PROVED. -/
theorem upper_seed_eq {x : ℝ} {k : ℕ} (hk : Real.sqrt x < (k : ℝ)) :
    primeWeight k + (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) =
      lowerRho x k := by
  have hk0 : k ≠ 0 := by
    intro h
    simp only [h, Nat.cast_zero, not_lt_of_ge (Real.sqrt_nonneg x)] at hk
  by_cases hp : k.Prime
  · have hcut : topCut x ≤ k :=
      Nat.succ_le_of_lt ((Nat.floor_lt (Real.sqrt_nonneg x)).2 hk)
    have hmin : topCut x ≤ k.minFac := by simpa only [hp.minFac_eq] using hcut
    have hr : lowerRho x k = 1 := ite_eq_left (Or.inr hmin)
    simp [primeWeight, hp, hk0, hr]
  · simp [primeWeight, hp, hk0]

/-- P0069 page 41. Under the taper, which vanishes at or below 5x over 8, the kept family
primeWeight plus its rough excess plus any addition c equals rho plus c, for x at least 4.
Transplant of `T131UpperMellin866.upper_tapered_rough_seed_eq` at the lab taper. PROVED. -/
theorem taper_kept_eq_rough (c : ℝ → ℕ → ℝ) {x : ℝ} (hx : 4 ≤ x) (k : ℕ) :
    bump ((k : ℝ) / x) * section4SiftedFamily (fun x k => primeWeight k +
      ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) + c x k)) x k =
    bump ((k : ℝ) / x) * section4SiftedFamily (fun x k => lowerRho x k + c x k) x k := by
  by_cases hzero : bump ((k : ℝ) / x) = 0
  · simp only [hzero, zero_mul]
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 4).trans_le hx
  have hk : (5 / 8 : ℝ) < (k : ℝ) / x := by
    by_contra! h
    apply hzero
    apply ContDiffBump.zero_of_le_dist
    show (1 / 2 : ℝ) ≤ dist ((k : ℝ) / x) (9 / 8)
    rw [Real.dist_eq]
    linarith [neg_le_abs ((k : ℝ) / x - 9 / 8)]
  have hk' := (lt_div_iff₀ hx0).mp hk
  have hsqrt : Real.sqrt x ≤ x / 2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hseed := upper_seed_eq (x := x) (k := k) (by linarith)
  simp only [section4SiftedFamily, ← add_assoc, hseed]

/-- P0069 page 24, display 4.1 transfers along eventual equality of the coefficients on
the dyadic window. Transplant of `Recut884_T131DiscardedSplit1208.leaf_mean_value_congr_window`.
PROVED. -/
theorem meanValue41_congr_eventually {ε : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, b x k = a x k)
    (ha : MeanValue41 ε a) : MeanValue41 ε b := by
  intro A hA
  obtain ⟨C, X, hC⟩ := ha A hA
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h
  refine ⟨C, max X Y, fun x hx q hq hqA χ σ hσ => ?_⟩
  have he : ∀ t : ℝ,
      ‖∑ k ∈ dyadic x, (b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖ =
      ‖∑ k ∈ dyadic x, (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖ := by
    intro t
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hY x ((le_max_right _ _).trans hx) k hk]
  simp_rw [he]
  exact hC x ((le_max_left _ _).trans hx) q hq hqA χ σ hσ

/-- P0069 page 24, display 4.1 is additive over a finite family, for epsilon below 0.675.
Transplant of `Recut884_T131DiscardedSplit1208.leaf_mean_value_finset_sum`, from
`Decomp312aSupplyAdd.meanValue41_add`. PROVED. -/
theorem meanValue41_finset_sum {ι : Type*} {ε : ℝ} (hε : ε < 0.675) (s : Finset ι)
    (a : ι → ℝ → ℕ → ℝ) (ha : ∀ i ∈ s, MeanValue41 ε (a i)) :
    MeanValue41 ε (fun x k => ∑ i ∈ s, a i x k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro A _
    refine ⟨0, 0, fun x hx q hq hqA χ σ hσ => ?_⟩
    simp
  | insert i s hi ih =>
    have hi' := ha i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using Decomp312aSupplyAdd.meanValue41_add hε hi' hs

/-- P0069 page 32 display 4.25 and page 42. The discarded C7 coefficient is at most the
maximum multiplicity of a prefix product among the tuples with nonzero rough weight, times
the number of divisors. Transplant of
`Recut884_T131DiscardedSplit1208.leaf_c7_divisor_bound_of_fibers`. PROVED. -/
theorem c7_divisor_bound_of_fibers (D : (Fin 7 → ℝ) → Prop)
    (z : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ)
    (hM : ∀ x k, ∀ u ∈ (k : ℕ).divisors,
      ((depthSevenTuples D x k).filter
        (fun p => roughProduct z p ≠ 0 ∧ prefixProduct p = u)).card ≤ M) :
    ∀ x k, |buchstabSum 7 D z x k| ≤ (M : ℝ) * ((k.divisors.card : ℕ) : ℝ) := by
  intro x k
  let S := depthSevenTuples D x k
  let U := S.filter fun n => roughProduct z n ≠ 0
  have hdiv (n : Fin 8 → ℕ) (hn : n ∈ U) : prefixProduct n ∈ k.divisors := by
    have hdata := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    refine Nat.mem_divisors.mpr ⟨⟨n (Fin.last 7), ?_⟩, ?_⟩
    · rw [← Fin.prod_univ_castSucc n]
      exact hdata.2.1.symm
    · exact (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hdata.1 0)).2
  have hcard : U.card ≤ M * k.divisors.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := prefixProduct) hdiv M
    intro u hu
    simpa only [U, S, Finset.filter_filter, and_assoc] using hM x k u hu
  have hsum : buchstabSum 7 D z x k = ∑ n ∈ U, (-1 : ℝ) ^ (7 : ℕ) * roughProduct z n := by
    unfold buchstabSum
    exact (Finset.sum_filter_of_ne fun _ _ hn => right_ne_zero_of_mul hn).symm
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ =>
        (abs_of_nonneg (roughIndicator_mem _ _).1).trans_le (roughIndicator_mem _ _).2
    _ = (U.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

/-! ### The LEAF -/

/-- LEAF: P0069 page 32 displays 4.24 and 4.25, Lemma 17 on pages 33 and 34, Lemma 28 on
pages 41 and 42, the page 42 count, and display 4.1 of page 24 by Theorem 4 and Lemmas 10
and 12 to 17. Class HARD. The page 41 schedule of the upper construction c1: at most a
dozen discarded C5 regions, each a closed polytope inside Region42; discarded C7 data
whose tuples with nonzero rough weight have at most M members over each prefix product;
the I1 density of the discarded C7 term, which the paper says is so small that u1 is below
1.0001, so below 7 times 10 to the minus 5 here after the dozen C5 integrals of
`T131DiscardedSplit1208.leaf_page42_integral_bound`; a kept family of n signed Buchstab sums
of depths at most 7, whose depth 0 member is the initial rough term psi of k and x to the
power 11 over 90; the exact signed identity rho plus the discarded sums equals the kept sum,
for all large x and every k of the dyadic window where the taper is nonzero; and display 4.1
for the taper times the sifted kept terms, one by one. The identity is the paper's final
identity on page 41 with the discarded sums moved to the left, where the discarded C5 sums
carry the cutoff data c5Cut of Lemma 28. -/
theorem leaf_upper_schedule (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ) (n : ℕ) (depth : Fin n → ℕ)
      (region : ∀ i, ℝ → (Fin (depth i) → ℝ) → Prop)
      (cut : ∀ i, ℝ → (Fin (depth i + 1) → ℕ) → Fin (depth i + 1) → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ Region42) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∀ x k, ∀ u ∈ (k : ℕ).divisors,
        ((depthSevenTuples D7 x k).filter
          (fun p => roughProduct z7 p ≠ 0 ∧ prefixProduct p = u)).card ≤ M) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
        lowerRho x k + ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k) =
          ∑ i, buchstabSum (depth i) (region i x) (cut i x) x k) ∧
      (∀ i, depth i ≤ 7 ∧
        MeanValue41 ε (taperSift fun x k => buchstabSum (depth i) (region i x) (cut i x) x k)) := by
  sorry

/-! ### Assembly -/

/-- P0069 pages 24, 41 and 42. The exact statement of
`T131DiscardedSplit1208.leaf_upper_kept_construction`, PROVED from `leaf_upper_schedule` and
the glue above with no other gap: the seed identity turns the prime weight plus its rough
excess into rho under the taper, the schedule identity turns rho plus the discarded sums into
the kept sum, and display 4.1 for the kept sum is the finite sum of the kept terms' 4.1. -/
theorem upper_kept_construction_of_schedule (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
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
  obtain ⟨D5, D7, z7, M, n, depth, region, cut, hD5, hM, hv7, hid, hkept⟩ :=
    leaf_upper_schedule h4 ε hε hε10
  refine ⟨D5, D7, z7, hD5, ⟨M, c7_divisor_bound_of_fibers D7 z7 M hM⟩, hv7, ?_⟩
  have hsmall : ε < 0.675 := by linarith
  have hsum := meanValue41_finset_sum hsmall Finset.univ
    (fun i => taperSift fun x k => buchstabSum (depth i) (region i x) (cut i x) x k)
    (fun i _ => (hkept i).2)
  refine meanValue41_congr_eventually ?_ hsum
  filter_upwards [hid, eventually_ge_atTop (4 : ℝ)] with x hx hx4
  intro k hk
  have e1 := taper_kept_eq_rough
    (fun x k => (∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k) hx4 k
  beta_reduce at e1 ⊢
  rw [e1]
  by_cases hz : bump ((k : ℝ) / x) = 0
  · simp only [hz, zero_mul, Finset.sum_const_zero]
  · simp only [section4SiftedFamily]
    rw [hx k hk hz, Finset.sum_mul, Finset.mul_sum]

end LeanLab.BHP1997.SplitP05UpperKept

#print axioms LeanLab.BHP1997.SplitP05UpperKept.upper_seed_eq
#print axioms LeanLab.BHP1997.SplitP05UpperKept.taper_kept_eq_rough
#print axioms LeanLab.BHP1997.SplitP05UpperKept.meanValue41_congr_eventually
#print axioms LeanLab.BHP1997.SplitP05UpperKept.meanValue41_finset_sum
#print axioms LeanLab.BHP1997.SplitP05UpperKept.c7_divisor_bound_of_fibers
#print axioms LeanLab.BHP1997.SplitP05UpperKept.upper_kept_construction_of_schedule

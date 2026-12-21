/-
P0069 pages 11, 24, 32 to 34 and 41 to 42. Re-cut of the upper kept construction.
The first Buchstab term, selected terminal sums and discarded prime counts have
separate analytic obligations. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131DiscardedSplit1208
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_positive_small_low
import LeanLab.BHP1997.T131SixPrimeSifted1208
import LeanLab.BHP1997.T131UpperMellin866

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

local notation "bump" => (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
local notation "dyadic" => (fun x : ℝ => Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
local notation "refWindow" => (fun x : ℝ => Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊)
local notation "taperSift" => (fun (a : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) =>
  bump ((k : ℝ) / x) * section4SiftedFamily a x k)
local notation "heightNorm" => (fun {q : ℕ} (a : ℝ → ℕ → ℝ) (x : ℝ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) =>
  ‖∑ k ∈ dyadic x, (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖)
local notation "lowHeight" => (fun x : ℝ => Real.exp (Real.log x ^ (1 / 3 : ℝ)))
local notation "highHeight" => (fun (ε x : ℝ) => x ^ (0.45 - 2 * ε / 3))
local notation "sampleBound" => (fun (ε : ℝ) (a : ℝ → ℕ → ℝ) =>
  ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
    1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
    ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
      (∀ t ∈ S, lowHeight x ≤ t ∧ t ≤ highHeight ε x) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, heightNorm a x χ (σ * t)) ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))

local notation "depthSevenTuples" => (fun (D : (Fin 7 → ℝ) → Prop) (x : ℝ) (k : ℕ) =>
  (Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ D (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x)))
local notation "roughProduct" => (fun (z : (Fin 8 → ℕ) → Fin 8 → ℝ) (n : Fin 8 → ℕ) =>
  ∏ i, roughIndicator (n i) ⌈z n i⌉₊)
local notation "prefixProduct" => (fun n : Fin 8 → ℕ => ∏ i : Fin 7, n i.castSucc)

local notation "affineCell" => (fun (d : ℕ) (R : (Fin d → ℝ) → Prop) =>
  ∃ (m : ℕ) (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ) (strict : Fin m → Bool),
    ∀ α, R α ↔ ∀ l, if strict l then (∑ i, a l i * α i) < b l else (∑ i, a l i * α i) ≤ b l)
local notation "primeCell" => (fun (d : ℕ) (R : (Fin (d + 1) → ℝ) → Prop) (x : ℝ) (k : ℕ) =>
  (((Fintype.piFinset fun _ : Fin (d + 1) => k.divisors).filter
    (fun (p : Fin (d + 1) → ℕ) => (∏ i, p i) = k ∧ (∀ i, (p i).Prime) ∧ Monotone p ∧
      R (fun i => Real.log (p i : ℝ) / Real.log x))).card : ℝ))
local notation "leftSection" => (fun (d : ℕ) (R : (Fin (d + 1) → ℝ) → Prop) =>
  {α : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
    R (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ i, α i) - u)) ∧
      Monotone (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ i, α i) - u))})
local notation "primeCellMass" => (fun (d : ℕ) (R : (Fin (d + 1) → ℝ) → Prop) =>
  ∫ α in leftSection d R, 1 / ((∏ i, α i) * (1 - ∑ i, α i)))

/-- LEAF: P0069 page 32 display 4.24 and pages 24 to 27. HARD.
Estimate the tapered and sifted initial rough term at cutoff x to the power 11 over 90.
The required conclusion is 4.1 for this one term. The 4.2 bounds of the printed sieve
lemmas are insufficient for this conclusion. -/
theorem leaf_upper_initial_mean_value (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) : MeanValue41 ε (taperSift lowerC1) := by
  sorry

/-- LEAF: P0069 pages 24, 33 and 42. HARD.
A cell of sorted prime tuples with all exponents bounded away from zero has
the reference density given by the reciprocal product integral.
Use the slice approached from below because the reference window ends at x.
This is a finite prime refinement of the Buchstab density calculation. -/
theorem leaf_prime_cell_reference_density (d : ℕ) (R : (Fin (d + 1) → ℝ) → Prop)
    (hcell : affineCell (d + 1) R) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ α, R α → ∀ i, δ ≤ α i) :
    ReferenceDensity (primeCellMass d R) (primeCell d R) := by
  sorry

/-- LEAF: P0069 page 32 displays 4.24 and 4.25, Lemma 17 on pages 33 and 34,
Lemma 28 on pages 41 and 42, and the well-spaced bounds on pages 11 to 24. HARD.
Reconstruct the selected upper branches on the dyadic window. Give the exact signed
identity and certify each positive-depth retained term by its own tapered samples.
Only selected C5 regions must be polytopes inside the strict page 42 envelope.
Supply the C7 term by a bound on the multiplicity of each prefix product and by
a finite ordered prime model on the reference window with the indicated total mass. -/
theorem leaf_upper_terminal_schedule (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ)
      (n : ℕ) (depth : Fin n → ℕ)
      (keptRegion : ∀ i, ℝ → (Fin (depth i) → ℝ) → Prop)
      (keptCut : ∀ i, ℝ → (Fin (depth i + 1) → ℕ) → Fin (depth i + 1) → ℝ)
      (m : ℕ) (d : Fin m → ℕ) (cell : ∀ i, (Fin (d i + 1) → ℝ) → Prop),
      (∀ r, (∀ α, D5 r α → α ∈ Region42) ∧
        ∃ (l : ℕ) (a : Fin l → Fin 5 → ℝ) (b : Fin l → ℝ),
          ∀ α, D5 r α ↔ ∀ j, ∑ i, a j i * α i ≤ b j) ∧
      (∀ x k, ∀ u ∈ (k : ℕ).divisors,
        ((depthSevenTuples D7 x k).filter
          (fun p => roughProduct z7 p ≠ 0 ∧ prefixProduct p = u)).card ≤ M) ∧
      (∀ i, affineCell (d i + 1) (cell i) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ α, cell i α → ∀ j, δ ≤ α j) ∧
      0 ≤ (∑ i, primeCellMass (d i) (cell i)) ∧
      (∑ i, primeCellMass (d i) (cell i)) < 7 / 10 ^ 5 ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ refWindow x,
        section4SiftedFamily (fun y l => -buchstabSum 7 D7 z7 y l) x k =
          ∑ i, primeCell (d i) (cell i) x k) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
        lowerRho x k + ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k) =
          lowerC1 x k +
            ∑ i, buchstabSum (depth i) (keptRegion i x) (keptCut i x) x k) ∧
      (∀ i, 1 ≤ depth i ∧ depth i ≤ 7 ∧ sampleBound ε
        (taperSift fun x k => buchstabSum (depth i) (keptRegion i x) (keptCut i x) x k)) := by
  sorry

/-- LEAF: P0069 page 32 display 4.25 and page 42. EASY.
Bound the discarded C7 coefficient using the maximum multiplicity of a prefix
product among the tuples with nonzero rough weight. -/
theorem leaf_c7_divisor_bound_of_fibers (D : (Fin 7 → ℝ) → Prop)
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

/-- LEAF: P0069 page 11 and page 24 display 4.1. EASY.
A well-spaced bound on the full height interval implies the height integral bound.
Two well-spaced samples suffice. -/
theorem leaf_mean_value_of_samples {ε : ℝ} {a : ℝ → ℕ → ℝ}
    (h : sampleBound ε a) : MeanValue41 ε a := by
  intro A hA
  obtain ⟨C, X, hC⟩ := h A hA
  refine ⟨2 * C, X, fun x hx q hq hqA χ σ hσ => ?_⟩
  have hc : Continuous (fun t => heightNorm a x χ (σ * t)) :=
    Decomp312aSupplyAdd.integrand_continuous a x σ χ
  obtain ⟨S₁, S₂, hI₁, hI₂, hsep₁, hsep₂, hsum⟩ :=
    Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums
      _ hc (fun _ => norm_nonneg _) (lowHeight x) (highHeight ε x)
  have hb₁ := hC x hx q hq hqA χ σ hσ S₁ hI₁ hsep₁
  have hb₂ := hC x hx q hq hqA χ σ hσ S₂ hI₂ hsep₂
  change (∫ t in lowHeight x..highHeight ε x, heightNorm a x χ (σ * t)) ≤ _
  linarith

/-- LEAF: P0069 page 24 display 4.1 and page 41. EASY.
A finite sum of retained coefficients satisfies 4.1 when every summand does. -/
theorem leaf_mean_value_finset_sum {ι : Type*} {ε : ℝ} (hε : ε < 0.675) (s : Finset ι)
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

/-- LEAF: P0069 page 24 display 4.1. EASY.
Eventual equality on the finite coefficient window preserves 4.1. -/
theorem leaf_mean_value_congr_window {ε : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, b x k = a x k)
    (ha : MeanValue41 ε a) : MeanValue41 ε b := by
  intro A hA
  obtain ⟨C, X, hC⟩ := ha A hA
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h
  refine ⟨C, max X Y, fun x hx q hq hqA χ σ hσ => ?_⟩
  have he (t : ℝ) : heightNorm b x χ (σ * t) = heightNorm a x χ (σ * t) := by
    apply congrArg norm
    exact Finset.sum_congr rfl fun k hk => by rw [hY x ((le_max_right _ _).trans hx) k hk]
  change (∫ t in lowHeight x..highHeight ε x, heightNorm b x χ (σ * t)) ≤ _
  simp_rw [he]
  exact hC x ((le_max_left _ _).trans hx) q hq hqA χ σ hσ

/-- P0069 pages 24, 32 and 41 to 42. The exact sealed conclusion follows from
the initial rough term, the certified upper decomposition and the prime-cell densities. -/
theorem leaf_upper_kept_construction_of_recut (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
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
  obtain ⟨D5, D7, z7, M, n, depth, region, cutoff, m, d, cell, hD5, hM, hcell,
    hnonneg, hbudget, hmodel, hidentity, hkept⟩ := leaf_upper_terminal_schedule h4 ε hε hε10
  have href :
      ReferenceDensity (∑ i, primeCellMass (d i) (cell i))
        (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k)) := by
    apply T131SixPrimeSifted1208.referenceDensity_of_eventually_eq hmodel
    apply T131DiscardedSplit1208.referenceDensity_finset_sum
    intro i _
    obtain ⟨hp, δ, hδ, hmin⟩ := hcell i
    exact leaf_prime_cell_reference_density (d i) (cell i) hp hδ hmin
  refine ⟨D5, D7, z7, hD5, ⟨M, leaf_c7_divisor_bound_of_fibers D7 z7 M hM⟩,
    ⟨_, hnonneg, hbudget, href⟩, ?_⟩
  apply (T131UpperMellin866.upper_tapered_rough_mean_value_iff bump rfl
    (fun x k => (∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k) ε).2
  have hsmall : ε < 0.675 := by linarith
  have hm := leaf_mean_value_finset_sum hsmall (Finset.univ : Finset (Fin n))
    (fun i => taperSift fun x k => buchstabSum (depth i) (region i x) (cutoff i x) x k)
    (fun i _ => leaf_mean_value_of_samples (hkept i).2.2)
  refine leaf_mean_value_congr_window ?_
    (Decomp312aSupplyAdd.meanValue41_add hsmall (leaf_upper_initial_mean_value h4 ε hε hε10) hm)
  filter_upwards [hidentity] with x hx k hk
  by_cases hb : bump ((k : ℝ) / x) = 0
  · simp only [hb, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [section4SiftedFamily]
    rw [hx k hk hb, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

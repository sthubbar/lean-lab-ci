/-
P0069, pages 24 to 41. Lower Section 4 region selection and reference density.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.LowerBuchstab860
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_positive_small_low
import LeanLab.BHP1997.Task795ReferenceDensity
import LeanLab.BHP1997.P02PrimeCellTask915

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open scoped BigOperators

private noncomputable def referenceIndices (x : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊

private noncomputable def heightNorm (a : ℝ → ℕ → ℝ) (x σ : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
    (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖

/-- An affine cell counts ordered prime tuples. Each row gives a normal vector, a
bound and a flag for a strict boundary. Retaining the ordered coordinates preserves
multiplicity when different tuples have the same product. -/
noncomputable def primeCellCount (r : ℕ) (δ : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (x : ℝ) (k : ℕ) : ℝ :=
  let tuples := (Fintype.piFinset fun _ : Fin r => k.divisors).filter
    (fun p : Fin r → ℕ =>
      (∏ i, p i) = k ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i * (Real.log (p i) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1))
  tuples.card

private noncomputable def lossBudget : Fin 5 → ℝ :=
  ![0.0003, 0.002, 0.002, 0.0003, 0.0001]

/-- LEAF: EASY. P0069 pages 26 and 32, displays 4.6 and 4.25.
For a piece already treated by a product estimate, put the last sift
in the region predicate. The raw coefficient is preserved. The new
last cutoff is one, so truncation is exact and its band is empty. -/
theorem leaf_exact_product_last_sift (j : ℕ) (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) {γ : ℝ}
    (hγ : 1 ≤ γ) :
    let R' y n := R y n ∧ siftedWeight (n (Fin.last j)) ⌈z y n (Fin.last j)⌉₊ = 1
    let z' (y : ℝ) (n : Fin (j + 1) → ℕ) :=
      Fin.snoc (fun i : Fin j => z y n i.castSucc) (1 : ℝ)
    buchstabPiece j R' z' (fun _ n t => Decomp528a.truncatedRough n t γ) x k =
      buchstabPiece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k ∧
    buchstabPiece j R' z' (fun _ n t => Decomp528a.roughBand n t γ) x k = 0 := by
  intro R' z'
  have h := buchstabPiece_truncation_of_last_cutoff_le_one j R' z' x k hγ
    (fun n _ => by simp [z'])
  refine ⟨h.2.trans ?_, h.1⟩
  unfold buchstabPiece
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp only [R', z', Fin.snoc_castSucc, Fin.snoc_last]
  by_cases hb : (∏ i, n i) = k ∧ R x n
  · obtain ⟨hk, hR⟩ := hb
    simp only [hk, hR, true_and, ite_true]
    by_cases hw : siftedWeight (n (Fin.last j)) ⌈z x n (Fin.last j)⌉₊ = 1
    · rw [ite_eq_left hw, hw]
      simp [siftedWeight, Nat.succ_le_iff, Nat.minFac_pos]
    · have hw0 : siftedWeight (n (Fin.last j)) ⌈z x n (Fin.last j)⌉₊ = 0 := by
        unfold siftedWeight at *
        split_ifs at * <;> simp_all
      simp [hw0]
  · have hb' : ¬ ((∏ i, n i) = k ∧ R x n ∧
        siftedWeight (n (Fin.last j)) ⌈z x n (Fin.last j)⌉₊ = 1) :=
      fun h' => hb ⟨h'.1, h'.2.1⟩
    simp [hb, hb']

/-- LEAF: EASY. P0069 page 11, well spaced samples, and page 24, display 4.1.
A uniform bound on every finite unit-spaced sample of the tapered norm
on the display 4.1 height interval implies the integral bound. -/
theorem leaf_mean_value_of_samples {ε : ℝ} (a : ℝ → ℕ → ℝ)
    (h : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S, heightNorm a x σ χ t) ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :
    MeanValue41 ε a := by
  intro A hA
  obtain ⟨C, X, hX⟩ := h A hA
  refine ⟨2 * C, X, fun x hx q hq hqx χ σ hσ => ?_⟩
  change (∫ t in _.._, heightNorm a x σ χ t) ≤ _
  obtain ⟨S₁, S₂, hr₁, hr₂, hs₁, hs₂, hi⟩ :=
    Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums (heightNorm a x σ χ)
      (Decomp312aSupplyAdd.integrand_continuous a x σ χ) (fun _ => norm_nonneg _) _ _
  calc
    _ ≤ _ + _ := hi
    _ ≤ (C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
        (C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :=
      add_le_add (hX x hx q hq hqx χ σ hσ S₁ hr₁ hs₁) (hX x hx q hq hqx χ σ hσ S₂ hr₂ hs₂)
    _ = _ := by ring

/-- LEAF: HARD. P0069 page 33, the reference interval use of Siegel Walfisz.
A fixed affine cell in the logarithms of a bounded number of primes,
each above a fixed positive power of x, has a character-uniform reference
density. The proof must handle faces at total exponent one using the side
from below. Rounding and repeated prime factors require explicit errors. -/
theorem leaf_prime_cell_reference_density (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  have hcount : primeCellCount r δ rows = P02Buchstab.primeCellCount r δ rows := by
    funext x k
    rfl
  rw [hcount]
  exact P02Buchstab.Task915.leaf_prime_cell_reference_density_split r hδ rows

/-- LEAF: EASY. P0069 pages 33 and 41, the mass budget on I1.
A bound on the normalized count for the trivial character bounds its
reference density. The saving exponent two suffices. -/
theorem leaf_density_le_principal_bound {a : ℝ → ℕ → ℝ} {u b : ℝ}
    (hu : ReferenceDensity u a)
    (hb : ∀ᶠ x : ℝ in atTop,
      (∑ k ∈ referenceIndices x, a x k) / referenceWidth x ≤ b / Real.log x) :
    u ≤ b := by
  by_contra! hub
  obtain ⟨C, X, hCX⟩ := hu 2 (by norm_num)
  have hL := Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (C / (u - b)))
  have hall : ∀ᶠ x : ℝ in atTop, X ≤ x ∧ 0 < x ∧
      max 1 (C / (u - b)) < Real.log x ∧
      (∑ k ∈ referenceIndices x, a x k) / referenceWidth x ≤ b / Real.log x := by
    filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (0 : ℝ), hL, hb]
      with x hx hx0 hlog hmass
    exact ⟨hx, hx0, hlog, hmass⟩
  obtain ⟨x, hx, _, hlog, hmass⟩ := hall.exists
  have hlog1 : 1 < Real.log x := (le_max_left _ _).trans_lt hlog
  have hlog0 : 0 < Real.log x := by linarith
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    push_cast
    nlinarith
  have h := hCX x hx 1 le_rfl hq (1 : DirichletCharacter ℂ 1)
  have hχ (k : ℕ) : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
    rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
  have hδ : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by simp [Thm2.delta]
  simp only [referenceAverage, hχ, mul_one, hδ, one_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_neg hlog0.le, Real.rpow_two, ← div_eq_mul_inv] at h
  have hs : (u - b) / Real.log x ≤ C / Real.log x ^ 2 := by
    calc
      _ ≤ u / Real.log x - (∑ k ∈ referenceIndices x, a x k) / referenceWidth x := by
        rw [sub_div]
        linarith
      _ ≤ |(∑ k ∈ referenceIndices x, a x k) / referenceWidth x - u / Real.log x| := by
        simpa only [neg_sub] using
          neg_le_abs ((∑ k ∈ referenceIndices x, a x k) / referenceWidth x - u / Real.log x)
      _ ≤ _ := h
  have hbad : C < Real.log x * (u - b) :=
    (div_lt_iff₀ (sub_pos.mpr hub)).mp ((le_max_right _ _).trans_lt hlog)
  have hle := (le_div_iff₀ (sq_pos_of_pos hlog0)).mp hs
  rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hlog0.ne'] at hle
  linarith only [hbad, hle]

/-- LEAF: EASY. P0069 pages 29 to 31, the recursive terms in Lemmas 13 and 15.
Compress the ordered prime prefix into one coordinate. Keep the original
factor and the remaining cofactor separate. The three coordinates recover
the whole input, including the length of the ordered prefix. -/
theorem leaf_pack_ordered_prime_prefix :
    Set.InjOn (fun t : ℕ × List ℕ × ℕ => (t.1, t.2.1.prod, t.2.2))
      {t | t.2.1.Pairwise (· ≥ ·) ∧ ∀ p ∈ t.2.1, p.Prime} := by
  intro a ha b hb h
  have hm : a.1 = b.1 := congrArg (fun t : ℕ × ℕ × ℕ => t.1) h
  have hn : a.2.2 = b.2.2 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
  have hprod : a.2.1.prod = b.2.1.prod := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h
  have hperm := (Nat.primeFactorsList_unique hprod ha.2).trans
    (Nat.primeFactorsList_unique rfl hb.2).symm
  exact Prod.ext hm (Prod.ext (List.Perm.eq_of_pairwise' ha.1 hb.1 hperm) hn)

/-- LEAF: HARD. P0069 pages 26 to 41, Lemmas 12 to 27 and displays 4.24 and 4.25.
Choose the retained list and the discarded cells on the same recursion.
The raw identity is required separately on I and I1. The five budgets
are bounds for principal counts on I1. For each retained piece supply
the discrete mean estimate for the actual truncation. The analytic
work uses Lemma 10 for the small last cutoffs and the Section 3 product
estimates for directly admissible branches. Put the last sieve of a
direct product in its predicate before truncating. The count of retained
pieces is fixed. Use the ordered prefix packing for the steps of Lemmas
13 and 15. The packing must still accommodate the other retained factors
within the depth bound. -/
theorem leaf_retained_regions_and_samples (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
        (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (J : ℕ) (j : Fin J → ℕ)
        (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
        (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
        (δ : ℝ) (N : Fin 5 → ℕ) (r : (i : Fin 5) → Fin (N i) → ℕ)
        (rows : (i : Fin 5) → (l : Fin (N i)) → List ((Fin (r i l) → ℝ) × ℝ × Bool))
        (b : Fin 5 → ℝ),
        let raw i := buchstabPiece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
        let trunc i := buchstabPiece (j i) (R i) (z i)
          (fun x n t => Decomp528a.truncatedRough n t (x ^ (ε / 12)))
        let loss i x k := ∑ l : Fin (N i), primeCellCount (r i l) δ (rows i l) x k
        (∀ a, D4 a → lowerDiscard4 w a) ∧ (∀ i, j i ≤ 6) ∧ 0 < δ ∧
        (∀ i, b i < lossBudget i) ∧
        (∀ᶠ x : ℝ in atTop, ∀ i,
          (∑ k ∈ referenceIndices x, loss i x k) / referenceWidth x ≤ b i / Real.log x) ∧
        (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
          section4SiftedFamily (lowerCoefficient D4 D6 z6) x k =
            ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
        (∀ᶠ x : ℝ in atTop, ∀ k ∈ referenceIndices x,
          (∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) = lowerCoefficient D4 D6 z6 x k ∧
          (∑ i : Fin 5, loss i x k) = buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) ∧
        (∀ i, ∀ᶠ x : ℝ in atTop, ∀ n, R i x n →
          z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (∀ i, ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
              t ≤ x ^ (0.45 - 2 * ε / 3)) →
            (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
            (∑ t ∈ S, heightNorm (fun y k =>
              (-1 : ℝ) ^ j i * Decomp528a.tapered (trunc i) y k) x σ χ t) ≤
              C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
  sorry

/-- LEAF: EASY. P0069 page 33, subtraction of the discarded masses.
Agreement on I1 with the top sieve minus the five loss coefficients
gives density one minus the sum of their densities. -/
theorem leaf_reference_of_losses (a : ℝ → ℕ → ℝ) (loss : Fin 5 → ℝ → ℕ → ℝ)
    (d : Fin 5 → ℝ)
    (hρ : ReferenceDensity 1 lowerRho)
    (hEq : ∀ᶠ x : ℝ in atTop, ∀ k ∈ referenceIndices x,
      a x k = lowerRho x k - ∑ i : Fin 5, loss i x k)
    (hD : ∀ i, ReferenceDensity (d i) (loss i)) :
    ReferenceDensity (1 - (d 0 + d 1 + d 2 + d 3 + d 4)) a := by
  have hsum := Decomp312a.reference_density_sum
    Finset.univ d loss (fun i _ => hD i)
  have h := Decomp312a.reference_density_add hρ (Decomp312a.reference_density_neg hsum)
  have h' : ReferenceDensity (1 - (d 0 + d 1 + d 2 + d 3 + d 4))
      (fun x k => lowerRho x k - ∑ i : Fin 5, loss i x k) := by
    simpa only [Fin.sum_univ_five, sub_eq_add_neg, add_assoc] using h
  exact Decomp312bFeed1122.t131_referenceDensity_of_eventually_eq hEq h'

/-- P0069 pages 24 to 41, the exact sealed statement assembled from the re-cut.
CONDITIONAL on the retained region and discrete height certificate and on the
reference density for affine prime cells. -/
theorem leaf_selected_lower_buchstab_data (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (J : ℕ) (j : Fin J → ℕ)
      (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
      (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
      (γ : Fin J → ℝ → ℝ) (d2 d3 d4 gamma d6 : ℝ),
      let raw i := buchstabPiece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
      let trunc i := buchstabPiece (j i) (R i) (z i)
        (fun x n t => Decomp528a.truncatedRough n t (γ i x))
      let band i := buchstabPiece (j i) (R i) (z i)
        (fun x n t => Decomp528a.roughBand n t (γ i x))
      (∀ a, D4 a → lowerDiscard4 w a) ∧ (∀ i, j i ≤ 6) ∧
      (0 ≤ d2 ∧ d2 < 0.0003) ∧ (0 ≤ d3 ∧ d3 < 0.002) ∧
      (0 ≤ d4 ∧ d4 < 0.002) ∧ (0 ≤ gamma ∧ gamma < 0.0003) ∧
      (0 ≤ d6 ∧ d6 < 0.0001) ∧
      (∀ᶠ x : ℝ in atTop, ∀ i, 1 ≤ γ i x) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        section4SiftedFamily (lowerCoefficient D4 D6 z6) x k =
          ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
      (∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ j i * Decomp528a.tapered (trunc i) x k)) ∧
      ReferenceDensity (1 - (d2 + d3 + d4 + gamma + d6))
        (fun x k => ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
      (∀ i, ((∀ᶠ x : ℝ in atTop, ∀ n, R i x n →
          z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
          (∀ᶠ x : ℝ in atTop, γ i x = x ^ (ε / 12))) ∨
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, band i x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, band i x k) ≤
            C * referenceWidth x * Real.log x ^ (-A))) := by
  obtain ⟨η, hη, hselect⟩ := leaf_retained_regions_and_samples h4
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη
  obtain ⟨w, D4, D6, z6, J, j, R, z, δ, N, r, rows, b, h4reg, hj, hδ,
    hBudget, hPrincipal, hShort, hRef, hCutoff, hSamples⟩ := hselect ε hε hεη
  choose u hu0 huRef using fun (i : Fin 5) (l : Fin (N i)) =>
    leaf_prime_cell_reference_density (r i l) hδ (rows i l)
  let d (i : Fin 5) : ℝ := ∑ l : Fin (N i), u i l
  let loss (i : Fin 5) (x : ℝ) (k : ℕ) : ℝ :=
    ∑ l : Fin (N i), primeCellCount (r i l) δ (rows i l) x k
  have hd (i : Fin 5) : ReferenceDensity (d i) (loss i) :=
    Decomp312a.reference_density_sum Finset.univ
      (u i) (fun l => primeCellCount (r i l) δ (rows i l)) (fun l _ => huRef i l)
  have hds (i : Fin 5) : 0 ≤ d i ∧ d i < lossBudget i := by
    refine ⟨Finset.sum_nonneg (fun l _ => hu0 i l), ?_⟩
    apply (leaf_density_le_principal_bound (hd i) ?_).trans_lt (hBudget i)
    exact hPrincipal.mono (fun _ hx => hx i)
  let γ' (_ : Fin J) (x : ℝ) := x ^ (ε / 12)
  have hγ : ∀ᶠ x : ℝ in atTop, ∀ i : Fin J, 1 ≤ γ' i x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx i
    exact Real.one_le_rpow hx (by positivity)
  let raw i := buchstabPiece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
  have hRefEq : ∀ᶠ x : ℝ in atTop, ∀ k ∈ referenceIndices x,
      (∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) =
        lowerRho x k - ∑ i : Fin 5, loss i x k := by
    filter_upwards [hRef] with x hx k hk
    obtain ⟨hcoef, hloss⟩ := hx k hk
    have hkpos := (Finset.mem_Ioc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    rw [show (∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) = _ from hcoef,
      lowerCoefficient, ite_eq_right hk0, lowerMinorant, show (∑ i : Fin 5, loss i x k) = _ from hloss]
    ring
  have hρ := lowerRho_referenceDensity_of_prime Task795.prime_density_on_I1
  have href := leaf_reference_of_losses
    (fun x k => ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) loss d hρ hRefEq hd
  have h₀ : 0 ≤ d 0 ∧ d 0 < 0.0003 := by simpa [lossBudget] using hds 0
  have h₁ : 0 ≤ d 1 ∧ d 1 < 0.002 := by simpa [lossBudget] using hds 1
  have h₂ : 0 ≤ d 2 ∧ d 2 < 0.002 := by simpa [lossBudget] using hds 2
  have h₃ : 0 ≤ d 3 ∧ d 3 < 0.0003 := by simpa [lossBudget] using hds 3
  have h₄ : 0 ≤ d 4 ∧ d 4 < 0.0001 := by simpa [lossBudget] using hds 4
  exact ⟨w, D4, D6, z6, J, j, R, z, γ', d 0, d 1, d 2, d 3, d 4,
    h4reg, hj, h₀, h₁, h₂, h₃, h₄, hγ, hShort,
    fun i => leaf_mean_value_of_samples _ (hSamples i), href,
    fun i => Or.inl ⟨hCutoff i, Filter.Eventually.of_forall (fun _ => rfl)⟩⟩

end LeanLab.BHP1997.LowerSupply795.Recut888

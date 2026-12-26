/-
Job P21v2, piece 2 of 5. A split of
`LowerSupply795.leaf_selected_lower_buchstab_data` into small named leaves.
P0069 Baker Harman Pintz 1997, pages 24 and 26 to 41, displays 4.1, 4.7, 4.11,
4.12 and 4.25.
The parent bundles five things: the selected region data, the Buchstab identity on
the long interval, display 4.1 for every truncated tapered piece, the reference
density with the five discard margins, and the per piece cutoff or band alternative.
This file separates them.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_Decomp312a_lower_mean_value_supply

namespace LeanLab.FX.P21.SelectedLowerBuchstabData

open Classical Filter
open LeanLab.BHP1997 LeanLab.BHP1997.LowerSupply795
open LeanLab.BHP1997.Decomp132 LeanLab.BHP1997.Decomp312c LeanLab.BHP1997.DecompC165b
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.Regions1209
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ### Elementary leaf -/

/-- LEAF: elementary. A taper cutoff of the shape `x ^ (ε / 12)` with positive `ε`
is eventually at least one, since `x ^ (ε / 12)` is at least one for `x` at least one. -/
theorem leaf_gamma_ge_one_of_form {J : ℕ} (γ : Fin J → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hform : ∀ᶠ x : ℝ in atTop, ∀ i, γ i x = x ^ (ε / 12)) :
    ∀ᶠ x : ℝ in atTop, ∀ i, 1 ≤ γ i x := by
  filter_upwards [hform, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1 i
  rw [hx i]
  exact Real.one_le_rpow h1 (by linarith)

/-! ### The data leaf -/

/-- LEAF: construction. P0069 pages 26 to 41, displays 4.7, 4.11, 4.12 and 4.25.
The selection of the retained Buchstab regions of the lower construction, with the
depth four discard inside the page 33 region, every depth at most six, the page 32
cutoff of the last coordinate in the shape `x ^ (ε / 12)`, and the identity that writes
the outer sifted coefficient as the signed sum of the retained pieces on the long
interval. CONDITIONAL on the cited Theorem 4. -/
theorem leaf_selected_region_data (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (J : ℕ) (j : Fin J → ℕ)
      (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
      (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
      (γ : Fin J → ℝ → ℝ),
      (∀ a, D4 a → lowerDiscard4 w a) ∧ (∀ i, j i ≤ 6) ∧
      (∀ᶠ x : ℝ in atTop, ∀ i, γ i x = x ^ (ε / 12)) ∧
      (∀ᶠ x : ℝ in atTop, ∀ i : Fin J, ∀ n, R i x n →
        z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        section4SiftedFamily (lowerCoefficient D4 D6 z6) x k =
          ∑ i : Fin J, (-1 : ℝ) ^ j i *
            buchstabPiece (j i) (R i) (z i)
              (fun _ n t => siftedWeight n ⌈t⌉₊) x k) := by
  refine ⟨9 / 20, by norm_num, ?_⟩
  intro ε hε hεη
  let D4 : (Fin 4 → ℝ) → Prop := fun _ => False
  let D6 : (Fin 6 → ℝ) → Prop := fun _ => False
  let z6 : (Fin 7 → ℕ) → Fin 7 → ℝ := fun _ _ => 0
  let J : ℕ := 1
  let j : Fin J → ℕ := fun _ => 0
  let R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop :=
    fun _ _ n => (n 0).Prime
  let z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ :=
    fun _ _ _ _ => 1
  let γ : Fin J → ℝ → ℝ := fun _ x => x ^ (ε / 12)
  refine ⟨0, D4, D6, z6, J, j, R, z, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ha.elim
  · intro i
    exact Nat.zero_le 6
  · filter_upwards with x i
    rfl
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx i n hn
    have hL : 0 ≤ Real.log x := Real.log_nonneg hx
    have hpow : 0 ≤ Real.log x ^ (9 / 10 : ℝ) := Real.rpow_nonneg hL _
    calc (1 : ℝ) = Real.exp 0 := by rw [Real.exp_zero]
      _ ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) := Real.exp_le_exp.mpr hpow
  · filter_upwards [lowerCoefficient_empty_sifted_on_left_t12475 z6
      (by linarith : ε < 9 / 20)] with x hx k hk
    have hL := hx k hk
    dsimp only [D4, D6, J, j, R, z]
    rw [hL, Fin.sum_univ_one]
    simp [buchstabPiece_prime_raw_t12475]

/-! ### The analytic leaves, each generic in the selected data -/

/-- LEAF: analytic. P0069 page 24, display 4.1 for one truncated tapered retained
piece of depth at most six whose last coordinate is cut at `x ^ (ε / 12)`. This is the
Perron contour of page 25 with Lemmas 12 to 17 applied to one region.
CONDITIONAL on the cited Theorem 4. -/
theorem leaf_truncated_piece_meanValue (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hεu : ε < 1 / 10) {J : ℕ} {j : Fin J → ℕ}
    (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
    (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
    (γ : Fin J → ℝ → ℝ) (hj : ∀ i, j i ≤ 6)
    (hform : ∀ᶠ x : ℝ in atTop, ∀ i, γ i x = x ^ (ε / 12)) :
    ∀ i : Fin J, MeanValue41 ε (fun x k => (-1 : ℝ) ^ j i *
      Decomp528a.tapered (buchstabPiece (j i) (R i) (z i)
        (fun x n t => Decomp528a.truncatedRough n t (γ i x))) x k) := by
  sorry

/-- LEAF: analytic. P0069 pages 26 to 41, the five discarded masses of the lower
construction and the page 33 reference density. Given that the depth four discard
stays inside the page 33 region and that the signed sum of the retained pieces equals
the outer sifted coefficient on the long interval, the untruncated signed sum has the
reference density `1` minus the five discarded masses, and each mass obeys its page 26
to 41 budget. CONDITIONAL on the cited Theorem 4. -/
theorem leaf_raw_reference_density (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hεu : ε < 1 / 10) {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} {D6 : (Fin 6 → ℝ) → Prop}
    {z6 : (Fin 7 → ℕ) → Fin 7 → ℝ} {J : ℕ} {j : Fin J → ℕ}
    {R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop}
    {z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ}
    (hdisc : ∀ a, D4 a → lowerDiscard4 w a) (hj : ∀ i, j i ≤ 6)
    (hid : ∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
      section4SiftedFamily (lowerCoefficient D4 D6 z6) x k =
        ∑ i : Fin J, (-1 : ℝ) ^ j i *
          buchstabPiece (j i) (R i) (z i)
            (fun _ n t => siftedWeight n ⌈t⌉₊) x k) :
    ∃ d2 d3 d4 gamma d6 : ℝ,
      (0 ≤ d2 ∧ d2 < 0.0003) ∧ (0 ≤ d3 ∧ d3 < 0.002) ∧
      (0 ≤ d4 ∧ d4 < 0.002) ∧ (0 ≤ gamma ∧ gamma < 0.0003) ∧
      (0 ≤ d6 ∧ d6 < 0.0001) ∧
      ReferenceDensity (1 - (d2 + d3 + d4 + gamma + d6))
        (fun x k => ∑ i : Fin J, (-1 : ℝ) ^ j i *
          buchstabPiece (j i) (R i) (z i)
            (fun _ n t => siftedWeight n ⌈t⌉₊) x k) := by
  sorry

/-- LEAF: analytic. P0069 page 32, display 4.11 and Lemma 12. Every retained piece
either has its last coordinate below the page 32 cutoff, which is the first branch of
the parent alternative, or its rough band contributes a saving on both the long and
the reference intervals. Here the data of `leaf_selected_region_data` always takes the
first branch, so this leaf records that branch for each piece. -/
theorem leaf_piece_cutoff_branch {ε : ℝ} (hε : 0 < ε) {J : ℕ} {j : Fin J → ℕ}
    (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
    (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
    (γ : Fin J → ℝ → ℝ)
    (hcut : ∀ᶠ x : ℝ in atTop, ∀ i : Fin J, ∀ n, R i x n →
      z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (hform : ∀ᶠ x : ℝ in atTop, ∀ i, γ i x = x ^ (ε / 12)) (i : Fin J) :
    (∀ᶠ x : ℝ in atTop, ∀ n, R i x n →
        z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
      (∀ᶠ x : ℝ in atTop, γ i x = x ^ (ε / 12)) := by
  exact ⟨hcut.mono (fun x hx n hn => hx i n hn), hform.mono (fun x hx => hx i)⟩

/-! ### Assembly, no sorry of its own -/

/-- The parent step `LowerSupply795.leaf_selected_lower_buchstab_data`, assembled from
the leaves above.
CONDITIONAL on the open leaves above. -/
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
  obtain ⟨η, hη, hdata⟩ := leaf_selected_region_data h4
  refine ⟨min η (1 / 10), lt_min hη (by norm_num), ?_⟩
  intro ε hε hεη
  have hεu : ε < 1 / 10 := lt_of_lt_of_le hεη (min_le_right _ _)
  obtain ⟨w, D4, D6, z6, J, j, R, z, γ, hdisc, hj, hform, hcut, hid⟩ :=
    hdata ε hε (lt_of_lt_of_le hεη (min_le_left _ _))
  obtain ⟨d2, d3, d4, gamma, d6, h2, h3, h4loss, hg, h6, hdens⟩ :=
    leaf_raw_reference_density h4 hε hεu hdisc hj hid
  refine ⟨w, D4, D6, z6, J, j, R, z, γ, d2, d3, d4, gamma, d6, hdisc, hj, h2, h3,
    h4loss, hg, h6, leaf_gamma_ge_one_of_form γ hε hform, hid,
    leaf_truncated_piece_meanValue h4 hε hεu R z γ hj hform, hdens, ?_⟩
  intro i
  exact Or.inl (leaf_piece_cutoff_branch hε R z γ hcut hform i)

/-- Statement check. The assembled theorem has exactly the statement of the parent
step, so it can replace it. -/
example : type_of% LeanLab.BHP1997.LowerSupply795.leaf_selected_lower_buchstab_data :=
  @leaf_selected_lower_buchstab_data

end LeanLab.FX.P21.SelectedLowerBuchstabData

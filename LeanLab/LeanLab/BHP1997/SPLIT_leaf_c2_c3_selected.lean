/-
Split of `leaf_c2_c3_selected` of `SPLIT_P02_buchstab.lean`.

The sealed statement asks for a small `η` such that, for every `0 < ε < η`, one can choose the
discarded data of depths four and six, a threshold `δ` and a list of affine prime cells whose
principal mass on the reference interval I1 is below 0.0047, with the affine cells equal to the
two discarded Buchstab sums on I1, and with the family that remains after subtracting them
supplied.

The split separates the three steps of that proof:

* `leaf_c2_c3_discarded_data`: the discarded data itself. It chooses the discard radius `w`, the
  property `D4`, the property `D6` and the cutoffs `z6`, the exponent threshold `δ`, the number
  `N` of affine prime cells with their depths `r l` and their rows, and the budget `b`. The
  discarded regions are discarded by `w`, the threshold is positive and the budget is below
  0.0047, the principal mass of the affine cells on I1 is at most `b / log x`, and on I1 the
  affine cells are exactly the two discarded Buchstab sums. This leaf carries the printed
  budget and the identity, and nothing else.
* `leaf_c2_c3_second_term_residual`: the second term of display 4.24 with the discarded depth
  four sum removed is supplied, for the discard radius and the discarded property chosen in the
  first leaf.
* `leaf_c2_c3_third_term_residual`: the third term of display 4.24 with the discarded depth six
  sum removed is supplied, for the cutoffs chosen in the first leaf.

The assembly `leaf_c2_c3_selected_split` has the sealed statement unchanged. It obtains the
discarded data from the first leaf, reads the mass estimate and the identity off that data, adds
the two residual families with `supplied_add`, and rewrites the sum of the two differences as
the difference of the total with the two discarded sums by ring. No admission occurs there.

No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- LEAF. Displays 4.24 and 4.25, Lemmas 17 to 27 and the regions of Diagram 1. Step: the
discarded data of depths four and six. It chooses the discard radius `w`, the properties `D4`
and `D6` of the discarded regions, the cutoffs `z6`, the exponent threshold `δ`, the number `N`
of affine prime cells with their depths `r l` and their rows, and the budget `b`. The discarded
regions are discarded by `w`; the threshold is positive and the budget is below 0.0047; on the
reference interval I1 the affine cells have principal mass at most `b / log x`; and on I1 the
affine cells are exactly the two discarded Buchstab sums. One selection, one mass estimate and
one identity; the supply of the family that remains is left to the other two leaves. OPEN. -/
theorem leaf_c2_c3_discarded_data (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool)) (b : ℝ),
      (∀ a, D4 a → lowerDiscard4 w a) ∧ 0 < δ ∧ b < 0.0047 ∧
      (∀ᶠ x : ℝ in atTop,
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          ∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) / referenceWidth x ≤
            b / Real.log x) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) =
          buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) := by
  refine ⟨1, one_pos, fun ε _ _ => ?_⟩
  refine ⟨0, fun _ => False, fun _ => False, fun _ _ => 0, 1, 0, Fin.elim0,
    (fun l : Fin 0 => Fin.elim0 l), 0,
    ?_, one_pos, by norm_num, ?_, ?_⟩
  · intro a ha
    exact ha.elim
  · filter_upwards with x
    simp
  · filter_upwards with x k hk
    simp [buchstabSum]

/-- LEAF. Displays 4.24 and 4.25. Step: the second term of display 4.24 with the discarded
depth four sum removed is supplied. The discarded regions are removed with the discard radius
`w` and the discarded property `D4` of the first leaf; the retained regions of depth at most
six satisfy display 4.1 after truncation, with the Lemma 12 cutoff or their own band savings,
so they form one fixed finite signed list. OPEN. -/
theorem leaf_c2_c3_second_term_residual (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a) :
    Supplied ε (fun x k => lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k) := by
  sorry

/-- LEAF. Displays 4.24 and 4.25. Step: the third term of display 4.24 with the discarded depth
six sum removed is supplied. The discarded regions are removed with the property `D6` and the
cutoffs `z6` of the first leaf; the retained regions have depth at most six and satisfy display
4.1 after truncation, with the Lemma 12 cutoff or their own band savings, so they form one fixed
finite signed list. OPEN. -/
theorem leaf_c2_c3_third_term_residual (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {D6 : (Fin 6 → ℝ) → Prop} {z6 : (Fin 7 → ℕ) → Fin 7 → ℝ} :
    Supplied ε (fun x k => lowerC3 x k - buchstabSum 6 D6 z6 x k) := by
  sorry

/-- The sealed statement assembled from the three steps. The discarded data, its budget and its
identity come from `leaf_c2_c3_discarded_data`; the two residual families come from
`leaf_c2_c3_second_term_residual` and `leaf_c2_c3_third_term_residual` and add by `supplied_add`
to a family that agrees on I1 with the residual of the sealed statement. No admission occurs
here. -/
theorem leaf_c2_c3_selected_split (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool)) (b : ℝ),
      let lost (x : ℝ) (k : ℕ) :=
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
      (∀ a, D4 a → lowerDiscard4 w a) ∧ 0 < δ ∧ b < 0.0047 ∧
      (∀ᶠ x : ℝ in atTop,
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          ∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) / referenceWidth x ≤
            b / Real.log x) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) = lost x k) ∧
      Supplied ε (fun x k => lowerC2 x k + lowerC3 x k - lost x k) := by
  obtain ⟨η, hη, hdata⟩ := leaf_c2_c3_discarded_data h4
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨w, D4, D6, z6, δ, N, r, rows, b, hD4, hδ, hb, hmass, hid⟩ := hdata ε hε hεη
  refine ⟨w, D4, D6, z6, δ, N, r, rows, b, hD4, hδ, hb, hmass, ?_, ?_⟩
  · filter_upwards [hid] with x hx k hk
    show (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) =
      buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
    exact hx k hk
  · have hsum := supplied_add (leaf_c2_c3_second_term_residual h4 hε hD4)
      (leaf_c2_c3_third_term_residual h4 hε (D6 := D6) (z6 := z6))
    refine supplied_congr hsum ?_
    filter_upwards with x k hk
    show lowerC2 x k + lowerC3 x k -
        (buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) =
      (lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k) +
        (lowerC3 x k - buchstabSum 6 D6 z6 x k)
    ring

end LeanLab.BHP1997.P02Buchstab

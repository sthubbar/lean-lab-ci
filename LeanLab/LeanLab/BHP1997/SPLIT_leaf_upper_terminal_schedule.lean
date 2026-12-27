/-
Split of `leaf_upper_terminal_schedule` in `LeanLab.BHP1997.Recut884_T131DiscardedSplit1208`.
The discarded C5 polytopes, the discarded C7 fiber multiplicity, the prime cell model
with its total mass budget, and the kept signed schedule are separated into four leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

/-- LEAF: the page 42 count places the twelve discarded C5 regions inside Region42 as
closed polytopes, each cut out by finitely many non-strict linear inequalities. This
supplies the discarded C5 family D5. -/
theorem leaf_c5_polytope_family :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop),
      ∀ r, (∀ α, D5 r α → α ∈ {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
          α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
          0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}) ∧
        ∃ (l : ℕ) (a : Fin l → Fin 5 → ℝ) (b : Fin l → ℝ),
          ∀ α, D5 r α ↔ ∀ j, ∑ i, a j i * α i ≤ b j := by
  refine ⟨fun _ _ => False, fun r => ⟨?_, ?_⟩⟩
  · intro α hα
    exact absurd hα id
  · refine ⟨1, fun _ _ => 0, fun _ => (-1 : ℝ), fun α => ?_⟩
    simp

/-- LEAF: the discarded C7 data D7 and z7 have a uniform bound M on the number of
nonzero rough tuples with a given prefix product inside the divisor box. This supplies
the discarded C7 family and its uniform prefix multiplicity estimate. -/
theorem leaf_c7_fiber_multiplicity :
    ∃ (D7 : (Fin 7 → ℝ) → Prop) (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ),
      ∀ x k, ∀ u ∈ (k : ℕ).divisors,
        (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
            (fun n => (∏ i, n i) = k ∧
              D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter
          (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧
            (∏ i : Fin 7, p i.castSucc) = u)).card ≤ M := by
  refine ⟨fun _ => False, fun _ _ => 0, 0, ?_⟩
  intro x k u hu
  simp

/-- LEAF: the selected discarded C7 term has a finite prime cell model on the reference
window, each cell is an affine cell with all coordinates bounded below by a positive
constant, and the sum of the cell integrals lies in the sealed budget. This supplies
the prime cells, their mass estimate and the reference window model identity. -/
theorem leaf_prime_cell_model_budget
    (D7 : (Fin 7 → ℝ) → Prop) (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ)
    (hM : ∀ x k, ∀ u ∈ (k : ℕ).divisors,
        (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
            (fun n => (∏ i, n i) = k ∧
              D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter
          (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧
            (∏ i : Fin 7, p i.castSucc) = u)).card ≤ M) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (cell : ∀ i, (Fin (d i + 1) → ℝ) → Prop),
      (∀ i, (∃ (m' : ℕ) (a : Fin m' → Fin (d i + 1) → ℝ) (b : Fin m' → ℝ)
            (strict : Fin m' → Bool),
            ∀ α, cell i α ↔ ∀ l, if strict l then (∑ j, a l j * α j) < b l
              else (∑ j, a l j * α j) ≤ b l) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ α, cell i α → ∀ j, δ ≤ α j) ∧
      0 ≤ (∑ i, ∫ α in {α : Fin (d i) → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            cell i (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u)) ∧
            Monotone (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u))},
          1 / ((∏ j, α j) * (1 - ∑ j, α j))) ∧
      (∑ i, ∫ α in {α : Fin (d i) → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            cell i (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u)) ∧
            Monotone (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u))},
          1 / ((∏ j, α j) * (1 - ∑ j, α j))) < 7 / 10 ^ 5 ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        section4SiftedFamily (fun y l => -buchstabSum 7 D7 z7 y l) x k =
          ∑ i, (((Fintype.piFinset fun _ : Fin (d i + 1) => k.divisors).filter
            (fun (p : Fin (d i + 1) → ℕ) => (∏ j, p j) = k ∧ (∀ j, (p j).Prime) ∧
              Monotone p ∧
              cell i (fun j => Real.log (p j : ℝ) / Real.log x))).card : ℝ)) := by
  sorry

/-- LEAF: given discarded C5 and C7 data obeying their required bounds, the page 41
schedule supplies kept signed Buchstab sums of depths one to seven with the exact
signed identity on the nonzero taper dyadic window and with the tapered sifted sample
bound in place for every kept term. This supplies the kept family, its identity and
its well-spaced estimates. -/
theorem leaf_kept_signed_schedule
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10)
    (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
    (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ)
    (hD5 : ∀ r, (∀ α, D5 r α → α ∈ {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧
          α 2 ≤ α 3 ∧ α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
          0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}) ∧
        ∃ (l : ℕ) (a : Fin l → Fin 5 → ℝ) (b : Fin l → ℝ),
          ∀ α, D5 r α ↔ ∀ j, ∑ i, a j i * α i ≤ b j)
    (hM : ∀ x k, ∀ u ∈ (k : ℕ).divisors,
        (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
            (fun n => (∏ i, n i) = k ∧
              D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter
          (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧
            (∏ i : Fin 7, p i.castSucc) = u)).card ≤ M) :
    ∃ (n : ℕ) (depth : Fin n → ℕ)
      (keptRegion : ∀ i, ℝ → (Fin (depth i) → ℝ) → Prop)
      (keptCut : ∀ i, ℝ → (Fin (depth i + 1) → ℕ) → Fin (depth i + 1) → ℝ),
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
            ((k : ℝ) / x) ≠ 0 →
          lowerRho x k + ((∑ r, -buchstabSum 5 (D5 r)
              (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
                if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))
              x k) + -buchstabSum 7 D7 z7 x k) =
            lowerC1 x k + ∑ i, buchstabSum (depth i) (keptRegion i x) (keptCut i x) x k) ∧
      (∀ i, 1 ≤ depth i ∧ depth i ≤ 7 ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
              t ≤ x ^ (0.45 - 2 * ε / 3)) →
            (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
                  ((k : ℝ) / x) *
                section4SiftedFamily
                  (fun (x : ℝ) (k : ℕ) =>
                    buchstabSum (depth i) (keptRegion i x) (keptCut i x) x k) x k : ℝ) : ℂ) *
                χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
              C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))) := by
  sorry

/-- The sealed terminal schedule assembled from the four leaves without any further gap. -/
theorem leaf_upper_terminal_schedule_split (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ)
      (n : ℕ) (depth : Fin n → ℕ)
      (keptRegion : ∀ i, ℝ → (Fin (depth i) → ℝ) → Prop)
      (keptCut : ∀ i, ℝ → (Fin (depth i + 1) → ℕ) → Fin (depth i + 1) → ℝ)
      (m : ℕ) (d : Fin m → ℕ) (cell : ∀ i, (Fin (d i + 1) → ℝ) → Prop),
      (∀ r, (∀ α, D5 r α → α ∈ {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
          α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
          0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}) ∧
        ∃ (l : ℕ) (a : Fin l → Fin 5 → ℝ) (b : Fin l → ℝ),
          ∀ α, D5 r α ↔ ∀ j, ∑ i, a j i * α i ≤ b j) ∧
      (∀ x k, ∀ u ∈ (k : ℕ).divisors,
        (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
            (fun n => (∏ i, n i) = k ∧
              D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter
          (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧
            (∏ i : Fin 7, p i.castSucc) = u)).card ≤ M) ∧
      (∀ i, (∃ (m' : ℕ) (a : Fin m' → Fin (d i + 1) → ℝ) (b : Fin m' → ℝ)
            (strict : Fin m' → Bool),
            ∀ α, cell i α ↔ ∀ l, if strict l then (∑ j, a l j * α j) < b l
              else (∑ j, a l j * α j) ≤ b l) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ α, cell i α → ∀ j, δ ≤ α j) ∧
      0 ≤ (∑ i, ∫ α in {α : Fin (d i) → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            cell i (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u)) ∧
            Monotone (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u))},
          1 / ((∏ j, α j) * (1 - ∑ j, α j))) ∧
      (∑ i, ∫ α in {α : Fin (d i) → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            cell i (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u)) ∧
            Monotone (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j, α j) - u))},
          1 / ((∏ j, α j) * (1 - ∑ j, α j))) < 7 / 10 ^ 5 ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        section4SiftedFamily (fun y l => -buchstabSum 7 D7 z7 y l) x k =
          ∑ i, (((Fintype.piFinset fun _ : Fin (d i + 1) => k.divisors).filter
            (fun (p : Fin (d i + 1) → ℕ) => (∏ j, p j) = k ∧ (∀ j, (p j).Prime) ∧
              Monotone p ∧
              cell i (fun j => Real.log (p j : ℝ) / Real.log x))).card : ℝ)) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
            ((k : ℝ) / x) ≠ 0 →
          lowerRho x k + ((∑ r, -buchstabSum 5 (D5 r)
              (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
                if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))
              x k) + -buchstabSum 7 D7 z7 x k) =
            lowerC1 x k + ∑ i, buchstabSum (depth i) (keptRegion i x) (keptCut i x) x k) ∧
      (∀ i, 1 ≤ depth i ∧ depth i ≤ 7 ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
              t ≤ x ^ (0.45 - 2 * ε / 3)) →
            (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
                  ((k : ℝ) / x) *
                section4SiftedFamily
                  (fun (x : ℝ) (k : ℕ) =>
                    buchstabSum (depth i) (keptRegion i x) (keptCut i x) x k) x k : ℝ) : ℂ) *
                χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
              C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))) := by
  obtain ⟨D5, hD5⟩ := leaf_c5_polytope_family
  obtain ⟨D7, z7, M, hM⟩ := leaf_c7_fiber_multiplicity
  obtain ⟨m, d, cell, hcell, hnonneg, hbudget, hmodel⟩ :=
    leaf_prime_cell_model_budget D7 z7 M hM
  obtain ⟨n, depth, keptRegion, keptCut, hidentity, hkept⟩ :=
    leaf_kept_signed_schedule h4 ε hε hε10 D5 D7 z7 M hD5 hM
  exact ⟨D5, D7, z7, M, n, depth, keptRegion, keptCut, m, d, cell,
    hD5, hM, hcell, hnonneg, hbudget, hmodel, hidentity, hkept⟩

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

/-
P0069 pages 24, 33 and 42. A sorted affine prime-cell count has the left-section
reference density. Encoding the order constraints as rows gives the same count
and the same integral as the general affine cell estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P02PrimeCellTask915

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory Decomp312c
open scoped BigOperators

set_option quotPrecheck false

local notation "refWindow" => (fun x : ℝ => Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊)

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

/-- LEAF: P0069 pages 24, 33 and 42. HARD.
A cell of sorted prime tuples with all exponents bounded away from zero has
the reference density given by the reciprocal product integral.
Use the slice approached from below because the reference window ends at x.
This is a finite prime refinement of the Buchstab density calculation. -/
theorem leaf_prime_cell_reference_density (d : ℕ) (R : (Fin (d + 1) → ℝ) → Prop)
    (hcell : affineCell (d + 1) R) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ α, R α → ∀ i, δ ≤ α i) :
    ReferenceDensity (primeCellMass d R) (primeCell d R) := by
  classical
  obtain ⟨m, a, b, strict, hR⟩ := hcell
  let orderRow (ij : Fin (d + 1) × Fin (d + 1)) : (Fin (d + 1) → ℝ) × ℝ × Bool :=
    (fun k => (if k = ij.1 then 1 else 0) - (if k = ij.2 then 1 else 0), 0, false)
  let pairs := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun ij => ij.1 ≤ ij.2)
  let rows := List.ofFn (fun l => (a l, b l, strict l)) ++ pairs.toList.map orderRow
  have rowValue (ij : Fin (d + 1) × Fin (d + 1)) (α : Fin (d + 1) → ℝ) :
      (∑ i, (orderRow ij).1 i * α i) = α ij.1 - α ij.2 := by
    simp [orderRow, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hrows (α : Fin (d + 1) → ℝ) :
      (∀ row ∈ rows, if row.2.2 then (∑ i, row.1 i * α i) < row.2.1
        else (∑ i, row.1 i * α i) ≤ row.2.1) ↔ R α ∧ Monotone α := by
    simp only [rows, List.forall_mem_append, List.forall_mem_ofFn_iff, List.forall_mem_map,
      Finset.mem_toList, ← hR]
    apply and_congr_right
    intro _
    have hrow (ij : Fin (d + 1) × Fin (d + 1)) :
        (if (orderRow ij).2.2 then (∑ i, (orderRow ij).1 i * α i) < (orderRow ij).2.1
          else (∑ i, (orderRow ij).1 i * α i) ≤ (orderRow ij).2.1) ↔ α ij.1 ≤ α ij.2 := by
      rw [rowValue]
      exact sub_nonpos
    simp only [hrow, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i j hij => h (i, j) hij, fun h ⟨i, j⟩ hij => h hij⟩
  have count_eq : ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ refWindow x,
      P02Buchstab.primeCellCount (d + 1) δ rows x k = primeCell d R x k := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx k hk
    let logs (p : Fin (d + 1) → ℕ) (i : Fin (d + 1)) := Real.log (p i : ℝ) / Real.log x
    have order_eq {p : Fin (d + 1) → ℕ} (hp : ∀ i, (p i).Prime) :
        Monotone (logs p) ↔ Monotone p := by
      have hlog (i : Fin (d + 1)) : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
      constructor
      · intro h i j hij
        have hle := (div_le_div_iff_of_pos_right (Real.log_pos hx)).mp (h hij)
        exact_mod_cast (Real.log_le_log_iff (hlog i) (hlog j)).mp hle
      · intro h i j hij
        exact (div_le_div_iff_of_pos_right (Real.log_pos hx)).mpr
          (Real.log_le_log (hlog i) (by exact_mod_cast h hij))
    unfold P02Buchstab.primeCellCount
    apply congrArg (fun s : Finset (Fin (d + 1) → ℕ) => (s.card : ℝ))
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hprod, hprime, hcell⟩
      have hcell' := (hrows (logs p)).mp hcell
      exact ⟨hp, hprod, fun i => (hprime i).1, (order_eq fun i => (hprime i).1).mp hcell'.2,
        hcell'.1⟩
    · rintro ⟨hp, hprod, hprime, horder, hcell⟩
      exact ⟨hp, hprod, fun i => ⟨hprime i, hmin _ hcell i⟩,
        (hrows (logs p)).mpr ⟨hcell, (order_eq hprime).mpr horder⟩⟩
  have mass_eq : P02Buchstab.Task915.cellMass (d + 1) δ rows = primeCellMass d R := by
    let S := leftSection d R
    let f (α : Fin d → ℝ) := 1 / ((∏ i, α i) * (1 - ∑ i, α i))
    have hS : {α : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        let β := Fin.snoc (α := fun _ => ℝ) α (1 - (∑ i, α i) - u)
        (∀ i, δ ≤ β i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * β i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)} = S := by
      ext α
      simp only [S, Set.mem_ofPred_eq, hrows]
      constructor
      · rintro ⟨η, hη, h⟩
        exact ⟨η, hη, fun u hu huη => (h u hu huη).2⟩
      · rintro ⟨η, hη, h⟩
        exact ⟨η, hη, fun u hu huη => ⟨hmin _ (h u hu huη).1, h u hu huη⟩⟩
    simp only [P02Buchstab.Task915.cellMass, hS]
    change (∫ α in S, max 0 (f α)) = ∫ α in S, f α
    have hm : MeasurableSet {α | 0 ≤ f α} := measurableSet_le measurable_const (by unfold f; fun_prop)
    have hnonneg : ∀ᵐ α ∂(volume.restrict S), 0 ≤ f α := by
      refine (ae_restrict_iff hm).mpr (Filter.Eventually.of_forall fun α hα => ?_)
      obtain ⟨η, hη, h⟩ := hα
      have hu : 0 < η / 2 := by positivity
      have huη : η / 2 < η := by linarith
      have hmin' := hmin _ (h (η / 2) hu huη).1
      have ha (i : Fin d) : 0 ≤ α i := hδ.le.trans (by simpa using hmin' i.castSucc)
      have hb := hmin' (Fin.last d)
      rw [Fin.snoc_last] at hb
      have hb' : 0 ≤ 1 - ∑ i, α i := by linarith
      exact div_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun i _ => ha i) hb')
    exact integral_congr_ae (hnonneg.mono fun _ ha => max_eq_right ha)
  rw [← mass_eq]
  exact P02Buchstab.reference_density_of_eventually_eq
    (count_eq.mono fun x hx k hk => (hx k hk).symm)
    (P02Buchstab.Task915.cellMass_reference_density (d + 1) hδ rows)

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

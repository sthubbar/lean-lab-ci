/-
P0069 pages 33 and 42. Reference density for ordered affine prime cells.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter MeasureTheory Decomp312c
open scoped BigOperators

/-- P0069 page 33 after display 4.25 and page 42, the ordered reciprocal-product
integral. A cell of sorted prime tuples has the left-section reference density.
CONDITIONAL on the affine description of the region and its positive exponent floor. -/
theorem sorted_affine_prime_cell_reference_density (d : ℕ) (R : (Fin (d + 1) → ℝ) → Prop)
    (hcell : ∃ (m : ℕ) (a : Fin m → Fin (d + 1) → ℝ) (b : Fin m → ℝ) (strict : Fin m → Bool),
      ∀ α, R α ↔ ∀ l,
        if strict l then (∑ i, a l i * α i) < b l else (∑ i, a l i * α i) ≤ b l)
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ α, R α → ∀ i, δ ≤ α i) :
    let leftSection := {a : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
      let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
      R α ∧ Monotone α}
    let mass := ∫ a in leftSection, 1 / ((∏ i, a i) * (1 - ∑ i, a i))
    let count (x : ℝ) (k : ℕ) :=
      (((Fintype.piFinset fun _ : Fin (d + 1) => k.divisors).filter
        (fun (p : Fin (d + 1) → ℕ) => (∏ i, p i) = k ∧ (∀ i, (p i).Prime) ∧ Monotone p ∧
          R (fun i => Real.log (p i : ℝ) / Real.log x))).card : ℝ)
    ReferenceDensity mass count := by
  intro leftSection mass count
  obtain ⟨m, a, b, strict, hR⟩ := hcell
  let orderRow (i : Fin d) : (Fin (d + 1) → ℝ) × ℝ × Bool :=
    (Pi.single i.castSucc 1 - Pi.single i.succ 1, 0, false)
  let rows := List.ofFn (fun i => (a i, b i, strict i)) ++ List.ofFn orderRow
  have hrows (α : Fin (d + 1) → ℝ) :
      (∀ row ∈ rows, if row.2.2 then (∑ i, row.1 i * α i) < row.2.1 else
        (∑ i, row.1 i * α i) ≤ row.2.1) ↔ R α ∧ Monotone α := by
    simp only [rows, List.forall_mem_append, List.forall_mem_ofFn_iff, List.forall_mem_ofFn_iff,
      hR α, Fin.monotone_iff_le_succ]
    simp [orderRow, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hcount (x : ℝ) (hx : 1 < x) (k : ℕ) :
      count x k = primeCellCount (d + 1) δ rows x k := by
    dsimp only [count, primeCellCount]
    apply congrArg (fun s : Finset (Fin (d + 1) → ℕ) => (s.card : ℝ))
    ext p
    simp only [Finset.mem_filter]
    let α (i : Fin (d + 1)) := Real.log (p i : ℝ) / Real.log x
    have horder (hp : ∀ i, (p i).Prime) : Monotone p ↔ Monotone α := by
      have hlog := Real.log_pos hx
      constructor
      · intro hpOrder i j hij
        apply (div_le_div_iff_of_pos_right hlog).2
        exact Real.log_le_log (by exact_mod_cast (hp i).pos) (by exact_mod_cast hpOrder hij)
      · intro hαOrder i j hij
        have hi : 0 < (p i : ℝ) := by exact_mod_cast (hp i).pos
        have hj : 0 < (p j : ℝ) := by exact_mod_cast (hp j).pos
        exact_mod_cast (Real.log_le_log_iff hi hj).1 ((div_le_div_iff_of_pos_right hlog).1
          (hαOrder hij))
    constructor
    · rintro ⟨hdiv, hprod, hp, hsorted, hr⟩
      exact ⟨hdiv, hprod, fun i => ⟨hp i, hmin α hr i⟩,
        (hrows α).2 ⟨hr, (horder hp).1 hsorted⟩⟩
    · rintro ⟨hdiv, hprod, hp, hr⟩
      have hprime : ∀ i, (p i).Prime := fun i => (hp i).1
      obtain ⟨hRα, hαOrder⟩ := (hrows α).1 hr
      exact ⟨hdiv, hprod, hprime, (horder hprime).2 hαOrder, hRα⟩
  have hsection : {a : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)} = leftSection := by
    ext a
    simp only [leftSection, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨η, hη, h⟩
      exact ⟨η, hη, fun u hu huη => (hrows _).1 (h u hu huη).2⟩
    · rintro ⟨η, hη, h⟩
      refine ⟨η, hη, fun u hu huη => ?_⟩
      exact ⟨hmin _ (h u hu huη).1, (hrows _).2 (h u hu huη)⟩
  have hmass : Task915.cellMass (d + 1) δ rows = mass := by
    simp only [mass, Task915.cellMass, hsection]
    apply integral_congr_ae
    let f (a : Fin d → ℝ) := 1 / ((∏ i, a i) * (1 - ∑ i, a i))
    have hm : MeasurableSet {a | 0 ≤ f a} := measurableSet_le measurable_const (by fun_prop)
    have hsubset : leftSection ⊆ {a | 0 ≤ f a} := by
      rintro a ⟨η, hη, h⟩
      have hu : 0 < η / 2 := by positivity
      have hα := hmin _ (h (η / 2) hu (by linarith)).1
      have hp : ∀ i, 0 < a i := fun i => hδ.trans_le (by simpa using hα i.castSucc)
      have ht : 0 < 1 - ∑ i, a i := by
        have hlast := hα (Fin.last d)
        simp only [Fin.snoc_last] at hlast
        linarith
      change 0 ≤ f a
      exact one_div_nonneg.mpr (mul_nonneg (Finset.prod_nonneg fun i _ => (hp i).le) ht.le)
    have ha : ∀ᵐ a ∂volume.restrict (leftSection), a ∈ {a | 0 ≤ f a} :=
      ae_restrict_of_ae_restrict_of_subset hsubset (ae_restrict_mem hm)
    filter_upwards [ha] with a ha
    exact max_eq_right ha
  rw [← hmass]
  refine reference_density_of_eventually_eq (a := primeCellCount (d + 1) δ rows) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx k hk
    exact hcount x hx k
  · intro A hA
    obtain ⟨Cp, hp⟩ := Recut949.leaf_modulus_one_error (d + 1) hδ rows A hA
    obtain ⟨Cn, hn⟩ := Recut949.leaf_nonprincipal_error (d + 1) hδ rows A hA
    refine ⟨max Cp Cn, eventually_atTop.mp ?_⟩
    filter_upwards [hp, hn, Recut949.leaf_principal_modulus_reduction (d + 1) hδ rows A,
      eventually_ge_atTop (1 : ℝ)] with x hpx hnx hprincipal hx q hq hqx χ
    have hpow := Real.rpow_nonneg (Real.log_nonneg hx) (-A)
    by_cases hχ : χ = 1
    · subst χ
      rw [hprincipal q hq hqx, Thm2.delta, ite_eq_left rfl, one_mul]
      exact hpx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
    · simpa only [Thm2.delta, ite_eq_right hχ, zero_mul, zero_div, sub_zero] using
        (hnx q hq hqx χ hχ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

end LeanLab.BHP1997.P02Buchstab

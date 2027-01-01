/-
P0069 pages 32 to 41. Prove2Me design for the retained second and third
Buchstab terms. The choice of discarded regions belongs with the paper schedule.
The arithmetic conversion of the five integral budgets is independent of that choice.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P02PrimeCellTask915
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp312c MinorantDefs1208 Regions1209
open scoped BigOperators

/-- LEAF: CITED. P0069 pages 32 to 41, displays 4.24 and 4.25 and Lemmas 17 to 27.
Choose the joint retained schedule for the second and third terms. Assign the
discarded affine prime cells to Delta 2, Delta 3, Delta 4, Gamma and the depth
six remainder with the five strict integral budgets printed on page 41.
The paper leaves parts of the selection implicit. Its retained terms satisfy
display 4.2. The lab Supplied certificate asks for display 4.1 after truncation.
DOI 10.1017/CBO9780511526091.004. -/
theorem leaf_c2_c3_schedule_with_integrals (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool))
      (part : Fin N → Fin 5),
      let lost (x : ℝ) (k : ℕ) :=
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
      (∀ a, D4 a → lowerDiscard4 w a) ∧ 0 < δ ∧
      (∀ j : Fin 5, (∑ l ∈ Finset.univ.filter (fun l => part l = j),
        cellMass (r l) δ (rows l)) <
          (![0.0003, 0.002, 0.002, 0.0003, 0.0001] : Fin 5 → ℝ) j) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) = lost x k) ∧
      Supplied ε (fun x k => lowerC2 x k + lowerC3 x k - lost x k) := by
  sorry

/-- LEAF: EASY. Baker, Harman and Pintz, pages 33 and 41. A strict budget for the leading mass
absorbs a remainder of order inverse log squared. The eventual bound keeps
strict slack in the budget. The transfer uses only the scalar error bound. -/
theorem leaf_strict_budget_of_log_error (f : ℝ → ℝ) {v B C : ℝ} (hv : v < B)
    (herr : ∀ᶠ x : ℝ in atTop, |f x - v / Real.log x| ≤ C * Real.log x ^ (-2 : ℝ)) :
    ∃ b : ℝ, b < B ∧ ∀ᶠ x : ℝ in atTop, f x ≤ b / Real.log x := by
  have hgap : 0 < B - v := sub_pos.mpr hv
  set b : ℝ := (v + B) / 2 with hbdef
  have hbv : v < b := by rw [hbdef]; linarith
  have hbB : b < B := by rw [hbdef]; linarith
  have hba : 0 < b - v := sub_pos.mpr hbv
  refine ⟨b, hbB, ?_⟩
  have hlogtop : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hev_pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x :=
    hlogtop.eventually (eventually_gt_atTop (0 : ℝ))
  have hev_ge : ∀ᶠ x : ℝ in atTop, |C| / (b - v) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (|C| / (b - v)))
  filter_upwards [herr, hev_pos, hev_ge] with x hxherr hlogpos hlogge
  have hle : f x - v / Real.log x ≤ C * Real.log x ^ (-2 : ℝ) := (abs_le.mp hxherr).2
  have hce : C * Real.log x ^ (-2 : ℝ) ≤ |C| * Real.log x ^ (-2 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_pos_of_pos hlogpos _).le
  have hC : |C| ≤ (b - v) * Real.log x := by
    have htmp := (div_le_iff₀ hba).mp hlogge
    linarith
  have hrewrite : |C| * Real.log x ^ (-2 : ℝ) ≤ (b - v) / Real.log x := by
    have hpow : Real.log x ^ (-2 : ℝ) = 1 / Real.log x ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hlogpos.le,
        Real.rpow_two, one_div]
    rw [hpow, mul_one_div]
    have hL2 : 0 < Real.log x ^ 2 := by positivity
    rw [div_le_iff₀ hL2]
    calc |C| ≤ (b - v) * Real.log x := hC
      _ = (b - v) / Real.log x * Real.log x ^ 2 := by
        field_simp [hlogpos.ne']
  have hsum : f x ≤ v / Real.log x + (b - v) / Real.log x := by linarith
  have hfinal : v / Real.log x + (b - v) / Real.log x = b / Real.log x := by
    rw [← add_div]
    ring_nf
  rw [hfinal] at hsum
  exact hsum

/-- P0069 pages 32 to 41. The unchanged selected second and third term statement.
The five integral bounds give the strict total budget. The proved principal cell
asymptotic supplies the inverse log squared remainder. CONDITIONAL on Theorem 4
and on the cited joint schedule. -/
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
  obtain ⟨η, hη, hs⟩ := leaf_c2_c3_schedule_with_integrals h4
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη
  obtain ⟨w, D4, D6, z6, δ, N, r, rows, part, hD4, hδ, hparts, hlost, hsup⟩ :=
    hs ε hε hεη
  let mass (l : Fin N) := cellMass (r l) δ (rows l)
  let budget : Fin 5 → ℝ := ![0.0003, 0.002, 0.002, 0.0003, 0.0001]
  let counts (l : Fin N) := primeCellCount (r l) δ (rows l)
  have hbudget : (∑ l : Fin N, mass l) < (0.0047 : ℝ) := by
    calc
      _ = ∑ j : Fin 5, ∑ l ∈ Finset.univ.filter (fun l => part l = j), mass l :=
        (Finset.sum_fiberwise Finset.univ part mass).symm
      _ < ∑ j : Fin 5, budget j :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hparts j
      _ = _ := by norm_num [budget, Fin.sum_univ_succ]
  choose C X hcell using fun l : Fin N =>
    leaf_cell_principal_asymptotic_split (r l) hδ (rows l) 2 (by norm_num)
  let f (x : ℝ) :=
    (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, ∑ l : Fin N, counts l x k) /
      referenceWidth x
  have herr : ∀ᶠ x : ℝ in atTop,
      |f x - (∑ l : Fin N, mass l) / Real.log x| ≤
        (∑ l : Fin N, C l) * Real.log x ^ (-2 : ℝ) := by
    filter_upwards [eventually_all.mpr (fun l : Fin N => eventually_ge_atTop (X l))]
      with x hx
    have hsum : f x - (∑ l : Fin N, mass l) / Real.log x =
        ∑ l : Fin N, ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, counts l x k) /
          referenceWidth x - mass l / Real.log x) := by
      simp only [f, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [Finset.sum_comm (s := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊)]
    rw [hsum, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hcell l x (hx l))
  obtain ⟨b, hb, hprincipal⟩ := leaf_strict_budget_of_log_error f hbudget herr
  exact ⟨w, D4, D6, z6, δ, N, r, rows, b, hD4, hδ, hb, hprincipal, hlost, hsup⟩

end LeanLab.BHP1997.P02Buchstab.Task915

import LeanLab.LanguascoPintzZaccagnini2007.ZeroFacts481

/-!
Pintz 2018 pages 8 and 32, displays 2.8 and 10.2.
The exceptional family includes the pole and lists zeros with multiplicity.
The multiset construction follows the lab proof eq25_full_zero_inventory.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

open Classical in
/-- The native zero box with the pole at zero and each other triple listed
exactly as many times as its analytic order. The restriction to a finite box
follows from the analytic finiteness result for the native L-function. -/
theorem pintz_zero_inventory869 (X : ℕ) (H T P : ℝ) :
    ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
      z 0 = ⟨1, 1, 1⟩ ∧
      (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
      (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) =
        if w ∈ zeroBox481 X H T P then analyticOrderNatAt (Lfun481 w.2.1) w.2.2 else 0) := by
  classical
  let W := Σ r : ℕ, DirichletCharacter ℂ r × ℂ
  have hfinite := zeroBox_finite481 X H T P
  let S := hfinite.toFinset
  let ord (w : W) := analyticOrderNatAt (Lfun481 w.2.1) w.2.2
  let L := S.val.bind fun w => Multiset.replicate (ord w) w
  let K := L.toList.length
  let v : List.Vector W K := ⟨L.toList, rfl⟩
  let z : Fin (K + 1) → W := Fin.cases ⟨1, 1, 1⟩ v.get
  refine ⟨K, z, rfl, ?_, ?_⟩
  · intro i
    refine Fin.cases (by simp) (fun j _ => ?_) i
    change v.get j ∈ zeroBox481 X H T P
    have hj : v.get j ∈ L.toList := List.get_mem _ _
    obtain ⟨w, hw, hm⟩ := Multiset.mem_bind.mp (Multiset.mem_toList.mp hj)
    exact (Multiset.eq_of_mem_replicate hm) ▸ hfinite.mem_toFinset.mp (show w ∈ S from hw)
  · intro w
    have hfiber : (univ.filter (fun i => i ≠ 0 ∧ z i = w)) =
        (univ.erase (0 : Fin (K + 1))).filter (fun i => z i = w) := by
      ext i
      simp
    rw [hfiber, Fin.univ_succ, erase_cons, filter_map, card_map]
    have hcount : L.count w = if w ∈ zeroBox481 X H T P then ord w else 0 := by
      rw [show L.count w = ∑ x ∈ S, (Multiset.replicate (ord x) x).count w from Multiset.count_bind]
      simp only [Multiset.count_replicate, sum_ite_eq', S, hfinite.mem_toFinset]
    change ((univ.filter (fun i => v.get i = w)).card : ℕ) = _
    rw [Fin.card_filter_univ_eq_vector_get_eq_count]
    change L.toList.count w = _
    calc
      _ = (L.toList : Multiset W).count w := (Multiset.coe_count w L.toList).symm
      _ = _ := by simpa only [Multiset.coe_toList] using hcount

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_zero_inventory869

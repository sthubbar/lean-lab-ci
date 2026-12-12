/-
AI wrote the Lean code. Goldbach is open.
-/

import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic

open SimpleGraph SimpleGraph.TripartiteFromTriangles
open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The dense set progression count in Green and Tao, page 161, Theorem 5.1.
Each triangle in the corners graph gives a centered progression and one free
group element. Triangle removal bounds the number of these triangles below. -/
theorem dense_set_progression_count {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) {δ : ℝ} (hA : δ * Fintype.card G ≤ A.card) :
    27 * SimpleGraph.triangleRemovalBound (δ / 9) * (Fintype.card G : ℝ)^2 ≤
      ((univ : Finset (G × G)).filter fun p =>
        p.1 - p.2 ∈ A ∧ p.1 ∈ A ∧ p.1 + p.2 ∈ A).card := by
  classical
  let T := ((univ : Finset G) ×ˢ A).image fun p => (p.1, p.1+p.2, p.1+(p.1+p.2))
  have hmem (a b c : G) : (a,b,c) ∈ T ↔ b-a ∈ A ∧ c = a+b := by
    constructor
    · rintro h
      obtain ⟨⟨x,y⟩,hxy,hh⟩ := mem_image.mp h
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      simpa [add_sub_cancel_left] using (mem_product.mp hxy).2
    · rintro ⟨hb,rfl⟩
      exact mem_image.mpr ⟨(a,b-a),mem_product.mpr ⟨mem_univ _,hb⟩,by simp⟩
  have hcard : T.card = Fintype.card G * A.card := by
    rw [Finset.card_image_of_injective, card_product, card_univ]
    rintro ⟨a,b⟩ ⟨x,y⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl,hb,_⟩ := h
    exact ⟨rfl,add_left_cancel hb⟩
  let : ExplicitDisjoint T := by
    constructor
    · intro a b c a' h h'
      exact add_right_cancel ((hmem _ _ _ |>.mp h).2.symm.trans (hmem _ _ _ |>.mp h').2)
    · intro a b c b' h h'
      exact add_left_cancel ((hmem _ _ _ |>.mp h).2.symm.trans (hmem _ _ _ |>.mp h').2)
    · intro a b c c' h h'
      exact (hmem _ _ _ |>.mp h).2.trans (hmem _ _ _ |>.mp h').2.symm
  have hfar : (graph T).FarFromTriangleFree (δ/9) := by
    apply farFromTriangleFree
    rw [hcard]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _)]
  let P := (univ : Finset (G × G)).filter fun p => p.1 - p.2 ∈ A ∧ p.1 ∈ A ∧ p.1 + p.2 ∈ A
  let τ (u : G × G × G) := toTriangle (u.1, u.1+u.2.1, u.1+(u.1+u.2.1)+u.2.2)
  have hsub : (graph T).cliqueFinset 3 ⊆ ((univ : Finset G) ×ˢ P).image τ := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,habc,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c',hc'⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨b',hb'⟩ := Graph.in₀₂_iff.mp hac
    obtain ⟨a',ha'⟩ := Graph.in₁₂_iff.mp hbc
    obtain ⟨hmid,_⟩ := (hmem _ _ _).mp hc'
    obtain ⟨hplus,he₁⟩ := (hmem _ _ _).mp hb'
    obtain ⟨hminus,he₂⟩ := (hmem _ _ _).mp ha'
    refine mem_image.mpr ⟨(a,b-a,c-(a+b)), mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩,?_⟩
    · change b-a-(c-(a+b)) ∈ A ∧ b-a ∈ A ∧ b-a+(c-(a+b)) ∈ A
      exact ⟨by convert hminus using 1; rw [he₂]; abel, hmid,
        by convert hplus using 1; rw [he₁]; abel⟩
    · change toTriangle (a,a+(b-a),a+(a+(b-a))+(c-(a+b))) = _
      simpa using habc
  have hupper := (card_le_card hsub).trans card_image_le
  rw [card_product,card_univ] at hupper
  have hbound := hfar.le_card_cliqueFinset.trans (Nat.cast_le.mpr hupper)
  simp only [Fintype.card_sum,Nat.cast_add,Nat.cast_mul] at hbound
  change _ ≤ (P.card : ℝ)
  apply le_of_mul_le_mul_left (a := (Fintype.card G : ℝ)) _ (by positivity)
  convert hbound using 1; ring

/-- Green and Tao, page 161, Theorem 5.1. A bounded nonnegative function
of positive mean has a positive normalized three term progression count. -/
theorem dense_weighted_progressions {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℝ),
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) → δ * Fintype.card G ≤ ∑ x, g x →
      c * (Fintype.card G : ℝ)^2 ≤
        ∑ p : G × G, g (p.1 - p.2) * g p.1 * g (p.1 + p.2) := by
  classical
  let d := δ/2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d^3 * (27 * triangleRemovalBound (d/9)), by positivity, ?_⟩
  intro G _ _ g hg hmean
  let A := univ.filter fun x => d ≤ g x
  have hupper : ∑ x, g x ≤ ∑ x, (d + if x ∈ A then 1 else 0) := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx]; linarith [(hg x).2]
    · have hx' : ¬ d ≤ g x := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [ite_eq_right hx]; linarith
  have hcard : d * Fintype.card G ≤ A.card := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter,
      Finset.filter_mem_eq_inter, univ_inter, mul_one] at hupper
    dsimp [d] at hupper ⊢
    linarith
  let P := (univ : Finset (G × G)).filter fun p =>
    p.1 - p.2 ∈ A ∧ p.1 ∈ A ∧ p.1 + p.2 ∈ A
  have hP := dense_set_progression_count A hcard
  calc
    _ = d^3 * (27 * triangleRemovalBound (d/9) * (Fintype.card G : ℝ)^2) := by ring
    _ ≤ d^3 * P.card := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ∑ _p ∈ P, d^3 := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, g (p.1 - p.2) * g p.1 * g (p.1 + p.2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb,hc⟩ := (mem_filter.mp hp).2
      have h (x) (hx : x ∈ A) : d ≤ g x := (mem_filter.mp hx).2
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul (h _ ha) (h _ hb) hd.le (hg _).1)
        (h _ hc) hd.le (mul_nonneg (hg _).1 (hg _).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ P) fun p _ _ =>
      mul_nonneg (mul_nonneg (hg _).1 (hg _).1) (hg _).1

end LeanLab.Teravainen2016

/-
Split of the OPEN target `fixedKappa_of_allLevels` of SieveAllLevels1611 into four leaves, with an
assembly that has the target's statement verbatim and uses no sorry.

The target is the lab's own reduction, written out in the doc comment of the target, U-1611: the
fixed level linear sieve with κ weights in the remainder follows from the all levels sieve of
Bordignon, Johnston, Starichkova, Theorem 2.1 and Lemma 2.7, as quoted for P0021 p. 1218. Its hand
proof has a construction part, steps 1 to 7, and a limit part, step 8. With z' = exp(M C),
C = (1 + εF) log z and D' = (D(1 - δ))^M, the level of the lifted system is
log D' / log z' = log (D(1 - δ)) / log z / (1 + εF) for every M, so the construction gives the bound
at exactly this level for each δ, and only the limit δ → 0 is left for step 8.

Leaf 1, HARD: steps 1 to 7 plus one application of the all levels sieve, at a fixed δ.
Leaf 2, MEDIUM: step 8 for the upper bound, continuity of 2e^γ/s + c h(s) at s > 0.
Leaf 3, MEDIUM: step 8 for the lower bound, continuity of 2e^γ log(s - 1)/s - c h(s) at s > 1.
Leaf 4, MEDIUM: the level log (D(1 - δ)) / log z / (1 + εF) tends to s* as δ → 0+.

This file adds no definition, changes no existing file, and leaves the sealed statement untouched.
The assembly declares neither the target nor any leaf as a hypothesis.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BS2022GRH.SieveAllLevelsCore1611
import LeanLab.BS2022GRH.Limit700
import LeanLab.AlmostPrimes.Decomp1528b

namespace LeanLab.BS2022GRH.SieveAllLevels1611
open Real Finset Classical Filter Topology
open LeanLab.BS2022GRH LeanLab.BS2022GRH.ChenThresholdGRH

/-! ### Private helpers for `lift_exists_1611` -/

/-- Weighted subset sum: for any finite set `B` and function `f`,
`∑_{S ⊆ B} (∏_{r∈S} f r) (∏_{r∈B\S} (1 - f r)) = 1`. -/
private lemma powset_weight_sum (B : Finset ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ B.powerset, (∏ r ∈ S, f r) * (∏ r ∈ B \ S, (1 - f r)) = 1 := by
  have h := Finset.prod_add (fun r : ℕ => f r) (fun r : ℕ => 1 - f r) B
  rw [← h]
  simp

/-- The same sum restricted to nonempty subsets. -/
private lemma powset_weight_sum_nonempty (B : Finset ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ B.powerset.filter (fun S => S.Nonempty), (∏ r ∈ S, f r) *
      (∏ r ∈ B \ S, (1 - f r)) = 1 - ∏ r ∈ B, (1 - f r) := by
  have htotal := powset_weight_sum B f
  have hsplit := Finset.sum_filter_add_sum_filter_not B.powerset (fun S : Finset ℕ => S.Nonempty)
    (fun S => (∏ r ∈ S, f r) * (∏ r ∈ B \ S, (1 - f r)))
  have hempty : (∑ S ∈ B.powerset.filter (fun S : Finset ℕ => ¬ S.Nonempty),
      (∏ r ∈ S, f r) * (∏ r ∈ B \ S, (1 - f r))) = ∏ r ∈ B, (1 - f r) := by
    have hset : B.powerset.filter (fun S : Finset ℕ => ¬ S.Nonempty) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hem⟩
        exact Finset.not_nonempty_iff_eq_empty.mp hem
      · rintro rfl
        exact ⟨Finset.empty_subset B, by simp⟩
    rw [hset, Finset.sum_singleton]
    simp
  rw [← hsplit] at htotal
  linarith


/-- Sum over the subsets of a disjoint union factors as a double sum. -/
private lemma sum_powerset_union (U V : Finset ℕ) (h : Disjoint U V) (F : Finset ℕ → ℝ) :
    ∑ T ∈ (U ∪ V).powerset, F T =
      ∑ T1 ∈ U.powerset, ∑ T2 ∈ V.powerset, F (T1 ∪ T2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun T : Finset ℕ => (T ∩ U, T ∩ V))
    (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_powerset] at hT
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨fun x hx => (Finset.mem_inter.mp hx).2,
      fun x hx => (Finset.mem_inter.mp hx).2⟩
  · intro p hp
    rcases p with ⟨T1, T2⟩
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with hx1 | hx2
    · exact Or.inl (hp.1 hx1)
    · exact Or.inr (hp.2 hx2)
  · intro T hT
    simp only [Finset.mem_powerset] at hT
    show (T ∩ U) ∪ (T ∩ V) = T
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with ⟨hxT, _⟩ | ⟨hxT, _⟩ <;> exact hxT
    · intro hxT
      have hxUV : x ∈ U ∪ V := hT hxT
      simp only [Finset.mem_union] at hxUV
      simp only [Finset.mem_union, Finset.mem_inter]
      rcases hxUV with hxU | hxV
      · exact Or.inl ⟨hxT, hxU⟩
      · exact Or.inr ⟨hxT, hxV⟩
  · intro p hp
    rcases p with ⟨T1, T2⟩
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨hT1, hT2⟩ := hp
    have h1 : (T1 ∪ T2) ∩ U = T1 := by
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx with ⟨hx1 | hx2, hxU⟩
        · exact hx1
        · exfalso
          exact Finset.disjoint_left.mp h hxU (hT2 hx2)
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hx), hT1 hx⟩
    have h2 : (T1 ∪ T2) ∩ V = T2 := by
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx with ⟨hx1 | hx2, hxV⟩
        · exfalso
          exact Finset.disjoint_left.mp h (hT1 hx1) hxV
        · exact hx2
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hT2 hx⟩
    exact Prod.ext h1 h2
  · intro T hT
    show F T = F ((T ∩ U) ∪ (T ∩ V))
    congr 1
    ext x
    constructor
    · intro hxT
      have hxUV : x ∈ U ∪ V := (Finset.mem_powerset.mp hT) hxT
      simp only [Finset.mem_union] at hxUV
      simp only [Finset.mem_union, Finset.mem_inter]
      rcases hxUV with hxU | hxV
      · exact Or.inl ⟨hxT, hxU⟩
      · exact Or.inr ⟨hxT, hxV⟩
    · intro hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with ⟨hxT, _⟩ | ⟨hxT, _⟩ <;> exact hxT

/-- For disjoint blocks `C i`, a sum over subsets of their union whose sections lie in
allowable finite families `A i` factors as the product of the block sums. -/
private lemma sum_powerset_blocks {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (A : ι → Finset (Finset ℕ)) (hA : ∀ i ∈ I, A i ⊆ (C i).powerset)
    (h : ι → Finset ℕ → ℝ) :
    ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I, T ∩ C i ∈ A i)),
        ∏ i ∈ I, h i (T ∩ C i)
      = ∏ i ∈ I, ∑ S ∈ A i, h i S := by
  induction I using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j) :=
      fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hA_s : ∀ i ∈ s, A i ⊆ (C i).powerset :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (C a) (s.biUnion C) := by
      apply Finset.disjoint_left.mpr
      intro x hxa hxU
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))) hxa hxi
    have hdisj_Ua : Disjoint (s.biUnion C) (C a) := hdisj_a.symm
    have hL : (∑ T ∈ ((insert a s).biUnion C).powerset.filter
        (fun T => ∀ i ∈ insert a s, T ∩ C i ∈ A i),
          ∏ i ∈ insert a s, h i (T ∩ C i))
        = ∑ T ∈ ((s.biUnion C) ∪ C a).powerset,
            if (∀ i ∈ insert a s, T ∩ C i ∈ A i)
            then ∏ i ∈ insert a s, h i (T ∩ C i) else 0 := by
      rw [Finset.biUnion_insert, Finset.union_comm (C a), Finset.sum_filter]
    rw [hL, sum_powerset_union (s.biUnion C) (C a) hdisj_Ua]
    have hstep : (∑ T1 ∈ (s.biUnion C).powerset, ∑ T2 ∈ (C a).powerset,
          if (∀ i ∈ insert a s, (T1 ∪ T2) ∩ C i ∈ A i)
          then ∏ i ∈ insert a s, h i ((T1 ∪ T2) ∩ C i) else 0)
        = (∑ T1 ∈ (s.biUnion C).powerset, ∑ T2 ∈ (C a).powerset,
            (if (∀ i ∈ s, T1 ∩ C i ∈ A i)
              then ∏ i ∈ s, h i (T1 ∩ C i) else 0) *
            (if T2 ∈ A a then h a T2 else 0)) := by
      apply Finset.sum_congr rfl
      intro T1 hT1
      apply Finset.sum_congr rfl
      intro T2 hT2
      have hT1U : T1 ⊆ s.biUnion C := Finset.mem_powerset.mp hT1
      have hT2C : T2 ⊆ C a := Finset.mem_powerset.mp hT2
      have hT1a : T1 ∩ C a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        exact Finset.disjoint_left.mp hdisj_Ua (hT1U hx1) hx2
      have hT2i : ∀ i ∈ s, T2 ∩ C i = ∅ := by
        intro i hi
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        have hdisj_ai : Disjoint (C a) (C i) :=
          hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (fun h => ha (h ▸ hi))
        exact Finset.disjoint_left.mp hdisj_ai (hT2C hx1) hx2
      have hinter_i : ∀ i ∈ s, (T1 ∪ T2) ∩ C i = T1 ∩ C i := by
        intro i hi
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx
          obtain ⟨hxU, hxC⟩ := hx
          rcases hxU with hx1 | hx2
          · exact ⟨hx1, hxC⟩
          · exfalso
            have hmem : x ∈ T2 ∩ C i := Finset.mem_inter.mpr ⟨hx2, hxC⟩
            rw [hT2i i hi] at hmem
            exact Finset.notMem_empty x hmem
        · intro hx
          obtain ⟨hx1, hxC⟩ := hx
          exact ⟨Or.inl hx1, hxC⟩
      have hinter_a : (T1 ∪ T2) ∩ C a = T2 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx
          obtain ⟨hxU, hxC⟩ := hx
          rcases hxU with hx1 | hx2
          · exfalso
            have hmem : x ∈ T1 ∩ C a := Finset.mem_inter.mpr ⟨hx1, hxC⟩
            rw [hT1a] at hmem
            exact Finset.notMem_empty x hmem
          · exact hx2
        · intro hx
          exact ⟨Or.inr hx, hT2C hx⟩
      have hcond : (∀ i ∈ insert a s, (T1 ∪ T2) ∩ C i ∈ A i) ↔
          (∀ i ∈ s, T1 ∩ C i ∈ A i) ∧ T2 ∈ A a := by
        constructor
        · intro h
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [← hinter_i i hi]; exact h i (Finset.mem_insert_of_mem hi)
          · rw [← hinter_a]; exact h a (Finset.mem_insert_self a s)
        · rintro ⟨h1, h2⟩ i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rwa [hinter_a]
          · rw [hinter_i i hi]; exact h1 i hi
      have hprod_eq : (∏ i ∈ insert a s, h i ((T1 ∪ T2) ∩ C i)) =
          (∏ i ∈ s, h i (T1 ∩ C i)) * h a T2 := by
        rw [Finset.prod_insert ha, hinter_a]
        rw [Finset.prod_congr rfl (fun i hi => by rw [hinter_i i hi])]
        exact mul_comm _ _
      by_cases hP : (∀ i ∈ s, T1 ∩ C i ∈ A i) <;> by_cases hQ : T2 ∈ A a
      · have hc := hcond.mpr ⟨hP, hQ⟩
        rw [if_pos hc, if_pos hP, if_pos hQ, hprod_eq]
      · have hc : ¬ (∀ i ∈ insert a s, (T1 ∪ T2) ∩ C i ∈ A i) :=
          fun h => hQ (hcond.mp h).2
        rw [if_neg hc, if_pos hP, if_neg hQ]; ring
      · have hc : ¬ (∀ i ∈ insert a s, (T1 ∪ T2) ∩ C i ∈ A i) :=
          fun h => hP (hcond.mp h).1
        rw [if_neg hc, if_neg hP, if_pos hQ]; ring
      · have hc : ¬ (∀ i ∈ insert a s, (T1 ∪ T2) ∩ C i ∈ A i) :=
          fun h => hP (hcond.mp h).1
        rw [if_neg hc, if_neg hP, if_neg hQ]; ring
    rw [hstep]
    have hfac : (∑ T1 ∈ (s.biUnion C).powerset, ∑ T2 ∈ (C a).powerset,
          (if (∀ i ∈ s, T1 ∩ C i ∈ A i)
            then ∏ i ∈ s, h i (T1 ∩ C i) else 0) *
          (if T2 ∈ A a then h a T2 else 0))
        = (∑ T1 ∈ (s.biUnion C).powerset,
            if (∀ i ∈ s, T1 ∩ C i ∈ A i)
            then ∏ i ∈ s, h i (T1 ∩ C i) else 0) *
          (∑ T2 ∈ (C a).powerset, if T2 ∈ A a then h a T2 else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T1 hT1
      rw [Finset.mul_sum]
    rw [hfac]
    have hinner : (∑ T2 ∈ (C a).powerset, if T2 ∈ A a then h a T2 else 0)
        = ∑ S ∈ A a, h a S := by
      have hset : (C a).powerset.filter (fun S => S ∈ A a) = A a := by
        ext S
        constructor
        · intro hS
          exact (Finset.mem_filter.mp hS).2
        · intro hS
          exact Finset.mem_filter.mpr ⟨hA a (Finset.mem_insert_self a s) hS, hS⟩
      conv_rhs => rw [← hset]
      rw [Finset.sum_filter]
    have houter : (∑ T1 ∈ (s.biUnion C).powerset,
          if (∀ i ∈ s, T1 ∩ C i ∈ A i)
          then ∏ i ∈ s, h i (T1 ∩ C i) else 0)
        = ∑ T1 ∈ (s.biUnion C).powerset.filter (fun T => ∀ i ∈ s, T ∩ C i ∈ A i),
            ∏ i ∈ s, h i (T1 ∩ C i) := by
      exact (Finset.sum_filter (p := fun T => ∀ i ∈ s, T ∩ C i ∈ A i)
        (f := fun T => ∏ i ∈ s, h i (T ∩ C i))).symm
    rw [hinner, houter, ih hdisj_s hA_s, Finset.prod_insert ha, mul_comm]


/-- Bernoulli subset weights summed over subsets containing a fixed `S0`. -/
private lemma sum_bernoulli_superset (B S0 : Finset ℕ) (f : ℕ → ℝ) (hS0 : S0 ⊆ B) :
    ∑ S ∈ B.powerset.filter (fun S => S0 ⊆ S),
        (∏ r ∈ S, f r) * (∏ r ∈ B \ S, (1 - f r))
      = ∏ r ∈ S0, f r := by
  have hSdiff_union : ∀ S ∈ B.powerset.filter (fun S => S0 ⊆ S), S0 ∪ (S \ S0) = S := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hS.2 h
      · exact (Finset.mem_sdiff.mp h).1
    · intro hx
      by_cases hx0 : x ∈ S0
      · exact Finset.mem_union.mpr (Or.inl hx0)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hx0⟩))
  have hTdiff_union : ∀ T ∈ (B \ S0).powerset, (S0 ∪ T) \ S0 = T := by
    intro T hT
    simp only [Finset.mem_powerset] at hT
    ext x
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp hx1 with h | h
      · exact absurd h hx2
      · exact h
    · intro hx
      have hxT : x ∈ T := hx
      have hdisj : x ∉ S0 := (Finset.mem_sdiff.mp (hT hxT)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxT), hdisj⟩
  have hbij : (∑ S ∈ B.powerset.filter (fun S => S0 ⊆ S),
        (∏ r ∈ S, f r) * (∏ r ∈ B \ S, (1 - f r)))
      = ∑ T ∈ (B \ S0).powerset,
          (∏ r ∈ S0, f r) * ((∏ r ∈ T, f r) *
            (∏ r ∈ (B \ S0) \ T, (1 - f r))) := by
    refine Finset.sum_nbij' (fun S : Finset ℕ => S \ S0)
      (fun T : Finset ℕ => S0 ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [Finset.mem_powerset]
      intro x hx
      obtain ⟨hxS, hx0⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hS.1 hxS, hx0⟩
    · intro T hT
      simp only [Finset.mem_powerset] at hT
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hS0 h
        · exact (Finset.mem_sdiff.mp (hT h)).1
      · intro x hx
        exact Finset.mem_union.mpr (Or.inl hx)
    · intro S hS
      exact hSdiff_union S hS
    · intro T hT
      exact hTdiff_union T hT
    · intro S hS
      have hSeq : S0 ∪ (S \ S0) = S := hSdiff_union S hS
      have hSeq_mem : ∀ x, x ∈ S0 ∪ (S \ S0) ↔ x ∈ S := by
        intro x; rw [hSeq]
      have hB_eq : B \ S = (B \ S0) \ (S \ S0) := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxB, ?_⟩, ?_⟩
          · intro hx0
            exact hxS ((hSeq_mem x).mp (Finset.mem_union.mpr (Or.inl hx0)))
          · intro hxT
            exact hxS ((hSeq_mem x).mp (Finset.mem_union.mpr (Or.inr hxT)))
        · intro hx
          obtain ⟨hxB0, hxT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨hxB, hx0⟩ := Finset.mem_sdiff.mp hxB0
          refine Finset.mem_sdiff.mpr ⟨hxB, ?_⟩
          intro hxS
          rcases Finset.mem_union.mp ((hSeq_mem x).mpr hxS) with h | h
          · exact hx0 h
          · exact hxT h
      have hsubS : S0 ⊆ S := (Finset.mem_filter.mp hS).2
      have hprod : (∏ r ∈ S, f r) =
          (∏ r ∈ S0, f r) * (∏ r ∈ S \ S0, f r) := by
        have hp := Finset.prod_sdiff hsubS (f := f)
        rw [mul_comm] at hp
        exact hp.symm
      rw [hprod, hB_eq]
      ring
  rw [hbij]
  have hfac : (∑ T ∈ (B \ S0).powerset,
        (∏ r ∈ S0, f r) * ((∏ r ∈ T, f r) *
          (∏ r ∈ (B \ S0) \ T, (1 - f r))))
      = (∏ r ∈ S0, f r) * (∑ T ∈ (B \ S0).powerset,
        (∏ r ∈ T, f r) * (∏ r ∈ (B \ S0) \ T, (1 - f r))) := by
    rw [Finset.mul_sum]
  rw [hfac, powset_weight_sum]
  ring


/-- Total weight over all allowed section choices is one block by block. -/
private lemma sum_section_weights_total {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (C : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (f : ℕ → ℝ) (g : ι → ℝ) (d : ι → Prop) [∀ i, Decidable (d i)]
    (hgpos : ∀ i ∈ I, 0 < g i)
    (hprod : ∀ i ∈ I, ∏ r ∈ C i, (1 - f r) = 1 - g i) :
    ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I,
        T ∩ C i ∈ (if d i then (C i).powerset.filter (fun S => S.Nonempty) else {∅}))),
      ∏ i ∈ I, (if d i then
        (∏ r ∈ T ∩ C i, f r) * (∏ r ∈ C i \ (T ∩ C i), (1 - f r)) / g i else 1)
      = 1 := by
  classical
  let A : ι → Finset (Finset ℕ) := fun i =>
    if d i then (C i).powerset.filter (fun S => S.Nonempty) else {∅}
  let h : ι → Finset ℕ → ℝ := fun i S =>
    if d i then (∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r)) / g i else 1
  have hA : ∀ i ∈ I, A i ⊆ (C i).powerset := by
    intro i hi S hS
    by_cases hd : d i
    · simp only [A, if_pos hd, Finset.mem_filter] at hS
      exact hS.1
    · simp only [A, if_neg hd, Finset.mem_singleton] at hS
      subst hS
      simp
  have key := sum_powerset_blocks I C hdisj A hA h
  have hL : (∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I,
        T ∩ C i ∈ (if d i then (C i).powerset.filter (fun S => S.Nonempty) else {∅}))),
        ∏ i ∈ I, (if d i then
          (∏ r ∈ T ∩ C i, f r) * (∏ r ∈ C i \ (T ∩ C i), (1 - f r)) / g i else 1))
      = ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I, T ∩ C i ∈ A i)),
          ∏ i ∈ I, h i (T ∩ C i) := by
    apply Finset.sum_congr
    · ext T; simp [A]
    · intro T _; rfl
  rw [hL, key]
  apply Finset.prod_eq_one
  intro i hi
  by_cases hd : d i
  · have hA_i : A i = (C i).powerset.filter (fun S => S.Nonempty) := by simp [A, hd]
    have hsum0 := powset_weight_sum_nonempty (C i) f
    have hsum : (∑ S ∈ A i, h i S)
        = (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
            (∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) / g i := by
      rw [hA_i]
      simp_rw [h, if_pos hd, div_eq_mul_inv]
      rw [Finset.sum_mul]
    rw [hsum, hsum0, hprod i hi]
    have hgne : g i ≠ 0 := (hgpos i hi).ne'
    rw [show (1 : ℝ) - (1 - g i) = g i by ring, div_self hgne]
  · have hA_i : A i = {∅} := by simp [A, hd]
    rw [hA_i, Finset.sum_singleton]
    simp [h, hd]

/-- Sum over subsets with a prescribed nonempty-section pattern. -/
private lemma sum_image_weights {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (C : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (f : ℕ → ℝ) (g : ι → ℝ) (hgpos : ∀ i ∈ I, 0 < g i)
    (Aset : Finset ι) (hAset : Aset ⊆ I) :
    ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I,
        (T ∩ C i).Nonempty ↔ i ∈ Aset)),
      ∏ i ∈ I, (if (T ∩ C i).Nonempty then (∏ r ∈ T ∩ C i, f r) / g i else 1)
      = ∏ i ∈ Aset, ((∏ r ∈ C i, (1 + f r)) - 1) / g i := by
  classical
  let A : ι → Finset (Finset ℕ) := fun i =>
    if i ∈ Aset then (C i).powerset.filter (fun S => S.Nonempty) else {∅}
  let h : ι → Finset ℕ → ℝ := fun i S =>
    if S.Nonempty then (∏ r ∈ S, f r) / g i else 1
  have hA : ∀ i ∈ I, A i ⊆ (C i).powerset := by
    intro i hi S hS
    by_cases hd : i ∈ Aset
    · simp only [A, if_pos hd, Finset.mem_filter] at hS
      exact hS.1
    · simp only [A, if_neg hd, Finset.mem_singleton] at hS
      subst hS
      simp
  have key := sum_powerset_blocks I C hdisj A hA h
  have hL : (∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I,
        (T ∩ C i).Nonempty ↔ i ∈ Aset)),
        ∏ i ∈ I, (if (T ∩ C i).Nonempty then (∏ r ∈ T ∩ C i, f r) / g i else 1))
      = ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I, T ∩ C i ∈ A i)),
          ∏ i ∈ I, h i (T ∩ C i) := by
    apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter, A]
      constructor
      · intro hT
        refine ⟨hT.1, fun i hi => ?_⟩
        by_cases hd : i ∈ Aset
        · have hne := (hT.2 i hi).mpr hd
          simp only [if_pos hd, Finset.mem_filter]
          exact ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hne⟩
        · have hnot : ¬ (T ∩ C i).Nonempty := by
            intro hne
            exact hd ((hT.2 i hi).mp hne)
          simp only [if_neg hd, Finset.mem_singleton]
          exact Finset.not_nonempty_iff_eq_empty.mp hnot
      · intro hT
        refine ⟨hT.1, fun i hi => ?_⟩
        by_cases hd : i ∈ Aset
        · have hmem := hT.2 i hi
          simp only [if_pos hd, Finset.mem_filter] at hmem
          exact ⟨fun _ => hd, fun _ => hmem.2⟩
        · have hmem := hT.2 i hi
          simp only [if_neg hd, Finset.mem_singleton] at hmem
          exact iff_of_false (by simp [hmem]) hd
    · intro T _; rfl
  rw [hL, key]
  have hprod1 : (∏ i ∈ I, ∑ S ∈ A i, h i S)
      = ∏ i ∈ I, (if i ∈ Aset then
          ((∏ r ∈ C i, (1 + f r)) - 1) / g i else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hd : i ∈ Aset
    · have hA_i : A i = (C i).powerset.filter (fun S => S.Nonempty) := by simp [A, hd]
      rw [hA_i]
      have hsum0 := block_sum_eq (C i) f
      have hsum : (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty), h i S)
          = (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
              ∏ r ∈ S, f r) / g i := by
        have hstep : ∀ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
            h i S = (∏ r ∈ S, f r) * (g i)⁻¹ := by
          intro S hS
          have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
          simp [h, hne, div_eq_mul_inv]
        calc (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty), h i S)
            = ∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
                (∏ r ∈ S, f r) * (g i)⁻¹ := Finset.sum_congr rfl hstep
          _ = (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
                ∏ r ∈ S, f r) * (g i)⁻¹ := (Finset.sum_mul _ _ _).symm
          _ = (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
                ∏ r ∈ S, f r) / g i := by rw [div_eq_mul_inv]
      rw [hsum, hsum0, if_pos hd]
    · have hA_i : A i = {∅} := by simp [A, hd]
      rw [hA_i, Finset.sum_singleton, if_neg hd]
      simp [h]
  rw [hprod1]
  rw [Finset.prod_ite_mem]
  have hinter : I ∩ Aset = Aset := Finset.inter_eq_right.mpr hAset
  rw [hinter]



/-- Weighted sum over allowed sections that contain prescribed sections of `T0`. -/
private lemma sum_section_weights_contains {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (C : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (f : ℕ → ℝ) (g : ι → ℝ) (d : ι → Prop) [∀ i, Decidable (d i)]
    (hgpos : ∀ i ∈ I, 0 < g i)
    (hprod : ∀ i ∈ I, ∏ r ∈ C i, (1 - f r) = 1 - g i)
    (T0 : Finset ℕ) :
    ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I,
        T ∩ C i ∈ (if d i then (C i).powerset.filter (fun S => S.Nonempty) else {∅})
        ∧ T0 ∩ C i ⊆ T ∩ C i)),
      ∏ i ∈ I, (if d i then
        (∏ r ∈ T ∩ C i, f r) * (∏ r ∈ C i \ (T ∩ C i), (1 - f r)) / g i else 1)
    = ∏ i ∈ I, (if d i then
        (if (T0 ∩ C i).Nonempty then (∏ r ∈ T0 ∩ C i, f r) / g i else 1)
       else (if T0 ∩ C i = ∅ then (1 : ℝ) else 0)) := by
  classical
  let A : ι → Finset (Finset ℕ) := fun i =>
    ((if d i then (C i).powerset.filter (fun S => S.Nonempty) else {∅})).filter
      (fun S => T0 ∩ C i ⊆ S)
  let h : ι → Finset ℕ → ℝ := fun i S =>
    if d i then (∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r)) / g i else 1
  have hA : ∀ i ∈ I, A i ⊆ (C i).powerset := by
    intro i hi S hS
    simp only [A, Finset.mem_filter] at hS
    by_cases hd : d i
    · have hS1 := hS.1
      simp only [if_pos hd, Finset.mem_filter] at hS1
      exact hS1.1
    · have hS1 := hS.1
      simp only [if_neg hd, Finset.mem_singleton] at hS1
      subst hS1
      simp
  have key := sum_powerset_blocks I C hdisj A hA h
  have hL : (∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I,
        T ∩ C i ∈ (if d i then (C i).powerset.filter (fun S => S.Nonempty) else {∅})
        ∧ T0 ∩ C i ⊆ T ∩ C i)),
      ∏ i ∈ I, (if d i then
        (∏ r ∈ T ∩ C i, f r) * (∏ r ∈ C i \ (T ∩ C i), (1 - f r)) / g i else 1))
      = ∑ T ∈ ((I.biUnion C).powerset.filter (fun T => ∀ i ∈ I, T ∩ C i ∈ A i)),
          ∏ i ∈ I, h i (T ∩ C i) := by
    apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter, A]
    · intro T _; rfl
  rw [hL, key]
  apply Finset.prod_congr rfl
  intro i hi
  set S0 := T0 ∩ C i with hS0def
  have hS0sub : S0 ⊆ C i := Finset.inter_subset_right
  by_cases hd : d i
  · by_cases hne : S0.Nonempty
    · have hA_i : A i = (C i).powerset.filter (fun S => S0 ⊆ S) := by
        ext S
        simp only [A, if_pos hd, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hsub, hSne⟩, hcont⟩
          exact ⟨hsub, hcont⟩
        · rintro ⟨hsub, hcont⟩
          exact ⟨⟨hsub, Finset.Nonempty.mono hcont hne⟩, hcont⟩
      have hstep : ∀ S ∈ (C i).powerset.filter (fun S => S0 ⊆ S),
          h i S = ((∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) * (g i)⁻¹ := by
        intro S hS
        simp [h, hd, div_eq_mul_inv]
      have hsup := sum_bernoulli_superset (C i) S0 f hS0sub
      rw [hA_i, if_pos hd, if_pos hne]
      calc (∑ S ∈ (C i).powerset.filter (fun S => S0 ⊆ S), h i S)
          = ∑ S ∈ (C i).powerset.filter (fun S => S0 ⊆ S),
              ((∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) * (g i)⁻¹ :=
            Finset.sum_congr rfl hstep
        _ = (∑ S ∈ (C i).powerset.filter (fun S => S0 ⊆ S),
              (∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) * (g i)⁻¹ :=
            (Finset.sum_mul _ _ _).symm
        _ = (∏ r ∈ S0, f r) * (g i)⁻¹ := by rw [hsup]
        _ = (∏ r ∈ S0, f r) / g i := by rw [div_eq_mul_inv]
    · have hS0empty : S0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hA_i : A i = (C i).powerset.filter (fun S => S.Nonempty) := by
        ext S
        simp only [A, if_pos hd, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hsub, hSne⟩, hcont⟩; exact ⟨hsub, hSne⟩
        · rintro ⟨hsub, hSne⟩
          refine ⟨⟨hsub, hSne⟩, ?_⟩
          rw [← hS0def, hS0empty]; exact Finset.empty_subset S
      have hstep : ∀ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
          h i S = ((∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) * (g i)⁻¹ := by
        intro S hS
        simp [h, hd, div_eq_mul_inv]
      have hsum0 := powset_weight_sum_nonempty (C i) f
      have hgne : g i ≠ 0 := (hgpos i hi).ne'
      rw [hA_i, if_pos hd, if_neg hne]
      calc (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty), h i S)
          = ∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
              ((∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) * (g i)⁻¹ :=
            Finset.sum_congr rfl hstep
        _ = (∑ S ∈ (C i).powerset.filter (fun S => S.Nonempty),
              (∏ r ∈ S, f r) * (∏ r ∈ C i \ S, (1 - f r))) * (g i)⁻¹ :=
            (Finset.sum_mul _ _ _).symm
        _ = (1 - ∏ r ∈ C i, (1 - f r)) * (g i)⁻¹ := by rw [hsum0]
        _ = (1 - (1 - g i)) * (g i)⁻¹ := by rw [hprod i hi]
        _ = (1 : ℝ) := by
            rw [show (1 : ℝ) - (1 - g i) = g i by ring, mul_inv_cancel₀ hgne]
  · by_cases hS0empty : S0 = ∅
    · have hA_i : A i = {∅} := by
        ext S
        simp only [A, if_neg hd, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro ⟨hS, _⟩; exact hS
        · intro hS; subst hS
          refine ⟨rfl, ?_⟩
          simp [← hS0def, hS0empty]
      rw [hA_i, if_neg hd, if_pos hS0empty, Finset.sum_singleton]
      simp [h, hd]
    · have hA_i : A i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        simp only [A, if_neg hd, Finset.mem_filter, Finset.mem_singleton] at hS
        obtain ⟨rfl, hcont⟩ := hS
        exact hS0empty (Finset.subset_empty.mp hcont)
      rw [hA_i, if_neg hd, if_neg hS0empty, Finset.sum_empty]

/-- `n < 2^n` for every natural `n`. -/
private lemma two_pow_gt_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    rw [pow_succ]
    have hring : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by ring
    rw [hring]
    omega

/-- `c / n → 0` along the naturals. -/
private lemma tendsto_div_nat_atTop (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hc : Tendsto (fun n : ℕ => c * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using h.const_mul c
  have heq : (fun n : ℕ => c / (n : ℝ)) = fun n : ℕ => c * ((n : ℝ))⁻¹ := by
    funext n; rw [div_eq_mul_inv]
  rw [heq]
  exact hc

/-- `c / 2^n → 0` along the naturals. -/
private lemma tendsto_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ => c / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hc : Tendsto (fun n : ℕ => c * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using hpow.const_mul c
  have heq : (fun n : ℕ => c / (2 : ℝ) ^ n) = fun n : ℕ => c * ((2 : ℝ)⁻¹) ^ n := by
    funext n
    rw [div_eq_mul_inv, inv_pow]
  rw [heq]
  exact hc

/-- For a block of primes `B` with enough reciprocal sum, there is `c ∈ [0, 1 + η/2]`
with `∏_{r∈B} (1 - c/r) = 1 - γ`. -/
private lemma exists_c_for_block (B : Finset ℕ) (γ η : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hBpos : ∀ r ∈ B, 0 < (r : ℝ))
    (hBbig : ∀ r ∈ B, 1 + η / 2 < (r : ℝ))
    (hsum : -Real.log (1 - γ) ≤ (1 + η / 2) * ∑ r ∈ B, (1 : ℝ) / (r : ℝ)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 + η / 2 ∧
      (∀ r ∈ B, 0 ≤ c / (r : ℝ) ∧ c / (r : ℝ) < 1) ∧
      ∏ r ∈ B, (1 - c / (r : ℝ)) = 1 - γ := by
  set u := 1 + η / 2 with hu_def
  have hu0 : 0 < u := by positivity
  let F : ℝ → ℝ := fun c => ∏ r ∈ B, (1 - c / (r : ℝ))
  have hFcont : Continuous F := by
    dsimp [F]
    refine continuous_finset_prod B (fun r hr => ?_)
    exact continuous_const.sub (continuous_id.div_const (r : ℝ))
  have hF0 : F 0 = 1 := by
    dsimp [F]
    apply Finset.prod_eq_one
    intro r hr
    simp
  have hnonneg : ∀ r ∈ B, 0 ≤ 1 - u / (r : ℝ) := by
    intro r hr
    have hratio : u / (r : ℝ) ≤ 1 := by
      rw [div_le_one (hBpos r hr)]
      linarith [hBbig r hr]
    linarith
  have hFu : F u ≤ 1 - γ := by
    calc F u = ∏ r ∈ B, (1 - u / (r : ℝ)) := rfl
      _ ≤ ∏ r ∈ B, Real.exp (-(u / (r : ℝ))) := by
          apply Finset.prod_le_prod₀ hnonneg
          intro r hr
          exact Real.one_sub_le_exp_neg _
      _ = Real.exp (∑ r ∈ B, -(u / (r : ℝ))) := by rw [← Real.exp_sum]
      _ = Real.exp (-(u * ∑ r ∈ B, (1 : ℝ) / (r : ℝ))) := by
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro r hr
          simp [div_eq_mul_inv]
      _ ≤ Real.exp (Real.log (1 - γ)) := by
          apply Real.exp_le_exp.mpr
          have := hsum
          nlinarith
      _ = 1 - γ := Real.exp_log (by linarith)
  have hmem : 1 - γ ∈ Set.Icc (F u) (F 0) := by
    constructor
    · exact hFu
    · rw [hF0]; linarith
  have hIVT := intermediate_value_Icc' (show (0 : ℝ) ≤ u by positivity) hFcont.continuousOn
  obtain ⟨c, hcIcc, hcF⟩ := hIVT hmem
  refine ⟨c, hcIcc.1, ?_, ?_, hcF⟩
  · have hcu : c ≤ u := hcIcc.2
    rw [hu_def]; exact hcu
  · intro r hr
    have hrpos := hBpos r hr
    have hcr_nonneg : 0 ≤ c / (r : ℝ) := div_nonneg hcIcc.1 hrpos.le
    have hcr_lt : c / (r : ℝ) < 1 := by
      rw [div_lt_one hrpos]
      exact lt_of_le_of_lt hcIcc.2 (hBbig r hr)
    exact ⟨hcr_nonneg, hcr_lt⟩

/-- A prime dividing a product of primes belongs to the index set. -/
private lemma prime_dvd_prod_mem (r : ℕ) (hr : r.Prime) (T : Finset ℕ)
    (hT : ∀ u ∈ T, u.Prime) (hdvd : r ∣ ∏ u ∈ T, u) : r ∈ T := by
  have hne : (∏ u ∈ T, u) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    exact (hT u hu).ne_zero
  have hmem := hr.mem_primeFactors hdvd hne
  rwa [Nat.primeFactors_prod hT] at hmem

/-- For `n + 1 < r` with `r` prime, `r` divides `(n + 1) * ∏_{u ∈ T} u` exactly
when `r ∈ T`. -/
private lemma prime_dvd_offset_mul_prod_iff (r n : ℕ) (hr : r.Prime) (T : Finset ℕ)
    (hT : ∀ u ∈ T, u.Prime) (hbig : n + 1 < r) :
    r ∣ (n + 1) * ∏ u ∈ T, u ↔ r ∈ T := by
  constructor
  · intro hdvd
    rcases hr.dvd_or_dvd hdvd with h1 | h2
    · exact absurd h1 (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hbig)
    · exact prime_dvd_prod_mem r hr T hT h2
  · intro hrT
    have hprod : r ∣ ∏ u ∈ T, u := Finset.dvd_prod_of_mem (fun u => u) hrT
    exact dvd_mul_of_dvd_right hprod (n + 1)

/-- A product of distinct primes dividing `n` divides `n`. -/
private lemma prod_primes_dvd_of_dvd (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) {n : ℕ}
    (h : ∀ p ∈ A, p ∣ n) : (∏ p ∈ A, p) ∣ n := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpP : p.Prime := hA p (Finset.mem_insert_self p s)
    have hsA : ∀ q ∈ s, q.Prime := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpP (hsA q hq)).mpr
        (fun hpq => hp (hpq ▸ hq))
    have h1 : p ∣ n := h p (Finset.mem_insert_self p s)
    have h2 : (∏ q ∈ s, q) ∣ n := ih hsA (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have hmul := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    rw [Finset.prod_insert hp]
    exact hmul

/-- The combinatorial block lifting step of `lift_exists_1611`: from a block structure `C p`
at the old primes `p ∈ Pz`, with the exact product and size conditions, build the lifted
weighted system and prove `S' = S`, `X' = X` and `R' ≤ Rκ`. -/
private theorem lift_blocks_combinatorial
    (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (D : ℝ)
    (Pz : Finset ℕ)
    (ha : ∀ n, 0 ≤ a n) (hs : ∀ n, n ∉ supp → a n = 0)
    (hPzelem : ∀ p ∈ Pz, p.Prime ∧ p ∈ P)
    (hQsub : ∀ q ∈ Q, q ∈ Pz)
    (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    (M : ℕ) (hM : 0 < M) (δ : ℝ)
    (Q' : Finset ℕ) (liftQ : ℕ → ℕ) (C : ℕ → Finset ℕ) (g'fun : ℕ → ℝ)
    (hQ'eq : Q' = Q.image liftQ)
    (hQ'inj : ∀ q1 ∈ Q, ∀ q2 ∈ Q, liftQ q1 = liftQ q2 → q1 = q2)
    (hCdisj : ∀ p ∈ Pz, ∀ q ∈ Pz, p ≠ q → Disjoint (C p) (C q))
    (hCprime : ∀ p ∈ Pz, ∀ r ∈ C p, r.Prime)
    (hCbig : ∀ p ∈ Pz, ∀ r ∈ C p, supp.sum id + 1 < r)
    (hCQ : ∀ q ∈ Q, C q = {liftQ q})
    (hCprod : ∀ p ∈ Pz, ∏ r ∈ C p, (1 - g'fun r) = 1 - g p)
    (hg'01 : ∀ p ∈ Pz, ∀ r ∈ C p, 0 ≤ g'fun r ∧ g'fun r < 1)
    (hClift : ∀ p ∈ Pz, ∀ r ∈ C p, (p : ℝ) ^ M ≤ (r : ℝ))
    (hQ'prod_le : ((∏ p ∈ Q', p : ℕ) : ℝ) ≤
      (2 : ℝ) ^ Q.card * ((∏ q ∈ Q, q : ℕ) : ℝ) ^ M)
    (hMδ : (2 : ℝ) ^ Q.card * (1 - δ) ^ M ≤ 1)
    (hsmall : ∀ T' ∈ (Pz.biUnion C).powerset,
      ((∏ r ∈ T', r : ℕ) : ℝ) < ((∏ r ∈ Q', r : ℕ) : ℝ) * (D * (1 - δ)) ^ M →
      ((∏ p ∈ Pz.filter (fun p => (T' ∩ C p).Nonempty), p : ℕ) : ℝ) <
        ((∏ q ∈ Q, q : ℕ) : ℝ) * D) :
    let Pfin := Pz.biUnion C
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) <
      (∏ p ∈ Q, p : ℕ) * D), kappaT Q g T * |r (∏ p ∈ T, p)|
    ∃ (supp' : Finset ℕ) (a' : ℕ → ℝ),
      (∀ n, 0 ≤ a' n) ∧ (∀ n, n ∉ supp' → a' n = 0) ∧
      (∑ n ∈ supp'.filter (fun n => ∀ p ∈ Pfin, ¬ p ∣ n), a' n = S) ∧
      (∑ n ∈ supp', a' n * ∏ p ∈ Pfin, (1 - g'fun p) = X) ∧
      (∑ T ∈ Pfin.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) <
          (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M),
        |(∑ n ∈ supp'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
          - ∑ n ∈ supp', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p|
        ≤ Rκ) := by
  classical
  dsimp only
  set Pfin := Pz.biUnion C with hPfin
  set S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n with hS_def
  set X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p) with hX_def
  set r : ℕ → ℝ := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p with hr_def
  set Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) <
      (∏ p ∈ Q, p : ℕ) * D), kappaT Q g T * |r (∏ p ∈ T, p)| with hRκ_def
  let N0 := supp.sum id + 1
  let Mysets : ℕ → Finset (Finset ℕ) := fun n =>
    Pfin.powerset.filter (fun T => ∀ p ∈ Pz,
      T ∩ C p ∈ (if p ∣ n then (C p).powerset.filter (fun S => S.Nonempty) else {∅}))
  let Pairs : Finset (Σ _ : ℕ, Finset ℕ) := supp.sigma Mysets
  let wt : ℕ → ℕ → Finset ℕ → ℝ := fun n p S =>
    if p ∣ n then (∏ r ∈ S, g'fun r) * (∏ r ∈ C p \ S, (1 - g'fun r)) / g p else 1
  let Pw : (Σ _ : ℕ, Finset ℕ) → ℝ := fun P =>
    a P.1 * ∏ p ∈ Pz, wt P.1 p (P.2 ∩ C p)
  let LV : (Σ _ : ℕ, Finset ℕ) → ℕ := fun P => (P.1 + 1) * ∏ r ∈ P.2, r
  let support' : Finset ℕ := Pairs.image LV
  let a' : ℕ → ℝ := fun x => ∑ P ∈ Pairs, if LV P = x then Pw P else 0
  have hPfin_prime : ∀ r ∈ Pfin, r.Prime := by
    intro r hr
    obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
    exact hCprime p hp r hrp
  have hPfin_big : ∀ r ∈ Pfin, N0 < r := by
    intro r hr
    obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
    exact hCbig p hp r hrp
  have hPzpos : ∀ p ∈ Pz, 0 < g p := by
    intro p hp
    exact (hg p (hPzelem p hp).2).1
  have hPprod_pos : ∀ p ∈ Pz, 0 < 1 - g p := by
    intro p hp
    linarith [(hg p (hPzelem p hp).2).2]
  have hmem_pairs : ∀ P ∈ Pairs, P.1 ∈ supp ∧ P.2 ∈ Mysets P.1 := by
    intro P hP
    exact Finset.mem_sigma.mp hP
  have hP2_sub : ∀ P ∈ Pairs, P.2 ⊆ Pfin := by
    intro P hP r hr
    have h2 := (hmem_pairs P hP).2
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hr
  have hP2_prime : ∀ P ∈ Pairs, ∀ u ∈ P.2, u.Prime := by
    intro P hP u hu
    exact hPfin_prime u (hP2_sub P hP hu)
  have hP1_le : ∀ P ∈ Pairs, P.1 + 1 < N0 ∨ P.1 + 1 ≤ N0 := by
    intro P hP
    right
    have hmem := (hmem_pairs P hP).1
    have hle : P.1 ≤ supp.sum id := by
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hn_lt_r : ∀ P ∈ Pairs, ∀ r ∈ Pfin, P.1 + 1 < r := by
    intro P hP r hr
    have hmem := (hmem_pairs P hP).1
    have hle : P.1 ≤ supp.sum id := by
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    have hbig := hPfin_big r hr
    dsimp [N0] at hbig
    omega
  have hLV_dvd : ∀ P ∈ Pairs, ∀ p ∈ Pfin, p ∣ LV P ↔ p ∈ P.2 := by
    intro P hP p hp
    exact prime_dvd_offset_mul_prod_iff p P.1 (hPfin_prime p hp) P.2
      (hP2_prime P hP) (hn_lt_r P hP p hp)
  have hLV_inj : Set.InjOn LV (↑Pairs) := by
    rintro ⟨n, T⟩ hP ⟨m, U⟩ hQ hEq
    have hn : n ∈ supp := (Finset.mem_sigma.mp hP).1
    have hm : m ∈ supp := (Finset.mem_sigma.mp hQ).1
    have hTsub : T ⊆ Pfin := by
      intro r hr
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hP).2).1 hr
    have hUsub : U ⊆ Pfin := by
      intro r hr
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hQ).2).1 hr
    have hTU : T ⊆ U := by
      intro r hrT
      have hrP : r.Prime := hPfin_prime r (hTsub hrT)
      have hbig : m + 1 < r := by
        have hle : m ≤ supp.sum id := by
          exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
        have hbig0 := hPfin_big r (hTsub hrT)
        dsimp [N0] at hbig0
        omega
      have hdvd0 : r ∣ LV ⟨n, T⟩ :=
        (prime_dvd_offset_mul_prod_iff r n hrP T
          (fun u hu => hPfin_prime u (hTsub hu)) (by
            have hle : n ≤ supp.sum id :=
              Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hn
            have hbig0 := hPfin_big r (hTsub hrT)
            dsimp [N0] at hbig0
            omega)).mpr hrT
      have hdvd : r ∣ LV ⟨m, U⟩ := by
        rwa [← hEq]
      exact (prime_dvd_offset_mul_prod_iff r m hrP U
        (fun u hu => hPfin_prime u (hUsub hu)) hbig).mp hdvd
    have hUT : U ⊆ T := by
      intro r hrU
      have hrP : r.Prime := hPfin_prime r (hUsub hrU)
      have hbig : n + 1 < r := by
        have hle : n ≤ supp.sum id := by
          exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hn
        have hbig0 := hPfin_big r (hUsub hrU)
        dsimp [N0] at hbig0
        omega
      have hdvd0 : r ∣ LV ⟨m, U⟩ :=
        (prime_dvd_offset_mul_prod_iff r m hrP U
          (fun u hu => hPfin_prime u (hUsub hu)) (by
            have hle : m ≤ supp.sum id :=
              Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
            have hbig0 := hPfin_big r (hUsub hrU)
            dsimp [N0] at hbig0
            omega)).mpr hrU
      have hdvd : r ∣ LV ⟨n, T⟩ := by
        rwa [hEq]
      exact (prime_dvd_offset_mul_prod_iff r n hrP T
        (fun u hu => hPfin_prime u (hTsub hu)) hbig).mp hdvd
    have hT_eq : T = U := Finset.Subset.antisymm hTU hUT
    have hprod_pos : 0 < ∏ r ∈ U, r := by
      apply Finset.prod_pos
      intro r hr
      exact (hPfin_prime r (hUsub hr)).pos
    have hnm : n + 1 = m + 1 := by
      apply Nat.mul_right_cancel hprod_pos
      have hEq' : (n + 1) * ∏ r ∈ T, r = (m + 1) * ∏ r ∈ U, r := hEq
      rwa [hT_eq] at hEq'
    have hnm' : n = m := by omega
    cases hnm'
    cases hT_eq
    rfl
  have hwt_nonneg : ∀ n p S, p ∈ Pz → S ⊆ C p → 0 ≤ wt n p S := by
    intro n p S hp hSsub
    dsimp [wt]
    split_ifs with hdiv
    · have hnum_nonneg : 0 ≤ (∏ r ∈ S, g'fun r) * (∏ r ∈ C p \ S, (1 - g'fun r)) := by
        apply mul_nonneg
        · apply Finset.prod_nonneg
          intro r hr
          exact (hg'01 p hp r (hSsub hr)).1
        · apply Finset.prod_nonneg
          intro r hr
          have hrC : r ∈ C p := (Finset.mem_sdiff.mp hr).1
          linarith [(hg'01 p hp r hrC).2]
      exact div_nonneg hnum_nonneg (hPzpos p hp).le
    · norm_num
  have hPw_nonneg : ∀ P ∈ Pairs, 0 ≤ Pw P := by
    intro P hP
    dsimp [Pw]
    apply mul_nonneg (ha P.1)
    apply Finset.prod_nonneg
    intro p hp
    exact hwt_nonneg P.1 p (P.2 ∩ C p) hp Finset.inter_subset_right
  have ha'_nonneg : ∀ n, 0 ≤ a' n := by
    intro x
    dsimp [a']
    apply Finset.sum_nonneg
    intro P hP
    split_ifs
    · exact hPw_nonneg P hP
    · norm_num
  have ha'_zero : ∀ n, n ∉ support' → a' n = 0 := by
    intro x hx
    dsimp [a']
    apply Finset.sum_eq_zero
    intro P hP
    have hne : LV P ≠ x := by
      intro h
      exact hx (Finset.mem_image.mpr ⟨P, hP, h⟩)
    simp [hne]
  have ha'_val : ∀ P ∈ Pairs, a' (LV P) = Pw P := by
    intro P hP
    dsimp [a']
    rw [Finset.sum_eq_single P]
    · simp
    · intro Q hQ hne
      have hneq : LV Q ≠ LV P := by
        intro h
        exact hne (hLV_inj hQ hP h)
      simp [hneq]
    · intro hnot
      exact absurd hP hnot
  have hsum_support : ∀ F : ℕ → ℝ,
      ∑ x ∈ support', a' x * F x = ∑ P ∈ Pairs, Pw P * F (LV P) := by
    intro F
    change ∑ x ∈ Pairs.image LV, a' x * F x = _
    rw [Finset.sum_image (s := Pairs) (g := LV)
      (f := fun x : ℕ => a' x * F x) (fun Q hQ P hP hEq => hLV_inj hQ hP hEq)]
    apply Finset.sum_congr rfl
    intro P hP
    rw [ha'_val P hP]
  have hMysets_eq_singleton : ∀ n ∈ supp, (∀ p ∈ Pz, ¬ p ∣ n) → Mysets n = {∅} := by
    intro n hn havoid
    ext T
    constructor
    · intro hT
      simp only [Finset.mem_singleton]
      have hTpow := Finset.mem_filter.mp hT
      have hTsub : T ⊆ Pfin := Finset.mem_powerset.mp hTpow.1
      have hTsections := hTpow.2
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hrT
      obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp (hTsub hrT)
      have hmem : T ∩ C p = ∅ := by
        have h := hTsections p hp
        simp only [havoid p hp, if_false] at h
        simpa only [Finset.mem_singleton] using h
      have hrInter : r ∈ T ∩ C p := Finset.mem_inter.mpr ⟨hrT, hrp⟩
      rw [hmem] at hrInter
      exact Finset.notMem_empty r hrInter
    · intro hT
      simp only [Finset.mem_singleton] at hT
      subst hT
      simp only [Mysets, Finset.mem_filter, Finset.empty_subset, Finset.mem_powerset, true_and]
      intro p hp
      simp [havoid p hp]
  have hLV_empty_avoid : ∀ n ∈ supp, (∀ p ∈ Pz, ¬ p ∣ n) →
      ∀ p ∈ Pfin, ¬ p ∣ LV ⟨n, ∅⟩ := by
    intro n hn havoid p hp hdvd
    have hle : n ≤ supp.sum id :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hn
    have hpbig := hPfin_big p hp
    dsimp [N0] at hpbig
    have hlt : n + 1 < p := by omega
    dsimp [LV] at hdvd
    simp only [Finset.prod_empty, mul_one] at hdvd
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hlt hdvd
  have hPw_empty : ∀ n ∈ supp, (∀ p ∈ Pz, ¬ p ∣ n) → Pw ⟨n, ∅⟩ = a n := by
    intro n hn havoid
    dsimp [Pw]
    change a n * ∏ p ∈ Pz, wt n p (∅ ∩ C p) = a n
    have hwt1 : ∀ p ∈ Pz, wt n p (∅ ∩ C p) = 1 := by
      intro p hp
      dsimp [wt]
      rw [if_neg (havoid p hp)]
    rw [Finset.prod_eq_one hwt1, mul_one]
  have hSnew : (∑ n ∈ support'.filter (fun n => ∀ p ∈ Pfin, ¬ p ∣ n), a' n) = S := by
    rw [Finset.sum_filter]
    have hstep : (∑ x ∈ support', if (∀ p ∈ Pfin, ¬ p ∣ x) then a' x else 0)
        = ∑ P ∈ Pairs, Pw P * (if (∀ p ∈ Pfin, ¬ p ∣ LV P) then (1 : ℝ) else 0) := by
      have h := hsum_support (fun x => if (∀ p ∈ Pfin, ¬ p ∣ x) then (1 : ℝ) else 0)
      apply Eq.trans _ h
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    rw [hstep]
    rw [show Pairs = supp.sigma Mysets from rfl, Finset.sum_sigma]
    have hinner : ∀ n ∈ supp,
        (∑ T ∈ Mysets n, Pw ⟨n, T⟩ *
          (if (∀ p ∈ Pfin, ¬ p ∣ LV ⟨n, T⟩) then (1 : ℝ) else 0))
          = if (∀ p ∈ Pz, ¬ p ∣ n) then a n else 0 := by
      intro n hn
      by_cases havoid : ∀ p ∈ Pz, ¬ p ∣ n
      · have hms := hMysets_eq_singleton n hn havoid
        rw [hms, Finset.sum_singleton]
        have hPw := hPw_empty n hn havoid
        have hAv := hLV_empty_avoid n hn havoid
        rw [if_pos havoid, if_pos hAv, hPw]
        ring
      · rw [if_neg havoid]
        apply Finset.sum_eq_zero
        intro T hT
        push_neg at havoid
        obtain ⟨p0, hp0, hdiv⟩ := havoid
        have hsec := (Finset.mem_filter.mp hT).2 p0 hp0
        simp only [hdiv, if_true] at hsec
        have hne : (T ∩ C p0).Nonempty := (Finset.mem_filter.mp hsec).2
        obtain ⟨r, hrmem⟩ := hne
        have hrT : r ∈ T := (Finset.mem_inter.mp hrmem).1
        have hrC : r ∈ C p0 := (Finset.mem_inter.mp hrmem).2
        have hrPfin : r ∈ Pfin := Finset.mem_biUnion.mpr ⟨p0, hp0, hrC⟩
        have hPair : (⟨n, T⟩ : Σ _ : ℕ, Finset ℕ) ∈ Pairs :=
          Finset.mem_sigma.mpr ⟨hn, hT⟩
        have hdvd : r ∣ LV ⟨n, T⟩ := (hLV_dvd ⟨n, T⟩ hPair r hrPfin).mpr hrT
        have hnotavoid : ¬ (∀ p ∈ Pfin, ¬ p ∣ LV ⟨n, T⟩) := fun h => h r hrPfin hdvd
        simp [hnotavoid]
    calc (∑ n ∈ supp, ∑ T ∈ Mysets n, Pw ⟨n, T⟩ *
          (if (∀ p ∈ Pfin, ¬ p ∣ LV ⟨n, T⟩) then (1 : ℝ) else 0))
        = ∑ n ∈ supp, if (∀ p ∈ Pz, ¬ p ∣ n) then a n else 0 :=
          Finset.sum_congr rfl hinner
      _ = ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n := by
          rw [Finset.sum_filter]
      _ = S := by rw [hS_def]
  have hsum_wt_n : ∀ n ∈ supp,
      (∑ T ∈ Mysets n, ∏ p ∈ Pz, wt n p (T ∩ C p)) = 1 := by
    intro n hn
    have hspec := sum_section_weights_total (I := Pz) (C := C) hCdisj
      (f := g'fun) (g := fun p => g p) (d := fun p => p ∣ n) hPzpos hCprod
    rw [show Mysets n = (Pz.biUnion C).powerset.filter (fun T => ∀ p ∈ Pz,
        T ∩ C p ∈ (if p ∣ n then (C p).powerset.filter (fun S => S.Nonempty) else {∅})) by
        simp only [Mysets, hPfin]]
    rw [← hspec]
  have hprodPfin : ∏ p ∈ Pfin, (1 - g'fun p) = ∏ p ∈ Pz, (1 - g p) := by
    rw [hPfin]
    have hpd : Set.PairwiseDisjoint (↑Pz : Set ℕ) C := by
      intro p hp q hq hpq
      exact hCdisj p hp q hq hpq
    rw [Finset.prod_biUnion hpd]
    apply Finset.prod_congr rfl
    intro p hp
    exact hCprod p hp
  have hXnew : (∑ n ∈ support', a' n * ∏ p ∈ Pfin, (1 - g'fun p)) = X := by
    have hsum_a : (∑ x ∈ support', a' x) = ∑ n ∈ supp, a n := by
      have h := hsum_support (fun _ : ℕ => (1 : ℝ))
      simp only [mul_one] at h
      rw [h]
      rw [show Pairs = supp.sigma Mysets from rfl, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [Pw]
      calc (∑ T ∈ Mysets n, a n * ∏ p ∈ Pz, wt n p (T ∩ C p))
          = a n * ∑ T ∈ Mysets n, ∏ p ∈ Pz, wt n p (T ∩ C p) :=
            (Finset.mul_sum (s := Mysets n)
              (f := fun T => ∏ p ∈ Pz, wt n p (T ∩ C p)) (a := a n)).symm
        _ = a n * 1 := by rw [hsum_wt_n n hn]
        _ = a n := by ring
    have h1 : (∑ x ∈ support', a' x * ∏ p ∈ Pfin, (1 - g'fun p))
        = (∑ x ∈ support', a' x) * (∏ p ∈ Pfin, (1 - g'fun p)) := by
      rw [Finset.sum_mul]
    rw [h1, hsum_a, hprodPfin, hX_def]
    rw [Finset.sum_mul]
  have hsum_a_total : (∑ x ∈ support', a' x) = ∑ n ∈ supp, a n := by
    have h := hsum_support (fun _ : ℕ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    rw [show Pairs = supp.sigma Mysets from rfl, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [Pw]
    calc (∑ T ∈ Mysets n, a n * ∏ p ∈ Pz, wt n p (T ∩ C p))
        = a n * ∑ T ∈ Mysets n, ∏ p ∈ Pz, wt n p (T ∩ C p) :=
          (Finset.mul_sum (s := Mysets n)
            (f := fun T => ∏ p ∈ Pz, wt n p (T ∩ C p)) (a := a n)).symm
      _ = a n * 1 := by rw [hsum_wt_n n hn]
      _ = a n := by ring
  have hPw_total : (∑ P ∈ Pairs, Pw P) = ∑ n ∈ supp, a n := by
    have h := hsum_support (fun _ : ℕ => (1 : ℝ))
    simp only [mul_one] at h
    exact h.symm.trans hsum_a_total
  have hSections_subset : ∀ T1 T2 : Finset ℕ, T1 ⊆ Pfin →
      (T1 ⊆ T2 ↔ ∀ p ∈ Pz, T1 ∩ C p ⊆ T2 ∩ C p) := by
    intro T1 T2 hT1
    constructor
    · intro hsub p hp r hr
      obtain ⟨hr1, hrC⟩ := Finset.mem_inter.mp hr
      exact Finset.mem_inter.mpr ⟨hsub hr1, hrC⟩
    · intro hsec r hrT1
      have hrPfin : r ∈ Pfin := hT1 hrT1
      rw [hPfin] at hrPfin
      obtain ⟨p, hp, hrCp⟩ := Finset.mem_biUnion.mp hrPfin
      have hmem := hsec p hp (Finset.mem_inter.mpr ⟨hrT1, hrCp⟩)
      exact (Finset.mem_inter.mp hmem).1
  let AT : Finset ℕ → Finset ℕ := fun T => Pz.filter (fun p => (T ∩ C p).Nonempty)
  let Cof : Finset ℕ → ℝ := fun T =>
    ∏ p ∈ AT T, (∏ r ∈ T ∩ C p, g'fun r) / g p
  have hAT_sub : ∀ T, AT T ⊆ Pz := by
    intro T; exact Finset.filter_subset _ _
  have hAT_prime : ∀ T, ∀ p ∈ AT T, p.Prime := by
    intro T p hp
    exact (hPzelem p (hAT_sub T hp)).1
  have hT_biUnion : ∀ T ∈ Pfin.powerset,
      T = (AT T).biUnion (fun p => T ∩ C p) := by
    intro T hT
    have hTsub : T ⊆ Pfin := Finset.mem_powerset.mp hT
    ext r
    constructor
    · intro hrT
      have hrPfin : r ∈ Pfin := hTsub hrT
      rw [hPfin] at hrPfin
      obtain ⟨p, hp, hrCp⟩ := Finset.mem_biUnion.mp hrPfin
      have hpA : p ∈ AT T :=
        Finset.mem_filter.mpr ⟨hp, ⟨r, Finset.mem_inter.mpr ⟨hrT, hrCp⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_inter.mpr ⟨hrT, hrCp⟩⟩
    · intro hr
      obtain ⟨p, hp, hrsec⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_inter.mp hrsec).1
  have hAT_disj : ∀ T, Set.PairwiseDisjoint (↑(AT T) : Set ℕ) (fun p => T ∩ C p) := by
    intro T p hp q hq hpq
    have hpz := hAT_sub T hp
    have hqz := hAT_sub T hq
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hCdisj p hpz q hqz hpq)
  have hCof_alt : ∀ T ∈ Pfin.powerset,
      Cof T * (∏ p ∈ AT T, g p) = ∏ r ∈ T, g'fun r := by
    intro T hT
    have hden_ne : (∏ p ∈ AT T, g p) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hPzpos p (hAT_sub T hp)).ne'
    have hb := hT_biUnion T hT
    calc Cof T * (∏ p ∈ AT T, g p)
        = (∏ p ∈ AT T, (∏ r ∈ T ∩ C p, g'fun r) / g p) *
            (∏ p ∈ AT T, g p) := rfl
      _ = (∏ p ∈ AT T, (∏ r ∈ T ∩ C p, g'fun r)) /
            (∏ p ∈ AT T, g p) * (∏ p ∈ AT T, g p) := by
            rw [Finset.prod_div_distrib]
      _ = ∏ p ∈ AT T, ∏ r ∈ T ∩ C p, g'fun r := by
            rw [div_mul_cancel₀ _ hden_ne]
      _ = ∏ r ∈ (AT T).biUnion (fun p => T ∩ C p), g'fun r := by
            rw [Finset.prod_biUnion (hAT_disj T)]
      _ = ∏ r ∈ T, g'fun r := by rw [← hb]
  have hfirst : ∀ T ∈ Pfin.powerset,
      (∑ n ∈ support'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
        = ∑ P ∈ Pairs, Pw P * (if T ⊆ P.2 then (1 : ℝ) else 0) := by
    intro T hT
    rw [Finset.sum_filter]
    have hstep : (∑ x ∈ support', if (∏ p ∈ T, p) ∣ x then a' x else 0)
        = ∑ P ∈ Pairs, Pw P * (if (∏ p ∈ T, p) ∣ LV P then (1 : ℝ) else 0) := by
      have h := hsum_support (fun x : ℕ =>
        if (∏ p ∈ T, p) ∣ x then (1 : ℝ) else 0)
      apply Eq.trans _ h
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    rw [hstep]
    apply Finset.sum_congr rfl
    intro P hP
    have hTsub : T ⊆ Pfin := Finset.mem_powerset.mp hT
    have hiff : ((∏ p ∈ T, p) ∣ LV P) ↔ T ⊆ P.2 := by
      constructor
      · intro hdvd r hrT
        have hrPfin : r ∈ Pfin := hTsub hrT
        have hrdvd : r ∣ LV P :=
          dvd_trans (Finset.dvd_prod_of_mem (fun p => p) hrT) hdvd
        exact (hLV_dvd P hP r hrPfin).mp hrdvd
      · intro hsub
        have hprod_dvd : (∏ p ∈ T, p) ∣ ∏ p ∈ P.2, p :=
          Finset.prod_dvd_prod_of_subset T P.2 (fun p => p) hsub
        have hP2_dvd : (∏ p ∈ P.2, p) ∣ LV P := by
          dsimp [LV]
          exact dvd_mul_left (∏ p ∈ P.2, p) (P.1 + 1)
        exact dvd_trans hprod_dvd hP2_dvd
    by_cases hsub : T ⊆ P.2
    · rw [if_pos hsub, if_pos (hiff.mpr hsub), mul_one]
    · rw [if_neg hsub, if_neg (fun h => hsub (hiff.mp h))]
  have hsecond : ∀ T ∈ Pfin.powerset,
      (∑ n ∈ support', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p)
        = (∏ p ∈ T, g'fun p) * (∑ n ∈ supp, a n) := by
    intro T hT
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp =>
      hPfin_prime p (Finset.mem_powerset.mp hT hp)
    have hpf : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod hTprime
    rw [hpf]
    have h := hsum_support (fun _ : ℕ => ∏ p ∈ T, g'fun p)
    rw [h, ← Finset.sum_mul, hPw_total, mul_comm]
  have hInner : ∀ T ∈ Pfin.powerset, ∀ n ∈ supp,
      (∑ Tch ∈ Mysets n, Pw ⟨n, Tch⟩ * (if T ⊆ Tch then (1 : ℝ) else 0))
        = a n * (if ∀ p ∈ AT T, p ∣ n then Cof T else 0) := by
    intro T hT n hn
    let F : ℕ → ℝ := fun p =>
      if p ∣ n then (if (T ∩ C p).Nonempty then (∏ r ∈ T ∩ C p, g'fun r) / g p else 1)
      else (if T ∩ C p = ∅ then (1 : ℝ) else 0)
    let bigfilter : Finset (Finset ℕ) :=
      (Pz.biUnion C).powerset.filter (fun Tch => ∀ p ∈ Pz,
        Tch ∩ C p ∈ (if p ∣ n then (C p).powerset.filter (fun S => S.Nonempty) else {∅})
        ∧ T ∩ C p ⊆ Tch ∩ C p)
    have hstep1 : (∑ Tch ∈ Mysets n, Pw ⟨n, Tch⟩ * (if T ⊆ Tch then (1 : ℝ) else 0))
        = a n * ∑ Tch ∈ Mysets n,
            (if T ⊆ Tch then (∏ p ∈ Pz, wt n p (Tch ∩ C p)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Tch hTch
      dsimp [Pw]
      by_cases hsub : T ⊆ Tch
      · rw [if_pos hsub, if_pos hsub]; ring
      · rw [if_neg hsub, if_neg hsub]; ring
    have hstep2 : (∑ Tch ∈ Mysets n,
          (if T ⊆ Tch then (∏ p ∈ Pz, wt n p (Tch ∩ C p)) else 0))
        = ∑ Tch ∈ (Mysets n).filter (fun Tch => T ⊆ Tch),
            ∏ p ∈ Pz, wt n p (Tch ∩ C p) :=
      (Finset.sum_filter (s := Mysets n) (p := fun Tch => T ⊆ Tch)
        (f := fun Tch => ∏ p ∈ Pz, wt n p (Tch ∩ C p))).symm
    have hfilterset : (Mysets n).filter (fun Tch => T ⊆ Tch) = bigfilter := by
      ext Tch
      simp only [Mysets, bigfilter, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsub, hsec⟩, hTTch⟩
        refine ⟨?_, fun p hp => ⟨hsec p hp, ?_⟩⟩
        · exact hsub
        · exact (hSections_subset T Tch (Finset.mem_powerset.mp hT)).mp hTTch p hp
      · rintro ⟨hsub, hsec⟩
        refine ⟨⟨?_, fun p hp => (hsec p hp).1⟩, ?_⟩
        · exact hsub
        · exact (hSections_subset T Tch (Finset.mem_powerset.mp hT)).mpr
            (fun p hp => (hsec p hp).2)
    have hcontains := sum_section_weights_contains (I := Pz) (C := C) hCdisj
      (f := g'fun) (g := fun p => g p) (d := fun p => p ∣ n) hPzpos hCprod T
    have hsum_cont : (∑ Tch ∈ bigfilter, ∏ p ∈ Pz, wt n p (Tch ∩ C p))
        = ∏ p ∈ Pz, F p := by
      rw [show bigfilter = (Pz.biUnion C).powerset.filter (fun Tch => ∀ p ∈ Pz,
          Tch ∩ C p ∈ (if p ∣ n then (C p).powerset.filter (fun S => S.Nonempty) else {∅})
          ∧ T ∩ C p ⊆ Tch ∩ C p) from rfl]
      rw [← hcontains]
    have hprodF : (∏ p ∈ Pz, F p) = if ∀ p ∈ AT T, p ∣ n then Cof T else 0 := by
      have hnonA : ∀ p ∈ Pz, p ∉ AT T → F p = 1 := by
        intro p hp hpA
        have hnotne : ¬ (T ∩ C p).Nonempty := by
          intro hne; exact hpA (Finset.mem_filter.mpr ⟨hp, hne⟩)
        have hempty : T ∩ C p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnotne
        dsimp [F]
        by_cases hd : p ∣ n <;> simp [hd, hnotne, hempty]
      have hsdiff := Finset.prod_sdiff (hAT_sub T) (f := F)
      rw [← hsdiff,
        Finset.prod_eq_one (fun p hp =>
          hnonA p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2),
        one_mul]
      by_cases hall : ∀ p ∈ AT T, p ∣ n
      · rw [if_pos hall]
        apply Finset.prod_congr rfl
        intro p hp
        have hne := (Finset.mem_filter.mp hp).2
        have hd := hall p hp
        dsimp [F]
        simp [hd, hne]
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨p0, hp0, hp0ndvd⟩ := hall
        have hne : (T ∩ C p0).Nonempty := (Finset.mem_filter.mp hp0).2
        apply Finset.prod_eq_zero (f := F) hp0
        dsimp [F]
        rw [if_neg hp0ndvd]
        have : T ∩ C p0 ≠ ∅ := fun h => by rw [h] at hne; exact Finset.not_nonempty_empty hne
        simp [this]
    rw [hstep1, hstep2, hfilterset, hsum_cont, hprodF]
  have hrT : ∀ T ∈ Pfin.powerset,
      (∑ n ∈ support'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
        - ∑ n ∈ support', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p
      = Cof T * r (∏ p ∈ AT T, p) := by
    intro T hT
    have hA_sub := hAT_sub T
    have hA_prime : ∀ p ∈ AT T, p.Prime := hAT_prime T
    have hdvd_iff : ∀ n, (∀ p ∈ AT T, p ∣ n) ↔ (∏ p ∈ AT T, p) ∣ n := by
      intro n
      constructor
      · intro h; exact prod_primes_dvd_of_dvd (AT T) hA_prime h
      · intro hdvd p hp
        exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q) hp) hdvd
    have hmu : (∑ P ∈ Pairs, Pw P * (if T ⊆ P.2 then (1 : ℝ) else 0))
        = Cof T * ∑ n ∈ supp.filter (fun n => (∏ p ∈ AT T, p) ∣ n), a n := by
      rw [show Pairs = supp.sigma Mysets from rfl, Finset.sum_sigma]
      calc (∑ n ∈ supp, ∑ Tch ∈ Mysets n,
              Pw ⟨n, Tch⟩ * (if T ⊆ Tch then (1 : ℝ) else 0))
          = ∑ n ∈ supp, a n * (if ∀ p ∈ AT T, p ∣ n then Cof T else 0) :=
            Finset.sum_congr rfl (fun n hn => hInner T hT n hn)
        _ = ∑ n ∈ supp, (if (∏ p ∈ AT T, p) ∣ n then Cof T * a n else 0) := by
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hcond : ∀ p ∈ AT T, p ∣ n
            · rw [if_pos hcond, if_pos ((hdvd_iff n).mp hcond)]; ring
            · rw [if_neg hcond, if_neg (fun hd => hcond ((hdvd_iff n).mpr hd))]; ring
        _ = ∑ n ∈ supp.filter (fun n => (∏ p ∈ AT T, p) ∣ n), Cof T * a n := by
            rw [Finset.sum_filter]
        _ = Cof T * ∑ n ∈ supp.filter (fun n => (∏ p ∈ AT T, p) ∣ n), a n := by
            rw [Finset.mul_sum]
    have hsecondA : (∑ n ∈ support', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p)
        = Cof T * ((∑ n ∈ supp, a n) * ∏ p ∈ AT T, g p) := by
      rw [hsecond T hT]
      have hCA := hCof_alt T hT
      calc (∏ p ∈ T, g'fun p) * (∑ n ∈ supp, a n)
          = (Cof T * ∏ p ∈ AT T, g p) * (∑ n ∈ supp, a n) := by rw [hCA]
        _ = Cof T * ((∑ n ∈ supp, a n) * ∏ p ∈ AT T, g p) := by ring
    have hold : r (∏ p ∈ AT T, p) =
        (∑ n ∈ supp.filter (fun n => (∏ p ∈ AT T, p) ∣ n), a n)
        - (∑ n ∈ supp, a n) * ∏ p ∈ AT T, g p := by
      dsimp [r]
      have hpf : (∏ p ∈ AT T, p).primeFactors = AT T :=
        Nat.primeFactors_prod hA_prime
      rw [hpf, Finset.sum_mul]
    rw [hfirst T hT, hsecondA, hold, mul_sub, hmu]
  -- grouping step still to be filled
  have hCof_nonneg : ∀ T ∈ Pfin.powerset, 0 ≤ Cof T := by
    intro T hT
    dsimp [Cof]
    apply Finset.prod_nonneg
    intro p hp
    apply div_nonneg
    · apply Finset.prod_nonneg
      intro r hr
      have hrC : r ∈ C p := (Finset.mem_inter.mp hr).2
      exact (hg'01 p (hAT_sub T hp) r hrC).1
    · exact (hPzpos p (hAT_sub T hp)).le
  have hCof_prod_eq : ∀ T ∈ Pfin.powerset,
      Cof T = ∏ p ∈ Pz,
        (if (T ∩ C p).Nonempty then (∏ r ∈ T ∩ C p, g'fun r) / g p else 1) := by
    intro T hT
    dsimp [Cof, AT]
    have hrew : (∏ p ∈ Pz,
        (if (T ∩ C p).Nonempty then (∏ r ∈ T ∩ C p, g'fun r) / g p else 1))
        = ∏ p ∈ Pz,
          (if p ∈ Pz.filter (fun p => (T ∩ C p).Nonempty)
            then (∏ r ∈ T ∩ C p, g'fun r) / g p else 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp only [Finset.mem_filter, hp, true_and]
    rw [hrew, Finset.prod_ite_mem]
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hFiberBound : ∀ A ∈ Pz.powerset,
      (∑ T ∈ Pfin.powerset.filter (fun T => AT T = A), Cof T)
        ≤ kappaT Q g A := by
    intro A hA
    have hAsub : A ⊆ Pz := Finset.mem_powerset.mp hA
    have hfilter_eq : Pfin.powerset.filter (fun T => AT T = A) =
        ((Pz.biUnion C).powerset.filter (fun T => ∀ i ∈ Pz,
          (T ∩ C i).Nonempty ↔ i ∈ A)) := by
      rw [hPfin]
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTsub, hATeq⟩
        refine ⟨hTsub, fun i hi => ?_⟩
        have hmem : i ∈ AT T ↔ i ∈ A := by rw [hATeq]
        have hmem' : i ∈ AT T ↔ (T ∩ C i).Nonempty := by
          dsimp [AT]
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨hi, h⟩⟩
        exact hmem'.symm.trans hmem
      · rintro ⟨hTsub, hsec⟩
        refine ⟨hTsub, ?_⟩
        ext i
        dsimp [AT]
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hne⟩
          exact (hsec i hi).mp hne
        · intro hiA
          have hi : i ∈ Pz := hAsub hiA
          exact ⟨hi, (hsec i hi).mpr hiA⟩
    have hsumimg := sum_image_weights (I := Pz) (C := C) hCdisj
      (f := g'fun) (g := fun p => g p) hPzpos A hAsub
    have hsum_eq : (∑ T ∈ Pfin.powerset.filter (fun T => AT T = A), Cof T)
        = ∏ p ∈ A, ((∏ r ∈ C p, (1 + g'fun r)) - 1) / g p := by
      rw [hfilter_eq, ← hsumimg]
      apply Finset.sum_congr rfl
      intro T hT
      have hTpow : T ∈ Pfin.powerset := (Finset.mem_filter.mp hT).1
      rw [hCof_prod_eq T hTpow]
    rw [hsum_eq]
    let fac : ℕ → ℝ := fun p => ((∏ r ∈ C p, (1 + g'fun r)) - 1) / g p
    have hQfac : ∀ q ∈ A ∩ Q, fac q = 1 := by
      intro q hq
      obtain ⟨hqA, hqQ⟩ := Finset.mem_inter.mp hq
      have hqPz := hAsub hqA
      have hCq : C q = {liftQ q} := hCQ q hqQ
      have hprodq := hCprod q hqPz
      rw [hCq, Finset.prod_singleton] at hprodq
      have hgeq : g'fun (liftQ q) = g q := by linarith
      dsimp [fac]
      rw [hCq, Finset.prod_singleton, hgeq]
      have hgne : g q ≠ 0 := (hPzpos q hqPz).ne'
      rw [show (1 : ℝ) + g q - 1 = g q by ring, div_self hgne]
    have hfac_nonneg : ∀ p ∈ A, 0 ≤ fac p := by
      intro p hp
      have hpPz := hAsub hp
      dsimp [fac]
      apply div_nonneg _ (hPzpos p hpPz).le
      have hprod1 : (1 : ℝ) ≤ ∏ r ∈ C p, (1 + g'fun r) := by
        apply Finset.one_le_prod₀
        intro r hr
        linarith [(hg'01 p hpPz r hr).1]
      linarith
    have hnonQ : ∀ p ∈ A \ Q, fac p ≤ (1 - g p)⁻¹ := by
      intro p hp
      obtain ⟨hpA, hpQ⟩ := Finset.mem_sdiff.mp hp
      have hpPz := hAsub hpA
      have hf : ∀ r ∈ C p, 0 ≤ g'fun r ∧ g'fun r ≤ 1 := by
        intro r hr
        constructor
        · exact (hg'01 p hpPz r hr).1
        · linarith [(hg'01 p hpPz r hr).2]
      exact block_kappa_le (C p) g'fun (g p) hf
        (hPzpos p hpPz) (hg p (hPzelem p hpPz).2).2 (hCprod p hpPz)
    have hsplit := Finset.prod_inter_mul_prod_diff A Q fac
    have h1prod : (∏ q ∈ A ∩ Q, fac q) = 1 :=
      Finset.prod_eq_one hQfac
    have h2bound : (∏ p ∈ A \ Q, fac p) ≤
        ∏ p ∈ A \ Q, (1 - g p)⁻¹ :=
      Finset.prod_le_prod₀ (fun p hp => hfac_nonneg p (Finset.mem_sdiff.mp hp).1)
        hnonQ
    have hprod_eq : (∏ p ∈ A, fac p) = (∏ q ∈ A ∩ Q, fac q) * ∏ p ∈ A \ Q, fac p :=
      hsplit.symm
    rw [hprod_eq, h1prod, one_mul]
    have hkappa : kappaT Q g A = ∏ p ∈ A \ Q, (1 - g p)⁻¹ := rfl
    rw [hkappa]
    exact h2bound
  have helig_old : ∀ T ∈ Pfin.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) <
        (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M),
      AT T ∈ Pz.powerset.filter (fun A => ((∏ p ∈ A, p : ℕ) : ℝ) <
        (∏ q ∈ Q, q : ℕ) * D) := by
    intro T hT
    have hTpow : T ∈ Pfin.powerset := (Finset.mem_filter.mp hT).1
    have helig : ((∏ p ∈ T, p : ℕ) : ℝ) <
        (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M := (Finset.mem_filter.mp hT).2
    have hTsub : T ∈ (Pz.biUnion C).powerset := by
      rw [← hPfin]; exact hTpow
    have hsmallT := hsmall T hTsub helig
    have hATpow : AT T ∈ Pz.powerset :=
      Finset.mem_powerset.mpr (hAT_sub T)
    exact Finset.mem_filter.mpr ⟨hATpow, by simpa [AT] using hsmallT⟩
  have hRnew : (∑ T ∈ Pfin.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) <
        (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M),
      |(∑ n ∈ support'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
        - ∑ n ∈ support', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p|
      ≤ Rκ) := by
    let oldFilt : Finset (Finset ℕ) := Pz.powerset.filter (fun A =>
      ((∏ p ∈ A, p : ℕ) : ℝ) < (∏ q ∈ Q, q : ℕ) * D)
    let newFilt : Finset (Finset ℕ) := Pfin.powerset.filter (fun T =>
      ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M)
    have hterm : ∀ T ∈ newFilt,
        |(∑ n ∈ support'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
          - ∑ n ∈ support', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p|
        = Cof T * |r (∏ p ∈ AT T, p)| := by
      intro T hTmem
      have hTpow : T ∈ Pfin.powerset := (Finset.mem_filter.mp hTmem).1
      rw [hrT T hTpow, abs_mul, abs_of_nonneg (hCof_nonneg T hTpow)]
    calc (∑ T ∈ newFilt,
          |(∑ n ∈ support'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
            - ∑ n ∈ support', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g'fun p|)
        = ∑ T ∈ newFilt, Cof T * |r (∏ p ∈ AT T, p)| :=
          Finset.sum_congr rfl hterm
      _ ≤ ∑ T ∈ Pfin.powerset.filter (fun T => AT T ∈ oldFilt),
            Cof T * |r (∏ p ∈ AT T, p)| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro T hTmem
            have hTpow : T ∈ Pfin.powerset := (Finset.mem_filter.mp hTmem).1
            exact Finset.mem_filter.mpr ⟨hTpow, helig_old T hTmem⟩
          · intro T hT _hnot
            exact mul_nonneg (hCof_nonneg T (Finset.mem_filter.mp hT).1) (abs_nonneg _)
      _ = ∑ A ∈ oldFilt,
            ∑ T ∈ Pfin.powerset.filter (fun T => AT T = A),
              Cof T * |r (∏ p ∈ AT T, p)| := by
          rw [Finset.sum_fiberwise_eq_sum_filter (s := Pfin.powerset) (t := oldFilt)
            (g := AT) (f := fun T => Cof T * |r (∏ p ∈ AT T, p)|)]
      _ ≤ ∑ A ∈ oldFilt, kappaT Q g A * |r (∏ p ∈ A, p)| := by
          apply Finset.sum_le_sum
          intro A hA
          have hAsub := hFiberBound A (Finset.mem_filter.mp hA).1
          have hconst : (∑ T ∈ Pfin.powerset.filter (fun T => AT T = A),
                Cof T * |r (∏ p ∈ AT T, p)|)
              = (∑ T ∈ Pfin.powerset.filter (fun T => AT T = A), Cof T) *
                |r (∏ p ∈ A, p)| := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro T hT
            have hATeq : AT T = A := (Finset.mem_filter.mp hT).2
            rw [hATeq]
          rw [hconst]
          exact mul_le_mul_of_nonneg_right hAsub (abs_nonneg _)
      _ = Rκ := by
          rw [hRκ_def]
  refine ⟨support', a', ha'_nonneg, ha'_zero, hSnew, hXnew, hRnew⟩

set_option maxHeartbeats 8000000 in
/-- LEAF: steps 1 to 6 of the hand proof of `fixedKappa_of_allLevels`: blocks B_i of new primes with
g'(p') = c_i/p', c_i → 1 by Mertens; lifts q' ≥ q^M of Q; image mass a'; S' = S, X' = X and
R' ≤ Rκ by `block_kappa_le` and `size_lift`. K = W_k + 1, y₀ the least new prime outside Q'.
HARD: Mertens on the primes of a range and the construction of the new integers. Strictly easier
than the parent: no sieve, no all levels premise. Non-vacuity: the system of
`fixedPremise_instance` meets every hypothesis. -/
private theorem lift_exists_1611 {εF : ℝ} :
  ∀ (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ),
    (∀ n, 0 ≤ a n) → (∀ n, n ∉ supp → a n = 0) → (∀ p ∈ P, p.Prime) → (↑Q ⊆ P) →
    (∀ q ∈ Q, (q : ℝ) < z) → (∀ p ∈ P, 0 < g p ∧ g p < 1) →
    0 < εF → 2 ≤ z →
    FixedPremise P Q g εF z →
    let Pz := (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
      kappaT Q g T * |r (∏ p ∈ T, p)|
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ K : ℝ, ∀ η : ℝ, 0 < η → ∀ Y : ℝ,
    ∃ (M : ℕ) (supp' : Finset ℕ) (a' : ℕ → ℝ) (P' : Set ℕ) (Q' : Finset ℕ) (g' : ℕ → ℕ → ℝ)
      (y₀ : ℝ),
      0 < M ∧
      (∀ n, 0 ≤ a' n) ∧ (∀ n, n ∉ supp' → a' n = 0) ∧ (∀ p ∈ P', p.Prime) ∧ (↑Q' ⊆ P') ∧
      (∀ n, ∀ p ∈ P', 0 ≤ g' n p ∧ g' n p < 1) ∧
      Y ≤ y₀ ∧ log (exp (M * ((1 + εF) * log z))) ≤ K * log y₀ ∧
      (∀ p ∈ P', p ∉ Q' → y₀ ≤ (p : ℝ)) ∧
      (∀ n, ∀ p ∈ P', p ∉ Q' → g' n p ≤ (1 + η) / (p : ℝ)) ∧
      ∑ n ∈ supp'.filter (fun n => ∀ p ∈ (range ⌈exp (M * ((1 + εF) * log z))⌉₊).filter
          (fun p => p ∈ P' ∧ (p : ℝ) < exp (M * ((1 + εF) * log z))), ¬ p ∣ n), a' n = S ∧
      ∑ n ∈ supp', a' n * ∏ p ∈ (range ⌈exp (M * ((1 + εF) * log z))⌉₊).filter
          (fun p => p ∈ P' ∧ (p : ℝ) < exp (M * ((1 + εF) * log z))), (1 - g' n p) = X ∧
      ∑ T ∈ ((range ⌈exp (M * ((1 + εF) * log z))⌉₊).filter
          (fun p => p ∈ P' ∧ (p : ℝ) < exp (M * ((1 + εF) * log z)))).powerset.filter
          (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M),
        |(∑ n ∈ supp'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
          - ∑ n ∈ supp', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g' n p| ≤ Rκ := by
  intro supp a P Q g z D ha hs hP hQ hQz hg hεF hz hfix
  intro Pz S X r Rκ δ hδ0 hδ1
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith : (1 : ℝ) < z)
  let Clog : ℝ := (1 + εF) * Real.log z
  have hClog_pos : 0 < Clog := by
    dsimp [Clog]; nlinarith
  let Aexp : ℝ := Real.exp Clog
  have hApos : 0 < Aexp := Real.exp_pos _
  have hlogAexp : Real.log Aexp = Clog := Real.log_exp _
  have hz_lt_Aexp : z < Aexp := by
    calc z = Real.exp (Real.log z) := (Real.exp_log hzpos).symm
      _ < Real.exp Clog := by
          apply Real.exp_lt_exp.mpr
          dsimp [Clog]; nlinarith
  have hAexp_gt_two : (2 : ℝ) < Aexp := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp Clog := by
          apply Real.exp_lt_exp.mpr
          have hlog2 : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
          dsimp [Clog]; nlinarith
  have hPzelem : ∀ p ∈ Pz, p.Prime ∧ p ∈ P := by
    intro p hp
    simp only [Pz, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hP p hp.2.1, hp.2.1⟩
  have hPz_z : ∀ p ∈ Pz, (p : ℝ) < z := by
    intro p hp
    simp only [Pz, Finset.mem_filter, Finset.mem_range] at hp
    exact hp.2.2
  have hQsubPz : ∀ q ∈ Q, q ∈ Pz := by
    intro q hq
    simp only [Pz, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hQ hq, hQz q hq⟩
    exact Nat.lt_ceil.mpr (hQz q hq)
  let Sft : Finset ℕ := Pz \ Q
  have hSft_sub : Sft ⊆ Pz := Finset.sdiff_subset
  have hPzpos : ∀ p ∈ Pz, 0 < g p := fun p hp => (hg p (hPzelem p hp).2).1
  have hPzltone : ∀ p ∈ Pz, g p < 1 := fun p hp => (hg p (hPzelem p hp).2).2
  have hSft_prime : ∀ p ∈ Sft, p.Prime := by
    intro p hp
    exact (hPzelem p (hSft_sub hp)).1
  have hSft_z : ∀ p ∈ Sft, (p : ℝ) < z := by
    intro p hp
    exact hPz_z p (hSft_sub hp)
  let Rfac : ℕ → ℝ := fun p => (1 - g p)⁻¹
  have hRfac_pos : ∀ p ∈ Sft, 0 < Rfac p := by
    intro p hp
    dsimp [Rfac]
    apply inv_pos.mpr
    linarith [(hg p (hPzelem p (hSft_sub hp)).2).2]
  have hRfac_ge1 : ∀ p ∈ Sft, 1 ≤ Rfac p := by
    intro p hp
    have h0 : 0 < 1 - g p := by linarith [(hg p (hPzelem p (hSft_sub hp)).2).2]
    have hgp0 : 0 ≤ g p := (hg p (hPzelem p (hSft_sub hp)).2).1.le
    dsimp [Rfac]
    rw [one_le_inv₀ h0]
    linarith
  have hRfac_gt1 : ∀ p ∈ Sft, 1 < Rfac p := by
    intro p hp
    have h0 : 0 < 1 - g p := by linarith [(hg p (hPzelem p (hSft_sub hp)).2).2]
    have hlt : (1 : ℝ) - g p < 1 := by linarith [(hg p (hPzelem p (hSft_sub hp)).2).1]
    dsimp [Rfac]
    rw [one_lt_inv₀ h0]
    exact hlt
  let Wp : ℕ → ℝ := fun p => ∏ r ∈ Sft.filter (fun r => p ≤ r), Rfac r
  let Wm : ℕ → ℝ := fun p => ∏ r ∈ Sft.filter (fun r => p < r), Rfac r
  let Wtot : ℝ := ∏ r ∈ Sft, Rfac r
  have hWp_pos : ∀ p, 0 < Wp p := by
    intro p; dsimp [Wp]; apply Finset.prod_pos; intro r hr
    exact hRfac_pos r (Finset.mem_filter.mp hr).1
  have hWm_pos : ∀ p, 0 < Wm p := by
    intro p; dsimp [Wm]; apply Finset.prod_pos; intro r hr
    exact hRfac_pos r (Finset.mem_filter.mp hr).1
  have hWp_ge1 : ∀ p, 1 ≤ Wp p := by
    intro p; dsimp [Wp]; apply Finset.one_le_prod₀; intro r hr
    exact hRfac_ge1 r (Finset.mem_filter.mp hr).1
  have hWm_ge1 : ∀ p, 1 ≤ Wm p := by
    intro p; dsimp [Wm]; apply Finset.one_le_prod₀; intro r hr
    exact hRfac_ge1 r (Finset.mem_filter.mp hr).1
  have hWtot_pos : 0 < Wtot := by
    dsimp [Wtot]; apply Finset.prod_pos; intro r hr; exact hRfac_pos r hr
  have hWtot_ge1 : 1 ≤ Wtot := by
    dsimp [Wtot]; apply Finset.one_le_prod₀; intro r hr; exact hRfac_ge1 r hr
  have hWp_le_Wtot : ∀ p ∈ Sft, Wp p ≤ Wtot := by
    intro p hp
    dsimp [Wp, Wtot]
    apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ Sft)
    · intro r hr
      exact le_trans zero_le_one (hRfac_ge1 r (Finset.mem_filter.mp hr).1)
    · intro r hr _
      exact hRfac_ge1 r hr
  let u : ℕ → ℝ := fun p => Clog / Wp p
  let v : ℕ → ℝ := fun p => Clog / Wm p
  let umin : ℝ := Clog / Wtot
  have humin_pos : 0 < umin := div_pos hClog_pos hWtot_pos
  have hu_ge_umin : ∀ p ∈ Sft, umin ≤ u p := by
    intro p hp
    dsimp [umin, u]
    exact div_le_div_of_nonneg_left hClog_pos.le (hWp_pos p) (hWp_le_Wtot p hp)
  have hWp_split : ∀ p ∈ Sft, Wp p = Rfac p * Wm p := by
    intro p hp
    have hset : Sft.filter (fun r => p ≤ r) =
        insert p (Sft.filter (fun r => p < r)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hrS, hpr⟩
        rcases lt_or_eq_of_le hpr with hlt | heq
        · exact Or.inr ⟨hrS, hlt⟩
        · exact Or.inl heq.symm
      · rintro (rfl | ⟨hrS, hlt⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hrS, le_of_lt hlt⟩
    have hnotmem : p ∉ Sft.filter (fun r => p < r) := by
      simp
    dsimp [Wp, Wm]
    rw [hset, Finset.prod_insert hnotmem]
  have hWm_le_Wp : ∀ p ∈ Sft, Wm p ≤ Wp p := by
    intro p hp
    have h := hWp_split p hp
    have hR := hRfac_ge1 p hp
    have hpos := hWm_pos p
    nlinarith
  have hu_pos : ∀ p ∈ Sft, 0 < u p := by
    intro p hp; exact div_pos hClog_pos (hWp_pos p)
  have hv_pos : ∀ p ∈ Sft, 0 < v p := by
    intro p hp; exact div_pos hClog_pos (hWm_pos p)
  have hu_le_v : ∀ p ∈ Sft, u p ≤ v p := by
    intro p hp
    dsimp [u, v]
    exact div_le_div_of_nonneg_left hClog_pos.le (hWm_pos p) (hWm_le_Wp p hp)
  have hv_le_Clog : ∀ p, v p ≤ Clog := by
    intro p
    dsimp [v]
    rw [div_le_iff₀ (hWm_pos p)]
    have hge := hWm_ge1 p
    nlinarith
  have hlogp_le_u : ∀ p ∈ Sft, Real.log p ≤ u p := by
    intro p hp
    have hpPz := hSft_sub hp
    have hpP : p ∈ P := (hPzelem p hpPz).2
    have hpprime := hSft_prime p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpprime.one_lt
    have hpz := hSft_z p hp
    have hpos_fixed := position_of_fixed (P := P) (Q := Q) (g := g) (εF := εF) (z := z)
      hfix (p := p) hpprime.one_lt hpz
    have hprod_eq : (∏ r ∈ (range ⌈z⌉₊).filter
        (fun r => r ∈ P ∧ r ∉ Q ∧ (p : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < z),
          (1 - g r)⁻¹) = Wp p := by
      dsimp [Wp]
      congr 1
      ext r
      simp only [Sft, Finset.mem_filter, Finset.mem_sdiff, Pz, Finset.mem_range, Nat.cast_le]
      tauto
    rw [hprod_eq] at hpos_fixed
    have hpos := hpos_fixed
    have hlogp_nonneg : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    have := (le_div_iff₀ (hWp_pos p)).mpr (by
      simpa [mul_comm] using hpos)
    exact this
  have hv_p_le_u_q : ∀ p ∈ Sft, ∀ q ∈ Sft, p < q → v p ≤ u q := by
    intro p hp q hq hpq
    have hsub : Sft.filter (fun r => q ≤ r) ⊆ Sft.filter (fun r => p < r) := by
      intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_of_lt_of_le hpq hr.2⟩
    have hWq_le_Wmp : Wp q ≤ Wm p := by
      dsimp [Wp, Wm]
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      · intro r hr
        exact le_trans zero_le_one (hRfac_ge1 r (Finset.mem_filter.mp (hsub hr)).1)
      · intro r hr _
        exact hRfac_ge1 r (Finset.mem_filter.mp hr).1
    dsimp [v, u]
    exact div_le_div_of_nonneg_left hClog_pos.le (hWp_pos q) hWq_le_Wmp
  refine ⟨Wtot + 1, ?_⟩
  intro η hη Y
  -- eventual choice of M
  have hEvBase : ∀ᶠ M : ℕ in atTop, supp.sum id + 1 < M :=
    eventually_gt_atTop (supp.sum id + 1)
  have hEvPow : ∀ᶠ M : ℕ in atTop, (1 + η / 2 : ℝ) < (2 : ℝ) ^ M := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact ht.eventually (eventually_gt_atTop (1 + η / 2))
  have hEvDelta : ∀ᶠ M : ℕ in atTop, (2 : ℝ) ^ Q.card * (1 - δ) ^ M ≤ 1 := by
    have hpow : Tendsto (fun M : ℕ => (1 - δ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ < 1)
    have hmul0 : Tendsto (fun M : ℕ => (2 : ℝ) ^ Q.card * (1 - δ) ^ M) atTop (𝓝 0) := by
      have hmul := hpow.const_mul ((2 : ℝ) ^ Q.card)
      simpa [mul_zero] using hmul
    have hev := hmul0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev] with M hM
    exact le_of_lt hM
  have hEvQlt : ∀ᶠ M : ℕ in atTop, ∀ q ∈ Q, 2 * (q : ℝ) ^ M < Aexp ^ M := by
    rw [Finset.eventually_all]
    intro q hq
    have hqprime := hP q (hQ hq)
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqprime.pos
    have hbase : 1 < Aexp / (q : ℝ) := by
      rw [one_lt_div hqpos]
      exact lt_trans (hQz q hq) hz_lt_Aexp
    have ht := tendsto_pow_atTop_atTop_of_one_lt hbase
    have hev := ht.eventually (eventually_gt_atTop (2 : ℝ))
    filter_upwards [hev] with M hM
    rw [div_pow, lt_div_iff₀ (pow_pos hqpos M)] at hM
    linarith
  have hEvInj : ∀ᶠ M : ℕ in atTop,
      ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 < q2 → 2 * (q1 : ℝ) ^ M < (q2 : ℝ) ^ M := by
    rw [Finset.eventually_all]
    intro q1 hq1
    rw [Finset.eventually_all]
    intro q2 hq2
    by_cases hlt : q1 < q2
    · have hq1pos : 0 < (q1 : ℝ) := by
        exact_mod_cast (hP q1 (hQ hq1)).pos
      have hbase : 1 < (q2 : ℝ) / (q1 : ℝ) := by
        rw [one_lt_div hq1pos]
        exact_mod_cast hlt
      have ht := tendsto_pow_atTop_atTop_of_one_lt hbase
      have hev := ht.eventually (eventually_gt_atTop (2 : ℝ))
      filter_upwards [hev] with M hM
      rw [div_pow, lt_div_iff₀ (pow_pos hq1pos M)] at hM
      intro _
      exact hM
    · filter_upwards with M
      intro hM
      exact absurd hM hlt
  have hEvErr : ∀ᶠ M : ℕ in atTop, ∀ p ∈ Sft,
      4 / ((M : ℝ) * u p) + (Q.card + 1 : ℝ) / (2 : ℝ) ^ M ≤
        (-Real.log (1 - g p)) * η / (2 + η) := by
    rw [Finset.eventually_all]
    intro p hp
    have hp_pos1 : 0 < 1 - g p := by linarith [(hg p (hPzelem p (hSft_sub hp)).2).2]
    have hp_lt1 : 1 - g p < 1 := by linarith [(hg p (hPzelem p (hSft_sub hp)).2).1]
    have hlogneg : Real.log (1 - g p) < 0 := by
      have := Real.log_lt_log hp_pos1 hp_lt1
      rwa [Real.log_one] at this
    have hLpos : 0 < -Real.log (1 - g p) := by linarith
    let target := (-Real.log (1 - g p)) * η / (2 + η)
    have htarget_pos : 0 < target := by
      dsimp [target]
      apply div_pos (mul_pos hLpos hη)
      linarith
    have ht1 : Tendsto (fun M : ℕ => 4 / ((M : ℝ) * u p)) atTop (𝓝 0) := by
      have h := tendsto_div_nat_atTop (4 / u p)
      have heq : (fun M : ℕ => 4 / ((M : ℝ) * u p)) = fun M : ℕ => (4 / u p) / (M : ℝ) := by
        funext M
        field_simp
      rw [heq]; exact h
    have ht2 : Tendsto (fun M : ℕ => (Q.card + 1 : ℝ) / (2 : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_div_two_pow (Q.card + 1 : ℝ)
    have h1 : ∀ᶠ M : ℕ in atTop, 4 / ((M : ℝ) * u p) < target / 2 :=
      ht1.eventually (Iio_mem_nhds (by positivity))
    have h2 : ∀ᶠ M : ℕ in atTop, (Q.card + 1 : ℝ) / (2 : ℝ) ^ M < target / 2 :=
      ht2.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [h1, h2] with M hM1 hM2
    dsimp [target] at hM1 hM2 ⊢
    linarith
  have hEvY : ∀ᶠ M : ℕ in atTop, Y ≤ Real.exp ((M : ℝ) * umin) := by
    have hmul : Tendsto (fun M : ℕ => umin * (M : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop humin_pos (tendsto_natCast_atTop_atTop (R := ℝ))
    have hexp : Tendsto (fun M : ℕ => Real.exp (umin * (M : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp hmul
    have hev := hexp.eventually (eventually_ge_atTop Y)
    filter_upwards [hev] with M hM
    simpa [mul_comm] using hM
  have hEvAll : ∀ᶠ M : ℕ in atTop,
      supp.sum id + 1 < M ∧ (1 + η / 2 : ℝ) < (2 : ℝ) ^ M ∧
      (2 : ℝ) ^ Q.card * (1 - δ) ^ M ≤ 1 ∧
      (∀ q ∈ Q, 2 * (q : ℝ) ^ M < Aexp ^ M) ∧
      (∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 < q2 → 2 * (q1 : ℝ) ^ M < (q2 : ℝ) ^ M) ∧
      (∀ p ∈ Sft, 4 / ((M : ℝ) * u p) + (Q.card + 1 : ℝ) / (2 : ℝ) ^ M ≤
        (-Real.log (1 - g p)) * η / (2 + η)) ∧
      Y ≤ Real.exp ((M : ℝ) * umin) := by
    filter_upwards [hEvBase, hEvPow, hEvDelta, hEvQlt, hEvInj, hEvErr, hEvY]
      with M h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEvAll
  let M : ℕ := 2 * N + 1
  have hMge : N ≤ M := by dsimp [M]; omega
  have hMprops := hN M hMge
  obtain ⟨hMN, hMpow, hMdelta, hMqlt, hMinj, hMerr, hMY⟩ := hMprops
  have hMpos : 0 < M := by have := supp.sum id; omega
  have hoddM : Odd M := ⟨N, by dsimp [M]⟩
  have htwoM_gt_N0 : supp.sum id + 1 < 2 ^ M := by
    have hgt := two_pow_gt_self M
    omega
  let liftQ : ℕ → ℕ := fun q =>
    if hq : q = 0 then 2
    else Classical.choose (Nat.exists_prime_lt_and_le_two_mul (q ^ M) (pow_ne_zero M hq))
  have hliftQ_prime : ∀ q ∈ Q, (liftQ q).Prime := by
    intro q hq
    have hqne : q ≠ 0 := (hP q (hQ hq)).ne_zero
    dsimp [liftQ]
    rw [dif_neg hqne]
    exact (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (q ^ M) (pow_ne_zero M hqne))).1
  have hliftQ_gt : ∀ q ∈ Q, q ^ M < liftQ q := by
    intro q hq
    have hqne : q ≠ 0 := (hP q (hQ hq)).ne_zero
    dsimp [liftQ]
    rw [dif_neg hqne]
    exact (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (q ^ M) (pow_ne_zero M hqne))).2.1
  have hliftQ_le : ∀ q ∈ Q, liftQ q ≤ 2 * q ^ M := by
    intro q hq
    have hqne : q ≠ 0 := (hP q (hQ hq)).ne_zero
    dsimp [liftQ]
    rw [dif_neg hqne]
    exact (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (q ^ M) (pow_ne_zero M hqne))).2.2
  let Q' : Finset ℕ := Q.image liftQ
  have hQ'eq : Q' = Q.image liftQ := rfl
  have hQ'inj : ∀ q1 ∈ Q, ∀ q2 ∈ Q, liftQ q1 = liftQ q2 → q1 = q2 := by
    intro q1 hq1 q2 hq2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1n := hliftQ_le q1 hq1
      have hle1 : (liftQ q1 : ℝ) ≤ 2 * (q1 : ℝ) ^ M := by
        exact_mod_cast hle1n
      have hgt2n := hliftQ_gt q2 hq2
      have hgt2 : (q2 : ℝ) ^ M < (liftQ q2 : ℝ) := by
        exact_mod_cast hgt2n
      have hm := hMinj q1 hq1 q2 hq2 hlt
      rw [heq] at hle1
      linarith
    · have hle1n := hliftQ_le q2 hq2
      have hle1 : (liftQ q2 : ℝ) ≤ 2 * (q2 : ℝ) ^ M := by
        exact_mod_cast hle1n
      have hgt2n := hliftQ_gt q1 hq1
      have hgt2 : (q1 : ℝ) ^ M < (liftQ q1 : ℝ) := by
        exact_mod_cast hgt2n
      have hm := hMinj q2 hq2 q1 hq1 hgt
      rw [← heq] at hle1
      linarith
  have hQ'card : Q'.card = Q.card := by
    dsimp [Q']
    exact Finset.card_image_of_injOn hQ'inj
  have hQ'_prime : ∀ p ∈ Q', p.Prime := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hliftQ_prime q hq
  have hQ'_N0 : ∀ p ∈ Q', supp.sum id + 1 < p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hqge2 : 2 ≤ q := (hP q (hQ hq)).two_le
    have hpowge : 2 ^ M ≤ q ^ M := Nat.pow_le_pow_left hqge2 M
    have hgt := hliftQ_gt q hq
    omega
  have hQ'prod_le_nat : (∏ q ∈ Q', q) ≤ 2 ^ Q.card * (∏ q ∈ Q, q) ^ M := by
    have hprod1 : (∏ q ∈ Q', q) = ∏ q ∈ Q, liftQ q := by
      dsimp [Q']
      exact Finset.prod_image (f := fun x : ℕ => x) (g := liftQ) hQ'inj
    rw [hprod1]
    calc (∏ q ∈ Q, liftQ q)
        ≤ ∏ q ∈ Q, (2 * q ^ M) :=
          Finset.prod_le_prod (fun q hq => hliftQ_le q hq)
      _ = (∏ q ∈ Q, (2 : ℕ)) * (∏ q ∈ Q, q ^ M) := by
          rw [Finset.prod_mul_distrib]
      _ = 2 ^ Q.card * (∏ q ∈ Q, q) ^ M := by
          rw [Finset.prod_const, ← Finset.prod_pow]
  have hQ'prod_le : ((∏ p ∈ Q', p : ℕ) : ℝ) ≤
      (2 : ℝ) ^ Q.card * ((∏ q ∈ Q, q : ℕ) : ℝ) ^ M := by
    exact_mod_cast hQ'prod_le_nat
  let yf : ℕ → ℝ := fun p => Real.exp ((M : ℝ) * u p)
  let xf : ℕ → ℝ := fun p => Real.exp ((M : ℝ) * v p)
  let zprime : ℝ := Real.exp ((M : ℝ) * ((1 + εF) * Real.log z))
  have hzprime_eq : zprime = Real.exp ((M : ℝ) * Clog) := by rfl
  have hlog_zprime : Real.log zprime = (M : ℝ) * ((1 + εF) * Real.log z) := by
    dsimp [zprime]; rw [Real.log_exp]
  have hzprime_eq_pow : zprime = Aexp ^ M := by
    dsimp [zprime, Aexp, Clog]
    rw [← Real.exp_nat_mul]
  have hzprime_pos : 0 < zprime := Real.exp_pos _
  have hQ'_lt_zprime : ∀ p ∈ Q', (p : ℝ) < zprime := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hpowlt : 2 * (q : ℝ) ^ M < Aexp ^ M := hMqlt q hq
    have hle : (liftQ q : ℝ) ≤ 2 * (q : ℝ) ^ M := by
      exact_mod_cast hliftQ_le q hq
    rw [hzprime_eq_pow]
    linarith
  have hlog2_le_u : ∀ p ∈ Sft, Real.log 2 ≤ u p := by
    intro p hp
    have hpge2 : (2 : ℝ) ≤ p := by exact_mod_cast (hSft_prime p hp).two_le
    exact le_trans (Real.log_le_log (by norm_num) hpge2) (hlogp_le_u p hp)
  have htwoM_le_y : ∀ p ∈ Sft, (2 : ℝ) ^ M ≤ yf p := by
    intro p hp
    dsimp [yf]
    calc (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp ((M : ℝ) * u p) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (hlog2_le_u p hp) (by exact_mod_cast hMpos.le)
  have hy_ge_two : ∀ p ∈ Sft, (2 : ℝ) ≤ yf p := by
    intro p hp
    have hM1 : 1 ≤ M := hMpos
    have h2pow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM1
    exact le_trans h2pow_ge2 (htwoM_le_y p hp)
  have hyx : ∀ p ∈ Sft, yf p ≤ xf p := by
    intro p hp
    dsimp [yf, xf]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (hu_le_v p hp) (by exact_mod_cast hMpos.le)
  have hx_le_zprime : ∀ p ∈ Sft, xf p ≤ zprime := by
    intro p hp
    dsimp [xf]
    rw [hzprime_eq]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (hv_le_Clog p) (by exact_mod_cast hMpos.le)
  have hy_pos : ∀ p, 0 < yf p := fun p => Real.exp_pos _
  let B : ℕ → Finset ℕ := fun p =>
    Finset.filter (fun r : ℕ => r ∉ Q')
      (Finset.filter (fun r : ℕ => (r : ℝ) < zprime)
        (Finset.filter (fun r : ℕ => Nat.Prime r)
          (Finset.Ioc ⌊yf p⌋₊ ⌊xf p⌋₊)))
  have hB_sub_Ioc : ∀ p, ∀ r ∈ B p, ⌊yf p⌋₊ < r ∧ r ≤ ⌊xf p⌋₊ := by
    intro p r hr
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hr
    exact hr.1.1.1
  have hB_prime : ∀ p, ∀ r ∈ B p, r.Prime := by
    intro p r hr
    simp only [B, Finset.mem_filter] at hr
    exact hr.1.1.2
  have hB_zprime : ∀ p, ∀ r ∈ B p, (r : ℝ) < zprime := by
    intro p r hr
    simp only [B, Finset.mem_filter] at hr
    exact hr.1.2
  have hB_not_Q' : ∀ p, ∀ r ∈ B p, r ∉ Q' := by
    intro p r hr
    simp only [B, Finset.mem_filter] at hr
    exact hr.2
  have hB_gt_y : ∀ p, ∀ r ∈ B p, yf p < r := by
    intro p r hr
    have hlt := (hB_sub_Ioc p r hr).1
    have hfl := Nat.lt_floor_add_one (yf p)
    have hrge : ⌊yf p⌋₊ + 1 ≤ r := hlt
    have : yf p < (⌊yf p⌋₊ : ℝ) + 1 := hfl
    have hcast : yf p < (r : ℝ) := by
      have hr' : ((⌊yf p⌋₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hrge
      push_cast at hr'
      linarith
    exact hcast
  have hB_gt_twoM : ∀ p ∈ Sft, ∀ r ∈ B p, (2 : ℝ) ^ M < (r : ℝ) := by
    intro p hp r hr
    have h1 := htwoM_le_y p hp
    have h2 := hB_gt_y p r hr
    linarith
  have hB_big : ∀ p ∈ Sft, ∀ r ∈ B p, 1 + η / 2 < (r : ℝ) := by
    intro p hp r hr
    have h2 := hB_gt_twoM p hp r hr
    linarith
  have hB_N0 : ∀ p ∈ Sft, ∀ r ∈ B p, supp.sum id + 1 < r := by
    intro p hp r hr
    have h2 := hB_gt_twoM p hp r hr
    have h3 : (supp.sum id + 1 : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast htwoM_gt_N0
    have h4 : (supp.sum id + 1 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast h4
  have hB_pos : ∀ p ∈ Sft, ∀ r ∈ B p, 0 < (r : ℝ) := by
    intro p hp r hr
    exact_mod_cast (hB_prime p r hr).pos
  have hc_exists : ∀ p ∈ Sft, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 + η / 2 ∧
      (∀ r ∈ B p, 0 ≤ c / (r : ℝ) ∧ c / (r : ℝ) < 1) ∧
      ∏ r ∈ B p, (1 - c / (r : ℝ)) = 1 - g p := by
    intro p hp
    have hpPz := hSft_sub hp
    have hgp0 : 0 < g p := hPzpos p hpPz
    have hgp1 : g p < 1 := hPzltone p hpPz
    let Ip : Finset ℕ := (Ioc ⌊yf p⌋₊ ⌊xf p⌋₊).filter Nat.Prime
    have hy2 : (2 : ℝ) ≤ yf p := hy_ge_two p hp
    have hyx' : yf p ≤ xf p := hyx p hp
    have hlogy : Real.log (yf p) = (M : ℝ) * u p := Real.log_exp _
    have hlogx : Real.log (xf p) = (M : ℝ) * v p := Real.log_exp _
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hlogy_pos : 0 < Real.log (yf p) := by
      rw [hlogy]; exact mul_pos hMposR (hu_pos p hp)
    have hlogx_pos : 0 < Real.log (xf p) := by
      rw [hlogx]; exact mul_pos hMposR (hv_pos p hp)
    have hratio : v p / u p = Rfac p := by
      dsimp [v, u]
      rw [hWp_split p hp]
      have hCl : Clog ≠ 0 := hClog_pos.ne'
      have hWmne : Wm p ≠ 0 := (hWm_pos p).ne'
      have hRne : Rfac p ≠ 0 := (hRfac_pos p hp).ne'
      field_simp [hCl, hWmne, hRne]
    have hlogratio : Real.log (Real.log (xf p)) - Real.log (Real.log (yf p)) =
        -Real.log (1 - g p) := by
      rw [hlogx, hlogy]
      have hMne : (M : ℝ) ≠ 0 := hMposR.ne'
      have hune : u p ≠ 0 := (hu_pos p hp).ne'
      have hvne : v p ≠ 0 := (hv_pos p hp).ne'
      have h1 : (M : ℝ) * v p ≠ 0 := mul_ne_zero hMne hvne
      have h2 : (M : ℝ) * u p ≠ 0 := mul_ne_zero hMne hune
      rw [← Real.log_div h1 h2]
      have hdiv : ((M : ℝ) * v p) / ((M : ℝ) * u p) = v p / u p := by
        field_simp [hMne]
      rw [hdiv, hratio]
      dsimp [Rfac]
      rw [Real.log_inv]
    have hMert := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hyx'
    have hIp_lower : -Real.log (1 - g p) - 4 / ((M : ℝ) * u p) ≤
        ∑ r ∈ Ip, (1 : ℝ) / (r : ℝ) := by
      have hlow := (abs_le.mp hMert).1
      have hlogy' : Real.log (yf p) = (M : ℝ) * u p := hlogy
      have hdiv4 : 4 / Real.log (yf p) = 4 / ((M : ℝ) * u p) := by rw [hlogy']
      rw [hdiv4] at hlow
      dsimp [Ip]
      linarith [hlow, hlogratio]
    have hB_sub_Ip : B p ⊆ Ip := by
      intro r hr
      simp only [B, Ip, Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
      exact ⟨hr.1.1.1, hr.1.1.2⟩
    let rem : Finset ℕ := Ip \ B p
    have hsum_split := Finset.sum_sdiff hB_sub_Ip
      (f := fun r : ℕ => (1 : ℝ) / (r : ℝ))
    have hrem_term : ∀ r ∈ rem, (1 : ℝ) / (r : ℝ) ≤ 1 / (2 : ℝ) ^ M := by
      intro r hr
      obtain ⟨hrIp, hrNotB⟩ := Finset.mem_sdiff.mp hr
      have hrPrime : r.Prime := (Finset.mem_filter.mp hrIp).2
      have hrpos : 0 < (r : ℝ) := by exact_mod_cast hrPrime.pos
      have hr_gt : (2 : ℝ) ^ M < (r : ℝ) := by
        by_cases hrQ' : r ∈ Q'
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hrQ'
          have hqge2 : 2 ≤ q := (hP q (hQ hq)).two_le
          have hpowge : 2 ^ M ≤ q ^ M := Nat.pow_le_pow_left hqge2 M
          have hpowgeR : ((2 : ℝ) ^ M) ≤ ((q : ℝ) ^ M) := by exact_mod_cast hpowge
          have hgtq : (q : ℝ) ^ M < (liftQ q : ℝ) := by
            have := hliftQ_gt q hq
            exact_mod_cast this
          linarith
        · have hrIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hrIp).1
          have hr_le_floor : r ≤ ⌊xf p⌋₊ := hrIoc.2
          have hfloor_le : ((⌊xf p⌋₊ : ℕ) : ℝ) ≤ xf p :=
            Nat.floor_le (le_of_lt (Real.exp_pos _))
          have hr_le_x : (r : ℝ) ≤ xf p := by
            have hr_leR : (r : ℝ) ≤ ((⌊xf p⌋₊ : ℕ) : ℝ) := by exact_mod_cast hr_le_floor
            linarith
          have hle_zp : (r : ℝ) ≤ zprime := le_trans hr_le_x (hx_le_zprime p hp)
          have hge_zp : zprime ≤ (r : ℝ) := by
            by_contra hnot
            have hlt : (r : ℝ) < zprime := lt_of_not_ge hnot
            have hrB : r ∈ B p := by
              apply Finset.mem_filter.mpr
              refine ⟨?_, hrQ'⟩
              exact Finset.mem_filter.mpr ⟨hrIp, hlt⟩
            exact hrNotB hrB
          have hreq : (r : ℝ) = zprime := le_antisymm hle_zp hge_zp
          have hzp_gt : (2 : ℝ) ^ M < zprime := by
            rw [hzprime_eq_pow]
            exact pow_lt_pow_left₀ hAexp_gt_two (by norm_num) hMpos.ne'
          linarith
      exact one_div_le_one_div_of_le (pow_pos (by norm_num) M) (le_of_lt hr_gt)
    have hrem_bound_sum : ∑ r ∈ rem, (1 : ℝ) / (r : ℝ) ≤
        (Q.card + 1 : ℝ) / (2 : ℝ) ^ M := by
      have hrem_sum := Finset.sum_le_sum hrem_term
      have hcard_sum : ∑ r ∈ rem, (1 / (2 : ℝ) ^ M) =
          (rem.card : ℝ) * (1 / (2 : ℝ) ^ M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_rem : rem.card ≤ Q.card + 1 := by
        let extra := rem.filter (fun r => r ∉ Q')
        have hrem_subset : rem ⊆ Q' ∪ extra := by
          intro r hr
          by_cases hrQ' : r ∈ Q'
          · exact Finset.mem_union.mpr (Or.inl hrQ')
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hr, hrQ'⟩))
        have hcard_le_union : rem.card ≤ (Q' ∪ extra).card := Finset.card_le_card hrem_subset
        have hcard_union : (Q' ∪ extra).card ≤ Q'.card + extra.card :=
          Finset.card_union_le Q' extra
        have hextra_card : extra.card ≤ 1 := by
          by_cases hne : extra.Nonempty
          · obtain ⟨r0, hr0⟩ := hne
            rw [Finset.card_le_one]
            intro r1 hr1 r2 hr2
            have hcast_eq : ∀ r ∈ extra, (r : ℝ) = zprime := by
              intro r hr
              obtain ⟨hrrem, hrQ'⟩ := Finset.mem_filter.mp hr
              obtain ⟨hrIp, hrNotB⟩ := Finset.mem_sdiff.mp hrrem
              have hr_eq : (r : ℝ) = zprime := by
                have hle_x : (r : ℝ) ≤ xf p := by
                  have hrIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hrIp).1
                  have hfloor_le : ((⌊xf p⌋₊ : ℕ) : ℝ) ≤ xf p :=
                    Nat.floor_le (le_of_lt (Real.exp_pos _))
                  have := hrIoc.2
                  have hrR : (r : ℝ) ≤ ((⌊xf p⌋₊ : ℕ) : ℝ) := by exact_mod_cast this
                  linarith
                have hle_zp : (r : ℝ) ≤ zprime := le_trans hle_x (hx_le_zprime p hp)
                have hge_zp : zprime ≤ (r : ℝ) := by
                  by_contra hnot
                  have hlt : (r : ℝ) < zprime := lt_of_not_ge hnot
                  have hrB : r ∈ B p := by
                    apply Finset.mem_filter.mpr
                    refine ⟨?_, hrQ'⟩
                    exact Finset.mem_filter.mpr ⟨hrIp, hlt⟩
                  exact hrNotB hrB
                exact le_antisymm hle_zp hge_zp
              exact hr_eq
            have h1 := hcast_eq r1 hr1
            have h2 := hcast_eq r2 hr2
            exact_mod_cast (h1.trans h2.symm)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            omega
        calc rem.card ≤ (Q' ∪ extra).card := hcard_le_union
          _ ≤ Q'.card + extra.card := hcard_union
          _ = Q.card + extra.card := by rw [hQ'card]
          _ ≤ Q.card + 1 := by omega
      have hcard_cast : (rem.card : ℝ) ≤ (Q.card : ℝ) + 1 := by exact_mod_cast hcard_rem
      have hnonneg : 0 ≤ 1 / (2 : ℝ) ^ M := by positivity
      calc ∑ r ∈ rem, (1 : ℝ) / (r : ℝ)
          ≤ ∑ r ∈ rem, (1 / (2 : ℝ) ^ M) := Finset.sum_le_sum hrem_term
        _ = (rem.card : ℝ) * (1 / (2 : ℝ) ^ M) := hcard_sum
        _ ≤ ((Q.card : ℝ) + 1) * (1 / (2 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_right hcard_cast hnonneg
        _ = (Q.card + 1 : ℝ) / (2 : ℝ) ^ M := by ring
    have hB_lower : -Real.log (1 - g p) -
        (4 / ((M : ℝ) * u p) + (Q.card + 1 : ℝ) / (2 : ℝ) ^ M) ≤
        ∑ r ∈ B p, (1 : ℝ) / (r : ℝ) := by
      have hs : (∑ r ∈ Ip \ B p, (1 : ℝ) / (r : ℝ)) +
          (∑ r ∈ B p, (1 : ℝ) / (r : ℝ)) = ∑ r ∈ Ip, (1 : ℝ) / (r : ℝ) := hsum_split
      linarith [hIp_lower, hrem_bound_sum, hs]
    have hLpos : 0 < -Real.log (1 - g p) := by
      have hp1 : 0 < 1 - g p := by linarith
      have hp1lt : 1 - g p < 1 := by linarith
      have := Real.log_lt_log hp1 hp1lt
      rw [Real.log_one] at this
      linarith
    have hsum_c : -Real.log (1 - g p) ≤ (1 + η / 2) * ∑ r ∈ B p, (1 : ℝ) / (r : ℝ) := by
      have hmul1 := mul_le_mul_of_nonneg_left hB_lower (by positivity : 0 ≤ 1 + η / 2)
      have hmul2 := mul_le_mul_of_nonneg_left (hMerr p hp) (by positivity : 0 ≤ 1 + η / 2)
      have hid : (1 + η / 2) * ((-Real.log (1 - g p)) * η / (2 + η)) =
          (-Real.log (1 - g p)) * η / 2 := by
        field_simp
      nlinarith [hmul1, hmul2, hid, hη, hLpos]
    exact exists_c_for_block (B p) (g p) η hgp0 hgp1 hη (hB_pos p hp) (hB_big p hp) hsum_c
  let c : ℕ → ℝ := fun p =>
    if hp : p ∈ Sft then Classical.choose (hc_exists p hp) else 0
  have hc_spec : ∀ p ∈ Sft, 0 ≤ c p ∧ c p ≤ 1 + η / 2 ∧
      (∀ r ∈ B p, 0 ≤ c p / (r : ℝ) ∧ c p / (r : ℝ) < 1) ∧
      ∏ r ∈ B p, (1 - c p / (r : ℝ)) = 1 - g p := by
    intro p hp
    dsimp [c]
    rw [dif_pos hp]
    exact Classical.choose_spec (hc_exists p hp)
  have hB_disjoint : ∀ p ∈ Sft, ∀ q ∈ Sft, p ≠ q → Disjoint (B p) (B q) := by
    intro p hp q hq hpq
    rw [Finset.disjoint_left]
    intro r hrp hrq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hv_le : v p ≤ u q := hv_p_le_u_q p hp q hq hlt
      have hle_exp : xf p ≤ yf q := by
        dsimp [xf, yf]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hv_le (by exact_mod_cast hMpos.le)
      have hr_le_floor : r ≤ ⌊xf p⌋₊ := (hB_sub_Ioc p r hrp).2
      have hfloor_le : ((⌊xf p⌋₊ : ℕ) : ℝ) ≤ xf p :=
        Nat.floor_le (le_of_lt (Real.exp_pos _))
      have hr_le : (r : ℝ) ≤ xf p := le_trans (by exact_mod_cast hr_le_floor) hfloor_le
      have hy_lt : yf q < (r : ℝ) := hB_gt_y q r hrq
      linarith
    · have hv_le : v q ≤ u p := hv_p_le_u_q q hq p hp hgt
      have hle_exp : xf q ≤ yf p := by
        dsimp [xf, yf]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hv_le (by exact_mod_cast hMpos.le)
      have hr_le_floor : r ≤ ⌊xf q⌋₊ := (hB_sub_Ioc q r hrq).2
      have hfloor_le : ((⌊xf q⌋₊ : ℕ) : ℝ) ≤ xf q :=
        Nat.floor_le (le_of_lt (Real.exp_pos _))
      have hr_le : (r : ℝ) ≤ xf q := le_trans (by exact_mod_cast hr_le_floor) hfloor_le
      have hy_lt : yf p < (r : ℝ) := hB_gt_y p r hrp
      linarith
  let g'fun : ℕ → ℝ := fun r =>
    if h : ∃ q ∈ Q, liftQ q = r then g (Classical.choose h)
    else ∑ p ∈ Sft, if r ∈ B p then c p / (r : ℝ) else 0
  have hg'fun_Q : ∀ q ∈ Q, g'fun (liftQ q) = g q := by
    intro q hq
    have hEx : ∃ q' ∈ Q, liftQ q' = liftQ q := ⟨q, hq, rfl⟩
    have hmem : Classical.choose hEx ∈ Q := (Classical.choose_spec hEx).1
    have heq : liftQ (Classical.choose hEx) = liftQ q := (Classical.choose_spec hEx).2
    dsimp [g'fun]
    rw [dif_pos hEx]
    rw [hQ'inj _ hmem q hq heq]
  have hg'fun_B : ∀ p ∈ Sft, ∀ r ∈ B p, g'fun r = c p / (r : ℝ) := by
    intro p hp r hr
    have hnotQ : ¬ ∃ q ∈ Q, liftQ q = r := by
      rintro ⟨q, hq, hqr⟩
      exact hB_not_Q' p r hr (by
        rw [← hqr]
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    dsimp [g'fun]
    rw [dif_neg hnotQ]
    rw [Finset.sum_eq_single p]
    · simp [hr]
    · intro p2 hp2 hne
      have hnotmem : r ∉ B p2 := by
        intro hr2
        exact Finset.disjoint_left.mp (hB_disjoint p hp p2 hp2 (Ne.symm hne)) hr hr2
      simp [hnotmem]
    · intro hnot
      exact absurd hp hnot
  let C : ℕ → Finset ℕ := fun p => if p ∈ Q then {liftQ p} else B p
  have hC_Q : ∀ q ∈ Q, C q = {liftQ q} := by
    intro q hq; dsimp [C]; rw [if_pos hq]
  have hC_Sft : ∀ p ∈ Sft, C p = B p := by
    intro p hp; dsimp [C]; rw [if_neg (Finset.mem_sdiff.mp hp).2]
  have hC_disj : ∀ p ∈ Pz, ∀ q ∈ Pz, p ≠ q → Disjoint (C p) (C q) := by
    intro p hp q hq hpq
    rw [Finset.disjoint_left]
    intro r hrp hrq
    by_cases hpQ : p ∈ Q <;> by_cases hqQ : q ∈ Q
    · have hcp := hC_Q p hpQ
      have hcq := hC_Q q hqQ
      have h1 : r = liftQ p := by simpa [hcp] using hrp
      have h2 : r = liftQ q := by simpa [hcq] using hrq
      exact hpq (hQ'inj p hpQ q hqQ (h1.symm.trans h2))
    · have hcp := hC_Q p hpQ
      have hqSft : q ∈ Sft := Finset.mem_sdiff.mpr ⟨hq, hqQ⟩
      have hcq := hC_Sft q hqSft
      have h1 : r = liftQ p := by simpa [hcp] using hrp
      rw [hcq] at hrq
      exact hB_not_Q' q r hrq (by
        rw [h1]
        exact Finset.mem_image.mpr ⟨p, hpQ, rfl⟩)
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      have hcq := hC_Q q hqQ
      rw [hcp] at hrp
      have h2 : r = liftQ q := by simpa [hcq] using hrq
      exact hB_not_Q' p r hrp (by
        rw [h2]
        exact Finset.mem_image.mpr ⟨q, hqQ, rfl⟩)
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hqSft : q ∈ Sft := Finset.mem_sdiff.mpr ⟨hq, hqQ⟩
      rw [hC_Sft p hpSft] at hrp
      rw [hC_Sft q hqSft] at hrq
      exact Finset.disjoint_left.mp (hB_disjoint p hpSft q hqSft hpq) hrp hrq
  have hC_prime : ∀ p ∈ Pz, ∀ r ∈ C p, r.Prime := by
    intro p hp r hr
    by_cases hpQ : p ∈ Q
    · have hcp := hC_Q p hpQ
      rw [hcp, Finset.mem_singleton] at hr
      subst hr
      exact hliftQ_prime p hpQ
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      rw [hcp] at hr
      exact hB_prime p r hr
  have hC_big : ∀ p ∈ Pz, ∀ r ∈ C p, supp.sum id + 1 < r := by
    intro p hp r hr
    by_cases hpQ : p ∈ Q
    · have hcp := hC_Q p hpQ
      rw [hcp, Finset.mem_singleton] at hr
      subst hr
      exact hQ'_N0 (liftQ p) (Finset.mem_image.mpr ⟨p, hpQ, rfl⟩)
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      rw [hcp] at hr
      exact hB_N0 p hpSft r hr
  have hC_prod : ∀ p ∈ Pz, ∏ r ∈ C p, (1 - g'fun r) = 1 - g p := by
    intro p hp
    by_cases hpQ : p ∈ Q
    · have hcp := hC_Q p hpQ
      rw [hcp, Finset.prod_singleton, hg'fun_Q p hpQ]
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      rw [hcp]
      have hstep : (∏ r ∈ B p, (1 - g'fun r)) =
          ∏ r ∈ B p, (1 - c p / (r : ℝ)) := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [hg'fun_B p hpSft r hr]
      rw [hstep]
      exact (hc_spec p hpSft).2.2.2
  have hg'01_C : ∀ p ∈ Pz, ∀ r ∈ C p, 0 ≤ g'fun r ∧ g'fun r < 1 := by
    intro p hp r hr
    by_cases hpQ : p ∈ Q
    · have hcp := hC_Q p hpQ
      rw [hcp, Finset.mem_singleton] at hr
      subst hr
      rw [hg'fun_Q p hpQ]
      exact ⟨le_of_lt (hg p (hPzelem p hp).2).1, (hg p (hPzelem p hp).2).2⟩
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      rw [hcp] at hr
      rw [hg'fun_B p hpSft r hr]
      exact ((hc_spec p hpSft).2.2.1 r hr)
  have hC_lift : ∀ p ∈ Pz, ∀ r ∈ C p, (p : ℝ) ^ M ≤ (r : ℝ) := by
    intro p hp r hr
    by_cases hpQ : p ∈ Q
    · have hcp := hC_Q p hpQ
      rw [hcp, Finset.mem_singleton] at hr
      subst hr
      have hgt := hliftQ_gt p hpQ
      exact_mod_cast le_of_lt hgt
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      rw [hcp] at hr
      have hpprime := hSft_prime p hpSft
      have hppos : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
      have hlog_le := hlogp_le_u p hpSft
      have hexp_le : Real.exp ((M : ℝ) * Real.log p) ≤ yf p := by
        dsimp [yf]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hlog_le (by exact_mod_cast hMpos.le)
      have hexp_eq : Real.exp ((M : ℝ) * Real.log p) = (p : ℝ) ^ M := by
        rw [Real.exp_nat_mul, Real.exp_log hppos]
      have hy_lt : yf p < (r : ℝ) := hB_gt_y p r hr
      rw [hexp_eq] at hexp_le
      linarith
  have hC_zprime : ∀ p ∈ Pz, ∀ r ∈ C p, (r : ℝ) < zprime := by
    intro p hp r hr
    by_cases hpQ : p ∈ Q
    · have hcp := hC_Q p hpQ
      rw [hcp, Finset.mem_singleton] at hr
      subst hr
      exact hQ'_lt_zprime (liftQ p) (Finset.mem_image.mpr ⟨p, hpQ, rfl⟩)
    · have hpSft : p ∈ Sft := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      have hcp := hC_Sft p hpSft
      rw [hcp] at hr
      exact hB_zprime p r hr
  have hPfin_prime : ∀ r ∈ Pz.biUnion C, r.Prime := by
    intro r hr
    obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
    exact hC_prime p hp r hrp
  have hQ'esubPfin : (↑Q' : Set ℕ) ⊆ (↑(Pz.biUnion C) : Set ℕ) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_biUnion.mpr ⟨q, hQsubPz q hq, by
      rw [hC_Q q hq]; simp⟩
  have hQprod_pos_nat : 0 < (∏ q ∈ Q, q) := by
    apply Finset.prod_pos
    intro q hq
    exact (hP q (hQ hq)).pos
  have hQprod_pos : 0 < ((∏ q ∈ Q, q : ℕ) : ℝ) := by exact_mod_cast hQprod_pos_nat
  have hQ'prod_pos_nat : 0 < (∏ p ∈ Q', p) := by
    apply Finset.prod_pos
    intro q hq
    exact hQ'_prime q hq |>.pos
  have hQ'prod_pos : 0 < ((∏ p ∈ Q', p : ℕ) : ℝ) := by exact_mod_cast hQ'prod_pos_nat
  have hsmall : ∀ T' ∈ (Pz.biUnion C).powerset,
      ((∏ r ∈ T', r : ℕ) : ℝ) < ((∏ r ∈ Q', r : ℕ) : ℝ) * (D * (1 - δ)) ^ M →
      ((∏ p ∈ Pz.filter (fun p => (T' ∩ C p).Nonempty), p : ℕ) : ℝ) <
        ((∏ q ∈ Q, q : ℕ) : ℝ) * D := by
    intro T' hT' helig
    let Afil : Finset ℕ := Pz.filter (fun p => (T' ∩ C p).Nonempty)
    have hAsub : Afil ⊆ Pz := Finset.filter_subset _ _
    have hApr : ∀ p ∈ Afil, p.Prime := fun p hp =>
      (hPzelem p (hAsub hp)).1
    have hTsub : T' ⊆ Pz.biUnion C := Finset.mem_powerset.mp hT'
    have hTpos_nat : 0 < ∏ r ∈ T', r := by
      apply Finset.prod_pos
      intro r hr
      exact (hPfin_prime r (hTsub hr)).pos
    have hTpos : (0 : ℝ) < ((∏ r ∈ T', r : ℕ) : ℝ) := by exact_mod_cast hTpos_nat
    have h1δpos : 0 < 1 - δ := by linarith
    by_cases hDpos : 0 < D
    · have hT_eq : T' = Afil.biUnion (fun p => T' ∩ C p) := by
        ext r
        constructor
        · intro hrT
          obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp (hTsub hrT)
          have hpA : p ∈ Afil :=
            Finset.mem_filter.mpr ⟨hp, ⟨r, Finset.mem_inter.mpr ⟨hrT, hrp⟩⟩⟩
          exact Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_inter.mpr ⟨hrT, hrp⟩⟩
        · intro hr
          obtain ⟨p, hp, hsec⟩ := Finset.mem_biUnion.mp hr
          exact (Finset.mem_inter.mp hsec).1
      have hpd : Set.PairwiseDisjoint (↑Afil : Set ℕ) (fun p => T' ∩ C p) := by
        intro p hp q hq hpq
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (hC_disj p (hAsub hp) q (hAsub hq) hpq)
      have hprod_factor_nat : (∏ r ∈ T', r) =
          ∏ p ∈ Afil, ∏ r ∈ T' ∩ C p, r := by
        conv_lhs => rw [hT_eq]
        rw [Finset.prod_biUnion hpd]
      have hprod_factor : ((∏ r ∈ T', r : ℕ) : ℝ) =
          ∏ p ∈ Afil, ∏ r ∈ T' ∩ C p, (r : ℝ) := by
        rw [hprod_factor_nat, Finset.prod_natCast]
        apply Finset.prod_congr rfl
        intro p hp
        rw [Finset.prod_natCast]
      have hsec_ge : ∀ p ∈ Afil, (p : ℝ) ^ M ≤ ∏ r ∈ T' ∩ C p, (r : ℝ) := by
        intro p hp
        have hne : (T' ∩ C p).Nonempty := (Finset.mem_filter.mp hp).2
        obtain ⟨r0, hr0⟩ := hne
        have hr0T : r0 ∈ T' := (Finset.mem_inter.mp hr0).1
        have hr0C : r0 ∈ C p := (Finset.mem_inter.mp hr0).2
        have hlift := hC_lift p (hAsub hp) r0 hr0C
        have hpr1 : ∀ r ∈ T' ∩ C p, (1 : ℝ) ≤ r := by
          intro r hr
          have hrP : r.Prime := hPfin_prime r (hTsub (Finset.mem_inter.mp hr).1)
          exact_mod_cast hrP.one_lt.le
        have hsingle : (r0 : ℝ) ≤ ∏ r ∈ T' ∩ C p, (r : ℝ) := by
          have hsub : ({r0} : Finset ℕ) ⊆ T' ∩ C p := by
            rw [Finset.singleton_subset_iff]; exact hr0
          calc (r0 : ℝ) = ∏ r ∈ ({r0} : Finset ℕ), (r : ℝ) := by simp
            _ ≤ ∏ r ∈ T' ∩ C p, (r : ℝ) :=
              Finset.prod_le_prod_of_subset_of_one_le₀ hsub
                (fun r hr => by
                  rw [Finset.mem_singleton.mp hr]
                  exact le_of_lt (by
                    exact_mod_cast (hPfin_prime r0 (hTsub hr0T)).pos))
                (fun r hr _ => hpr1 r hr)
        linarith
      have hprod_ge : (∏ p ∈ Afil, (p : ℝ) ^ M) ≤
          ∏ p ∈ Afil, ∏ r ∈ T' ∩ C p, (r : ℝ) := by
        apply Finset.prod_le_prod₀ _ hsec_ge
        intro p hp
        exact pow_nonneg (by exact_mod_cast (hApr p hp).pos.le) M
      have hAcast : ((∏ p ∈ Afil, p : ℕ) : ℝ) = ∏ p ∈ Afil, (p : ℝ) :=
        Finset.prod_natCast Afil (fun p : ℕ => p)
      have hpow_le : ((∏ p ∈ Afil, p : ℕ) : ℝ) ^ M ≤ ((∏ r ∈ T', r : ℕ) : ℝ) := by
        rw [hAcast, ← Finset.prod_pow, hprod_factor]
        exact hprod_ge
      have hpowmul : (D * (1 - δ)) ^ M = D ^ M * (1 - δ) ^ M := by rw [mul_pow]
      have hthr_le : ((∏ p ∈ Q', p : ℕ) : ℝ) * (D * (1 - δ)) ^ M ≤
          (((∏ q ∈ Q, q : ℕ) : ℝ) * D) ^ M := by
        have hpowbase : (((∏ q ∈ Q, q : ℕ) : ℝ) * D) ^ M =
            ((∏ q ∈ Q, q : ℕ) : ℝ) ^ M * D ^ M := by rw [mul_pow]
        calc ((∏ p ∈ Q', p : ℕ) : ℝ) * (D * (1 - δ)) ^ M
            ≤ ((2 : ℝ) ^ Q.card * ((∏ q ∈ Q, q : ℕ) : ℝ) ^ M) *
                (D * (1 - δ)) ^ M := by
              apply mul_le_mul_of_nonneg_right hQ'prod_le
              positivity
          _ = ((2 : ℝ) ^ Q.card * (1 - δ) ^ M) *
                (((∏ q ∈ Q, q : ℕ) : ℝ) ^ M * D ^ M) := by
              rw [hpowmul]; ring
          _ ≤ 1 * (((∏ q ∈ Q, q : ℕ) : ℝ) ^ M * D ^ M) := by
              apply mul_le_mul_of_nonneg_right hMdelta
              positivity
          _ = (((∏ q ∈ Q, q : ℕ) : ℝ) * D) ^ M := by
              rw [hpowbase, one_mul]
      have hT_lt_pow : ((∏ r ∈ T', r : ℕ) : ℝ) <
          (((∏ q ∈ Q, q : ℕ) : ℝ) * D) ^ M := lt_of_lt_of_le helig hthr_le
      have hA_lt_pow : ((∏ p ∈ Afil, p : ℕ) : ℝ) ^ M <
          (((∏ q ∈ Q, q : ℕ) : ℝ) * D) ^ M :=
        lt_of_le_of_lt hpow_le hT_lt_pow
      have hbase_nonneg : 0 ≤ ((∏ q ∈ Q, q : ℕ) : ℝ) * D :=
        (mul_pos hQprod_pos hDpos).le
      have hMne : M ≠ 0 := Nat.pos_iff_ne_zero.mp hMpos
      have hroot := (pow_lt_pow_iff_left₀
        (by exact_mod_cast (Nat.zero_le (∏ p ∈ Afil, p)) : (0 : ℝ) ≤ ((∏ p ∈ Afil, p : ℕ) : ℝ))
        hbase_nonneg hMne).mp hA_lt_pow
      simpa [Afil] using hroot
    · have hDnonpos : D ≤ 0 := le_of_not_gt hDpos
      by_cases hDzero : D = 0
      · subst D
        rw [zero_mul, zero_pow (Nat.pos_iff_ne_zero.mp hMpos), mul_zero] at helig
        linarith
      · have hDneg : D < 0 := lt_of_le_of_ne hDnonpos hDzero
        have hbase_neg : D * (1 - δ) < 0 := mul_neg_of_neg_of_pos hDneg h1δpos
        have hnegpow : (D * (1 - δ)) ^ M < 0 := by
          have hposM : 0 < (-(D * (1 - δ))) ^ M := pow_pos (by linarith) M
          have hodd := hoddM.neg_pow (D * (1 - δ))
          rw [hodd] at hposM
          linarith
        have hrhs_neg : ((∏ r ∈ Q', r : ℕ) : ℝ) * (D * (1 - δ)) ^ M < 0 :=
          mul_neg_of_pos_of_neg hQ'prod_pos hnegpow
        linarith
  have hcomb := lift_blocks_combinatorial (supp := supp) (a := a) (P := P) (Q := Q)
    (g := g) (D := D) (Pz := Pz) ha hs hPzelem hQsubPz hg M hMpos δ
    Q' liftQ C g'fun hQ'eq hQ'inj hC_disj hC_prime hC_big hC_Q hC_prod hg'01_C hC_lift
    hQ'prod_le hMdelta hsmall
  dsimp only at hcomb
  obtain ⟨supp', a', ha'_nonneg, ha'_zero, hS', hX', hR'⟩ := hcomb
  have hPz'_eq : (range ⌈Real.exp ((M : ℝ) * ((1 + εF) * Real.log z))⌉₊).filter
      (fun p => p ∈ (↑(Pz.biUnion C) : Set ℕ) ∧
        (p : ℝ) < Real.exp ((M : ℝ) * ((1 + εF) * Real.log z))) = Pz.biUnion C := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hrP, _⟩; exact hrP
    · intro hrP
      obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hrP
      have hrz : (r : ℝ) < Real.exp ((M : ℝ) * ((1 + εF) * Real.log z)) := hC_zprime p hp r hrp
      exact ⟨Nat.lt_ceil.mpr hrz, hrP, hrz⟩
  let y0 : ℝ := max Y (Real.exp ((M : ℝ) * umin))
  refine ⟨M, supp', a', (↑(Pz.biUnion C) : Set ℕ), Q', (fun _ p => g'fun p), y0,
    hMpos, ha'_nonneg, ha'_zero, ?_, hQ'esubPfin, ?_, le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hPfin_prime p hp
  · intro n p hp
    obtain ⟨p0, hp0, hrp0⟩ := Finset.mem_biUnion.mp (show p ∈ Pz.biUnion C from hp)
    exact hg'01_C p0 hp0 p hrp0
  · have hlogy0 : (M : ℝ) * umin ≤ Real.log y0 := by
      have hpos : 0 < Real.exp ((M : ℝ) * umin) := Real.exp_pos _
      have hle : Real.exp ((M : ℝ) * umin) ≤ y0 := le_max_right _ _
      have h := Real.log_le_log hpos hle
      rwa [Real.log_exp] at h
    have hzlog : Real.log (Real.exp ((M : ℝ) * ((1 + εF) * Real.log z))) = (M : ℝ) * Clog := by
      rw [Real.log_exp]
    rw [hzlog]
    have hcoef : Clog ≤ (Wtot + 1) * umin := by
      rw [show umin = Clog / Wtot from rfl]
      have h1 : Clog * Wtot ≤ (Wtot + 1) * Clog := by
        nlinarith [hClog_pos, hWtot_pos]
      have h2 := div_le_div_of_nonneg_right h1 hWtot_pos.le
      have h3 : Clog * Wtot / Wtot = Clog := by field_simp [hWtot_pos.ne']
      have h4 : (Wtot + 1) * Clog / Wtot = (Wtot + 1) * (Clog / Wtot) := by
        field_simp [hWtot_pos.ne']
      rwa [h3, h4] at h2
    have hstep : (M : ℝ) * Clog ≤ (Wtot + 1) * ((M : ℝ) * umin) := by
      have h := mul_le_mul_of_nonneg_left hcoef (by exact_mod_cast hMpos.le : (0 : ℝ) ≤ (M : ℝ))
      nlinarith [h]
    have hstep2 := mul_le_mul_of_nonneg_left hlogy0
      (by linarith [hWtot_pos] : (0 : ℝ) ≤ Wtot + 1)
    linarith
  · intro p hpPfin hpnotQ
    obtain ⟨p0, hp0, hrp0⟩ := Finset.mem_biUnion.mp (show p ∈ Pz.biUnion C from hpPfin)
    have hp0notQ : p0 ∉ Q := by
      intro hq
      have hcp := hC_Q p0 hq
      rw [hcp] at hrp0
      have hpeq : p = liftQ p0 := Finset.mem_singleton.mp hrp0
      apply hpnotQ
      rw [hpeq]
      exact Finset.mem_image.mpr ⟨p0, hq, rfl⟩
    have hp0Sft : p0 ∈ Sft := Finset.mem_sdiff.mpr ⟨hp0, hp0notQ⟩
    have hcp := hC_Sft p0 hp0Sft
    rw [hcp] at hrp0
    have hgt_y : yf p0 < (p : ℝ) := hB_gt_y p0 p hrp0
    have human := hu_ge_umin p0 hp0Sft
    have hexp_le : Real.exp ((M : ℝ) * umin) ≤ yf p0 := by
      dsimp [yf]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left human (by exact_mod_cast hMpos.le)
    have hltp : Real.exp ((M : ℝ) * umin) < (p : ℝ) := lt_of_le_of_lt hexp_le hgt_y
    have hYp : Y < (p : ℝ) := lt_of_le_of_lt hMY hltp
    dsimp [y0]
    exact max_le hYp.le hltp.le
  · intro n p hpPfin hpnotQ
    obtain ⟨p0, hp0, hrp0⟩ := Finset.mem_biUnion.mp (show p ∈ Pz.biUnion C from hpPfin)
    have hp0notQ : p0 ∉ Q := by
      intro hq
      have hcp := hC_Q p0 hq
      rw [hcp] at hrp0
      have hpeq : p = liftQ p0 := Finset.mem_singleton.mp hrp0
      apply hpnotQ
      rw [hpeq]
      exact Finset.mem_image.mpr ⟨p0, hq, rfl⟩
    have hp0Sft : p0 ∈ Sft := Finset.mem_sdiff.mpr ⟨hp0, hp0notQ⟩
    have hcp := hC_Sft p0 hp0Sft
    rw [hcp] at hrp0
    have hgval := hg'fun_B p0 hp0Sft p hrp0
    have hppos : 0 < (p : ℝ) := by exact_mod_cast (hB_prime p0 p hrp0).pos
    have hc_le : c p0 ≤ 1 + η / 2 := (hc_spec p0 hp0Sft).2.1
    show g'fun p ≤ (1 + η) / (p : ℝ)
    rw [hgval]
    calc c p0 / (p : ℝ) ≤ (1 + η / 2) / (p : ℝ) :=
          div_le_div_of_nonneg_right hc_le hppos.le
      _ ≤ (1 + η) / (p : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hppos.le
  · rw [Finset.filter_congr_decidable]
    rw [Finset.filter_congr_decidable]
    refine Eq.trans ?_ hS'
    apply Finset.sum_congr
    · ext n
      constructor
      · intro hn1
        obtain ⟨hn, h⟩ := Finset.mem_filter.mp hn1
        refine Finset.mem_filter.mpr ⟨hn, ?_⟩
        intro p hp
        exact h p (by
          obtain ⟨p0, hp0, hpp0⟩ := Finset.mem_biUnion.mp hp
          have hrz := hC_zprime p0 hp0 p hpp0
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_ceil.mpr hrz, hp, hrz⟩)
      · intro hn2
        obtain ⟨hn, h⟩ := Finset.mem_filter.mp hn2
        refine Finset.mem_filter.mpr ⟨hn, ?_⟩
        intro p hpF
        simp only [Finset.mem_filter, Finset.mem_range] at hpF
        exact h p hpF.2.1
    · intro n hn; rfl
  · rw [Finset.filter_congr_decidable]
    refine Eq.trans ?_ hX'
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.prod_congr
    · ext y
      constructor
      · intro hyF
        exact (Finset.mem_filter.mp hyF).2.1
      · intro hyP
        obtain ⟨p, hp, hyp⟩ := Finset.mem_biUnion.mp hyP
        have hrz := hC_zprime p hp y hyp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hrz), hyP, hrz⟩
    · intro y hy; rfl
  · rw [Finset.filter_congr_decidable]
    rw [Finset.filter_congr_decidable]
    dsimp only [Rκ, r]
    refine le_trans ?_ hR'
    apply le_of_eq
    apply Finset.sum_congr
    · ext T
      constructor
      · intro hT
        obtain ⟨hTpow, hthr⟩ := Finset.mem_filter.mp hT
        have hsub := Finset.mem_powerset.mp hTpow
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hthr⟩
        intro p hpT
        have hpF := hsub hpT
        simp only [Finset.mem_filter, Finset.mem_range] at hpF
        exact hpF.2.1
      · intro hT
        obtain ⟨hTpow, hthr⟩ := Finset.mem_filter.mp hT
        have hsub := Finset.mem_powerset.mp hTpow
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hthr⟩
        intro p hpT
        have hp := hsub hpT
        obtain ⟨p0, hp0, hpp0⟩ := Finset.mem_biUnion.mp hp
        have hrz := hC_zprime p0 hp0 p hpp0
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_ceil.mpr hrz, hp, hrz⟩
    · intro T hT; rfl

/-- Mertens' second theorem on a range, in the index form of this file: for `2 ≤ u < w`,
`∑_{u ≤ p < w} 1/p ≤ log (log w / log u) + 5/log u`. From the in-tree explicit Mertens estimate
`AlmostPrimes.Decomp1528b.mertens2_block` (error `4/log u`, proved without cited inputs) plus the
bookkeeping between the two index conventions `u ≤ p < w` and `⌊u⌋ < p ≤ ⌊w⌋`, which differ in at
most the two endpoints. -/
private theorem mertens_range_sum_1611 {u w : ℝ} (hu : 2 ≤ u) (huw : u < w) :
    ∑ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w), (1 : ℝ) / p
      ≤ log (log w / log u) + 5 / log u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have huw' : u ≤ w := huw.le
  have hlu : 0 < log u := log_pos (by linarith)
  have hlw : 0 < log w := log_pos (by linarith)
  set T := (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) with hT
  set S := (Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime with hS
  have hmemT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w := by
    intro p
    simp only [hT, mem_filter, mem_range, Nat.lt_ceil]
    tauto
  have hmemS : ∀ p : ℕ, p ∈ S ↔ ⌊u⌋₊ < p ∧ p ≤ ⌊w⌋₊ ∧ p.Prime := by
    intro p
    simp only [hS, mem_filter, mem_Ioc]
    tauto
  have hd : ∀ p ∈ T \ S, (p : ℝ) = u := by
    intro p hp
    obtain ⟨hpT, hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hup, hpw⟩ := (hmemT p).mp hpT
    by_contra hne
    apply hpS
    rw [hmemS p]
    refine ⟨?_, ?_, hpr⟩
    · exact (Nat.floor_lt hu0.le).mpr (lt_of_le_of_ne hup (Ne.symm hne))
    · exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ w)).mpr hpw.le
  have hpart : ∑ p ∈ T \ S, (1 : ℝ) / p ≤ 1 / u := by
    have h1 : ∑ p ∈ T \ S, (1 : ℝ) / p ≤ ∑ p ∈ T \ S, (1 / u) := by
      apply sum_le_sum
      intro p hp
      rw [hd p hp]
    have h2 : ∑ _p ∈ T \ S, (1 / u) = #(T \ S) * (1 / u) := by simp
    have h3 : #(T \ S) ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      have h4 := hd p hp
      have h5 := hd q hq
      exact_mod_cast h4.trans h5.symm
    have h4 : ((#(T \ S) : ℕ) : ℝ) * (1 / u) ≤ 1 * (1 / u) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast h3
    calc ∑ p ∈ T \ S, (1 : ℝ) / p ≤ ∑ _p ∈ T \ S, (1 / u) := h1
      _ = #(T \ S) * (1 / u) := h2
      _ ≤ 1 * (1 / u) := h4
      _ = 1 / u := one_mul _
  have hssplit : ∑ p ∈ T \ S, (1 : ℝ) / p + ∑ p ∈ T ∩ S, (1 : ℝ) / p = ∑ p ∈ T, (1 : ℝ) / p := by
    have h2 := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p)
      (s₁ := T ∩ S) (s₂ := T) inter_subset_left
    have h3 : T \ (T ∩ S) = T \ S := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hp, hq⟩
        exact ⟨hp, fun hS => hq ⟨hp, hS⟩⟩
      · rintro ⟨hp, hS⟩
        exact ⟨hp, fun h => hS h.2⟩
    rwa [h3] at h2
  have hTS : ∑ p ∈ T ∩ S, (1 : ℝ) / p ≤ ∑ p ∈ S, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hu huw'
  have hMle : ∑ p ∈ S, (1 : ℝ) / p ≤ (log (log w) - log (log u)) + 4 / log u := by
    have := (abs_le.mp hM).2
    linarith
  have hinv : 1 / u ≤ 1 / log u :=
    one_div_le_one_div_of_le hlu (by linarith [Real.log_le_self hu0.le])
  have hlogid : log (log w / log u) = log (log w) - log (log u) :=
    Real.log_div hlw.ne' hlu.ne'
  rw [hlogid]
  calc ∑ p ∈ T, (1 : ℝ) / p
      = ∑ p ∈ T \ S, (1 : ℝ) / p + ∑ p ∈ T ∩ S, (1 : ℝ) / p := hssplit.symm
    _ ≤ 1 / u + ∑ p ∈ S, (1 : ℝ) / p := add_le_add hpart hTS
    _ ≤ 1 / log u + (log (log w) - log (log u) + 4 / log u) := add_le_add hinv hMle
    _ = log (log w) - log (log u) + 5 / log u := by ring

/-- PROVED: (1 - x)⁻¹ ≤ exp (x (1 + 2x)) for 0 ≤ x ≤ 1/2. -/
private theorem inv_one_sub_le_exp_1611 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ exp (x * (1 + 2 * x)) := by
  have hpos : 0 < 1 - x := by linarith
  have he : 1 + x * (1 + 2 * x) ≤ exp (x * (1 + 2 * x)) := by
    have := add_one_le_exp (x * (1 + 2 * x)); linarith
  have hk : 1 ≤ (1 + x * (1 + 2 * x)) * (1 - x) := by nlinarith [mul_nonneg h0 h0]
  rw [inv_le_iff_one_le_mul₀' hpos]
  calc (1 : ℝ) ≤ (1 + x * (1 + 2 * x)) * (1 - x) := hk
    _ ≤ exp (x * (1 + 2 * x)) * (1 - x) := by gcongr
    _ = (1 - x) * exp (x * (1 + 2 * x)) := by ring

set_option maxHeartbeats 2000000 in
/-- **Assembly**, CONDITIONAL ON `mertens_range_sum_1611`: the statement of `mertens_range_product`
verbatim. -/
private theorem mertens_range_product_1611 {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ Y : ℝ, 2 ≤ Y ∧ ∀ u w : ℝ, Y ≤ u → u < w → log w ≤ K * log u →
      ∏ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 - (1 + η) / (p : ℝ))⁻¹ ≤ (1 + ε) * (log w / log u) := by
  set C : ℝ := 5 with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; norm_num
  have hC : ∀ u w : ℝ, 2 ≤ u → u < w →
      ∑ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 : ℝ) / p ≤ log (log w / log u) + C / log u := by
    intro u w hu huw
    rw [hCdef]
    exact mertens_range_sum_1611 hu huw
  set K₁ := max K 2 with hK₁
  have hK₁2 : (2 : ℝ) ≤ K₁ := le_max_right K 2
  set L := log K₁ with hL
  have hL0 : 0 < L := log_pos (by linarith)
  set t := log (1 + ε) with ht
  have ht0 : 0 < t := log_pos (by linarith)
  set η := min (1 / 2) (t / (4 * L)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hηh : η ≤ 1 / 2 := min_le_left _ _
  have hηL : η * L ≤ t / 4 := by
    have : η ≤ t / (4 * L) := min_le_right _ _
    calc η * L ≤ t / (4 * L) * L := by gcongr
      _ = t / 4 := by field_simp
  set Y := max (max 4 (24 * L / t + 1)) (exp (6 * C / t + 1)) with hY
  have hY4 : (4 : ℝ) ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hYL : 24 * L / t ≤ Y := by
    have : 24 * L / t + 1 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hYe : exp (6 * C / t + 1) ≤ Y := le_max_right _ _
  have hlogY : 6 * C / t + 1 ≤ log Y := by
    rw [← log_exp (6 * C / t + 1)]; exact log_le_log (exp_pos _) hYe
  refine ⟨η, hη0, by linarith, Y, by linarith, ?_⟩
  intro u w hYu huw hK
  have hu4 : (4 : ℝ) ≤ u := le_trans hY4 hYu
  have hlogu : 0 < log u := log_pos (by linarith)
  have hlogw : log u < log w := log_lt_log (by linarith) huw
  set R := log w / log u with hR
  have hR1 : 1 < R := (one_lt_div hlogu).2 hlogw
  have hRK : R ≤ K := by rw [hR, div_le_iff₀ hlogu]; exact hK
  have hlogR : log R ≤ L := log_le_log (by linarith) (le_trans hRK (le_max_left K 2))
  set c := 2 * (1 + η) / Y with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  set β := (1 + c) * (1 + η) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ3 : β ≤ 3 := by nlinarith
  set F := (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) with hF
  -- factorwise bound
  have hfac : ∀ p ∈ F, (1 - (1 + η) / (p : ℝ))⁻¹ ≤ exp ((1 + η) / (p : ℝ) * (1 + c)) := by
    intro p hp
    simp only [hF, mem_filter] at hp
    have hpu : u ≤ (p : ℝ) := hp.2.2.1
    have hpY : Y ≤ (p : ℝ) := le_trans hYu hpu
    have hp0 : (0 : ℝ) < p := by linarith
    have hx0 : 0 ≤ (1 + η) / (p : ℝ) := by positivity
    have hxY : (1 + η) / (p : ℝ) ≤ (1 + η) / Y := div_le_div_of_nonneg_left (by linarith)
      (by linarith) hpY
    have hxh : (1 + η) / Y ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    refine le_trans (inv_one_sub_le_exp_1611 _ hx0 (by linarith)) (exp_le_exp.2 ?_)
    apply mul_le_mul_of_nonneg_left _ hx0
    have : 2 * ((1 + η) / (p : ℝ)) ≤ c := by
      rw [hc, mul_div_assoc]; linarith
    linarith
  have hprod : ∏ p ∈ F, (1 - (1 + η) / (p : ℝ))⁻¹ ≤ exp (β * ∑ p ∈ F, (1 : ℝ) / p) := by
    calc ∏ p ∈ F, (1 - (1 + η) / (p : ℝ))⁻¹
        ≤ ∏ p ∈ F, exp ((1 + η) / (p : ℝ) * (1 + c)) := by
          apply prod_le_prod₀ _ hfac
          intro p hp
          simp only [hF, mem_filter] at hp
          have hpY : Y ≤ (p : ℝ) := le_trans hYu hp.2.2.1
          have : (1 + η) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact inv_nonneg.2 (by linarith)
      _ = exp (β * ∑ p ∈ F, (1 : ℝ) / p) := by
          rw [← exp_sum, mul_sum]
          congr 1
          apply sum_congr rfl
          intro p _
          rw [hβ]; ring
  have hsum := hC u w (by linarith) huw
  have hexp : β * ∑ p ∈ F, (1 : ℝ) / p ≤ log R + (t / 4 + t / 4 + t / 2) := by
    have h1 : β * ∑ p ∈ F, (1 : ℝ) / p ≤ β * (log R + C / log u) :=
      mul_le_mul_of_nonneg_left hsum hβ0
    have hlogR0 : 0 ≤ log R := log_nonneg hR1.le
    -- (β - 1) log R ≤ η L + 2 c L
    have hb1 : β - 1 ≤ η + 2 * c := by rw [hβ]; nlinarith
    have hcL : 2 * c * L ≤ t / 4 := by
      have : c ≤ 3 / Y := by
        rw [hc]; apply div_le_div_of_nonneg_right _ (by linarith); linarith
      have hY0 : 0 < Y := by linarith
      have h24 : 24 * L ≤ Y * t := by
        have := hYL; rw [div_le_iff₀ ht0] at this; linarith
      calc 2 * c * L ≤ 2 * (3 / Y) * L := by gcongr
        _ = 6 * L / Y := by ring
        _ ≤ t / 4 := by rw [div_le_iff₀ hY0]; linarith
    have hpart1 : (β - 1) * log R ≤ t / 4 + t / 4 := by
      have hb0 : 0 ≤ β - 1 := by rw [hβ]; nlinarith
      calc (β - 1) * log R ≤ (η + 2 * c) * L := by
            apply mul_le_mul hb1 hlogR hlogR0 (by positivity)
        _ = η * L + 2 * c * L := by ring
        _ ≤ t / 4 + t / 4 := by linarith
    have hpart2 : β * (C / log u) ≤ t / 2 := by
      have hlogYu : log Y ≤ log u := log_le_log (by linarith) hYu
      have hlu : 6 * C / t + 1 ≤ log u := le_trans hlogY hlogYu
      have hCt : 6 * C ≤ t * (log u - 1) := by
        have h6 : 6 * C / t ≤ log u - 1 := by linarith
        rw [div_le_iff₀ ht0] at h6; linarith
      have : C / log u ≤ t / 6 := by
        rw [div_le_iff₀ hlogu]; nlinarith
      have hCu : 0 ≤ C / log u := div_nonneg hC0 hlogu.le
      calc β * (C / log u) ≤ 3 * (C / log u) := mul_le_mul_of_nonneg_right hβ3 hCu
        _ ≤ 3 * (t / 6) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = t / 2 := by ring
    have hexpand : β * (log R + C / log u) = log R + (β - 1) * log R + β * (C / log u) := by ring
    calc β * ∑ p ∈ F, (1 : ℝ) / p ≤ β * (log R + C / log u) := h1
      _ = log R + (β - 1) * log R + β * (C / log u) := hexpand
      _ ≤ log R + (t / 4 + t / 4) + t / 2 := add_le_add (add_le_add le_rfl hpart1) hpart2
      _ = log R + (t / 4 + t / 4 + t / 2) := by ring
  have hfin : exp (β * ∑ p ∈ F, (1 : ℝ) / p) ≤ (1 + ε) * R := by
    have hR0 : 0 < R := by linarith
    have e1 : exp t = 1 + ε := exp_log (by linarith)
    have e2 : exp (log R) = R := exp_log hR0
    have hle : β * ∑ p ∈ F, (1 : ℝ) / p ≤ log R + t := by
      have : t / 4 + t / 4 + t / 2 = t := by ring
      rw [this] at hexp; exact hexp
    calc exp (β * ∑ p ∈ F, (1 : ℝ) / p) ≤ exp (log R + t) := exp_le_exp.2 hle
      _ = R * (1 + ε) := by rw [exp_add, e1, e2]
      _ = (1 + ε) * R := mul_comm _ _
  exact le_trans hprod hfin


set_option maxHeartbeats 2000000 in
/-- LEAF: step 7 of the hand proof of `fixedKappa_of_allLevels`: the new system is all primes of a
range at density near 1/p', so it satisfies `AllLevelsPremise` with ε. Levels u below y₀ reduce to
y₀, levels with w ≤ y₀ give the empty product. For y₀ ≤ u < w ≤ z' the ratio log w / log u is at most
K, so ∏ (1 - (1 + η)/p)⁻¹ ≤ (log w / log u)^{1+η} (1 + O(1/log² u)) ≤ (1 + ε) log w / log u once
K^η and the Mertens error are small. HARD: explicit Mertens, Rosser and Schoenfeld type, not in
Mathlib. Strictly easier than the parent: no construction and no sieve. Non-vacuity: P' = Q' = ∅
meets every hypothesis, and so does P' the primes of [y₀, z') with g' = 1/p. -/
private theorem premise_of_range_1611 {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ Y : ℝ, ∀ (P' : Set ℕ) (Q' : Finset ℕ) (g' : ℕ → ℕ → ℝ) (z' y₀ : ℝ),
      (∀ p ∈ P', p.Prime) → (∀ n, ∀ p ∈ P', 0 ≤ g' n p ∧ g' n p < 1) →
      Y ≤ y₀ → log z' ≤ K * log y₀ →
      (∀ p ∈ P', p ∉ Q' → y₀ ≤ (p : ℝ)) →
      (∀ n, ∀ p ∈ P', p ∉ Q' → g' n p ≤ (1 + η) / (p : ℝ)) →
      AllLevelsPremise P' Q' g' ε z' := by
  obtain ⟨η, hη0, hη1, Y, hY2, hM⟩ := mertens_range_product_1611 hε K
  refine ⟨η, hη0, Y, ?_⟩
  intro P' Q' g' z' y₀ hP hg hY hK hlarge hgη n u w hu huw hwz
  have hy₀2 : (2 : ℝ) ≤ y₀ := le_trans hY2 hY
  have hlogu : 0 < log u := log_pos hu
  have hlogw : log u < log w := log_lt_log (by linarith) huw
  have hratio : 1 < log w / log u := (one_lt_div hlogu).2 hlogw
  set u₁ := max u y₀ with hu₁
  have hFsub : ∀ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
      p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w ∧ p ∈ P' ∧ p ∉ Q' := by
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨_, hpP, hpQ, hup, hpw⟩ := hp
    exact ⟨hP p hpP, max_le hup (hlarge p hpP hpQ), hpw, hpP, hpQ⟩
  -- each factor
  have hfac : ∀ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
      0 ≤ (1 - g' n p)⁻¹ ∧ (1 - g' n p)⁻¹ ≤ (1 - (1 + η) / (p : ℝ))⁻¹ := by
    intro p hp
    obtain ⟨_, hpu, _, hpP, hpQ⟩ := hFsub p hp
    have hp2 : (2 : ℝ) ≤ p := le_trans hy₀2 (le_trans (le_max_right u y₀) hpu)
    have hlt : (1 + η) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hg1 := hg n p hpP
    have hgle := hgη n p hpP hpQ
    refine ⟨inv_nonneg.2 (by linarith [hg1.2]), ?_⟩
    exact inv_anti₀ (by linarith) (by linarith)
  by_cases hcase : w ≤ u₁
  · have hempty : (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w)
        = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨_, hpu, hpw, _⟩ := hFsub p hp
      linarith
    rw [hempty, prod_empty]
    nlinarith
  · replace hcase := not_le.1 hcase
    have hYu₁ : Y ≤ u₁ := le_trans hY (le_max_right u y₀)
    have hlogy₀ : 0 < log y₀ := log_pos (by linarith)
    have hlogwz : log w ≤ log z' := log_le_log (by linarith) hwz
    have hKpos : 0 < K := by
      by_contra hn
      replace hn := not_lt.1 hn
      have : K * log y₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hlogy₀.le
      linarith
    have hlogu₁ : log y₀ ≤ log u₁ := log_le_log (by linarith) (le_max_right u y₀)
    have hrange : log w ≤ K * log u₁ := by
      have := mul_le_mul_of_nonneg_left hlogu₁ hKpos.le
      linarith
    have hMer := hM u₁ w hYu₁ hcase hrange
    have hsub : (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) ⊆
        (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w) := by
      intro p hp
      have h1 := hFsub p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, h1.1, h1.2.1, h1.2.2.1⟩
    have hone : ∀ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w),
        1 ≤ (1 - (1 + η) / (p : ℝ))⁻¹ := by
      intro p hp
      simp only [mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := le_trans hy₀2 (le_trans (le_max_right u y₀) hp.2.2.1)
      have hpos : 0 < (1 + η) / (p : ℝ) := div_pos (by linarith) (by linarith)
      have hlt : (1 + η) / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      exact one_le_inv₀ (by linarith) |>.2 (by linarith)
    calc ∏ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - g' n p)⁻¹
        ≤ ∏ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - (1 + η) / (p : ℝ))⁻¹ :=
          prod_le_prod₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
      _ ≤ ∏ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - (1 + η) / (p : ℝ))⁻¹ :=
          prod_le_prod_of_subset_of_one_le₀ hsub
            (fun p hp => le_trans zero_le_one (hone p (hsub hp)))
            (fun p hp _ => hone p hp)
      _ ≤ (1 + ε) * (log w / log u₁) := hMer
      _ ≤ (1 + ε) * (log w / log u) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_left (by linarith) hlogu
            (log_le_log (by linarith) (le_max_left u y₀))

/-- The level of the lifted system, PROVED: log D' / log z' = sδ for every M ≥ 1. -/
private theorem lifted_level_1611 (z D εF δ : ℝ) (M : ℕ) (hM : 0 < M) (hlogz : 0 < log z) (h1 : 0 < 1 + εF) :
    log ((D * (1 - δ)) ^ M) / log (exp (M * ((1 + εF) * log z)))
      = log (D * (1 - δ)) / log z / (1 + εF) := by
  rw [Real.log_pow, Real.log_exp]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  field_simp

/-- The size conditions of the lifted system, PROVED: z^c < D(1 - δ) gives exp(M c log z) ≤ D'. -/
private theorem lifted_size_1611 (z D δ c : ℝ) (M : ℕ) (hz : 0 < z) (h : z ^ c < D * (1 - δ)) :
    exp (M * (c * log z)) ≤ (D * (1 - δ)) ^ M := by
  have e : exp (M * (c * log z)) = (z ^ c) ^ M := by
    rw [rpow_def_of_pos hz, ← Real.exp_nat_mul]; ring_nf
  rw [e]
  exact pow_le_pow_left₀ (rpow_pos_of_pos hz _).le h.le M


private theorem lifted_bound_of_allLevels_aux {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
  ∀ (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ),
    (∀ n, 0 ≤ a n) → (∀ n, n ∉ supp → a n = 0) → (∀ p ∈ P, p.Prime) → (↑Q ⊆ P) →
    (∀ q ∈ Q, (q : ℝ) < z) → (∀ p ∈ P, 0 < g p ∧ g p < 1) →
    0 < εF → 0 < ε → ε < 1 / 63 → 2 ≤ z →
    FixedPremise P Q g εF z →
    let Pz := (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
      kappaT Q g T * |r (∏ p ∈ T, p)|
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    let sδ := log (D * (1 - δ)) / log z / (1 + εF)
    (z ^ (1 + εF) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 3 →
      S ≤ (2 * exp eulerMascheroniConstant / sδ + ε * C₁ * exp 2 * hS sδ) * X + Rκ) ∧
    (z ^ (2 * (1 + εF)) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 4 →
      (2 * exp eulerMascheroniConstant * log (sδ - 1) / sδ - ε * C₂ * exp 2 * hS sδ) * X - Rκ
        ≤ S) := by
  intro supp a P Q g z D ha hs hP hQ hQz hg hεF hε hε63 hz hfix
  intro Pz S X r Rκ δ hδ0 hδ1 sδ
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith : 1 < z)
  have h1εF : 0 < 1 + εF := by linarith
  obtain ⟨K, hK⟩ := lift_exists_1611 (εF := εF) supp a P Q g z D ha hs hP hQ hQz hg hεF hz hfix
    δ hδ0 hδ1
  obtain ⟨η, hη, Y, hY⟩ := premise_of_range_1611 hε K
  obtain ⟨M, supp', a', P', Q', g', y₀, hM, ha', hs', hP', hQ', hg', hY0, hK0, hlarge, hgη,
    hSeq, hXeq, hReq⟩ := hK η hη Y
  have hprem := hY P' Q' g' _ y₀ hP' hg' hY0 hK0 hlarge hgη
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hz' : 2 ≤ exp (M * ((1 + εF) * log z)) := by
    have hl2 : log 2 ≤ log z := log_le_log (by norm_num) hz
    have : log 2 ≤ M * ((1 + εF) * log z) := by
      have : log z ≤ (1 + εF) * log z := by nlinarith
      have : (1 + εF) * log z ≤ M * ((1 + εF) * log z) := by nlinarith
      linarith
    calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.2 this
  have H := h supp' a' P' Q' g' _ ((D * (1 - δ)) ^ M) ha' hs' hP' hQ' hg' hε hε63 hz' hprem
  dsimp only at H
  rw [lifted_level_1611 z D εF δ M hM hlogz h1εF] at H
  simp only [hSeq, hXeq] at H
  have hsδle : ∀ c : ℝ, 0 < D * (1 - δ) → sδ ≤ log D / log z / (1 + εF) := by
    intro _ hDδ
    have hD0 : 0 < D := by
      by_contra hn; have hn2 := not_lt.1 hn; nlinarith
    have : log (D * (1 - δ)) ≤ log D := log_le_log hDδ (by nlinarith)
    show log (D * (1 - δ)) / log z / (1 + εF) ≤ log D / log z / (1 + εF)
    apply div_le_div_of_nonneg_right _ h1εF.le
    exact div_le_div_of_nonneg_right this hlogz.le
  refine ⟨fun hD hs3 => ?_, fun hD hs4 => ?_⟩
  · have hDδ : 0 < D * (1 - δ) := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hsz : exp (M * ((1 + εF) * log z)) ≤ (D * (1 - δ)) ^ M :=
      lifted_size_1611 z D δ (1 + εF) M hzpos hD
    have := (H.1 hsz (le_trans (hsδle 0 hDδ) hs3))
    refine le_trans (le_of_eq ?_) (le_trans this ?_)
    · convert hSeq.symm
    · refine add_le_add le_rfl ?_
      convert hReq using 1
  · have hDδ : 0 < D * (1 - δ) := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hsz : exp (M * ((1 + εF) * log z)) ^ 2 ≤ (D * (1 - δ)) ^ M := by
      have := lifted_size_1611 z D δ (2 * (1 + εF)) M hzpos hD
      rw [← Real.exp_nat_mul] at *
      convert this using 2; push_cast; ring
    have := (H.2 hsz (le_trans (hsδle 0 hDδ) hs4))
    refine le_trans ?_ (le_trans this (le_of_eq ?_))
    · refine sub_le_sub le_rfl ?_
      convert hReq using 1
    · convert hSeq


/-- LEAF: steps 1 to 7 of the hand proof of `fixedKappa_of_allLevels`, then one use of
`LinearSieveAllLevels` at z' = exp(M (1 + εF) log z), D' = (D(1 - δ))^M, M large; the new level is
sδ for every M. HARD: needs Mertens on all primes of a range, not in Mathlib. Strictly easier than
the target: level sδ < s*, no limit. Non-vacuity: see `fixedPremise_of_lemma7`. -/
theorem lifted_bound_of_allLevels {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
  ∀ (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ),
    (∀ n, 0 ≤ a n) → (∀ n, n ∉ supp → a n = 0) → (∀ p ∈ P, p.Prime) → (↑Q ⊆ P) →
    (∀ q ∈ Q, (q : ℝ) < z) → (∀ p ∈ P, 0 < g p ∧ g p < 1) →
    0 < εF → 0 < ε → ε < 1 / 63 → 2 ≤ z →
    FixedPremise P Q g εF z →
    let Pz := (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
      kappaT Q g T * |r (∏ p ∈ T, p)|
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    let sδ := log (D * (1 - δ)) / log z / (1 + εF)
    (z ^ (1 + εF) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 3 →
      S ≤ (2 * exp eulerMascheroniConstant / sδ + ε * C₁ * exp 2 * hS sδ) * X + Rκ) ∧
    (z ^ (2 * (1 + εF)) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 4 →
      (2 * exp eulerMascheroniConstant * log (sδ - 1) / sδ - ε * C₂ * exp 2 * hS sδ) * X - Rκ
        ≤ S) := by
  exact lifted_bound_of_allLevels_aux h

/-- LEAF: step 8, upper half. F(s) = 2e^γ/s and h(s) are continuous at s₀ > 0, `hS` agrees at the
break points 2 and 3, so a bound S ≤ (F(f δ) + c h(f δ)) X + R holding for all small δ > 0 passes to
the limit s₀ of f δ. MEDIUM: continuity of a piecewise function and closedness of ≤. Strictly
easier than the target: pure real analysis, no sieve. Non-vacuity: f constant equal to s₀ = 1 with
S = 0, X = R = 0 satisfies the hypothesis. -/
theorem upper_limit (S X R c s₀ : ℝ) (hs₀ : 0 < s₀) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 s₀))
    (hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      S ≤ (2 * exp eulerMascheroniConstant / f δ + c * hS (f δ)) * X + R) :
    S ≤ (2 * exp eulerMascheroniConstant / s₀ + c * hS s₀) * X + R := by
  have hh : Tendsto (fun δ => (2 * exp eulerMascheroniConstant / f δ +
      c * hS (f δ)) * X + R) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * exp eulerMascheroniConstant / s₀ + c * hS s₀) * X + R)) :=
    (((tendsto_const_nhds.div hf hs₀.ne').add
      (tendsto_const_nhds.mul (Limit700.continuous_hS.continuousAt.tendsto.comp hf))).mul
        tendsto_const_nhds).add tendsto_const_nhds
  exact ge_of_tendsto hh hev

/-- LEAF: step 8, lower half. f(s) = 2e^γ log(s - 1)/s and h(s) are continuous at s₀ > 1, so a
bound holding for all small δ > 0 passes to the limit s₀ of f δ. MEDIUM, as `upper_limit`. Strictly
easier than the target: pure real analysis. Non-vacuity: f constant equal to s₀ = 3 with
S = X = R = 0. -/
theorem lower_limit (S X R c s₀ : ℝ) (hs₀ : 1 < s₀) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 s₀))
    (hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (2 * exp eulerMascheroniConstant * log (f δ - 1) / f δ - c * hS (f δ)) * X - R ≤ S) :
    (2 * exp eulerMascheroniConstant * log (s₀ - 1) / s₀ - c * hS s₀) * X - R ≤ S := by
  have hl := (hf.sub_const 1).log (show s₀ - 1 ≠ 0 by linarith)
  have hh : Tendsto (fun δ => (2 * exp eulerMascheroniConstant * log (f δ - 1) /
      f δ - c * hS (f δ)) * X - R) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * exp eulerMascheroniConstant * log (s₀ - 1) / s₀ - c * hS s₀) * X - R)) :=
    (((tendsto_const_nhds.mul hl).div hf (by linarith)).sub
      (tendsto_const_nhds.mul (Limit700.continuous_hS.continuousAt.tendsto.comp hf))).mul
        tendsto_const_nhds |>.sub tendsto_const_nhds
  exact le_of_tendsto hh hev

/-- LEAF: step 8, the level. For D > 0 and z ≥ 2 the level log (D(1 - δ)) / log z / (1 + εF) of
the lifted system tends to s* = log D / log z / (1 + εF) as δ → 0+. MEDIUM: continuity of log at
D > 0. Strictly easier than the target. Non-vacuity: z = 2, D = 1, εF = 1. -/
theorem level_tendsto (z D εF : ℝ) (hD : 0 < D) :
    Tendsto (fun δ => log (D * (1 - δ)) / log z / (1 + εF)) (𝓝[>] 0)
      (𝓝 (log D / log z / (1 + εF))) := by
  have hx : Tendsto (fun δ : ℝ => D * (1 - δ)) (𝓝[>] 0) (𝓝 D) := by
    have hc : Continuous (fun δ : ℝ => D * (1 - δ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ((hx.log hD.ne').div_const (log z)).div_const (1 + εF)

/-- The eventual conditions on δ, PROVED: for w < D, small δ > 0 has δ < 1 and w < D(1 - δ). -/
theorem eventually_small (w D : ℝ) (hw : w < D) (hD : 0 < D) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 ∧ w < D * (1 - δ) := by
  have hc : Tendsto (fun δ : ℝ => D * (1 - δ)) (𝓝[>] 0) (𝓝 (D * (1 - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero, mul_one] at hc
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w < D * (1 - δ) := hc.eventually (lt_mem_nhds hw)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h1, h2, h3] with δ a b c using ⟨b, c, a⟩

/-- **Assembly**, CONDITIONAL ON the four leaves: the target statement verbatim. -/
theorem fixedKappa_of_allLevels_split {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
    LinearSieveFixedKappa εF ε C₁ C₂ := by
  intro supp a P Q g z D ha hs hP hQ hQz hg hεF hε hε63 hz hfix
  have L := lifted_bound_of_allLevels (εF := εF) h supp a P Q g z D ha hs hP hQ hQz hg hεF hε
    hε63 hz hfix
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith : 1 < z)
  have h1εF : 0 < 1 + εF := by linarith
  have hlim := level_tendsto z D εF
  intro Pz S X r Rκ sS
  refine ⟨fun hD hs3 => ?_, fun hD hs4 => ?_⟩
  · have hD0 : 0 < D := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hsS : 0 < sS := by
      have hzD : log (z ^ (1 + εF)) < log D := log_lt_log (rpow_pos_of_pos hzpos _) hD
      rw [log_rpow hzpos] at hzD
      have : 0 < log D := lt_trans (by positivity) hzD
      positivity
    apply upper_limit S X Rκ (ε * C₁ * exp 2) sS hsS _ (hlim hD0)
    filter_upwards [eventually_small _ D hD hD0] with δ ⟨h0, h1, h2⟩
    exact (L δ h0 h1).1 h2 hs3
  · have hz2 : 0 < z ^ (2 * (1 + εF)) := rpow_pos_of_pos hzpos _
    have hD0 : 0 < D := lt_trans hz2 hD
    have hsS : 1 < sS := by
      have hzD : log (z ^ (2 * (1 + εF))) < log D := log_lt_log hz2 hD
      rw [log_rpow hzpos] at hzD
      have h2 : 2 * (1 + εF) < log D / log z := by rw [lt_div_iff₀ hlogz]; linarith
      have h3 : 2 < log D / log z / (1 + εF) := by rw [lt_div_iff₀ h1εF]; linarith
      show 1 < log D / log z / (1 + εF)
      linarith
    apply lower_limit S X Rκ (ε * C₂ * exp 2) sS hsS _ (hlim hD0)
    filter_upwards [eventually_small _ D hD hD0] with δ ⟨h0, h1, h2⟩
    exact (L δ h0 h1).2 h2 hs4

end LeanLab.BS2022GRH.SieveAllLevels1611

#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lifted_bound_of_allLevels
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.upper_limit
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lower_limit
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.level_tendsto
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.eventually_small
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.fixedKappa_of_allLevels_split

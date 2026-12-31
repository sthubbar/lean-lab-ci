/-
Split of the theorem averaged_singular_mass in Decomp570a into four leaf estimates:
two counting estimates for the admissible exponent tuples in the two congruence
branches modulo three, and two averaged mass estimates for those branches. The
assembly theorem averaged_singular_mass_split proves the exact target statement
from the four leaves with no sorry and does not use the target.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp570a

open Finset Real MeasureTheory Filter Topology LeanLab.Hathi2021.Decomp115

namespace LeanLab.Hathi2021.Decomp570a

open Decomp319a

private theorem int_mod3_eq_two_iff_zmod_h7x4 (z : ℤ) :
    z % 3 = 2 ↔ (z : ZMod 3) = 2 := by
  rw [show (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) by norm_num]
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  constructor
  · intro h
    have hz : (z - 2) % 3 = 0 := by omega
    have hd : (3 : ℤ) ∣ z - 2 := Int.dvd_of_emod_eq_zero hz
    have hd' : (3 : ℤ) ∣ 2 - z := by
      have := dvd_neg.mpr hd
      simpa [neg_sub] using this
    exact hd'
  · intro h
    have hd : (3 : ℤ) ∣ z - 2 := by
      have := dvd_neg.mpr h
      simpa [neg_sub] using this
    have hz : (z - 2) % 3 = 0 := Int.emod_eq_zero_of_dvd hd
    omega

private theorem two_pow_floor_L_le_h7x4 (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℝ) ^ ⌊L n⌋₊ ≤ (n : ℝ) / Real.log n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn'
  have hpos : 0 < (n : ℝ) / Real.log n := div_pos (by linarith) hlog
  have hL : L n = Real.log ((n : ℝ) / Real.log n) / Real.log 2 := rfl
  have hfl : ((⌊L n⌋₊ : ℕ) : ℝ) ≤ L n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / Real.log n := by
      rw [le_div_iff₀ hlog]
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
      linarith
    apply Nat.floor_le
    rw [hL]
    exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
  have h2 : (2 : ℝ) ^ ⌊L n⌋₊ = Real.exp (Real.log 2 * (⌊L n⌋₊ : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  rw [h2]
  calc Real.exp (Real.log 2 * (⌊L n⌋₊ : ℝ))
      ≤ Real.exp (Real.log 2 * L n) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hfl (Real.log_nonneg (by norm_num))
    _ = (n : ℝ) / Real.log n := by
        rw [hL, mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))),
          Real.exp_log hpos]

private theorem zmod_pow_two_even_h7x4 {k : ℕ} (hk : Even k) :
    (2 : ZMod 3) ^ k = 1 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  exact Even.neg_one_pow hk

private theorem zmod_pow_two_odd_h7x4 {k : ℕ} (hk : Odd k) :
    (2 : ZMod 3) ^ k = 2 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, Odd.neg_one_pow hk]

private theorem pattern_count_h7x4 (c : ZMod 3) (T : Finset (ZMod 3)) :
    5 * T.card ≤ ((Finset.univ : Finset (Fin 4 → Bool)).filter
      (fun p : Fin 4 → Bool =>
        c + ((4 + (Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) ∈ T)).card := by
  decide +kernel +revert

private theorem sum_last4_h7x4 (M : ℕ)
    (E O : Finset (Fin (M + 1)))
    (hEsub : ∀ v ∈ E, 4 ≤ v.val ∧ Even v.val)
    (hOsub : ∀ v ∈ O, 4 ≤ v.val ∧ Odd v.val)
    (p : Fin 4 → Bool) (v : Fin 4 → Fin (M + 1))
    (hv : ∀ i, v i ∈ (if p i then O else E)) :
    (∑ i : Fin 4, (2 : ZMod 3) ^ (v i).val) =
      ((4 + (Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) := by
  have hterm : ∀ i : Fin 4,
      (2 : ZMod 3) ^ (v i).val = if p i then (2 : ZMod 3) else 1 := by
    intro i
    have hi := hv i
    cases hpi : p i
    · simp only [hpi, Bool.false_eq_true, if_false]
      exact zmod_pow_two_even_h7x4 (hEsub (v i) (by simpa [hpi] using hi)).2
    · simp only [hpi, if_true]
      exact zmod_pow_two_odd_h7x4 (hOsub (v i) (by simpa [hpi] using hi)).2
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  have hsum : (∑ i : Fin 4, (if p i then (2 : ZMod 3) else 1)) =
      ((4 : ℕ) : ZMod 3) + (((Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) := by
    calc
      (∑ i : Fin 4, (if p i then (2 : ZMod 3) else 1))
          = ∑ i : Fin 4, ((1 : ZMod 3) + if p i then (1 : ZMod 3) else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases h : p i
              · simp only [h, if_true]
                norm_num
              · simp only [h, Bool.false_eq_true, if_false]
                norm_num
      _ = (∑ _i : Fin 4, (1 : ZMod 3)) +
            ∑ i : Fin 4, (if p i then (1 : ZMod 3) else 0) := by
              rw [Finset.sum_add_distrib]
      _ = ((4 : ℕ) : ZMod 3) + (((Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) := by
              have hc : (((Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) =
                  ∑ i : Fin 4, (if p i then (1 : ZMod 3) else 0) := by
                rw [Finset.card_filter]
                push_cast
                simp
              rw [hc, Finset.sum_const]
              simp
  rw [hsum]
  push_cast
  ring

private theorem last4_count_lower_h7x4 (M : ℕ)
    (E O : Finset (Fin (M + 1)))
    (hEsub : ∀ v ∈ E, 4 ≤ v.val ∧ Even v.val)
    (hOsub : ∀ v ∈ O, 4 ≤ v.val ∧ Odd v.val)
    (K : ℕ) (hEK : K ≤ E.card) (hOK : K ≤ O.card)
    (c : ZMod 3) (T : Finset (ZMod 3)) :
    (5 * T.card) * K ^ 4 ≤
      ((Finset.univ : Finset (Fin 4 → Fin (M + 1))).filter
        (fun v : Fin 4 → Fin (M + 1) =>
          (∀ i, 4 ≤ (v i).val) ∧
          c + (∑ i : Fin 4, (2 : ZMod 3) ^ (v i).val) ∈ T)).card := by
  classical
  let Pats : Finset (Fin 4 → Bool) :=
    (Finset.univ : Finset (Fin 4 → Bool)).filter
      (fun p : Fin 4 → Bool =>
        c + ((4 + (Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) ∈ T)
  let Q : (Fin 4 → Bool) → Finset (Fin 4 → Fin (M + 1)) :=
    fun p => Fintype.piFinset (fun i : Fin 4 => if p i then O else E)
  have hQsubset : ∀ p ∈ Pats, Q p ⊆
      ((Finset.univ : Finset (Fin 4 → Fin (M + 1))).filter
        (fun v : Fin 4 → Fin (M + 1) =>
          (∀ i, 4 ≤ (v i).val) ∧
          c + (∑ i : Fin 4, (2 : ZMod 3) ^ (v i).val) ∈ T)) := by
    intro p hp v hv
    have hv' : ∀ i, v i ∈ (if p i then O else E) := (Fintype.mem_piFinset.mp hv)
    have hp' : c + ((4 + (Finset.univ.filter (fun i : Fin 4 => p i)).card : ℕ) : ZMod 3) ∈ T :=
      (Finset.mem_filter.mp hp).2
    have hmem : ∀ i, v i ∈ (if p i then O else E) := hv'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      have hi := hmem i
      cases hpii : p i
      · simp only [hpii, Bool.false_eq_true, if_false] at hi
        exact (hEsub (v i) hi).1
      · simp only [hpii, if_true] at hi
        exact (hOsub (v i) hi).1
    · rw [sum_last4_h7x4 M E O hEsub hOsub p v hmem]
      exact hp'
  have hdisj : (↑Pats : Set (Fin 4 → Bool)).PairwiseDisjoint Q := by
    intro p hp q hq hpq
    change Disjoint (Q p) (Q q)
    rw [Finset.disjoint_left]
    intro v hvp hvq
    apply hpq
    funext i
    have hvp' : v i ∈ (if p i then O else E) := (Fintype.mem_piFinset.mp hvp) i
    have hvq' : v i ∈ (if q i then O else E) := (Fintype.mem_piFinset.mp hvq) i
    cases hpi : p i <;> cases hqi : q i
    · rfl
    · simp only [hpi, hqi, Bool.false_eq_true, if_false, if_true] at hvp' hvq'
      obtain ⟨a, ha⟩ := (hEsub (v i) hvp').2
      obtain ⟨b, hb⟩ := (hOsub (v i) hvq').2
      omega
    · simp only [hpi, hqi, Bool.false_eq_true, if_false, if_true] at hvp' hvq'
      obtain ⟨a, ha⟩ := (hEsub (v i) hvq').2
      obtain ⟨b, hb⟩ := (hOsub (v i) hvp').2
      omega
    · rfl
  have hQcard : ∀ p : Fin 4 → Bool, K ^ 4 ≤ (Q p).card := by
    intro p
    have hprod : (Q p).card = ∏ i : Fin 4, ((if p i then O else E) : Finset (Fin (M + 1))).card := by
      dsimp [Q]
      rw [Fintype.card_piFinset]
    rw [hprod]
    have hfactor : ∀ i : Fin 4, K ≤ ((if p i then O else E) : Finset (Fin (M + 1))).card := by
      intro i
      cases p i <;> simp [hEK, hOK]
    calc K ^ 4 = ∏ _i : Fin 4, K := by simp
      _ ≤ ∏ i : Fin 4, ((if p i then O else E) : Finset (Fin (M + 1))).card :=
          Finset.prod_le_prod (fun i hi => hfactor i)
  have hsub := Finset.card_le_card (Finset.biUnion_subset.mpr hQsubset)
  have hcard_union : (Pats.biUnion Q).card = ∑ p ∈ Pats, (Q p).card :=
    Finset.card_biUnion hdisj
  rw [hcard_union] at hsub
  have hsum : Pats.card * K ^ 4 ≤ ∑ p ∈ Pats, (Q p).card := by
    calc Pats.card * K ^ 4 = ∑ _p ∈ Pats, K ^ 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Pats, (Q p).card :=
          Finset.sum_le_sum (fun p hp => hQcard p)
  have hpat := pattern_count_h7x4 c T
  have h1 : (5 * T.card) * K ^ 4 ≤ Pats.card * K ^ 4 :=
    Nat.mul_le_mul_right (K ^ 4) hpat
  have hsum' : Pats.card * K ^ 4 ≤ ∑ p ∈ Pats, (Q p).card := by
    simpa [Pats, mul_comm] using hsum
  exact le_trans h1 (le_trans hsum' (by simpa [Pats] using hsub))


private theorem allowed_card_h7x4 (M : ℕ) (hM : 4 ≤ M) :
    ((Finset.univ : Finset (Fin (M + 1))).filter
      (fun v : Fin (M + 1) => 4 ≤ v.val)).card = M - 3 := by
  classical
  let e : {v : Fin (M + 1) // 4 ≤ v.val} ≃ Fin (M - 3) :=
  { toFun := fun v => ⟨v.val.val - 4, by omega⟩
    invFun := fun i => ⟨⟨i.val + 4, by have hi := i.isLt; omega⟩, by change 4 ≤ i.val + 4; omega⟩
    left_inv := by
      intro v
      apply Subtype.ext
      apply Fin.ext
      simp
      omega
    right_inv := by
      intro i
      have hi := i.isLt
      apply Fin.ext
      simp }
  have h1 : Fintype.card {v : Fin (M + 1) // 4 ≤ v.val} = M - 3 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [← h1, Fintype.card_subtype]

private theorem even_odd_subsets_of_K_h7x4 (M K : ℕ) (hM : 8 ≤ M) (hK : 2 * K ≤ M - 4) :
    ∃ E O : Finset (Fin (M + 1)),
      (∀ v ∈ E, 4 ≤ v.val ∧ Even v.val) ∧
      (∀ v ∈ O, 4 ≤ v.val ∧ Odd v.val) ∧
      E.card = K ∧ O.card = K := by
  classical
  let E : Finset (Fin (M + 1)) :=
    (Finset.univ : Finset (Fin K)).image
      (fun t : Fin K => (⟨4 + 2 * t.val, by have := t.isLt; omega⟩ : Fin (M + 1)))
  let O : Finset (Fin (M + 1)) :=
    (Finset.univ : Finset (Fin K)).image
      (fun t : Fin K => (⟨5 + 2 * t.val, by have := t.isLt; omega⟩ : Fin (M + 1)))
  have hEinj : Function.Injective
      (fun t : Fin K => (⟨4 + 2 * t.val, by have := t.isLt; omega⟩ : Fin (M + 1))) := by
    intro a b h
    have hv := congrArg (fun v : Fin (M + 1) => v.val) h
    dsimp at hv
    apply Fin.ext
    omega
  have hOinj : Function.Injective
      (fun t : Fin K => (⟨5 + 2 * t.val, by have := t.isLt; omega⟩ : Fin (M + 1))) := by
    intro a b h
    have hv := congrArg (fun v : Fin (M + 1) => v.val) h
    dsimp at hv
    apply Fin.ext
    omega
  refine ⟨E, O, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    constructor
    · dsimp; omega
    · refine ⟨t.val + 2, ?_⟩; dsimp; omega
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    constructor
    · dsimp; omega
    · refine ⟨t.val + 2, ?_⟩; dsimp; omega
  · dsimp [E]
    rw [Finset.card_image_of_injective _ hEinj, Finset.card_univ, Fintype.card_fin]
  · dsimp [O]
    rw [Finset.card_image_of_injective _ hOinj, Finset.card_univ, Fintype.card_fin]

private theorem even_odd_subsets_h7x4 (M : ℕ) (hM : 8 ≤ M) :
    ∃ E O : Finset (Fin (M + 1)),
      (∀ v ∈ E, 4 ≤ v.val ∧ Even v.val) ∧
      (∀ v ∈ O, 4 ≤ v.val ∧ Odd v.val) ∧
      E.card = (M - 4) / 2 ∧ O.card = (M - 4) / 2 := by
  exact even_odd_subsets_of_K_h7x4 M ((M - 4) / 2) hM (by
    rw [mul_comm]
    exact Nat.div_mul_le_self (M - 4) 2)



private theorem sum_full_split_h7x4 (M : ℕ) (u : Fin 78 → Fin (M + 1))
    (v : Fin 4 → Fin (M + 1)) :
    (∑ j : Fin 82, (2 : ZMod 3) ^ ((Fin.append u v) j).val) =
      (∑ i : Fin 78, (2 : ZMod 3) ^ (u i).val) +
        (∑ j : Fin 4, (2 : ZMod 3) ^ (v j).val) := by
  have h := Fin.sum_univ_add (fun j : Fin (78 + 4) =>
    (2 : ZMod 3) ^ ((Fin.append u v) j).val)
  change (∑ j : Fin 82, (2 : ZMod 3) ^ ((Fin.append u v) j).val) = _
  rw [h]
  simp only [Fin.append_left, Fin.append_right]

private theorem full_count_lower_h7x4 (M K : ℕ) (hM : 8 ≤ M)
    (E O : Finset (Fin (M + 1)))
    (hEsub : ∀ v ∈ E, 4 ≤ v.val ∧ Even v.val)
    (hOsub : ∀ v ∈ O, 4 ≤ v.val ∧ Odd v.val)
    (hEK : K ≤ E.card) (hOK : K ≤ O.card)
    (T : Finset (ZMod 3)) :
    (5 * T.card) * (M - 3) ^ 78 * K ^ 4 ≤
      ((Finset.univ : Finset (Fin 82 → Fin (M + 1))).filter
        (fun f : Fin 82 → Fin (M + 1) =>
          (∀ j, 4 ≤ (f j).val) ∧
          (∑ j : Fin 82, (2 : ZMod 3) ^ (f j).val) ∈ T)).card := by
  classical
  let Val := Fin (M + 1)
  let e : (Fin 82 → Val) ≃ ((Fin 78 → Val) × (Fin 4 → Val)) :=
  { toFun := fun f => (fun i => f (Fin.castAdd 4 i), fun j => f (Fin.natAdd 78 j))
    invFun := fun p => Fin.append p.1 p.2
    left_inv := by
      intro f
      funext i
      exact Fin.addCases (m := 78) (n := 4) (motive := fun i => Fin.append
        (fun i => f (Fin.castAdd 4 i)) (fun j => f (Fin.natAdd 78 j)) i = f i)
        (fun i => by rw [Fin.append_left]) (fun j => by rw [Fin.append_right]) i
    right_inv := by
      intro p
      apply Prod.ext <;> funext i
      · exact Fin.append_left p.1 p.2 i
      · exact Fin.append_right p.1 p.2 i }
  -- translate full filter card to Fintype.card of subtype
  have hcard_full : ((Finset.univ : Finset (Fin 82 → Fin (M + 1))).filter
        (fun f : Fin 82 → Fin (M + 1) =>
          (∀ j, 4 ≤ (f j).val) ∧
          (∑ j : Fin 82, (2 : ZMod 3) ^ (f j).val) ∈ T)).card =
      Fintype.card {f : Fin 82 → Val //
        (∀ j, 4 ≤ (f j).val) ∧
          (∑ j : Fin 82, (2 : ZMod 3) ^ (f j).val) ∈ T} := by
    rw [Fintype.card_subtype]
  rw [hcard_full]
  let Q : (Fin 82 → Val) → Prop := fun f =>
    (∀ j, 4 ≤ (f j).val) ∧
      (∑ j : Fin 82, (2 : ZMod 3) ^ (f j).val) ∈ T
  let Qp : ((Fin 78 → Val) × (Fin 4 → Val)) → Prop := fun p =>
    (∀ i, 4 ≤ (p.1 i).val) ∧ (∀ j, 4 ≤ (p.2 j).val) ∧
      ((∑ i : Fin 78, (2 : ZMod 3) ^ (p.1 i).val) +
       (∑ j : Fin 4, (2 : ZMod 3) ^ (p.2 j).val)) ∈ T
  have hQiff : ∀ f : Fin 82 → Val, Q f ↔ Qp (e f) := by
    intro f
    dsimp [Q, Qp]
    constructor
    · intro h
      refine ⟨fun i => h.1 (Fin.castAdd 4 i), fun j => h.1 (Fin.natAdd 78 j), ?_⟩
      have hs := sum_full_split_h7x4 M (e f).1 (e f).2
      have hf : Fin.append (e f).1 (e f).2 = f := by
        change e.symm (e f) = f
        exact e.symm_apply_apply f
      rw [hf] at hs
      rw [← hs]
      exact h.2
    · intro h
      constructor
      · intro j
        refine Fin.addCases (m := 78) (n := 4)
          (motive := fun j => 4 ≤ (f j).val)
          (fun i => ?_) (fun k => ?_) j
        · exact h.1 i
        · exact h.2.1 k
      · have hs := sum_full_split_h7x4 M (e f).1 (e f).2
        have hf : Fin.append (e f).1 (e f).2 = f := by
          change e.symm (e f) = f
          exact e.symm_apply_apply f
        rw [hf] at hs
        rw [hs]
        exact h.2.2
  -- convert subtype card across e
  have hcard_pair : Fintype.card {f : Fin 82 → Val // Q f} =
      ((Finset.univ : Finset ((Fin 78 → Val) × (Fin 4 → Val))).filter Qp).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e hQiff)
  rw [hcard_pair]
  -- express product filter card as sum over u of inner filters
  let g : (Fin 78 → Val) → ℕ := fun u =>
    ((Finset.univ : Finset (Fin 4 → Val)).filter (fun v => Qp (u, v))).card
  have hsplit_card : ((Finset.univ : Finset ((Fin 78 → Val) × (Fin 4 → Val))).filter Qp).card =
      ∑ u : Fin 78 → Val, g u := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u hu
    rw [show (∑ x : Fin 4 → Val, if Qp (u, x) then (1 : ℕ) else 0) =
        ((Finset.univ : Finset (Fin 4 → Val)).filter (fun v => Qp (u, v))).card by
      rw [Finset.card_filter]]
  rw [hsplit_card]
  let U : Finset (Fin 78 → Val) :=
    (Finset.univ : Finset (Fin 78 → Val)).filter
      (fun u : Fin 78 → Val => ∀ i, 4 ≤ (u i).val)
  have hg_inner : ∀ u ∈ U, (5 * T.card) * K ^ 4 ≤ g u := by
    intro u hu
    have hpre : (∀ i, 4 ≤ (u i).val) := (Finset.mem_filter.mp hu).2
    dsimp [g]
    have hQp_eq : (Finset.univ : Finset (Fin 4 → Val)).filter (fun v => Qp (u, v)) =
        (Finset.univ : Finset (Fin 4 → Val)).filter
          (fun v : Fin 4 → Val => (∀ j, 4 ≤ (v j).val) ∧
            ((∑ i : Fin 78, (2 : ZMod 3) ^ (u i).val) +
             (∑ j : Fin 4, (2 : ZMod 3) ^ (v j).val)) ∈ T) := by
      ext v
      simp only [Qp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2⟩
      · intro h; exact ⟨hpre, h.1, h.2⟩
    rw [hQp_eq]
    exact last4_count_lower_h7x4 M E O hEsub hOsub K hEK hOK
      (∑ i : Fin 78, (2 : ZMod 3) ^ (u i).val) T
  have hsum_ge : (∑ u ∈ U, g u) ≤ (∑ u : Fin 78 → Val, g u) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ U
    · intro u hu1 hu2; exact Nat.zero_le _
  have hU_lower : (5 * T.card) * K ^ 4 * U.card ≤ ∑ u ∈ U, g u := by
    calc (5 * T.card) * K ^ 4 * U.card
        = ∑ _u ∈ U, ((5 * T.card) * K ^ 4) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, g u := Finset.sum_le_sum hg_inner
  have hUcard : U.card = (M - 3) ^ 78 := by
    rw [← Fintype.card_subtype]
    let eU : {u : Fin 78 → Val // ∀ i, 4 ≤ (u i).val} ≃
        (Fin 78 → {v : Val // 4 ≤ v.val}) :=
    { toFun := fun u i => ⟨u.1 i, u.2 i⟩
      invFun := fun u => ⟨fun i => (u i).val, fun i => (u i).2⟩
      left_inv := by intro u; apply Subtype.ext; rfl
      right_inv := by intro u; rfl }
    rw [Fintype.card_congr eU, Fintype.card_fun]
    have hA : Fintype.card {v : Val // 4 ≤ v.val} = M - 3 := by
      rw [Fintype.card_subtype]
      exact allowed_card_h7x4 M (by omega)
    rw [hA, Fintype.card_fin]
  calc (5 * T.card) * (M - 3) ^ 78 * K ^ 4
      = (5 * T.card) * K ^ 4 * U.card := by rw [hUcard]; ring
    _ ≤ ∑ u ∈ U, g u := hU_lower
    _ ≤ ∑ u : Fin 78 → Val, g u := hsum_ge
    _ = _ := rfl


private theorem exp_le_inv_one_sub_h7x4 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.exp y ≤ 1 / (1 - y) := by
  have hpos : 0 < 1 - y := by linarith
  have hle : 1 - y ≤ Real.exp (-y) := Real.one_sub_le_exp_neg y
  have hmul : (1 - y) * Real.exp y ≤ 1 := by
    calc (1 - y) * Real.exp y
        ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_right hle (Real.exp_pos y).le
      _ = Real.exp ((-y) + y) := (Real.exp_add (-y) y).symm
      _ = 1 := by simp
  rw [le_div_iff₀ hpos]
  linarith [hmul]

private theorem one_add_pow_le_exp_h7x4 (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ Real.exp (n * x) := by
  have hbase : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  calc (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) hbase n
    _ = Real.exp (n * x) := by rw [← Real.exp_nat_mul]

private theorem ratio_product_le_h7x4 (M : ℕ) (hM : 4000 ≤ M) :
    (((M + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ)) ^ 78 *
      (((M + 1 : ℕ) : ℝ) / ((M - 5 : ℕ) : ℝ)) ^ 4 ≤ 5 / 4 := by
  have hM3 : (3 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 3 < M)
  have hM5 : (5 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 5 < M)
  have h1 : (((M + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ)) =
      1 + (4 : ℝ) / ((M - 3 : ℕ) : ℝ) := by
    have hA : (3 : ℕ) ≤ M := by omega
    have hcast : (((M + 1 : ℕ) : ℝ)) = ((M - 3 : ℕ) : ℝ) + 4 := by
      rw [Nat.cast_sub hA]; push_cast; ring
    rw [hcast]
    have hden : (0 : ℝ) < ((M - 3 : ℕ) : ℝ) := by
      have : 0 < M - 3 := by omega
      exact_mod_cast this
    have hne : ((M - 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden
    rw [add_div, div_self hne]
  have h2 : (((M + 1 : ℕ) : ℝ) / ((M - 5 : ℕ) : ℝ)) =
      1 + (6 : ℝ) / ((M - 5 : ℕ) : ℝ) := by
    have hA : (5 : ℕ) ≤ M := by omega
    have hcast : (((M + 1 : ℕ) : ℝ)) = ((M - 5 : ℕ) : ℝ) + 6 := by
      rw [Nat.cast_sub hA]; push_cast; ring
    rw [hcast]
    have hden : (0 : ℝ) < ((M - 5 : ℕ) : ℝ) := by
      have : 0 < M - 5 := by omega
      exact_mod_cast this
    have hne : ((M - 5 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden
    rw [add_div, div_self hne]
  have hx1nonneg : 0 ≤ (4 : ℝ) / ((M - 3 : ℕ) : ℝ) := by positivity
  have hx2nonneg : 0 ≤ (6 : ℝ) / ((M - 5 : ℕ) : ℝ) := by positivity
  have hb1 : (((M + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ)) ^ 78 ≤ 10 / 9 := by
    rw [h1]
    have hy : (78 : ℝ) * ((4 : ℝ) / ((M - 3 : ℕ) : ℝ)) ≤ 1 / 10 := by
      have hden : (0 : ℝ) < ((M - 3 : ℕ) : ℝ) := by
        have : 0 < M - 3 := by omega
        exact_mod_cast this
      rw [mul_div_assoc']
      apply (div_le_iff₀ hden).mpr
      have hMreal : (4000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hcast : ((M - 3 : ℕ) : ℝ) = (M : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ M)]; norm_num
      nlinarith
    have h1le : (1 : ℝ) ≤ 1 + (4 : ℝ) / ((M - 3 : ℕ) : ℝ) := by linarith
    calc (1 + (4 : ℝ) / ((M - 3 : ℕ) : ℝ)) ^ 78
        ≤ Real.exp (78 * ((4 : ℝ) / ((M - 3 : ℕ) : ℝ))) :=
          one_add_pow_le_exp_h7x4 _ hx1nonneg 78
      _ ≤ 1 / (1 - (1 / 10)) := by
          have hy0 : 0 ≤ (78 : ℝ) * ((4 : ℝ) / ((M - 3 : ℕ) : ℝ)) := by positivity
          have hy1 : (78 : ℝ) * ((4 : ℝ) / ((M - 3 : ℕ) : ℝ)) < 1 := by linarith [hy]
          calc Real.exp (78 * ((4 : ℝ) / ((M - 3 : ℕ) : ℝ)))
              ≤ 1 / (1 - (78 * ((4 : ℝ) / ((M - 3 : ℕ) : ℝ)))) :=
                exp_le_inv_one_sub_h7x4 hy0 hy1
            _ ≤ 1 / (1 - (1 / 10)) := by
                apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 10)
                linarith [hy]
      _ = 10 / 9 := by norm_num
  have hb2 : (((M + 1 : ℕ) : ℝ) / ((M - 5 : ℕ) : ℝ)) ^ 4 ≤ 10 / 9 := by
    rw [h2]
    have hy : (4 : ℝ) * ((6 : ℝ) / ((M - 5 : ℕ) : ℝ)) ≤ 1 / 10 := by
      have hden : (0 : ℝ) < ((M - 5 : ℕ) : ℝ) := by
        have : 0 < M - 5 := by omega
        exact_mod_cast this
      rw [mul_div_assoc']
      apply (div_le_iff₀ hden).mpr
      have hMreal : (4000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hcast : ((M - 5 : ℕ) : ℝ) = (M : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega : 5 ≤ M)]; norm_num
      nlinarith
    calc (1 + (6 : ℝ) / ((M - 5 : ℕ) : ℝ)) ^ 4
        ≤ Real.exp (4 * ((6 : ℝ) / ((M - 5 : ℕ) : ℝ))) :=
          one_add_pow_le_exp_h7x4 _ hx2nonneg 4
      _ ≤ 1 / (1 - (1 / 10)) := by
          have hy0 : 0 ≤ (4 : ℝ) * ((6 : ℝ) / ((M - 5 : ℕ) : ℝ)) := by positivity
          have hy1 : (4 : ℝ) * ((6 : ℝ) / ((M - 5 : ℕ) : ℝ)) < 1 := by linarith [hy]
          calc Real.exp (4 * ((6 : ℝ) / ((M - 5 : ℕ) : ℝ)))
              ≤ 1 / (1 - (4 * ((6 : ℝ) / ((M - 5 : ℕ) : ℝ)))) :=
                exp_le_inv_one_sub_h7x4 hy0 hy1
            _ ≤ 1 / (1 - (1 / 10)) := by
                apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 10)
                linarith [hy]
      _ = 10 / 9 := by norm_num
  calc (((M + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ)) ^ 78 *
        (((M + 1 : ℕ) : ℝ) / ((M - 5 : ℕ) : ℝ)) ^ 4
      ≤ (10 / 9) * (10 / 9) := by
        exact mul_le_mul hb1 hb2 (pow_nonneg (by positivity) _) (by norm_num)
    _ ≤ 5 / 4 := by norm_num

private theorem nat_div2_ge_h7x4 (M : ℕ) (hM : 6 ≤ M) :
    ((M - 5 : ℕ) : ℝ) ≤ 2 * (((M - 4) / 2 : ℕ) : ℝ) := by
  have hdiv : (M - 4) / 2 * 2 + (M - 4) % 2 = M - 4 := by
    have := Nat.div_add_mod (M - 4) 2
    omega
  have hmod : (M - 4) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hnat : M - 5 ≤ (M - 4) / 2 * 2 := by omega
  have hreal : ((M - 5 : ℕ) : ℝ) ≤ (((M - 4) / 2 * 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith


private theorem nat_mod3_eq_zmod_h7x4 (m n : ℕ) :
    m % 3 = n % 3 ↔ (m : ZMod 3) = (n : ZMod 3) := by
  constructor
  · intro h
    rw [← ZMod.natCast_mod m 3, ← ZMod.natCast_mod n 3, h]
  · intro h
    rw [← ZMod.natCast_mod m 3, ← ZMod.natCast_mod n 3] at h
    have hm : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hn : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases m % 3 <;> interval_cases n % 3 <;>
      first | rfl | (exfalso; revert h; decide)

private theorem T_card_same_h7x4 (a : ZMod 3) :
    ((Finset.univ : Finset (ZMod 3)).filter
      (fun z : ZMod 3 => a - z ≠ 2 ∧ a - z ≠ 2)).card = 2 := by
  revert a
  decide +kernel

private theorem T_card_diff_h7x4 (a b : ZMod 3) (hab : a ≠ b) :
    ((Finset.univ : Finset (ZMod 3)).filter
      (fun z : ZMod 3 => a - z ≠ 2 ∧ b - z ≠ 2)).card = 1 := by
  revert a b
  decide +kernel

private theorem shift_cast_le_h7x4 (n : ℕ) (hn : 3 ≤ n)
    (v : Fin 82 → Fin (⌊L n⌋₊ + 1)) :
    ((∑ j : Fin 82, (2 : ℤ) ^ (v j).val : ℤ) : ℝ) ≤
      82 * ((n : ℝ) / Real.log n) := by
  have hM : (2 : ℝ) ^ ⌊L n⌋₊ ≤ (n : ℝ) / Real.log n := two_pow_floor_L_le_h7x4 n hn
  have hsum : ((∑ j : Fin 82, (2 : ℤ) ^ (v j).val : ℤ) : ℝ) =
      ∑ j : Fin 82, (2 : ℝ) ^ (v j).val := by
    push_cast
    rfl
  rw [hsum]
  calc ∑ j : Fin 82, (2 : ℝ) ^ (v j).val
      ≤ ∑ _j : Fin 82, (2 : ℝ) ^ ⌊L n⌋₊ := by
        apply Finset.sum_le_sum
        intro j hj
        apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hlt := (v j).isLt
        omega
    _ = 82 * (2 : ℝ) ^ ⌊L n⌋₊ := by simp
    _ ≤ 82 * ((n : ℝ) / Real.log n) := by
        exact mul_le_mul_of_nonneg_left hM (by norm_num)

private theorem hcast_zmod_sum_h7x4 (v : Fin 82 → Fin (⌊L n₁⌋₊ + 1)) :
    (((∑ j : Fin 82, (2 : ℤ) ^ (v j).val : ℤ) : ZMod 3)) =
      ∑ j : Fin 82, (2 : ZMod 3) ^ (v j).val := by
  push_cast
  rfl


private theorem real_bound_common_h7x4 (M c : ℕ) (hM : 4000 ≤ M) :
    ((c : ℝ) / 20) * ((M + 1 : ℕ) : ℝ) ^ 82 ≤
      ((c : ℝ) * ((M - 3 : ℕ) : ℝ) ^ 78) *
        ((((M - 4) / 2 : ℕ) : ℝ) ^ 4) := by
  have hc : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hM3pos : (0 : ℝ) < ((M - 3 : ℕ) : ℝ) := by
    have : 0 < M - 3 := by omega
    exact_mod_cast this
  have hM5pos : (0 : ℝ) < ((M - 5 : ℕ) : ℝ) := by
    have : 0 < M - 5 := by omega
    exact_mod_cast this
  have hM3ne : ((M - 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt hM3pos
  have hM5ne : ((M - 5 : ℕ) : ℝ) ≠ 0 := ne_of_gt hM5pos
  have hratio := ratio_product_le_h7x4 M hM
  have hprodpos : 0 ≤ (((M - 3 : ℕ) : ℝ) ^ 78 * ((M - 5 : ℕ) : ℝ) ^ 4) := by positivity
  have hmult := mul_le_mul_of_nonneg_right hratio hprodpos
  have hpoweq :
      ((((M + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ)) ^ 78 *
        (((M + 1 : ℕ) : ℝ) / ((M - 5 : ℕ) : ℝ)) ^ 4) *
        (((M - 3 : ℕ) : ℝ) ^ 78 * ((M - 5 : ℕ) : ℝ) ^ 4) =
      ((M + 1 : ℕ) : ℝ) ^ 82 := by
    rw [div_pow, div_pow]
    field_simp [hM3ne, hM5ne]
  rw [hpoweq] at hmult
  have hpow : ((M + 1 : ℕ) : ℝ) ^ 82 ≤
      (5 / 4 : ℝ) * (((M - 3 : ℕ) : ℝ) ^ 78 * ((M - 5 : ℕ) : ℝ) ^ 4) := by
    linarith
  have hKge : ((M - 5 : ℕ) : ℝ) / 2 ≤ (((M - 4) / 2 : ℕ) : ℝ) := by
    have h := nat_div2_ge_h7x4 M (by omega)
    linarith
  have hKnonneg : (0 : ℝ) ≤ (((M - 4) / 2 : ℕ) : ℝ) := by positivity
  have hK4 : (((M - 5 : ℕ) : ℝ) / 2) ^ 4 ≤ ((((M - 4) / 2 : ℕ) : ℝ)) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity) hKge
  have hstep1 : (((c : ℝ) / 20) * ((M + 1 : ℕ) : ℝ) ^ 82) ≤
      ((c : ℝ) / 20) * ((5 / 4 : ℝ) *
        (((M - 3 : ℕ) : ℝ) ^ 78 * ((M - 5 : ℕ) : ℝ) ^ 4)) := by
    apply mul_le_mul_of_nonneg_left hpow (by positivity)
  have hstep2 : ((c : ℝ) / 20) * ((5 / 4 : ℝ) *
        (((M - 3 : ℕ) : ℝ) ^ 78 * ((M - 5 : ℕ) : ℝ) ^ 4)) =
      (((c : ℝ) * ((M - 3 : ℕ) : ℝ) ^ 78) *
        ((((M - 5 : ℕ) : ℝ) / 2) ^ 4)) := by
    ring_nf
  have hstep3 : (((c : ℝ) * ((M - 3 : ℕ) : ℝ) ^ 78) *
        ((((M - 5 : ℕ) : ℝ) / 2) ^ 4)) ≤
      ((c : ℝ) * ((M - 3 : ℕ) : ℝ) ^ 78) *
        ((((M - 4) / 2 : ℕ) : ℝ) ^ 4) := by
    apply mul_le_mul_of_nonneg_left hK4
    positivity
  linarith


private theorem residual_ge_two_of_big_h7x4
    (n₁ n₂ : ℕ) (hn₂ : 16 ≤ n₂) (hlt : n₂ < n₁)
    (hbig : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ (n₂ : ℝ) / 2)
    (ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1)) :
    2 ≤ (n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val ∧
      2 ≤ (n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val := by
  have hn₁3 : 3 ≤ n₁ := by omega
  have hbound := shift_cast_le_h7x4 n₁ hn₁3 ν
  have hh : ((∑ j : Fin 82, (2 : ℤ) ^ (ν j).val : ℤ) : ℝ) ≤ (n₂ : ℝ) / 2 :=
    hbound.trans hbig
  have hsumcast : ((∑ j : Fin 82, (2 : ℤ) ^ (ν j).val : ℤ) : ℝ) =
      ∑ j : Fin 82, (2 : ℝ) ^ (ν j).val := by
    push_cast
    rfl
  have hh' : (∑ j : Fin 82, (2 : ℝ) ^ (ν j).val) ≤ (n₂ : ℝ) / 2 := by
    rwa [← hsumcast]
  have hn₂r : (4 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : (4 : ℕ) ≤ n₂)
  have hn₁n₂ : (n₂ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hlt.le
  constructor
  · have hcast : ((2 : ℤ) : ℝ) ≤ (((n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  · have hcast : ((2 : ℤ) : ℝ) ≤ (((n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast

private theorem count_filter_lower_core_h7x4
    (n₁ n₂ : ℕ) (hn₂ : 16 ≤ n₂) (hlt : n₂ < n₁)
    (hM : 4000 ≤ ⌊L n₁⌋₊)
    (hbig : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ (n₂ : ℝ) / 2)
    (T : Finset (ZMod 3))
    (hT : ∀ z : ZMod 3, z ∈ T ↔ (n₁ : ZMod 3) - z ≠ 2 ∧ (n₂ : ZMod 3) - z ≠ 2) :
    (5 * T.card) * (⌊L n₁⌋₊ - 3) ^ 78 * (((⌊L n₁⌋₊ - 4) / 2) ^ 4) ≤
      ((Finset.univ : Finset (Fin 82 → Fin (⌊L n₁⌋₊ + 1))).filter
        (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card := by
  classical
  let M := ⌊L n₁⌋₊
  have hM8 : 8 ≤ M := by omega
  let K := (M - 4) / 2
  obtain ⟨E, O, hEsub, hOsub, hEcard, hOcard⟩ := even_odd_subsets_h7x4 M hM8
  have hEK : K ≤ E.card := by omega
  have hOK : K ≤ O.card := by omega
  let A : Finset (Fin 82 → Fin (M + 1)) :=
    (Finset.univ : Finset (Fin 82 → Fin (M + 1))).filter
      (fun f : Fin 82 → Fin (M + 1) =>
        (∀ j, 4 ≤ (f j).val) ∧
        (∑ j : Fin 82, (2 : ZMod 3) ^ (f j).val) ∈ T)
  have hfull := full_count_lower_h7x4 M K hM8 E O hEsub hOsub hEK hOK T
  -- Show the leaf filter equals A.
  have hfilter_eq :
      ((Finset.univ : Finset (Fin 82 → Fin (⌊L n₁⌋₊ + 1))).filter
        (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)) = A := by
    apply Finset.filter_congr
    intro ν hν
    constructor
    · rintro ⟨hν4, hr1, hr2, hm1, hm2⟩
      refine ⟨hν4, ?_⟩
      apply (hT ((∑ j : Fin 82, (2 : ZMod 3) ^ (ν j).val))).mpr
      constructor
      · intro heq
        have hcast := hcast_zmod_sum_h7x4 ν
        have hz : (((n₁ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val : ℤ) : ZMod 3) = 2 := by
          rw [Int.cast_sub, hcast]
          have hn1cast : ((n₁ : ℤ) : ZMod 3) = (n₁ : ZMod 3) := by norm_num
          rw [hn1cast]
          -- from heq: (n1:ZMod3) - hZ =2
          convert heq using 2 <;> ring
        have hm := (int_mod3_eq_two_iff_zmod_h7x4 _).mpr hz
        exact hm1 hm
      · intro heq
        have hcast := hcast_zmod_sum_h7x4 ν
        have hz : (((n₂ : ℤ) - ∑ j : Fin 82, (2 : ℤ) ^ (ν j).val : ℤ) : ZMod 3) = 2 := by
          rw [Int.cast_sub, hcast]
          have hn2cast : ((n₂ : ℤ) : ZMod 3) = (n₂ : ZMod 3) := by norm_num
          rw [hn2cast]
          convert heq using 2 <;> ring
        have hm := (int_mod3_eq_two_iff_zmod_h7x4 _).mpr hz
        exact hm2 hm
    · rintro ⟨hν4, hTmem⟩
      have hresp := residual_ge_two_of_big_h7x4 n₁ n₂ hn₂ hlt hbig ν
      have hmods := (hT ((∑ j : Fin 82, (2 : ZMod 3) ^ (ν j).val))).mp hTmem
      refine ⟨hν4, hresp.1, hresp.2, ?_, ?_⟩
      · by_contra hm
        have hz := (int_mod3_eq_two_iff_zmod_h7x4 _).mp hm
        have hcast := hcast_zmod_sum_h7x4 ν
        rw [Int.cast_sub, hcast] at hz
        have hn1cast : ((n₁ : ℤ) : ZMod 3) = (n₁ : ZMod 3) := by norm_num
        rw [hn1cast] at hz
        have : (n₁ : ZMod 3) - ∑ j : Fin 82, (2 : ZMod 3) ^ (ν j).val = 2 := by
          convert hz using 2 <;> ring
        exact hmods.1 this
      · by_contra hm
        have hz := (int_mod3_eq_two_iff_zmod_h7x4 _).mp hm
        have hcast := hcast_zmod_sum_h7x4 ν
        rw [Int.cast_sub, hcast] at hz
        have hn2cast : ((n₂ : ℤ) : ZMod 3) = (n₂ : ZMod 3) := by norm_num
        rw [hn2cast] at hz
        have : (n₂ : ZMod 3) - ∑ j : Fin 82, (2 : ZMod 3) ^ (ν j).val = 2 := by
          convert hz using 2 <;> ring
        exact hmods.2 this
  rw [hfilter_eq]
  exact hfull


private theorem count_prep_h7x4 (C : ℝ) :
    ∃ NL Nlog : ℕ, (∀ n ≥ NL, (4000 : ℝ) ≤ L n) ∧
      (∀ n ≥ Nlog, max (2 : ℝ) (164 * C) ≤ Real.log n) := by
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.mp
    (tendsto_L_atTop.eventually (Filter.eventually_ge_atTop (4000 : ℝ)))
  have hlogT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nlog, hNlog⟩ := Filter.eventually_atTop.mp
    (hlogT.eventually (Filter.eventually_ge_atTop (max (2 : ℝ) (164 * C))))
  exact ⟨NL, Nlog, hNL, hNlog⟩

private theorem count_leaf_bound_h7x4 (M : ℕ) (hM : 4000 ≤ M) (c k : ℕ)
    (hc : c = 5 * k) (hk : k = 1 ∨ k = 2) (Lval : ℝ)
    (hL0 : 0 ≤ Lval) (hLM : Lval < (M + 1 : ℕ)) :
    (if k = 1 then (1 / 4 : ℝ) else (1 / 2 : ℝ)) * Lval ^ 82 ≤
      ((5 * k : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ) ^ 78 *
        ((((M - 4) / 2 : ℕ) : ℝ) ^ 4) := by
  have hbase := real_bound_common_h7x4 M (5 * k) hM
  have hpowL : Lval ^ 82 ≤ ((M + 1 : ℕ) : ℝ) ^ 82 := by
    apply pow_le_pow_left₀ hL0
    exact_mod_cast (le_of_lt hLM)
  have hnonneg : (0 : ℝ) ≤ ((5 * k : ℕ) : ℝ) := by positivity
  have hf : (if k = 1 then (1 / 4 : ℝ) else (1 / 2 : ℝ)) =
      ((5 * k : ℕ) : ℝ) / 20 := by
    rcases hk with hk | hk <;> subst k <;> norm_num
  rw [hf]
  calc (((5 * k : ℕ) : ℝ) / 20) * Lval ^ 82
      ≤ (((5 * k : ℕ) : ℝ) / 20) * ((M + 1 : ℕ) : ℝ) ^ 82 := by
        apply mul_le_mul_of_nonneg_left hpowL (by positivity)
    _ ≤ ((5 * k : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ) ^ 78 *
          ((((M - 4) / 2 : ℕ) : ℝ) ^ 4) := hbase

private theorem count_leaf_proof_same_h7x4 (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 = n₂ % 3 →
      (1 / 2 : ℝ) * L n₁ ^ 82 ≤
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
  classical
  obtain ⟨NL, Nlog, hNL, hNlog⟩ := count_prep_h7x4 C
  refine ⟨max (max NL Nlog) 16, ?_⟩
  intro n₁ n₂ ho₁ ho₂ hn hlt hratio hsame
  have hNLn : NL ≤ n₁ := by
    have h1 : NL ≤ max (max NL Nlog) 16 := by
      exact le_trans (le_max_left NL Nlog) (le_max_left _ _)
    exact le_trans (le_trans h1 hn) hlt.le
  have hNlogn : Nlog ≤ n₂ := by
    have h1 : Nlog ≤ max (max NL Nlog) 16 :=
      le_trans (le_max_right NL Nlog) (le_max_left _ _)
    exact le_trans h1 hn
  have hn₂16 : 16 ≤ n₂ := le_trans (le_max_right _ _) hn
  have hn₁n₂ : n₂ ≤ n₁ := hlt.le
  have hLbig : (4000 : ℝ) ≤ L n₁ := hNL n₁ hNLn
  have hlog₂ : max (2 : ℝ) (164 * C) ≤ Real.log n₂ := hNlog n₂ hNlogn
  have hn₂pos_nat : 0 < n₂ := by omega
  have hn₂pos : (0 : ℝ) < n₂ := by exact_mod_cast hn₂pos_nat
  have hn₁pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have hlogmono : Real.log n₂ ≤ Real.log n₁ :=
    Real.log_le_log hn₂pos (by exact_mod_cast hn₁n₂)
  have hlog₁ : max (2 : ℝ) (164 * C) ≤ Real.log n₁ := le_trans hlog₂ hlogmono
  have hlogpos₁ : 0 < Real.log n₁ := by linarith [le_max_left (2 : ℝ) (164 * C)]
  have hCpos : 0 < C := by linarith
  have hbig : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ (n₂ : ℝ) / 2 := by
    have h1 : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ 82 * ((C * n₂) / Real.log n₁) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hlogpos₁.le
      linarith [hratio]
    have hlogC : 164 * C ≤ Real.log n₁ := le_trans (le_max_right _ _) hlog₁
    have h2 : 82 * ((C * n₂) / Real.log n₁) ≤ (n₂ : ℝ) / 2 := by
      rw [mul_div_assoc']
      have hmul : 82 * (C * n₂) ≤ (n₂ / 2) * Real.log n₁ := by
        nlinarith [hlogC, hn₂pos]
      exact (div_le_iff₀ hlogpos₁).mpr (by linarith [hmul])
    exact le_trans h1 h2
  have hn₁3 : 3 ≤ n₁ := by omega
  have hL0 : 0 ≤ L n₁ := by linarith
  have hM : 4000 ≤ ⌊L n₁⌋₊ := by
    apply (Nat.le_floor_iff hL0).mpr
    exact_mod_cast hLbig
  let T : Finset (ZMod 3) :=
    (Finset.univ : Finset (ZMod 3)).filter
      (fun z : ZMod 3 => (n₁ : ZMod 3) - z ≠ 2 ∧ (n₂ : ZMod 3) - z ≠ 2)
  have hcastsame : (n₁ : ZMod 3) = (n₂ : ZMod 3) :=
    (nat_mod3_eq_zmod_h7x4 n₁ n₂).mp hsame
  have hTcard : T.card = 2 := by
    have hTeq : T = (Finset.univ : Finset (ZMod 3)).filter
        (fun z : ZMod 3 => (n₁ : ZMod 3) - z ≠ 2 ∧ (n₁ : ZMod 3) - z ≠ 2) := by
      ext z
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcastsame]
    rw [hTeq]
    exact T_card_same_h7x4 (n₁ : ZMod 3)
  have hT : ∀ z : ZMod 3, z ∈ T ↔ (n₁ : ZMod 3) - z ≠ 2 ∧ (n₂ : ZMod 3) - z ≠ 2 := by
    intro z; simp [T]
  have hcore := count_filter_lower_core_h7x4 n₁ n₂ hn₂16 hlt hM hbig T hT
  rw [hTcard] at hcore
  have hcoreR : ((5 * 2 : ℕ) * (⌊L n₁⌋₊ - 3) ^ 78 *
      (((⌊L n₁⌋₊ - 4) / 2) ^ 4) : ℕ) ≤
      ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℕ) := by
    simpa using hcore
  have hcoreR' : ((5 * 2 : ℕ) : ℝ) * (((⌊L n₁⌋₊ - 3 : ℕ)) : ℝ) ^ 78 *
      ((((⌊L n₁⌋₊ - 4) / 2 : ℕ)) : ℝ) ^ 4 ≤
      ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
    exact_mod_cast hcoreR
  have hLM : L n₁ < (((⌊L n₁⌋₊ + 1 : ℕ)) : ℝ) := by
    have := Nat.lt_floor_add_one (L n₁)
    push_cast
    exact this
  have hbound := count_leaf_bound_h7x4 ⌊L n₁⌋₊ hM 10 2 rfl (Or.inr rfl)
    (L n₁) hL0 hLM
  have hbound' : (1 / 2 : ℝ) * L n₁ ^ 82 ≤
      ((5 * 2 : ℕ) : ℝ) * ((⌊L n₁⌋₊ - 3 : ℕ) : ℝ) ^ 78 *
        ((((⌊L n₁⌋₊ - 4) / 2 : ℕ) : ℝ) ^ 4) := by
    simpa using hbound
  exact le_trans hbound' hcoreR'

private theorem count_leaf_proof_diff_h7x4 (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 ≠ n₂ % 3 →
      (1 / 4 : ℝ) * L n₁ ^ 82 ≤
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
  classical
  obtain ⟨NL, Nlog, hNL, hNlog⟩ := count_prep_h7x4 C
  refine ⟨max (max NL Nlog) 16, ?_⟩
  intro n₁ n₂ ho₁ ho₂ hn hlt hratio hsame
  have hNLn : NL ≤ n₁ := by
    have h1 : NL ≤ max (max NL Nlog) 16 := by
      exact le_trans (le_max_left NL Nlog) (le_max_left _ _)
    exact le_trans (le_trans h1 hn) hlt.le
  have hNlogn : Nlog ≤ n₂ := by
    have h1 : Nlog ≤ max (max NL Nlog) 16 :=
      le_trans (le_max_right NL Nlog) (le_max_left _ _)
    exact le_trans h1 hn
  have hn₂16 : 16 ≤ n₂ := le_trans (le_max_right _ _) hn
  have hn₁n₂ : n₂ ≤ n₁ := hlt.le
  have hLbig : (4000 : ℝ) ≤ L n₁ := hNL n₁ hNLn
  have hlog₂ : max (2 : ℝ) (164 * C) ≤ Real.log n₂ := hNlog n₂ hNlogn
  have hn₂pos_nat : 0 < n₂ := by omega
  have hn₂pos : (0 : ℝ) < n₂ := by exact_mod_cast hn₂pos_nat
  have hn₁pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have hlogmono : Real.log n₂ ≤ Real.log n₁ :=
    Real.log_le_log hn₂pos (by exact_mod_cast hn₁n₂)
  have hlog₁ : max (2 : ℝ) (164 * C) ≤ Real.log n₁ := le_trans hlog₂ hlogmono
  have hlogpos₁ : 0 < Real.log n₁ := by linarith [le_max_left (2 : ℝ) (164 * C)]
  have hCpos : 0 < C := by linarith
  have hbig : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ (n₂ : ℝ) / 2 := by
    have h1 : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ 82 * ((C * n₂) / Real.log n₁) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hlogpos₁.le
      linarith [hratio]
    have hlogC : 164 * C ≤ Real.log n₁ := le_trans (le_max_right _ _) hlog₁
    have h2 : 82 * ((C * n₂) / Real.log n₁) ≤ (n₂ : ℝ) / 2 := by
      rw [mul_div_assoc']
      have hmul : 82 * (C * n₂) ≤ (n₂ / 2) * Real.log n₁ := by
        nlinarith [hlogC, hn₂pos]
      exact (div_le_iff₀ hlogpos₁).mpr (by linarith [hmul])
    exact le_trans h1 h2
  have hn₁3 : 3 ≤ n₁ := by omega
  have hL0 : 0 ≤ L n₁ := by linarith
  have hM : 4000 ≤ ⌊L n₁⌋₊ := by
    apply (Nat.le_floor_iff hL0).mpr
    exact_mod_cast hLbig
  let T : Finset (ZMod 3) :=
    (Finset.univ : Finset (ZMod 3)).filter
      (fun z : ZMod 3 => (n₁ : ZMod 3) - z ≠ 2 ∧ (n₂ : ZMod 3) - z ≠ 2)
  have hnecast : (n₁ : ZMod 3) ≠ (n₂ : ZMod 3) := by
    intro heq
    exact hsame ((nat_mod3_eq_zmod_h7x4 n₁ n₂).mpr heq)
  have hTcard : T.card = 1 := by
    exact T_card_diff_h7x4 (n₁ : ZMod 3) (n₂ : ZMod 3) hnecast
  have hT : ∀ z : ZMod 3, z ∈ T ↔ (n₁ : ZMod 3) - z ≠ 2 ∧ (n₂ : ZMod 3) - z ≠ 2 := by
    intro z; simp [T]
  have hcore := count_filter_lower_core_h7x4 n₁ n₂ hn₂16 hlt hM hbig T hT
  rw [hTcard] at hcore
  have hcoreR : ((5 * 1 : ℕ) * (⌊L n₁⌋₊ - 3) ^ 78 *
      (((⌊L n₁⌋₊ - 4) / 2) ^ 4) : ℕ) ≤
      ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℕ) := by
    simpa using hcore
  have hcoreR' : ((5 * 1 : ℕ) : ℝ) * (((⌊L n₁⌋₊ - 3 : ℕ)) : ℝ) ^ 78 *
      ((((⌊L n₁⌋₊ - 4) / 2 : ℕ)) : ℝ) ^ 4 ≤
      ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
    exact_mod_cast hcoreR
  have hLM : L n₁ < (((⌊L n₁⌋₊ + 1 : ℕ)) : ℝ) := by
    have := Nat.lt_floor_add_one (L n₁)
    push_cast
    exact this
  have hbound := count_leaf_bound_h7x4 ⌊L n₁⌋₊ hM 5 1 rfl (Or.inl rfl)
    (L n₁) hL0 hLM
  have hbound' : (1 / 4 : ℝ) * L n₁ ^ 82 ≤
      ((5 * 1 : ℕ) : ℝ) * ((⌊L n₁⌋₊ - 3 : ℕ) : ℝ) ^ 78 *
        ((((⌊L n₁⌋₊ - 4) / 2 : ℕ) : ℝ) ^ 4) := by
    simpa using hbound
  exact le_trans hbound' hcoreR'



/-- LEAF: counting step on the branch where n₁ and n₂ are congruent modulo three.
For every C above one and all sufficiently large ordered odd pairs with n₁ at most
C times n₂, the number of exponent tuples with every entry at least four, both
residuals at least two and both residuals avoiding the class two modulo three is
at least one half of L n₁ to the power 82. -/
theorem admissible_tuple_count_same_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 = n₂ % 3 →
      (1 / 2 : ℝ) * L n₁ ^ 82 ≤
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
  exact count_leaf_proof_same_h7x4 C hC

/-- LEAF: counting step on the branch where n₁ and n₂ are congruent to different
classes modulo three. For every C above one and all sufficiently large ordered odd
pairs with n₁ at most C times n₂, the number of exponent tuples with every entry at
least four, both residuals at least two and both residuals avoiding the class two
modulo three is at least one quarter of L n₁ to the power 82. -/
theorem admissible_tuple_count_diff_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 ≠ n₂ % 3 →
      (1 / 4 : ℝ) * L n₁ ^ 82 ≤
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
  exact count_leaf_proof_diff_h7x4 C hC

/-- LEAF: averaging step on the branch where n₁ and n₂ are congruent modulo three.
For every C above one and all sufficiently large ordered odd pairs with that
congruence and n₁ at most C times n₂, the singular series product mass is at least
566388 over 50000 times the number of admissible exponent tuples. -/
theorem admissible_mass_sum_same_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 = n₂ % 3 →
      (566388 / 50000 : ℝ) *
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) ≤
        singularMass n₁ n₂ := by
  sorry

/-- LEAF: averaging step on the branch where n₁ and n₂ are congruent to different
classes modulo three. For every C above one and all sufficiently large ordered odd
pairs with that separation and n₁ at most C times n₂, the singular series product
mass is at least 566388 over 25000 times the number of admissible exponent tuples. -/
theorem admissible_mass_sum_diff_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 ≠ n₂ % 3 →
      (566388 / 25000 : ℝ) *
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) ≤
        singularMass n₁ n₂ := by
  sorry

/-- The target statement averaged_singular_mass assembled from the four leaf
estimates by splitting on the congruence of n₁ and n₂ modulo three. -/
theorem averaged_singular_mass_split (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      (566388 / 100000 : ℝ) * L n₁ ^ 82 ≤ singularMass n₁ n₂ := by
  obtain ⟨N₁, h₁⟩ := admissible_tuple_count_same_residue_v9r3p C hC
  obtain ⟨N₂, h₂⟩ := admissible_tuple_count_diff_residue_v9r3p C hC
  obtain ⟨N₃, h₃⟩ := admissible_mass_sum_same_residue_v9r3p C hC
  obtain ⟨N₄, h₄⟩ := admissible_mass_sum_diff_residue_v9r3p C hC
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro n₁ n₂ ho₁ ho₂ hn hlt hratio
  have hN₁ : N₁ ≤ n₂ :=
    le_trans (le_max_left N₁ N₂)
      (le_trans (le_max_left (max N₁ N₂) (max N₃ N₄)) hn)
  have hN₂ : N₂ ≤ n₂ :=
    le_trans (le_max_right N₁ N₂)
      (le_trans (le_max_left (max N₁ N₂) (max N₃ N₄)) hn)
  have hN₃ : N₃ ≤ n₂ :=
    le_trans (le_max_left N₃ N₄)
      (le_trans (le_max_right (max N₁ N₂) (max N₃ N₄)) hn)
  have hN₄ : N₄ ≤ n₂ :=
    le_trans (le_max_right N₃ N₄)
      (le_trans (le_max_right (max N₁ N₂) (max N₃ N₄)) hn)
  by_cases hsame : n₁ % 3 = n₂ % 3
  · have hcnt := h₁ n₁ n₂ ho₁ ho₂ hN₁ hlt hratio hsame
    have hav := h₃ n₁ n₂ ho₁ ho₂ hN₃ hlt hratio hsame
    have hmul := mul_le_mul_of_nonneg_left hcnt
      (by norm_num : (0 : ℝ) ≤ 566388 / 50000)
    calc
      (566388 / 100000 : ℝ) * L n₁ ^ 82
          = (566388 / 50000 : ℝ) * ((1 / 2 : ℝ) * L n₁ ^ 82) := by ring
      _ ≤ (566388 / 50000 : ℝ) *
            ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
              (∀ j, 4 ≤ (ν j).val) ∧
              2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
              ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := hmul
      _ ≤ singularMass n₁ n₂ := hav
  · have hcnt := h₂ n₁ n₂ ho₁ ho₂ hN₂ hlt hratio hsame
    have hav := h₄ n₁ n₂ ho₁ ho₂ hN₄ hlt hratio hsame
    have hmul := mul_le_mul_of_nonneg_left hcnt
      (by norm_num : (0 : ℝ) ≤ 566388 / 25000)
    calc
      (566388 / 100000 : ℝ) * L n₁ ^ 82
          = (566388 / 25000 : ℝ) * ((1 / 4 : ℝ) * L n₁ ^ 82) := by ring
      _ ≤ (566388 / 25000 : ℝ) *
            ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
              (∀ j, 4 ≤ (ν j).val) ∧
              2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
              ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := hmul
      _ ≤ singularMass n₁ n₂ := hav

end LeanLab.Hathi2021.Decomp570a

#print axioms LeanLab.Hathi2021.Decomp570a.averaged_singular_mass_split

import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016.RelativeRoth

/-- The averaging argument of Varnavides in Green and Tao, page 161. -/
private theorem dense_set_pairs (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], K ≤ p →
      ∀ A : Finset (ZMod p), δ*p ≤ A.card →
      c*(p:ℝ)^2 ≤ ((Finset.univ.filter (fun v : ZMod p × ZMod p =>
        v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)).card : ℝ) := by
  let K := max 1 (cornersTheoremBound ((δ/2)/3))
  have hk : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hkr : (0:ℝ) < K := by exact_mod_cast hk
  refine ⟨δ/(2*(K:ℝ)^2),by positivity,K,?_⟩
  intro p inst hK A hA
  let T := ZMod p × ZMod p
  let w (v : T) (i : ℕ) : ZMod p := v.1 + i*v.2
  let S (v : T) := (range K).filter (fun i => w v i ∈ A)
  let G := univ.filter (fun v : T => δ/2*K ≤ ((S v).card:ℝ))
  let P := univ.filter (fun v : T => v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)
  have htot : ∑ v : T, (S v).card = K*A.card*p := by
    simp only [S,card_filter]
    rw [sum_comm]
    have he (i : ℕ) : ∑ v : T, (if w v i ∈ A then 1 else 0 : ℕ) = A.card*p := by
      rw [Fintype.sum_prod_type]
      rw [sum_comm]
      have he' (d : ZMod p) : (∑ a : ZMod p, if a+(i:ZMod p)*d ∈ A then 1 else 0 : ℕ) = A.card := by
        calc _ = ∑ a : ZMod p, if a ∈ A then 1 else 0 :=
               Equiv.sum_comp (Equiv.addRight ((i:ZMod p)*d)) _
             _ = _ := by simp
      simp only [w, he',sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      exact Nat.mul_comm _ _
    simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
    ring
  have hG : δ/2*(p:ℝ)^2 ≤ G.card := by
    have hu (v : T) : ((S v).card:ℝ) ≤ (if v ∈ G then (K:ℝ) else 0) + δ/2*K := by
      split_ifs with h
      · have hS : (S v).card ≤ K := (card_filter_le _ _).trans_eq (card_range _)
        linarith [show ((S v).card:ℝ) ≤ K by exact_mod_cast hS, mul_nonneg hδ.le hkr.le]
      · have h' : ¬ δ/2*K ≤ ((S v).card:ℝ) := by simpa [G] using h
        linarith
    have H := sum_le_sum (s:=univ) (fun v _ => hu v)
    have heq : ∑ v : T, ((S v).card:ℝ) = (K:ℝ)*A.card*p := by exact_mod_cast htot
    rw [heq,sum_add_distrib] at H
    simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul] at H
    apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ hkr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hkr.le) (show 0 ≤ (p:ℝ) by positivity)
    simp only [T,Fintype.card_prod,ZMod.card,Nat.cast_mul] at H
    nlinarith [H]
  have hex (v : {v // v ∈ G}) : ∃ i j : Fin K, i ≠ j ∧
      (w v i,w v j) ∈ P := by
    have hn := roth_3ap_theorem_nat (δ/2) (by positivity) (le_max_right 1 _) (S v)
      (filter_subset _ _) (mem_filter.mp v.property).2
    unfold ThreeAPFree at hn
    push_neg at hn
    obtain ⟨i,hi,j,hj,l,hl,heq,hne⟩ := hn
    obtain ⟨hiK,hiA⟩ := mem_filter.mp hi
    obtain ⟨hjK,hjA⟩ := mem_filter.mp hj
    obtain ⟨_,hlA⟩ := mem_filter.mp hl
    refine ⟨⟨i,mem_range.mp hiK⟩,⟨j,mem_range.mp hjK⟩,fun h => hne (congrArg Fin.val h),mem_filter.mpr ⟨mem_univ _,hiA,hjA,?_⟩⟩
    have hcast : (i:ZMod p) + l = (j:ZMod p) + j := by simpa using congrArg (fun t : ℕ => (t:ZMod p)) heq
    have h : 2*w v j - w v i = w v l := by dsimp [w]; linear_combination -v.val.2 * hcast
    rwa [h]
  choose i j hij hmem using hex
  let E (v : {v // v ∈ G}) : {v // v ∈ P} × (Fin K × Fin K) :=
    (⟨(w v (i v), w v (j v)),hmem v⟩,i v,j v)
  have hE : Function.Injective E := by
    intro v v' hv
    have hi : i v = i v' := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.2.1) hv
    have hj : j v = j v' := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.2.2) hv
    have h1 : w v (i v) = w v' (i v') := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.1.val.1) hv
    have h2 : w v (j v) = w v' (j v') := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.1.val.2) hv
    rw [← hi] at h1; rw [← hj] at h2
    have hne : ((i v:ℕ):ZMod p) ≠ ((j v:ℕ):ZMod p) := by
      intro h
      apply hij v
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt ((i v).isLt.trans_le hK),ZMod.val_natCast_of_lt ((j v).isLt.trans_le hK)] using congrArg ZMod.val h
    have hprod : (((i v:ℕ):ZMod p) - ((j v:ℕ):ZMod p))*(v.val.2-v'.val.2) = 0 := by
      dsimp [w] at h1 h2
      linear_combination h1-h2
    have hd := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
    apply Subtype.ext
    apply Prod.ext _ hd
    dsimp [w] at h1
    rw [hd] at h1
    exact add_right_cancel h1
  have hcard := Fintype.card_le_of_injective E hE
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hcard
  have hc : (G.card:ℝ) ≤ (P.card:ℝ)*((K:ℝ)*K) := by exact_mod_cast hcard
  change _ ≤ (P.card:ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith


/-- Green and Tao, Theorem 5.1 on page 161. A bounded function of positive
mean on a sufficiently large prime cyclic group has positive normalized
three term progression count uniformly in the prime. -/
theorem dense_weighted_progressions (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], K ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → δ*p ≤ ∑ x, f x →
      c*(p:ℝ)^2 ≤ ∑ x, ∑ y, f x*f y*f (2*y-x) := by
  obtain ⟨c,hc,K,H⟩ := dense_set_pairs (δ/2) (by positivity)
  refine ⟨c*(δ/2)^3,by positivity,K,?_⟩
  intro p inst hp f hf hav
  let A := univ.filter (fun x => δ/2 ≤ f x)
  have hA : δ/2*(p:ℝ) ≤ A.card := by
    have hu x : f x ≤ (if x ∈ A then 1 else 0 : ℝ)+δ/2 := by
      by_cases h : x ∈ A
      · rw [if_pos h]; linarith [(hf x).2]
      · rw [if_neg h]; have h' : ¬ δ/2 ≤ f x := by simpa [A] using h
        linarith
    have hh := sum_le_sum (s:=univ) (fun x _ => hu x)
    rw [sum_add_distrib] at hh
    simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_one] at hh
    linarith
  have hpair := H p hp A hA
  let P := univ.filter (fun v : ZMod p × ZMod p => v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)
  let F (v : ZMod p × ZMod p) := f v.1*f v.2*f (2*v.2-v.1)
  have hsum : (δ/2)^3*P.card ≤ ∑ v, F v := by
    calc _ = ∑ _v ∈ P, (δ/2)^3 := by simp [mul_comm]
         _ ≤ ∑ v ∈ P, F v := by
           apply sum_le_sum
           intro v hv
           obtain ⟨hx,hy,hz⟩ := (mem_filter.mp hv).2
           have h1 := (mem_filter.mp hx).2
           have h2 := (mem_filter.mp hy).2
           have h3 := (mem_filter.mp hz).2
           dsimp [F]
           rw [pow_succ,sq]
           exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hf _).1) h3 (by positivity) (mul_nonneg (hf _).1 (hf _).1)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
           mul_nonneg (mul_nonneg (hf _).1 (hf _).1) (hf _).1)
  change c*(p:ℝ)^2 ≤ P.card at hpair
  rw [Fintype.sum_prod_type] at hsum
  dsimp [F] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hpair (show 0 ≤ (δ/2)^3 by positivity)]

#print axioms dense_weighted_progressions
end LeanLab.Teravainen2016.RelativeRoth

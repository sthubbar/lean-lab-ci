import LeanLab.Cai2002.Split306TwoParamF

/-
Split306TwoParamG: the HARD LEAF leaf306_abel_stieltjes_tp of Split306TwoParamF.lean split,
ROUTE BURST S4 burst-20261208, KEEP GOING after units S4-01 and S4-02.
Nathanson Theorem 9.5, BJS display 34. Here
* tail_telescope_tp306: for a finite set S of naturals, the sum over p in S with p ≥ u of
  g(p) times the product of 1 - g(q) over q in S below p equals the product over q below u minus
  the product over all of S. PROVED, induction on the largest element;
* leaf306_abel_weights_tp: the Abel summation and Riemann comparison for finite weights w_p ≥ 0
  with tail sums at most c (K log z / log u - 1), a LEAF of class MEDIUM with no sieve in it;
* leaf306_abel_stieltjes_tp_final306: the exact statement of leaf306_abel_stieltjes_tp, PROVED
  from them and display 29 at w = z.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- Telescoping of the weights g(p) V(p). PROVED by induction on the largest element. -/
theorem tail_telescope_tp306 (g : ℕ → ℝ) (u : ℝ) (S : Finset ℕ) :
    ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
        g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q) =
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) - ∏ q ∈ S, (1 - g q) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have hf : ∀ p ∈ S, (insert a S).filter (fun q : ℕ => q < p) = S.filter (fun q : ℕ => q < p) :=
      fun p hp => by
        ext q; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h | h, hq⟩
          · subst h; exact absurd (hlt p hp) (not_lt.mpr hq.le)
          · exact ⟨h, hq⟩
        · rintro ⟨h, hq⟩; exact ⟨Or.inr h, hq⟩
    have hfa : (insert a S).filter (fun q : ℕ => q < a) = S := by
      ext q; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, hq⟩
        · subst h; exact absurd hq (lt_irrefl _)
        · exact h
      · intro h; exact ⟨Or.inr h, hlt q h⟩
    have hprod : ∏ q ∈ insert a S, (1 - g q) = (1 - g a) * ∏ q ∈ S, (1 - g q) :=
      Finset.prod_insert haS
    by_cases hu : u ≤ (a : ℝ)
    · have e1 : (insert a S).filter (fun p : ℕ => u ≤ (p : ℝ)) =
          insert a (S.filter (fun p : ℕ => u ≤ (p : ℝ))) := by
        rw [Finset.filter_insert, if_pos hu]
      have e2 : (insert a S).filter (fun q : ℕ => (q : ℝ) < u) =
          S.filter (fun q : ℕ => (q : ℝ) < u) := by
        rw [Finset.filter_insert, if_neg (not_lt.mpr hu)]
      have haS' : a ∉ S.filter (fun p : ℕ => u ≤ (p : ℝ)) := fun h => haS (mem_filter.mp h).1
      rw [e1, Finset.sum_insert haS', hfa, e2, hprod]
      have : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ (insert a S).filter (fun q : ℕ => q < p), (1 - g q) =
          ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q) :=
        Finset.sum_congr rfl (fun p hp => by rw [hf p (mem_filter.mp hp).1])
      rw [this, ih]; ring
    · push Not at hu
      have e1 : (insert a S).filter (fun p : ℕ => u ≤ (p : ℝ)) =
          S.filter (fun p : ℕ => u ≤ (p : ℝ)) := by
        rw [Finset.filter_insert, if_neg (not_le.mpr hu)]
      have e2 : (insert a S).filter (fun q : ℕ => (q : ℝ) < u) =
          insert a (S.filter (fun q : ℕ => (q : ℝ) < u)) := by
        rw [Finset.filter_insert, if_pos hu]
      have hall : S.filter (fun q : ℕ => (q : ℝ) < u) = S := by
        apply Finset.filter_true_of_mem
        intro q hq
        have : (q : ℝ) < a := by exact_mod_cast hlt q hq
        linarith
      have haS' : a ∉ S.filter (fun q : ℕ => (q : ℝ) < u) := fun h => haS (mem_filter.mp h).1
      rw [e1, e2, Finset.prod_insert haS', hprod, hall]
      have : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ (insert a S).filter (fun q : ℕ => q < p), (1 - g q) =
          ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q) :=
        Finset.sum_congr rfl (fun p hp => by rw [hf p (mem_filter.mp hp).1])
      rw [this]
      rw [hall] at ih
      rw [ih]; ring

/-- LEAF: Abel summation and Riemann comparison for finite weights, Nathanson Theorem 9.5, BJS
display 34, page 11. S is a finite set of integers p with 2 ≤ p < z, weights w_p ≥ 0 with every
tail sum over p ≥ u at most c (K log z / log u - 1) for 1 < u < z, and phi nonincreasing and
nonnegative on [2, ∞) with integrable shift. With s = log D / log z ≥ 3 the sum of
w_p phi(log (D / p) / log p) is at most c ((K - 1) phi(s - 1) + (K / s) times the integral of
phi(t - 1) over t > s). Proof sketch in the p5 note: Abel summation against the tails, then
phi(t - 1) ≥ phi(t_j - 1) on (t_(j+1), t_j). No prime, no g, no sieve occurs.
Class MEDIUM: a finite sum against an integral. -/
theorem leaf306_abel_weights_tp (S : Finset ℕ) (z : ℝ) (hz : 2 ≤ z)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ (p : ℝ) < z) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (c K : ℝ)
    (hc : 0 ≤ c) (hK1 : 1 < K)
    (htail : ∀ u : ℝ, 1 < u → u < z →
      ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), w p ≤ c * (K * (log z / log u) - 1))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 2 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 2 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 3 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ S, w p * φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      c * ((K - 1) * φ (log D / log z - 1) +
        K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  sorry

open Classical in
/-- The exact statement of leaf306_abel_stieltjes_tp, PROVED from leaf306_abel_weights_tp with
S the primes of P below z, w_p = g(p) V(p), c = V(z), and the tail bound from
tail_telescope_tp306 and display 29 at w = z. -/
theorem leaf306_abel_stieltjes_tp_final306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 2 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 2 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 3 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * φ (log D / log z - 1) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  set S := LeanLab.ChenExplicit.primesBelowIn P z with hSdef
  have hmem : ∀ p, p ∈ S ↔ p < ⌈z⌉₊ ∧ p ∈ P := fun p => by
    simp [hSdef, LeanLab.ChenExplicit.primesBelowIn]
  have hSP : ∀ p ∈ S, p ∈ P := fun p hp => ((hmem p).1 hp).2
  have hSz : ∀ p ∈ S, 2 ≤ p ∧ (p : ℝ) < z := fun p hp => by
    obtain ⟨h1, h2⟩ := (hmem p).1 hp
    exact ⟨(hP p h2).two_le, Nat.lt_ceil.mp h1⟩
  have hV : ∀ p ∈ S, LeanLab.ChenExplicit.primesBelowIn P (p : ℝ) =
      S.filter (fun q : ℕ => q < p) := fun p hp => by
    ext q
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range,
      Nat.ceil_natCast, hSdef]
    have hp1 : p < ⌈z⌉₊ := ((hmem p).1 hp).1
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hpos : ∀ q ∈ S, 0 < 1 - g q := fun q hq => by linarith [(hgp q (hSP q hq)).2]
  have hB : 0 ≤ ∏ q ∈ S, (1 - g q) := Finset.prod_nonneg (fun q hq => (hpos q hq).le)
  have hw0 : ∀ p ∈ S, 0 ≤ g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) :=
    fun p hp => by
      apply mul_nonneg (hgp p (hSP p hp)).1
      rw [hV p hp]
      exact Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)
  refine leaf306_abel_weights_tp S z hz hSz
    (fun p => g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) hw0
    (∏ q ∈ S, (1 - g q)) K hB hK1 ?_ φ hφa hφ0 D hD0 hs hint
  intro u hu1 huz
  have hsum : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) =
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) - ∏ q ∈ S, (1 - g q) := by
    rw [← tail_telescope_tp306 g u S]
    exact Finset.sum_congr rfl (fun p hp => by rw [hV p (mem_filter.mp hp).1])
  show ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) ≤ _
  rw [hsum]
  have hsplit : (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) *
      ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q) = ∏ q ∈ S, (1 - g q) := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun q : ℕ => (q : ℝ) < u) (fun q => 1 - g q)
    simp only [not_lt] at this
    exact this
  have hQpos : 0 < ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q) :=
    Finset.prod_pos (fun q hq => hpos q (mem_filter.mp hq).1)
  have hA : (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) =
      (∏ q ∈ S, (1 - g q)) *
        ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← hsplit]
    field_simp
  have h29' := h29 z u hu1 huz le_rfl
  rw [hA]
  have : (∏ q ∈ S, (1 - g q)) * ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q)⁻¹ ≤
      (∏ q ∈ S, (1 - g q)) * (K * (log z / log u)) :=
    mul_le_mul_of_nonneg_left h29' hB
  linarith

/-- Check, not a new statement: same type as the LEAF of Split306TwoParamF.lean. -/
example : (type_of% @leaf306_abel_stieltjes_tp) = (type_of% @leaf306_abel_stieltjes_tp_final306) :=
  rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_abel_stieltjes_tp_final306
#print axioms LeanLab.Cai2002.tail_telescope_tp306

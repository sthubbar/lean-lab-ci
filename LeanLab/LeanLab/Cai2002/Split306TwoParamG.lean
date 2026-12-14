import LeanLab.Cai2002.Split306TwoParamF

/-
Split306TwoParamG: the HARD LEAF leaf306_abel_stieltjes_tp of Split306TwoParamF.lean, now PROVED
in Split306TwoParamAbel306.lean together with its two helpers tail_telescope_tp306 and
leaf306_abel_weights_tp, which moved there so that F can cite them.
ROUTE BURST S4 burst-20261208, KEEP GOING after units S4-01 and S4-02.
Nathanson Theorem 9.5, BJS display 34. Here
* leaf306_abel_stieltjes_tp_final306: the exact statement of leaf306_abel_stieltjes_tp, PROVED
  from leaf306_abel_weights_tp, tail_telescope_tp306 and display 29 at w = z.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real MeasureTheory
noncomputable section
namespace LeanLab.Cai2002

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

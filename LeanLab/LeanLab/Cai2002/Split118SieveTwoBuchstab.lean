/-
P0044, Cai 2002, page 598, Lemma 1, reference [7]: the split of the LEAF leaf118TwoR_main_term of
Split118SieveTwoRosser.lean. Friedlander and Iwaniec, Opera de Cribro, Section 6.2 and the proof of
Theorem 11.13: the Rosser main term satisfies Buchstab's identity
Σ_{d ∣ P} λ⁺_d g(d) = V(P) + Σ_{q ∈ P} V(P_{<q}) g(q) Σ_{d} g(d),
the inner sum over d ∣ P_{>q} in D⁺ with an even number of primes and d q^{β+1} ≥ D, β = 2: these are
the chains d q failing the D⁺ condition first at the odd rank of q. The identity is PROVED here; the
estimate of its right side by V(z)(F(2) + ε) at z = D^{1/2} is the LEAF leaf118TwoB_buchstab_sum.
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRosser

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- Opera de Cribro Section 6.2: with a below every member of T, T ∪ {a} lies in D⁺ iff T does
and, when a has odd rank |T| + 1, (∏ T) a³ < D. -/
theorem rosser_insert_iff_split118TwoB (D : ℝ) (T : Finset ℕ) (a : ℕ) (ha : ∀ p ∈ T, a < p) :
    rosserUpper118TwoI D (insert a T) ↔ rosserUpper118TwoI D T ∧
      (Even T.card → ((∏ p ∈ T, p : ℕ) : ℝ) * (a : ℝ) ^ 3 < D) := by
  have haT : a ∉ T := fun hm => lt_irrefl a (ha a hm)
  have hf1 : (insert a T).filter (fun p => a ≤ p) = insert a T := by
    apply Finset.filter_true_of_mem
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · exact le_rfl
    · exact (ha p hpT).le
  have hf2 : (insert a T).filter (fun p => a < p) = T := by
    rw [Finset.filter_insert, if_neg (lt_irrefl a)]
    exact Finset.filter_true_of_mem ha
  constructor
  · intro h
    refine ⟨rosser_of_insert_split118TwoR D T a ha h, fun hev => ?_⟩
    have := h a (Finset.mem_insert_self a T)
      (by rw [hf1, Finset.card_insert_of_notMem haT]; exact hev.add_one)
    rwa [hf2] at this
  · rintro ⟨hT, hc⟩ r hr hoddr
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · rw [hf1, Finset.card_insert_of_notMem haT] at hoddr
      rw [hf2]
      exact hc (by
        rcases Nat.even_or_odd T.card with he | ho
        · exact he
        · exact absurd hoddr (Nat.not_odd_iff_even.mpr ho.add_one))
    · obtain ⟨h1, h2⟩ := rosser_insert_filter_split118TwoR T a r ha hrT
      rw [h1] at hoddr
      rw [h2]
      exact hT r hrT hoddr

open Classical in
/-- Opera de Cribro Section 6.2: with a below every member of T,
λ⁺(T ∪ {a}) = -λ⁺(T) + [T ∈ D⁺, |T| even, (∏ T) a³ ≥ D]. -/
theorem rosser_lam_insert_split118TwoB (D : ℝ) (T : Finset ℕ) (a : ℕ) (ha : ∀ p ∈ T, a < p) :
    rosserLam118TwoI D (insert a T) = -rosserLam118TwoI D T +
      (if rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (a : ℝ) ^ 3
        then 1 else 0) := by
  have haT : a ∉ T := fun hm => lt_irrefl a (ha a hm)
  have hiff := rosser_insert_iff_split118TwoB D T a ha
  unfold rosserLam118TwoI
  by_cases hT : rosserUpper118TwoI D T
  · by_cases hev : Even T.card
    · by_cases hlt : ((∏ p ∈ T, p : ℕ) : ℝ) * (a : ℝ) ^ 3 < D
      · have hI : rosserUpper118TwoI D (insert a T) := hiff.mpr ⟨hT, fun _ => hlt⟩
        rw [if_pos hI, if_pos hT, if_neg (by intro h; linarith [h.2.2]),
          Finset.card_insert_of_notMem haT, pow_succ]
        ring
      · have hI : ¬ rosserUpper118TwoI D (insert a T) := fun h => hlt ((hiff.mp h).2 hev)
        rw [if_neg hI, if_pos hT, if_pos ⟨hT, hev, le_of_not_gt hlt⟩, hev.neg_one_pow]
        ring
    · have hI : rosserUpper118TwoI D (insert a T) :=
        hiff.mpr ⟨hT, fun h => absurd h hev⟩
      rw [if_pos hI, if_pos hT, if_neg (by intro h; exact hev h.2.1),
        Finset.card_insert_of_notMem haT, pow_succ]
      ring
  · have hI : ¬ rosserUpper118TwoI D (insert a T) := fun h => hT (hiff.mp h).1
    rw [if_neg hI, if_neg hT, if_neg (by intro h; exact hT h.1)]
    ring

open Classical in
/-- Opera de Cribro Section 6.2, Buchstab's identity for the upper Rosser main term, β = 2:
Σ_{T ⊆ M} λ⁺(T) g(T) = V(M) + Σ_{q ∈ M} V(M_{<q}) g(q) Σ g(T), the inner sum over T ⊆ M_{>q} in D⁺
with |T| even and (∏ T) q³ ≥ D. -/
theorem rosser_buchstab_split118TwoB (D : ℝ) (g : ℕ → ℝ) (M : Finset ℕ) :
    ∑ T ∈ M.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p =
      ∏ p ∈ M, (1 - g p) +
        ∑ q ∈ M, (∏ p ∈ M.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (M.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p := by
  induction M using Finset.induction_on_min with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, Finset.sum_empty,
      add_zero, mul_one]
    unfold rosserLam118TwoI
    have h0 : rosserUpper118TwoI D ∅ := fun q hq => absurd hq (Finset.notMem_empty q)
    rw [if_pos h0]
    simp
  | insert a s ha ih =>
    have has : a ∉ s := fun hm => lt_irrefl a (ha a hm)
    -- left side
    have hL : ∑ T ∈ (insert a s).powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p =
        (1 - g a) * ∑ T ∈ s.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p +
          g a * ∑ T ∈ s.powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (a : ℝ) ^ 3), ∏ p ∈ T, g p := by
      rw [Finset.sum_powerset_insert has, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      have haT : ∀ p ∈ T, a < p := fun p hp => ha p (Finset.mem_powerset.mp hT hp)
      have hnot : a ∉ T := fun hm => lt_irrefl a (haT a hm)
      rw [rosser_lam_insert_split118TwoB D T a haT, Finset.prod_insert hnot]
      split_ifs <;> ring
    -- right side pieces
    have hfa1 : (insert a s).filter (fun p => p < a) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact lt_irrefl p
      · exact not_lt.mpr (ha p hps).le
    have hfa2 : (insert a s).filter (fun p => a < p) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a)]
      exact Finset.filter_true_of_mem ha
    have hq1 : ∀ q ∈ s, (insert a s).filter (fun p => p < q) =
        insert a (s.filter (fun p => p < q)) := by
      intro q hq
      rw [Finset.filter_insert, if_pos (ha q hq)]
    have hq2 : ∀ q ∈ s, (insert a s).filter (fun p => q < p) = s.filter (fun p => q < p) := by
      intro q hq
      rw [Finset.filter_insert, if_neg (not_lt.mpr (ha q hq).le)]
    have hnotf : ∀ q, a ∉ s.filter (fun p => p < q) := fun q hm =>
      has (Finset.mem_filter.mp hm).1
    rw [hL, ih, Finset.prod_insert has, Finset.sum_insert has, hfa1, hfa2, Finset.prod_empty]
    have hrest : ∑ q ∈ s, (∏ p ∈ (insert a s).filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ ((insert a s).filter (fun p => q < p)).powerset.filter (fun T =>
          rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
          ∏ p ∈ T, g p =
        (1 - g a) * ∑ q ∈ s, (∏ p ∈ s.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (s.filter (fun p => q < p)).powerset.filter (fun T =>
            rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
            ∏ p ∈ T, g p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [hq1 q hq, hq2 q hq, Finset.prod_insert (hnotf q)]
      ring
    rw [hrest]
    ring

open Classical in
/-- LEAF: Cai 2002 page 598, Lemma 1, the upper bound, reference [7]; Opera de Cribro
Theorem 11.13 with κ = 1, β = 2, page 207 of papers/OperaDeCribro2010-ch11.txt, the estimate of the
Buchstab form of the Rosser main term: under condition (11.129) with constant K, at z = D^{1/2},
V(z) + Σ_{q} V(q) g(q) Σ_{d} g(d) ≤ V(z)(F(2) + ε), F(2) = e^γ, once D ≥ D0(K, ε), the inner sums
over the chains d q failing D⁺ first at q. Class HARD, cited wall: the inductive estimate of
Section 11.9 for the failing chains. -/
theorem leaf118TwoB_buchstab_sum (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∏ p ∈ PP, (1 - g p) +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  sorry

/-- Page 598, Lemma 1: the exact statement of leaf118TwoR_main_term of Split118SieveTwoRosser.lean,
from Buchstab's identity and the LEAF leaf118TwoB_buchstab_sum. -/
theorem leaf118TwoR_main_term_split118TwoB (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ T ∈ PP.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  obtain ⟨D0, hD0⟩ := leaf118TwoB_buchstab_sum K hK ε hε
  refine ⟨D0, fun D hD PP hPP g hg hA2 => ?_⟩
  rw [rosser_buchstab_split118TwoB D g PP]
  exact hD0 D hD PP hPP g hg hA2

/-- Page 598, Lemma 1, the weight form at s = 2: the exact statement of leaf118TwoI_iwaniec_upper,
with the Rosser weights, CONDITIONAL ON leaf118TwoB_buchstab_sum only. -/
theorem leaf118TwoI_iwaniec_upper_split118TwoB (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∃ lam : Finset ℕ → ℝ, (∀ T, |lam T| ≤ 1) ∧
        (∀ T ∈ PP.powerset, lam T ≠ 0 → (((∏ p ∈ T, p : ℕ)) : ℝ) < D) ∧
        (∀ n : ℕ, (if ∀ p ∈ PP, ¬ p ∣ n then (1 : ℝ) else 0) ≤
          ∑ T ∈ PP.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n), lam T) ∧
        ∑ T ∈ PP.powerset, lam T * ∏ p ∈ T, g p ≤
          (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  obtain ⟨D0, hD0⟩ := leaf118TwoR_main_term_split118TwoB K hK ε hε
  refine ⟨max D0 2, fun D hD PP hPP g hg hA2 => ?_⟩
  have hD1 : 1 < D := by linarith [le_max_right D0 2]
  refine ⟨rosserLam118TwoI D, rosserLam_abs_le_split118TwoR D, ?_, ?_, ?_⟩
  · intro T hT hne
    have hup : rosserUpper118TwoI D T := by
      by_contra hc
      exact hne (by unfold rosserLam118TwoI; rw [if_neg hc])
    exact rosserUpper_lt_split118TwoR D hD1 T
      (fun p hp => (hPP p (Finset.mem_powerset.mp hT hp)).1.pos) hup
  · exact leaf118TwoR_upper_property D hD1 PP (fun p hp => (hPP p hp).1)
  · exact hD0 D (le_trans (le_max_left _ _) hD) PP hPP g hg hA2

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.rosser_buchstab_split118TwoB
#print axioms LeanLab.Cai2002.leaf118TwoI_iwaniec_upper_split118TwoB

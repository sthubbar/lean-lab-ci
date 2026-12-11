/-
P0044, Cai 2002, page 598, Lemma 1, reference [7], Iwaniec, Rosser's sieve, Acta Arith. 36 (1980):
the split of the LEAF leaf118TwoI_iwaniec_upper of Split118SieveTwoIwaniec.lean through the weights
Iwaniec uses. For the linear sieve, β = 2, the upper Rosser weights are λ⁺_d = μ(d) for d in
D⁺ = {d = p_1 ⋯ p_r : p_1 > ⋯ > p_r, p_1 ⋯ p_{m-1} p_m^{β+1} < D for every odd m ≤ r},
Friedlander and Iwaniec, Opera de Cribro, Section 6.2 and Theorem 11.13. A squarefree d is a set T
of primes, and the prime of rank m in T, counted from the largest, is the q ∈ T with exactly m
members of T at least q.
Pieces:
- rosserUpper118TwoI, the definition of D⁺ for β = 2, and rosserLam118TwoI, λ⁺ = (-1)^{|T|} on D⁺;
- leaf118TwoR_upper_property, PROVED, the combinatorial upper bound sieve property of λ⁺, by pairing
  T with T ∪ {q} for the smallest prime q;
- leaf118TwoR_main_term, LEAF HARD, the main term Σ λ⁺_d g(d) = V(z)(F(2) + o(1)) at s = 2;
- the size bound |λ⁺| ≤ 1 and the support bound d < D, PROVED, and the exact statement of
  leaf118TwoI_iwaniec_upper, PROVED from the main term LEAF.
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- Opera de Cribro Section 6.2, the upper Rosser set D⁺ for β = 2, as used by Iwaniec [7] in
Lemma 1 of Cai 2002, page 598: T, standing for d = ∏ T, lies in D⁺ when for every q ∈ T of odd
rank m, counted from the largest prime, the product of the members of T above q times q^{β+1} = q³
is below D. -/
def rosserUpper118TwoI (D : ℝ) (T : Finset ℕ) : Prop :=
  ∀ q ∈ T, Odd (T.filter (fun p => q ≤ p)).card →
    ((∏ p ∈ T.filter (fun p => q < p), p : ℕ) : ℝ) * (q : ℝ) ^ 3 < D

open Classical in
/-- Opera de Cribro Section 6.2: the upper Rosser weight λ⁺_d = μ(d) for d ∈ D⁺, else 0; for
d = ∏ T with T a set of primes, μ(d) = (-1)^{|T|}. -/
def rosserLam118TwoI (D : ℝ) (T : Finset ℕ) : ℝ :=
  if rosserUpper118TwoI D T then (-1 : ℝ) ^ T.card else 0

/-- Opera de Cribro Section 6.2: adding a prime q below every member of T keeps the ranks and the
products above every member of T, so the conditions of D⁺ at the members of T are unchanged. -/
theorem rosser_insert_filter_split118TwoR (T : Finset ℕ) (q r : ℕ) (hq : ∀ p ∈ T, q < p)
    (hr : r ∈ T) :
    (insert q T).filter (fun p => r ≤ p) = T.filter (fun p => r ≤ p) ∧
      (insert q T).filter (fun p => r < p) = T.filter (fun p => r < p) := by
  have hqr := hq r hr
  constructor
  · rw [Finset.filter_insert, if_neg (by omega)]
  · rw [Finset.filter_insert, if_neg (by omega)]

/-- If insert q T is in D⁺, q below every member of T, then T is in D⁺. -/
theorem rosser_of_insert_split118TwoR (D : ℝ) (T : Finset ℕ) (q : ℕ) (hq : ∀ p ∈ T, q < p)
    (h : rosserUpper118TwoI D (insert q T)) : rosserUpper118TwoI D T := by
  intro r hr hodd
  obtain ⟨h1, h2⟩ := rosser_insert_filter_split118TwoR T q r hq hr
  have := h r (Finset.mem_insert_of_mem hr) (by rw [h1]; exact hodd)
  rwa [h2] at this

/-- If T is in D⁺ with |T| odd and q is below every member of T, then insert q T is in D⁺: the new
prime q has even rank |T| + 1, so it brings no condition. -/
theorem rosser_insert_of_odd_split118TwoR (D : ℝ) (T : Finset ℕ) (q : ℕ) (hq : ∀ p ∈ T, q < p)
    (h : rosserUpper118TwoI D T) (hodd : Odd T.card) : rosserUpper118TwoI D (insert q T) := by
  have hqT : q ∉ T := fun hm => lt_irrefl q (hq q hm)
  intro r hr hoddr
  rcases Finset.mem_insert.mp hr with rfl | hrT
  · exfalso
    have hall : (insert r T).filter (fun p => r ≤ p) = insert r T := by
      apply Finset.filter_true_of_mem
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpT
      · exact le_rfl
      · exact (hq p hpT).le
    rw [hall, Finset.card_insert_of_notMem hqT] at hoddr
    exact (Nat.not_odd_iff_even.mpr (hodd.add_one)) hoddr
  · obtain ⟨h1, h2⟩ := rosser_insert_filter_split118TwoR T q r hq hrT
    rw [h1] at hoddr
    rw [h2]
    exact h r hrT hoddr

/-- Opera de Cribro Section 6.2, the pair identity behind Buchstab's recursion: with q below every
member of T, λ⁺(T) + λ⁺(T ∪ {q}) ≥ 0; it is 0 unless T ∈ D⁺, |T| even and T ∪ {q} ∉ D⁺, when it
is 1. -/
theorem rosser_pair_nonneg_split118TwoR (D : ℝ) (T : Finset ℕ) (q : ℕ) (hq : ∀ p ∈ T, q < p) :
    0 ≤ rosserLam118TwoI D T + rosserLam118TwoI D (insert q T) := by
  have hqT : q ∉ T := fun hm => lt_irrefl q (hq q hm)
  unfold rosserLam118TwoI
  by_cases hT : rosserUpper118TwoI D T
  · by_cases hI : rosserUpper118TwoI D (insert q T)
    · rw [if_pos hT, if_pos hI, Finset.card_insert_of_notMem hqT, pow_succ]
      ring_nf
      exact le_rfl
    · rw [if_pos hT, if_neg hI]
      rcases Nat.even_or_odd T.card with hev | hodd
      · rw [hev.neg_one_pow]; norm_num
      · exact absurd (rosser_insert_of_odd_split118TwoR D T q hq hT hodd) hI
  · have hI : ¬ rosserUpper118TwoI D (insert q T) :=
      fun h => hT (rosser_of_insert_split118TwoR D T q hq h)
    rw [if_neg hT, if_neg hI]
    norm_num

/-- Opera de Cribro Section 6.2: for every finite set M, Σ_{T ⊆ M} λ⁺(T) ≥ 0, splitting off the
smallest member q of M and pairing T with T ∪ {q}. -/
theorem rosser_sum_nonneg_split118TwoR (D : ℝ) (M : Finset ℕ) :
    0 ≤ ∑ T ∈ M.powerset, rosserLam118TwoI D T := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.powerset_empty, Finset.sum_singleton]
    unfold rosserLam118TwoI
    have h0 : rosserUpper118TwoI D ∅ := fun q hq => absurd hq (Finset.notMem_empty q)
    rw [if_pos h0]
    simp
  set q := M.min' hne
  have hqM : q ∈ M := M.min'_mem hne
  have hM : M = insert q (M.erase q) := (Finset.insert_erase hqM).symm
  have hqn : q ∉ M.erase q := Finset.notMem_erase q M
  rw [hM, Finset.sum_powerset_insert hqn, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro T hT
  apply rosser_pair_nonneg_split118TwoR
  intro p hp
  have hpM := Finset.mem_powerset.mp hT hp
  obtain ⟨hne', hpM'⟩ := Finset.mem_erase.mp hpM
  exact lt_of_le_of_ne (M.min'_le p hpM') (Ne.symm hne')

/-- Cai 2002 page 598, Lemma 1, reference [7]; Opera de Cribro Section 6.2, the upper bound sieve
property of the Rosser weights: Σ_{d ∣ (n, P)} λ⁺_d ≥ 1 if (n, P) = 1 and ≥ 0 always, for any
level D > 1 and any finite set of primes P. Proved here: the divisors ∏ T ∣ n are the subsets of
M = {p ∈ P : p ∣ n}, and the sum over them is at least 0, and equal to λ⁺(∅) = 1 for M = ∅. -/
theorem leaf118TwoR_upper_property (D : ℝ) (hD : 1 < D) (PP : Finset ℕ)
    (hPP : ∀ p ∈ PP, p.Prime) (n : ℕ) :
    (if ∀ p ∈ PP, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      ∑ T ∈ PP.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n), rosserLam118TwoI D T := by
  classical
  have hset : PP.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n) = (PP.filter (· ∣ n)).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hTP, hdvd⟩ p hp
      exact Finset.mem_filter.mpr ⟨hTP hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩
    · intro hT
      refine ⟨fun p hp => (Finset.mem_filter.mp (hT hp)).1, ?_⟩
      apply Finset.prod_primes_dvd n
      · intro p hp
        exact (hPP p (Finset.mem_filter.mp (hT hp)).1).prime
      · intro p hp
        exact (Finset.mem_filter.mp (hT hp)).2
  rw [hset]
  split_ifs with hn
  · have hempty : PP.filter (· ∣ n) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      exact hn p hp
    rw [hempty, Finset.powerset_empty, Finset.sum_singleton]
    unfold rosserLam118TwoI
    have h0 : rosserUpper118TwoI D ∅ := fun q hq => absurd hq (Finset.notMem_empty q)
    rw [if_pos h0]
    simp
  · exact rosser_sum_nonneg_split118TwoR D _

/-- LEAF: Cai 2002 page 598, Lemma 1, the upper bound, reference [7]; Opera de Cribro
Theorem 11.13 with κ = 1, β = 2, page 207 of the copy papers/OperaDeCribro2010-ch11.txt: under
condition (11.129), the A2 of Cai with constant K, the Rosser main term is
Σ_{d ∣ P(z)} λ⁺_d g(d) = V(z)(F(s) + O_K(log^{-1/6} D)), here at z = D^{1/2}, s = 2, F(2) = e^γ,
and the error is absorbed in ε once D ≥ D0(K, ε). Class HARD, cited wall. -/
theorem leaf118TwoR_main_term (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ T ∈ PP.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  sorry

/-- The Rosser weights have size at most 1. -/
theorem rosserLam_abs_le_split118TwoR (D : ℝ) (T : Finset ℕ) : |rosserLam118TwoI D T| ≤ 1 := by
  unfold rosserLam118TwoI
  split_ifs
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

/-- Opera de Cribro Section 6.2: every d ∈ D⁺ is below D, for D > 1 and d a product of positive
integers: at the smallest prime q of odd rank |T| this is the defining condition, and for |T| even
the condition at the second smallest q' gives d ≤ (∏_{p > q'} p) q'³ < D since q < q'. -/
theorem rosserUpper_lt_split118TwoR (D : ℝ) (hD : 1 < D) (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p)
    (h : rosserUpper118TwoI D T) : (((∏ p ∈ T, p : ℕ)) : ℝ) < D := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using hD
  set q := T.min' hne with hq
  have hqT : q ∈ T := T.min'_mem hne
  have hfilt : T.filter (fun p => q ≤ p) = T := by
    apply Finset.filter_true_of_mem
    intro p hp
    exact T.min'_le p hp
  have hfilt2 : T.filter (fun p => q < p) = T.erase q := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hlt⟩
      exact ⟨Nat.ne_of_gt hlt, hp⟩
    · rintro ⟨hne', hp⟩
      exact ⟨hp, lt_of_le_of_ne (T.min'_le p hp) (Ne.symm hne')⟩
  have hsplit : (∏ p ∈ T, p) = q * ∏ p ∈ T.erase q, p := (Finset.mul_prod_erase T _ hqT).symm
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hT q hqT
  have hRpos : (0 : ℝ) ≤ ((∏ p ∈ T.erase q, p : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases Nat.even_or_odd T.card with hev | hodd
  · -- the second smallest prime has odd rank
    have hcard : 2 ≤ T.card := by
      rcases hev with ⟨k, hk⟩
      have := Finset.card_pos.mpr hne
      omega
    have hne2 : (T.erase q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hqT]
      omega
    set q' := (T.erase q).min' hne2 with hq'
    have hq'T : q' ∈ T.erase q := (T.erase q).min'_mem hne2
    have hqq' : q < q' := by
      obtain ⟨hne', hm⟩ := Finset.mem_erase.mp hq'T
      exact lt_of_le_of_ne (T.min'_le q' hm) (Ne.symm hne')
    have hf3 : T.filter (fun p => q' ≤ p) = T.erase q := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hp, hle⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hne', hp⟩
        exact ⟨hp, (T.erase q).min'_le p (Finset.mem_erase.mpr ⟨hne', hp⟩)⟩
    have hf4 : T.filter (fun p => q' < p) = (T.erase q).erase q' := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hp, hlt⟩
        exact ⟨by omega, by omega, hp⟩
      · rintro ⟨hne1, hne2', hp⟩
        exact ⟨hp, lt_of_le_of_ne ((T.erase q).min'_le p (Finset.mem_erase.mpr ⟨hne2', hp⟩))
          (Ne.symm hne1)⟩
    have hodd' : Odd (T.filter (fun p => q' ≤ p)).card := by
      rw [hf3, Finset.card_erase_of_mem hqT]
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hc := h q' (Finset.mem_of_mem_erase hq'T) hodd'
    rw [hf4] at hc
    have hsplit2 : (∏ p ∈ T.erase q, p) = q' * ∏ p ∈ (T.erase q).erase q', p :=
      (Finset.mul_prod_erase _ _ hq'T).symm
    rw [hsplit, hsplit2]
    push_cast
    have hq'r : (q : ℝ) < q' := by exact_mod_cast hqq'
    have hR2 : (0 : ℝ) ≤ ((∏ p ∈ (T.erase q).erase q', p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hR2' : ((∏ p ∈ (T.erase q).erase q', p : ℕ) : ℝ) =
        ∏ p ∈ (T.erase q).erase q', (p : ℝ) := by push_cast; rfl
    rw [← hR2']
    have hq'1 : (1 : ℝ) ≤ q' := by linarith
    have h1 : (q : ℝ) ≤ (q' : ℝ) * q' := by nlinarith
    have hkey : (q : ℝ) * q' ≤ (q' : ℝ) ^ 3 := by
      calc (q : ℝ) * q' ≤ ((q' : ℝ) * q') * q' := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = (q' : ℝ) ^ 3 := by ring
    calc (q : ℝ) * ((q' : ℝ) * ((∏ p ∈ (T.erase q).erase q', p : ℕ) : ℝ))
        = ((q : ℝ) * q') * ((∏ p ∈ (T.erase q).erase q', p : ℕ) : ℝ) := by ring
      _ ≤ (q' : ℝ) ^ 3 * ((∏ p ∈ (T.erase q).erase q', p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hkey hR2
      _ = ((∏ p ∈ (T.erase q).erase q', p : ℕ) : ℝ) * (q' : ℝ) ^ 3 := by ring
      _ < D := hc
  · have hc := h q hqT (by rw [hfilt]; exact hodd)
    rw [hfilt2] at hc
    rw [hsplit]
    push_cast
    have hR' : ((∏ p ∈ T.erase q, p : ℕ) : ℝ) = ∏ p ∈ T.erase q, (p : ℝ) := by push_cast; rfl
    rw [← hR']
    have hkey : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) * q := by nlinarith
      calc (q : ℝ) = 1 * q := (one_mul _).symm
        _ ≤ ((q : ℝ) * q) * q := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = (q : ℝ) ^ 3 := by ring
    calc (q : ℝ) * ((∏ p ∈ T.erase q, p : ℕ) : ℝ)
        ≤ (q : ℝ) ^ 3 * ((∏ p ∈ T.erase q, p : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hkey hRpos
      _ = ((∏ p ∈ T.erase q, p : ℕ) : ℝ) * (q : ℝ) ^ 3 := by ring
      _ < D := hc

/-- Page 598, Lemma 1, the weight form at s = 2: the exact statement of leaf118TwoI_iwaniec_upper of
Split118SieveTwoIwaniec.lean, with lam the upper Rosser weights, from the two LEAFs above. -/
theorem leaf118TwoI_iwaniec_upper_split118TwoR (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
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
  obtain ⟨D0, hD0⟩ := leaf118TwoR_main_term K hK ε hε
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

#print axioms LeanLab.Cai2002.rosserUpper_lt_split118TwoR
#print axioms LeanLab.Cai2002.leaf118TwoI_iwaniec_upper_split118TwoR

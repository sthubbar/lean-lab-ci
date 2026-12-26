/-
P0044, Cai 2002, page 598, Lemma 1: the split of the LEAF leaf118TwoP_buchstab_sum of
Split118SieveTwoPairs.lean by the rank of the failing chain. Opera de Cribro (11.19), (11.128) and
Section 11.9: the upper Rosser main term is V(z) + Σ_{n odd} V_n(D, z), V_n ≈ f_n(s) V(z), and
F(s) = 1 + Σ_{n odd} f_n(s). At s = 2, β = 2, the first chains q with q³ ≥ D give
V_1(D, z) = Σ_{D^{1/3} ≤ q < z} g(q) V(q) = V(D^{1/3}) - V(z) ≤ (1/2 + o(1)) V(z), PROVED here by
telescoping and (11.129); the chains of rank n ≥ 3 are the LEAF leaf118TwoF_tail, with bound
(F(2) - 1 - f_1(2) + ε) V(z) = (e^γ - 3/2 + ε) V(z).
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRosser

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- Telescoping: Σ_{q ∈ M} V(M_{<q}) g(q) = 1 - V(M), with V the product of 1 - g. -/
theorem telescope_split118TwoF (g : ℕ → ℝ) (M : Finset ℕ) :
    ∑ q ∈ M, (∏ p ∈ M.filter (fun p => p < q), (1 - g p)) * g q = 1 - ∏ p ∈ M, (1 - g p) := by
  induction M using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun hm => lt_irrefl a (ha a hm)
    have h1 : (insert a s).filter (fun p => p < a) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a)]
      exact Finset.filter_true_of_mem ha
    have h2 : ∀ q ∈ s, (insert a s).filter (fun p => p < q) = s.filter (fun p => p < q) := by
      intro q hq
      rw [Finset.filter_insert, if_neg (not_lt.mpr (ha q hq).le)]
    rw [Finset.sum_insert has, h1, Finset.prod_insert has]
    have h3 : ∑ q ∈ s, (∏ p ∈ (insert a s).filter (fun p => p < q), (1 - g p)) * g q =
        ∑ q ∈ s, (∏ p ∈ s.filter (fun p => p < q), (1 - g p)) * g q :=
      Finset.sum_congr rfl (fun q hq => by rw [h2 q hq])
    rw [h3, ih]
    ring

open Classical in
/-- The Buchstab sum splits into the chains of rank 1, T = ∅ with q³ ≥ D, and the rest. -/
theorem buchstab_split_split118TwoF (D : ℝ) (g : ℕ → ℝ) (PP : Finset ℕ) :
    ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
          Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p =
      ∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => T = ∅), Finset.filter_filter,
    Finset.filter_filter, mul_add]
  congr 1
  have h0 : rosserUpper118TwoI D ∅ := fun q hq => absurd hq (Finset.notMem_empty q)
  have hset : ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧
      Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T = ∅)) =
      if D ≤ (q : ℝ) ^ 3 then {∅} else ∅ := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    split_ifs with hq
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, h⟩
        exact h
      · rintro rfl
        refine ⟨Finset.empty_subset _, ⟨h0, by simp, by simpa using hq⟩, rfl⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨_, _, hle⟩, rfl⟩
      apply hq
      simpa using hle
  rw [hset]
  split_ifs <;> simp

open Classical in
/-- Cai 2002 page 598, Lemma 1. The rank-one Rosser contribution uses the
reciprocal product estimate only with the upper endpoint equal to the sieve cut. -/
theorem first_term_endpoint_split118TwoF908 (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤
        (∏ p ∈ PP, (1 - g p)) * (1 / 2 + ε) := by
  refine ⟨max 8 (Real.exp (9 * K / ε)), fun D hD PP _ g hg hA2 => ?_⟩
  have hD8 : 8 ≤ D := le_trans (le_max_left _ _) hD
  have hDe : Real.exp (9 * K / ε) ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < D := by linarith
  set w : ℝ := D ^ ((1 : ℝ) / 3) with hw
  have hwpos : 0 < w := Real.rpow_pos_of_pos hDpos _
  have hw3 : w ^ 3 = D := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    norm_num
  have hw2 : 2 ≤ w := by
    by_contra h
    have : w ^ 3 < 2 ^ 3 := by
      have := not_le.mp h
      exact pow_lt_pow_left₀ this hwpos.le (by norm_num)
    rw [hw3] at this
    norm_num at this
    linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogw : Real.log w = Real.log D / 3 := by
    rw [hw, Real.log_rpow hDpos]
    ring
  have hlogz : Real.log (Real.sqrt D) = Real.log D / 2 := by
    rw [Real.log_sqrt hDpos.le]
  have hwz : w < Real.sqrt D := by
    have h1 : Real.log w < Real.log (Real.sqrt D) := by
      rw [hlogw, hlogz]
      linarith
    exact (Real.log_lt_log_iff hwpos (Real.sqrt_pos.mpr hDpos)).mp h1
  set S := PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3) with hS
  set R := PP.filter (fun q : ℕ => ¬ D ≤ (q : ℝ) ^ 3) with hR
  have hSeq : S = PP.filter (fun p : ℕ => w ≤ (p : ℝ)) := by
    ext p
    simp only [hS, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hle⟩
      refine ⟨hp, ?_⟩
      by_contra h
      have : (p : ℝ) ^ 3 < w ^ 3 :=
        pow_lt_pow_left₀ (not_le.mp h) (Nat.cast_nonneg p) (by norm_num)
      rw [hw3] at this
      exact (not_lt_of_ge hle) this
    · rintro ⟨hp, hle⟩
      refine ⟨hp, ?_⟩
      rw [← hw3]
      exact pow_le_pow_left₀ hwpos.le hle 3
  have hgS : ∀ p ∈ S, 0 < 1 - g p := fun p hp =>
    by have := (hg p (Finset.mem_filter.mp hp).1).2; linarith
  have hVS : 0 < ∏ p ∈ S, (1 - g p) := Finset.prod_pos hgS
  have hVR : 0 ≤ ∏ p ∈ R, (1 - g p) := Finset.prod_nonneg (fun p hp =>
    by have := (hg p (Finset.mem_filter.mp hp).1).2; linarith)
  -- V(PP_{<q}) = V(R) V(S_{<q}) for q ∈ S
  have hsplitq : ∀ q ∈ S, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) =
      (∏ p ∈ R, (1 - g p)) * ∏ p ∈ S.filter (fun p => p < q), (1 - g p) := by
    intro q hq
    have hqD : D ≤ (q : ℝ) ^ 3 := (Finset.mem_filter.mp hq).2
    have hunion : PP.filter (fun p => p < q) = R ∪ S.filter (fun p => p < q) := by
      ext p
      simp only [hR, hS, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, hpq⟩
        by_cases h : D ≤ (p : ℝ) ^ 3
        · exact Or.inr ⟨⟨hp, h⟩, hpq⟩
        · exact Or.inl ⟨hp, h⟩
      · rintro (⟨hp, h⟩ | ⟨⟨hp, _⟩, hpq⟩)
        · refine ⟨hp, ?_⟩
          by_contra hc
          have hqp : (q : ℝ) ≤ p := by exact_mod_cast not_lt.mp hc
          have : (q : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqp 3
          exact h (le_trans hqD this)
        · exact ⟨hp, hpq⟩
    have hdisj : Disjoint R (S.filter (fun p => p < q)) := by
      rw [Finset.disjoint_left]
      intro p hpR hpS
      exact (Finset.mem_filter.mp hpR).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
    rw [hunion, Finset.prod_union hdisj]
  have hfirst : ∑ q ∈ S, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q =
      (∏ p ∈ R, (1 - g p)) * (1 - ∏ p ∈ S, (1 - g p)) := by
    rw [← telescope_split118TwoF g S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hsplitq q hq]
    ring
  have hPPsplit : ∏ p ∈ PP, (1 - g p) = (∏ p ∈ S, (1 - g p)) * ∏ p ∈ R, (1 - g p) := by
    rw [hS, hR, Finset.prod_filter_mul_prod_filter_not]
  -- (11.129) at w = D^{1/3}, z' = D^{1/2}
  have hA := hA2 w hw2 hwz
  rw [← hSeq, Finset.prod_inv_distrib, hlogw, hlogz] at hA
  have hratio : Real.log D / 2 / (Real.log D / 3) = 3 / 2 := by field_simp
  rw [hratio] at hA
  have hKe : 3 * K / Real.log D ≤ ε / 3 := by
    have hlog9 : 9 * K / ε ≤ Real.log D := by
      rw [← Real.log_exp (9 * K / ε)]
      exact Real.log_le_log (Real.exp_pos _) hDe
    rw [div_le_iff₀ hlogD]
    rw [div_le_iff₀ hε] at hlog9
    nlinarith
  have hKe' : K / (Real.log D / 3) = 3 * K / Real.log D := by field_simp
  rw [hKe'] at hA
  -- 1/V(S) ≤ 3/2 (1 + ε/3)
  have hinv : (∏ p ∈ S, (1 - g p))⁻¹ ≤ 3 / 2 * (1 + ε / 3) := by
    calc (∏ p ∈ S, (1 - g p))⁻¹ ≤ 3 / 2 * (1 + 3 * K / Real.log D) := hA
      _ ≤ 3 / 2 * (1 + ε / 3) := by nlinarith
  rw [hfirst, hPPsplit]
  set VS := ∏ p ∈ S, (1 - g p)
  set VR := ∏ p ∈ R, (1 - g p)
  have hVR1 : VR ≤ VS * VR * (3 / 2 * (1 + ε / 3)) := by
    have h := mul_le_mul_of_nonneg_left hinv (mul_nonneg hVS.le hVR)
    have : VS * VR * VS⁻¹ = VR := by field_simp
    linarith
  nlinarith [mul_nonneg hVS.le hVR]

open Classical in
/-- Opera de Cribro (11.19) at n = 1, s = 2: V_1(D, z) = Σ_{D^{1/3} ≤ q < z} g(q) V(q) is at most
(1/2 + ε) V(z), by telescoping, V_1 = V(D^{1/3}) - V(z), and (11.129) at w = D^{1/3}, z' = z,
log z/log w = 3/2. -/
theorem first_term_split118TwoF (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤
        (∏ p ∈ PP, (1 - g p)) * (1 / 2 + ε) := by
  obtain ⟨D0, hD0⟩ := first_term_endpoint_split118TwoF908 K hK ε hε
  refine ⟨D0, fun D hD PP hPP g hg hA => hD0 D hD PP hPP g hg ?_⟩
  intro w hw hwz
  have hFilter : PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) =
      PP.filter (fun p : ℕ => w ≤ (p : ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hPP p h.1).2⟩⟩
  simpa only [hFilter] using hA w (Real.sqrt D) hw hwz le_rfl

open Classical in
/-- LEAF: Cai 2002 page 598, Lemma 1, reference [7]; Opera de Cribro, proof of Theorem 11.18 by
Proposition 11.14 and Corollary 11.17: the per-n bounds (11.136), (11.143) and (11.151) for V_n(D, z),
summed over the odd n ≥ 3 only, see papers/OperaDeCribro2010-ch11.txt pages 206 to 207:
under (11.129) for every 2 ≤ w < z' ≤ z = D^{1/2}, the chains d q failing D⁺ first at q with d ≠ 1
contribute at most (F(2) - 1 - f_1(2) + ε) V(z) = (e^γ - 3/2 + ε) V(z), once D ≥ D0(K, ε).
Class HARD, cited wall. -/
theorem leaf118TwoF_tail (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε) := by
  sorry

open Classical in
/-- Page 598, Lemma 1: the exact statement of leaf118TwoP_buchstab_sum of Split118SieveTwoPairs.lean,
from the proved first term and the LEAF leaf118TwoF_tail. -/
theorem leaf118TwoP_buchstab_sum_split118TwoF (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∏ p ∈ PP, (1 - g p) +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  obtain ⟨D1, h1⟩ := first_term_split118TwoF K hK (ε / 2) (by positivity)
  obtain ⟨D2, h2⟩ := leaf118TwoF_tail K hK (ε / 2) (by positivity)
  refine ⟨max D1 D2, fun D hD PP hPP g hg hA2 => ?_⟩
  have hf := h1 D (le_trans (le_max_left _ _) hD) PP hPP g hg hA2
  have ht := h2 D (le_trans (le_max_right _ _) hD) PP hPP g hg hA2
  rw [buchstab_split_split118TwoF D g PP]
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp =>
    by have := (hg p hp).2; linarith)
  nlinarith

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.telescope_split118TwoF
#print axioms LeanLab.Cai2002.buchstab_split_split118TwoF
#print axioms LeanLab.Cai2002.first_term_split118TwoF
#print axioms LeanLab.Cai2002.leaf118TwoP_buchstab_sum_split118TwoF

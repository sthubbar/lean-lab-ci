/-
Cai 2002 (P0044), page 603 to 604, display 4.13: assembly of the prime sum bound
leaf118TwoH_prime_sum of Split118SieveTwoHuxley.lean from the pieces of
Split118TwoHPrimeBlock, Split118TwoHRiemann and Split118TwoHTerm, and of the exact statement of
leaf118Two_huxley. Burst-20261209, session S2, unit S2-01.
AI wrote the Lean code, Claude. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.Split118TwoHPrimeBlock
import LeanLab.Cai2002.Split118TwoHRiemann
import LeanLab.Cai2002.Split118TwoHTerm

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Cover lemma: if every element e of E is the product of a pair x of P with g e at most U x,
and U is nonnegative on P, then the sum of g over E is at most the sum of U over P. -/
theorem twoH_sum_le_of_cover (E : Finset ℕ) (P : Finset (ℕ × ℕ)) (g : ℕ → ℝ)
    (U : ℕ × ℕ → ℝ) (hU : ∀ x ∈ P, 0 ≤ U x)
    (hcov : ∀ e ∈ E, ∃ x ∈ P, x.1 * x.2 = e ∧ g e ≤ U x) :
    ∑ e ∈ E, g e ≤ ∑ x ∈ P, U x := by
  classical
  have h1 : ∀ e ∈ E, g e ≤ ∑ x ∈ P.filter (fun x => x.1 * x.2 = e), U x := by
    intro e he
    obtain ⟨x, hx, hxe, hge⟩ := hcov e he
    refine hge.trans (Finset.single_le_sum (f := U)
      (fun y hy => hU y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mpr ⟨hx, hxe⟩))
  have hsub : E ⊆ P.image (fun x => x.1 * x.2) := by
    intro e he
    obtain ⟨x, hx, hxe, _⟩ := hcov e he
    exact Finset.mem_image.mpr ⟨x, hx, hxe⟩
  calc ∑ e ∈ E, g e
      ≤ ∑ e ∈ E, ∑ x ∈ P.filter (fun x => x.1 * x.2 = e), U x := Finset.sum_le_sum h1
    _ ≤ ∑ e ∈ P.image (fun x => x.1 * x.2), ∑ x ∈ P.filter (fun x => x.1 * x.2 = e), U x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact Finset.sum_nonneg (fun y hy => hU y (Finset.mem_filter.mp hy).1)
    _ = ∑ x ∈ P, U x :=
        Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) U

/-- Grouping lemma: a sum over A, each of whose terms is bounded by the bound of some block
index i below m with p in the block Ai i, is bounded by the sum over blocks. -/
theorem twoH_group_sum (A : Finset ℕ) (m : ℕ) (Ai : ℕ → Finset ℕ) (V : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ) (hF : ∀ i ∈ Finset.range m, ∀ p, 0 ≤ F i p)
    (hV : ∀ p ∈ A, ∃ i ∈ Finset.range m, p ∈ Ai i ∧ V p ≤ F i p) :
    ∑ p ∈ A, V p ≤ ∑ i ∈ Finset.range m, ∑ p ∈ Ai i, F i p := by
  classical
  have h1 : ∀ p ∈ A, V p ≤ ∑ i ∈ Finset.range m, if p ∈ Ai i then F i p else 0 := by
    intro p hp
    obtain ⟨i, hi, hpi, hle⟩ := hV p hp
    refine hle.trans ?_
    have := Finset.single_le_sum (f := fun j => if p ∈ Ai j then F j p else 0)
      (s := Finset.range m)
      (fun j hj => by
        split_ifs
        · exact hF j hj p
        · exact le_rfl) hi
    simpa [hpi] using this
  calc ∑ p ∈ A, V p
      ≤ ∑ p ∈ A, ∑ i ∈ Finset.range m, if p ∈ Ai i then F i p else 0 := Finset.sum_le_sum h1
    _ = ∑ i ∈ Finset.range m, ∑ p ∈ A, if p ∈ Ai i then F i p else 0 := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range m, ∑ p ∈ Ai i, F i p := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact (Finset.mem_filter.mp hp).2
        · intro p _ _
          exact hF i hi p

/-- Locating the block: if t 0 ≤ x < t m there is i < m with t i ≤ x < t (i+1). -/
theorem twoH_find_block (t : ℕ → ℝ) (m : ℕ) (x : ℝ) (h0 : t 0 ≤ x) (hm : x < t m) :
    ∃ i, i < m ∧ t i ≤ x ∧ x < t (i + 1) := by
  classical
  have hex : ∃ j, x < t j := ⟨m, hm⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, x < t j ∧ ∀ k < j, ¬ x < t k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hjm : j ≤ m := by
    by_contra h
    exact hjmin m (not_le.mp h) hm
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact absurd h0 (not_le.mpr hj)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  exact ⟨i, by omega, not_lt.mp (hjmin i (by omega)), hj⟩

/-- The pointwise step: replacing a1 by the larger ti1 only increases the weight. -/
theorem twoH_term_step (C a1 ti1 b2 η p1 p2 : ℝ) (hC : 0 ≤ C) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (ha : a1 ≤ ti1) (hpos : 0 < 1 - ti1 - η - b2) :
    C * ((1 / p1) * (1 / p2) * (1 / (1 - a1 - b2 - η))) ≤
      C * (1 / p1) * ((1 / (1 - ti1 - η - b2)) / p2) := by
  have h : 1 / (1 - a1 - b2 - η) ≤ 1 / (1 - ti1 - η - b2) :=
    one_div_le_one_div_of_le hpos (by linarith)
  have h1 : 0 ≤ C * (1 / p1) * (1 / p2) := by positivity
  calc C * ((1 / p1) * (1 / p2) * (1 / (1 - a1 - b2 - η)))
      = C * (1 / p1) * (1 / p2) * (1 / (1 - a1 - b2 - η)) := by ring
    _ ≤ C * (1 / p1) * (1 / p2) * (1 / (1 - ti1 - η - b2)) :=
        mul_le_mul_of_nonneg_left h h1
    _ = C * (1 / p1) * ((1 / (1 - ti1 - η - b2)) / p2) := by ring

/-- The inner sum over p2 for a fixed p1 in the block [N^t0, N^t1): the term bound of
`twoH_term_le` is replaced by the Riemann weight of `twoH_primeRiemann_le`. -/
theorem twoH_inner_block (N : ℕ) (hN : 1 < (N : ℝ)) (η t0 t1 K ε1 : ℝ)
    (hη1 : η ≤ 1 / 10) (ht0 : 1 / 11 ≤ t0) (ht1 : t1 ≤ 1 / 3.29)
    (hR : ∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t0) / 2)),
        (1 / (1 - t1 - η - Real.log p / Real.log N)) / p ≤ K + ε1)
    (p1 : ℕ) (hp1 : p1.Prime) (h1a : (N : ℝ) ^ t0 ≤ p1) (h1b : (p1 : ℝ) < (N : ℝ) ^ t1) :
    ∑ p2 ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ z2 N ≤ (p : ℝ) ∧ (p : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        (N : ℝ) ^ (0.95 : ℝ) / Real.log N * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ)) *
          (1 / (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η)))
      ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p1 : ℝ)) * (K + ε1) := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hC : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N :=
    div_nonneg (Real.rpow_nonneg hNpos.le _) hL.le
  have h329 : (1 / 3.29 : ℝ) < 0.31 := by norm_num
  -- positivity of the Riemann denominator below the exponent (1 - t0)/2
  have hden : ∀ b : ℝ, b < (1 - t0) / 2 → 0 < 1 - t1 - η - b := by
    intro b hb
    linarith
  have ha1 : Real.log p1 / Real.log N < t1 := (twoH_lt_pow_iff hN hp1pos).mp h1b
  have hsqrt : ((N : ℝ) / p1) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ ((1 - t0) / 2) := by
    have hNt : (0 : ℝ) < (N : ℝ) ^ t0 := Real.rpow_pos_of_pos hNpos _
    have h1 : (N : ℝ) / p1 ≤ (N : ℝ) ^ (1 - t0) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hNpos.le hNt h1a
    calc ((N : ℝ) / p1) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 - t0)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (div_nonneg hNpos.le hp1pos.le) h1 (by norm_num)
      _ = (N : ℝ) ^ ((1 - t0) / 2) := by
          rw [← Real.rpow_mul hNpos.le]
          congr 1
          ring
  have hsub : (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ z2 N ≤ (p : ℝ) ∧ (p : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ⊆
      (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t0) / 2)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, lt_of_lt_of_le hp.2.2.2 hsqrt⟩
  have hnn : ∀ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t0) / 2)), 
      0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p1 : ℝ)) *
        ((1 / (1 - t1 - η - Real.log p / Real.log N)) / p) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
    have hb := (twoH_lt_pow_iff hN hppos).mp hp.2.2.2
    have := hden _ hb
    positivity
  calc _ ≤ ∑ p2 ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ z2 N ≤ (p : ℝ) ∧ (p : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p1 : ℝ)) *
          ((1 / (1 - t1 - η - Real.log p2 / Real.log N)) / p2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hppos : (0 : ℝ) < p := by exact_mod_cast hp'.2.1.pos
        have hlt : (p : ℝ) < (N : ℝ) ^ ((1 - t0) / 2) := lt_of_lt_of_le hp'.2.2.2 hsqrt
        have hb := (twoH_lt_pow_iff hN hppos).mp hlt
        exact twoH_term_step _ _ _ _ _ _ _ hC hp1pos hppos ha1.le (by
          have := hden _ hb
          linarith)
    _ ≤ ∑ p2 ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t0) / 2)),
        (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p1 : ℝ)) *
          ((1 / (1 - t1 - η - Real.log p2 / Real.log N)) / p2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
    _ = (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p1 : ℝ)) *
          ∑ p2 ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t0) / 2)),
          ((1 / (1 - t1 - η - Real.log p2 / Real.log N)) / p2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

/-- The core: the sum over E is at most the sum over blocks i of
(K i + ε1) * (w i + ε2) times N^θ / log N, from the four pieces at a fixed N. -/
theorem twoH_core (N : ℕ) (hN : 1 < (N : ℝ)) (η : ℝ) (m : ℕ) (t K : ℕ → ℝ) (ε1 ε2 : ℝ)
    (hη1 : η ≤ 1 / 10)
    (ht0 : t 0 = 1 / 11) (htm : t m = 1 / 3.29)
    (htb : ∀ i ∈ Finset.range m, 1 / 11 ≤ t i ∧ t (i + 1) ≤ 1 / 3.29)
    (hK : ∀ i ∈ Finset.range m, 0 ≤ K i) (hε1 : 0 ≤ ε1)
    (hTerm : ∀ p1 p2 : ℕ, p1.Prime → p2.Prime →
      z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N → z2 N ≤ (p2 : ℝ) →
      (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ) →
      0 < 1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η ∧
      (N : ℝ) ^ (0.95 : ℝ) /
          (((p1 * p2 : ℕ) : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / ((p1 * p2 : ℕ) : ℝ))) ≤
        ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) *
          ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ)) *
            (1 / (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η))))
    (hR : ∀ i ∈ Finset.range m, ∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t i) / 2)),
        (1 / (1 - t (i + 1) - η - Real.log p / Real.log N)) / p ≤ K i + ε1)
    (hB : ∀ i ∈ Finset.range m, ∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (t i) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ (t (i + 1))), (1 : ℝ) / p ≤
        Real.log (t (i + 1) / t i) + ε2) :
    ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
      (N : ℝ) ^ (0.95 : ℝ) / Real.log N *
        ∑ i ∈ Finset.range m, (K i + ε1) * (Real.log (t (i + 1) / t i) + ε2) := by
  classical
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hC : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N :=
    div_nonneg (Real.rpow_nonneg hNpos.le _) hL.le
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (Finset.range (N + 1)).filter
      (fun p : ℕ => Nat.Prime p ∧ z1 N ≤ (p : ℝ) ∧ (p : ℝ) < z2 N) := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → Finset ℕ, ∀ p1, Bs p1 = (Finset.range (N + 1)).filter
      (fun p : ℕ => Nat.Prime p ∧ z2 N ≤ (p : ℝ) ∧ (p : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ), P = (A ×ˢ Finset.range (N + 1)).filter
      (fun x : ℕ × ℕ => Nat.Prime x.2 ∧ z2 N ≤ (x.2 : ℝ) ∧
        (x.2 : ℝ) < ((N : ℝ) / x.1) ^ (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hPmem : ∀ x : ℕ × ℕ, x ∈ P ↔ x.1 ∈ A ∧ x.2 ∈ Bs x.1 := by
    intro x
    rw [hP, hBs]
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → ℝ, ∀ p1 p2, U p1 p2 =
      (N : ℝ) ^ (0.95 : ℝ) / Real.log N * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ)) *
        (1 / (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η))) :=
    ⟨_, fun _ _ => rfl⟩
  have hAmem : ∀ p1 ∈ A, p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N := by
    intro p hp
    rw [hA] at hp
    exact (Finset.mem_filter.mp hp).2
  have hBmem : ∀ p1 p2, p2 ∈ Bs p1 → p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
      (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ) := by
    intro p1 p2 hp
    rw [hBs] at hp
    exact (Finset.mem_filter.mp hp).2
  -- step 1: cover
  have hstep1 : ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
      ∑ x ∈ P, U x.1 x.2 := by
    apply twoH_sum_le_of_cover _ _ _ _
    · intro x hx
      obtain ⟨hx1, hx2⟩ := (hPmem x).mp hx
      obtain ⟨hp1, h1a, h1b⟩ := hAmem _ hx1
      obtain ⟨hp2, h2a, h2b⟩ := hBmem _ _ hx2
      obtain ⟨hpos, _⟩ := hTerm x.1 x.2 hp1 hp2 h1a h1b h2a h2b
      rw [hU]
      have h1 : (0 : ℝ) < x.1 := by exact_mod_cast hp1.pos
      have h2 : (0 : ℝ) < x.2 := by exact_mod_cast hp2.pos
      positivity
    · intro e he
      simp only [caiE118Two, Finset.mem_filter] at he
      obtain ⟨_, p1, hp1r, p2, hp2r, hp1, hp2, heq, h1a, h1b, h2a, h2b, _⟩ := he
      refine ⟨(p1, p2), ?_, by simpa using heq.symm, ?_⟩
      · rw [hP]
        simp only [Finset.mem_filter, Finset.mem_product, hA]
        exact ⟨⟨⟨hp1r, hp1, h1a, h1b⟩, hp2r⟩, hp2, h2a, h2b⟩
      · subst heq
        rw [hU]
        exact (hTerm p1 p2 hp1 hp2 h1a h1b h2a h2b).2
  -- step 2: split into p1 and p2
  have hstep2 : ∑ x ∈ P, U x.1 x.2 = ∑ p1 ∈ A, ∑ p2 ∈ Bs p1, U p1 p2 :=
    Finset.sum_finset_product' P A Bs hPmem
  -- step 3: group by block
  obtain ⟨Ai, hAi⟩ : ∃ Ai : ℕ → Finset ℕ, ∀ i, Ai i = (Finset.range (N + 1)).filter
      (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (t i) ≤ (p : ℝ) ∧
        (p : ℝ) < (N : ℝ) ^ (t (i + 1))) := ⟨_, fun _ => rfl⟩
  have hstep3 : ∑ p1 ∈ A, ∑ p2 ∈ Bs p1, U p1 p2 ≤
      ∑ i ∈ Finset.range m, ∑ p ∈ Ai i,
        (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p : ℝ)) * (K i + ε1) := by
    apply twoH_group_sum A m Ai (fun p1 => ∑ p2 ∈ Bs p1, U p1 p2)
      (fun i p => (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p : ℝ)) * (K i + ε1))
    · intro i hi p
      have := hK i hi
      positivity
    · intro p1 hp1
      obtain ⟨hpp, h1a, h1b⟩ := hAmem _ hp1
      have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hpp.pos
      have hxa : t 0 ≤ Real.log p1 / Real.log N := by
        rw [ht0]
        exact (twoH_pow_le_iff hN hp1pos).mp h1a
      have hxb : Real.log p1 / Real.log N < t m := by
        rw [htm]
        exact (twoH_lt_pow_iff hN hp1pos).mp h1b
      obtain ⟨i, him, hia, hib⟩ := twoH_find_block t m _ hxa hxb
      have hi : i ∈ Finset.range m := Finset.mem_range.mpr him
      refine ⟨i, hi, ?_, ?_⟩
      · rw [hAi]
        simp only [Finset.mem_filter]
        refine ⟨(hA ▸ hp1 : p1 ∈ (Finset.range (N + 1)).filter _) |> fun h =>
          (Finset.mem_filter.mp h).1, hpp, (twoH_pow_le_iff hN hp1pos).mpr hia,
          (twoH_lt_pow_iff hN hp1pos).mpr hib⟩
      · have hp1a : (N : ℝ) ^ (t i) ≤ p1 := (twoH_pow_le_iff hN hp1pos).mpr hia
        have hp1b : (p1 : ℝ) < (N : ℝ) ^ (t (i + 1)) := (twoH_lt_pow_iff hN hp1pos).mpr hib
        have key := twoH_inner_block N hN η (t i) (t (i + 1)) (K i) ε1 hη1
          (htb i hi).1 (htb i hi).2 (hR i hi) p1 hpp hp1a hp1b
        calc ∑ p2 ∈ Bs p1, U p1 p2 = ∑ p2 ∈ (Finset.range (N + 1)).filter
              (fun p : ℕ => Nat.Prime p ∧ z2 N ≤ (p : ℝ) ∧
                (p : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)), U p1 p2 := by rw [hBs]
          _ ≤ _ := by simpa only [hU] using key
  -- step 4: sum over blocks
  have hstep4 : ∑ i ∈ Finset.range m, ∑ p ∈ Ai i,
        (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p : ℝ)) * (K i + ε1) ≤
      (N : ℝ) ^ (0.95 : ℝ) / Real.log N *
        ∑ i ∈ Finset.range m, (K i + ε1) * (Real.log (t (i + 1) / t i) + ε2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hKi := hK i hi
    have hnn : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (K i + ε1) := by positivity
    calc ∑ p ∈ Ai i, (N : ℝ) ^ (0.95 : ℝ) / Real.log N * (1 / (p : ℝ)) * (K i + ε1)
        = ((N : ℝ) ^ (0.95 : ℝ) / Real.log N * (K i + ε1)) * ∑ p ∈ Ai i, (1 : ℝ) / p := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ ((N : ℝ) ^ (0.95 : ℝ) / Real.log N * (K i + ε1)) *
            (Real.log (t (i + 1) / t i) + ε2) := by
          apply mul_le_mul_of_nonneg_left _ hnn
          rw [hAi]
          exact hB i hi
      _ = _ := by ring
  exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4))

/-- Arithmetic of the grid: the nodes t i = 1/11 + i (1/3.29 - 1/11)/m. -/
theorem twoH_grid_facts (m : ℕ) (hm : 0 < m) (t : ℕ → ℝ)
    (ht : ∀ i : ℕ, t i = 1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m) :
    t 0 = 1 / 11 ∧ t m = 1 / 3.29 ∧
      (∀ i ∈ Finset.range m, 1 / 11 ≤ t i ∧ t i < t (i + 1) ∧ t (i + 1) ≤ 1 / 3.29) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (0 : ℝ) < 1 / 3.29 - 1 / 11 := by norm_num
  refine ⟨by rw [ht]; simp, ?_, ?_⟩
  · rw [ht]
    field_simp
    ring
  · intro i hi
    have him : i + 1 ≤ m := Finset.mem_range.mp hi
    have him' : ((i : ℝ) + 1) ≤ m := by exact_mod_cast him
    have h0 : 0 ≤ (i : ℝ) * (1 / 3.29 - 1 / 11) / m := by positivity
    have hpos : 0 < (1 / 3.29 - 1 / 11 : ℝ) / m := by positivity
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have h1 : t (i + 1) = t i + (1 / 3.29 - 1 / 11) / m := by
      rw [ht, ht, hcast]; ring
    have h2 : ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m ≤ 1 / 3.29 - 1 / 11 := by
      rw [div_le_iff₀ hmR]
      nlinarith [mul_le_mul_of_nonneg_right him' hc.le]
    refine ⟨by rw [ht]; linarith, by rw [h1]; linarith, ?_⟩
    rw [ht, hcast]
    linarith

/-- The block weights: 0 ≤ log (t (i+1)/t i) ≤ 3 on the grid. -/
theorem twoH_weight_bounds (a b : ℝ) (ha : 1 / 11 ≤ a) (hab : a < b) (hb : b ≤ 1 / 3.29) :
    0 ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ 3 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hq : 0 < b / a := div_pos (by linarith) hapos
  refine ⟨Real.log_nonneg ((one_le_div hapos).mpr hab.le), ?_⟩
  have h4 : b / a ≤ 4 := by
    rw [div_le_iff₀ hapos]
    have : (1 / 3.29 : ℝ) < 0.31 := by norm_num
    linarith
  have := Real.log_le_sub_one_of_pos hq
  linarith

/-- The numeric combination: with 0 ≤ K i ≤ 2, 0 ≤ w i ≤ 3, ε ≤ 1 and 12 m ε ≤ δ. -/
theorem twoH_numeric (m : ℕ) (K w : ℕ → ℝ) (ε δ c0 : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεm : 12 * (m : ℝ) * ε ≤ δ)
    (hK : ∀ i ∈ Finset.range m, 0 ≤ K i ∧ K i ≤ 2)
    (hw : ∀ i ∈ Finset.range m, 0 ≤ w i ∧ w i ≤ 3)
    (hsum : ∑ i ∈ Finset.range m, w i * K i ≤ c0 + δ / 2) :
    ∑ i ∈ Finset.range m, (K i + ε) * (w i + ε) ≤ c0 + δ := by
  have h1 : ∀ i ∈ Finset.range m, (K i + ε) * (w i + ε) ≤ w i * K i + 6 * ε := by
    intro i hi
    obtain ⟨k0, k2⟩ := hK i hi
    obtain ⟨w0, w3⟩ := hw i hi
    nlinarith [mul_le_mul_of_nonneg_right k2 hε0.le, mul_le_mul_of_nonneg_right w3 hε0.le,
      mul_le_mul_of_nonneg_left hε1 hε0.le]
  calc ∑ i ∈ Finset.range m, (K i + ε) * (w i + ε)
      ≤ ∑ i ∈ Finset.range m, (w i * K i + 6 * ε) := Finset.sum_le_sum h1
    _ = ∑ i ∈ Finset.range m, w i * K i + (m : ℝ) * (6 * ε) := by
        rw [Finset.sum_add_distrib]
        simp
    _ ≤ c0 + δ := by nlinarith

/-- The statement of leaf118TwoH_prime_sum, proved from twoH_primeBlock_le,
twoH_primeRiemann_le, twoH_riemann_limit and twoH_term_le. Those four are proved in the sibling files, so this is PROVED. -/
theorem leaf118TwoH_prime_sum_from_pieces (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  classical
  obtain ⟨m, hm, η0, hη0, H⟩ := twoH_riemann_limit (δ / 2) (by positivity)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min η0 (1 / 10) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; exact lt_min hη0 (by norm_num)
  have hη1 : η ≤ 1 / 10 := by rw [hη]; exact min_le_right _ _
  have hηη0 : η ≤ η0 := by rw [hη]; exact min_le_left _ _
  obtain ⟨hKH, hsumH⟩ := H η hηpos.le hηη0
  obtain ⟨NT, hNT⟩ := twoH_term_le η hηpos hη1
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i : ℕ, t i = 1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ → ℝ, ∀ i : ℕ, K i =
      ∫ b in (1 / 3.29 : ℝ)..((1 - t i) / 2), (1 / (1 - t (i + 1) - η - b)) / b :=
    ⟨_, fun _ => rfl⟩
  have hcast : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := fun i => by push_cast; ring
  have hKH' : ∀ i ∈ Finset.range m, K i = ∫ b in (1 / 3.29 : ℝ)..((1 - (1 / 11 + (i : ℝ) *
      (1 / 3.29 - 1 / 11) / m)) / 2),
      (1 / (1 - (1 / 11 + ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m) - η - b)) / b := by
    intro i _
    rw [hKdef, ht i, ht (i + 1), hcast]
  obtain ⟨ht0, htm, htb⟩ := twoH_grid_facts m hm t ht
  have hK : ∀ i ∈ Finset.range m, 0 ≤ K i ∧ K i ≤ 2 := by
    intro i hi
    rw [hKH' i hi]
    exact hKH i hi
  set w : ℕ → ℝ := fun i => Real.log (t (i + 1) / t i) with hwdef
  have hw : ∀ i ∈ Finset.range m, 0 ≤ w i ∧ w i ≤ 3 := fun i hi =>
    twoH_weight_bounds _ _ (htb i hi).1 (htb i hi).2.1 (htb i hi).2.2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (δ / (12 * m)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have hεm : 12 * (m : ℝ) * ε ≤ δ := by
    have : ε ≤ δ / (12 * m) := by rw [hε]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hsum : ∑ i ∈ Finset.range m, w i * K i ≤
      (∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ / 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hsumH
    show Real.log (t (i + 1) / t i) * K i = _
    rw [hKH' i hi, ht i, ht (i + 1), hcast]
  have hnum := twoH_numeric m K w ε δ _ hε0 hε1 hεm hK hw hsum
  -- the thresholds
  have hblk : ∀ i : ℕ, ∃ N0 : ℕ, i ∈ Finset.range m → ∀ N : ℕ, N0 ≤ N →
      (∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ ((1 - t i) / 2)),
        (1 / (1 - t (i + 1) - η - Real.log p / Real.log N)) / p ≤ K i + ε) ∧
      (∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (t i) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ (t (i + 1))), (1 : ℝ) / p ≤
        Real.log (t (i + 1) / t i) + ε) := by
    intro i
    by_cases hi : i ∈ Finset.range m
    · obtain ⟨hti0, hti1, hti2⟩ := htb i hi
      have hbpos : (1 / 3.29 : ℝ) < (1 - t i) / 2 := by linarith
      have hden : ∀ b : ℝ, b ≤ (1 - t i) / 2 → 0 < 1 - t (i + 1) - η - b := by
        intro b hb
        have : (1 / 3.29 : ℝ) < 0.31 := by norm_num
        linarith
      have hbmem : ∀ b ∈ Set.Icc (1 / 3.29 : ℝ) ((1 - t i) / 2), b ≠ 0 ∧ 0 < 1 - t (i + 1) - η - b :=
        fun b hb => ⟨by have : (0 : ℝ) < 1 / 3.29 := by norm_num
                        linarith [hb.1], hden b hb.2⟩
      obtain ⟨N1, h1⟩ := twoH_primeRiemann_le (1 / 3.29) ((1 - t i) / 2) (by norm_num) hbpos
        (by linarith) (fun b => 1 / (1 - t (i + 1) - η - b))
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun b hb => ne_of_gt (hbmem b hb).2))
        (fun b hb => (one_div_pos.mpr (hbmem b hb).2).le) ε hε0
      obtain ⟨N2, h2⟩ := twoH_primeBlock_le (t i) (t (i + 1))
        (lt_of_lt_of_le (by norm_num) hti0) hti1 (by linarith) ε hε0
      refine ⟨max N1 N2, fun _ N hN => ⟨?_, h2 N (le_of_max_le_right hN)⟩⟩
      have := h1 N (le_of_max_le_left hN)
      rw [hKdef]
      exact this
    · exact ⟨0, fun h => absurd h hi⟩
  choose N1 hN1 using hblk
  refine ⟨max (max NT 2) (Finset.sup (Finset.range m) N1), fun N hN => ?_⟩
  have hNT' : NT ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNs : ∀ i ∈ Finset.range m, N1 i ≤ N := fun i hi =>
    le_trans (Finset.le_sup hi) (le_trans (le_max_right _ _) hN)
  have hN1R : (1 : ℝ) < N := by exact_mod_cast hN2
  have hcore := twoH_core N hN1R η m t K ε ε hη1 ht0 htm
    (fun i hi => ⟨(htb i hi).1, (htb i hi).2.2⟩) (fun i hi => (hK i hi).1) hε0.le
    (hNT N hNT') (fun i hi => (hN1 i hi N (hNs i hi)).1)
    (fun i hi => (hN1 i hi N (hNs i hi)).2)
  have hC : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_pos hN1R).le
  calc _ ≤ _ := hcore
    _ ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N *
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) :=
        mul_le_mul_of_nonneg_left hnum hC
    _ = _ := by ring

/-- Assembly: the exact statement of leaf118Two_huxley, from leaf118TwoH_prime_sum_from_pieces,
the proved Li increment bound and leaf118TwoH_endpoint. The four pieces are proved in the sibling files. -/
theorem leaf118Two_huxley_from_pieces (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      caiX118Two N 0.95 ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  obtain ⟨N1, h1⟩ := leaf118TwoH_endpoint
  obtain ⟨N2, h2⟩ := leaf118TwoH_prime_sum_from_pieces δ hδ
  refine ⟨max N1 N2, fun N hN => ?_⟩
  refine le_trans ?_ (h2 N (le_of_max_le_right hN))
  unfold caiX118Two
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hep, h2e⟩ := h1 N (le_of_max_le_left hN) e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hep
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hab : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (by linarith) heR.le
  refine le_trans (li118_inc_le_H _ _ h2e hab) (le_of_eq ?_)
  have hl : 0 < Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := Real.log_pos (by linarith)
  field_simp
  ring

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.twoH_sum_le_of_cover
#print axioms LeanLab.Cai2002.twoH_group_sum
#print axioms LeanLab.Cai2002.twoH_find_block
#print axioms LeanLab.Cai2002.twoH_term_step
#print axioms LeanLab.Cai2002.twoH_inner_block
#print axioms LeanLab.Cai2002.twoH_core
#print axioms LeanLab.Cai2002.twoH_grid_facts
#print axioms LeanLab.Cai2002.twoH_weight_bounds
#print axioms LeanLab.Cai2002.twoH_numeric
#print axioms LeanLab.Cai2002.leaf118TwoH_prime_sum_from_pieces
#print axioms LeanLab.Cai2002.leaf118Two_huxley_from_pieces

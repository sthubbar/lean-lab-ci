/-
Split of the Buchstab sum estimate leaf118TwoB_buchstab_sum into the rank-one chains
and the tail of nonempty even chains of rank at least three. The Buchstab decomposition
is proved; the two leaf bounds are left open.
-/
import LeanLab.Cai2002.Split118SieveTwoBuchstab

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

private theorem telescope_rank_one_q4t9z (g : ℕ → ℝ) (M : Finset ℕ) :
    ∑ q ∈ M, (∏ p ∈ M.filter (fun p => p < q), (1 - g p)) * g q =
      1 - ∏ p ∈ M, (1 - g p) := by
  induction M using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun hm => lt_irrefl a (ha a hm)
    have h1 : (insert a s).filter (fun p => p < a) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a)]
      exact Finset.filter_true_of_mem ha
    have h2 : ∀ q ∈ s, (insert a s).filter (fun p => p < q) =
        s.filter (fun p => p < q) := by
      intro q hq
      rw [Finset.filter_insert, if_neg (not_lt.mpr (ha q hq).le)]
    rw [Finset.sum_insert has, h1, Finset.prod_insert has]
    have h3 : ∑ q ∈ s, (∏ p ∈ (insert a s).filter (fun p => p < q), (1 - g p)) * g q =
        ∑ q ∈ s, (∏ p ∈ s.filter (fun p => p < q), (1 - g p)) * g q :=
      Finset.sum_congr rfl (fun q hq => by rw [h2 q hq])
    rw [h3, ih]
    ring

open Classical in
/-- LEAF: the rank-one part of the Buchstab sum, over the empty chain T = ∅ with q³ ≥ D,
is bounded by (1/2 + ε/3) times the product V = ∏_{p ∈ PP} (1 - g p). This is the
telescoping step together with the reciprocal product estimate at w = D^{1/3}. -/
theorem leaf118TwoB_rank_one_bound (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤
        (∏ p ∈ PP, (1 - g p)) * (1 / 2 + ε / 3) := by
  refine ⟨max 8 (Real.exp (27 * K / (2 * ε))), fun D hD PP hPP g hg hA2 => ?_⟩
  have hD8 : 8 ≤ D := le_trans (le_max_left _ _) hD
  have hDe : Real.exp (27 * K / (2 * ε)) ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < D := by linarith
  set w : ℝ := D ^ ((1 : ℝ) / 3) with hw
  have hwpos : 0 < w := Real.rpow_pos_of_pos hDpos _
  have hw3 : w ^ 3 = D := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    norm_num
  have hw2 : 2 ≤ w := by
    by_contra h
    have : w ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ (not_le.mp h) hwpos.le (by norm_num)
    rw [hw3] at this
    norm_num at this
    linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogz : Real.log (Real.sqrt D) = Real.log D / 2 := by
    rw [Real.log_sqrt hDpos.le]
  set S := PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3) with hS
  set R := PP.filter (fun q : ℕ => ¬ D ≤ (q : ℝ) ^ 3) with hR
  have hSeq : S = PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) := by
    ext p
    simp only [hS, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hle⟩
      refine ⟨hp, ?_, (hPP p hp).2⟩
      by_contra h
      have : (p : ℝ) ^ 3 < w ^ 3 := pow_lt_pow_left₀ (not_le.mp h) (Nat.cast_nonneg p) (by norm_num)
      rw [hw3] at this
      linarith
    · rintro ⟨hp, hle, _⟩
      refine ⟨hp, ?_⟩
      rw [← hw3]
      exact pow_le_pow_left₀ hwpos.le hle 3
  have hSeq2 : S = PP.filter (fun p : ℕ => w ≤ (p : ℝ)) := by
    ext p
    simp only [hSeq, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hle, _⟩
      exact ⟨hp, hle⟩
    · rintro ⟨hp, hle⟩
      exact ⟨hp, hle, (hPP p hp).2⟩
  have hgS : ∀ p ∈ S, 0 < 1 - g p := fun p hp =>
    by have := (hg p (Finset.mem_filter.mp hp).1).2; linarith
  have hVSpos : 0 < ∏ p ∈ S, (1 - g p) := Finset.prod_pos hgS
  have hVRnn : 0 ≤ ∏ p ∈ R, (1 - g p) := Finset.prod_nonneg (fun p hp =>
    by have := (hg p (Finset.mem_filter.mp hp).1).2; linarith)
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
    rw [← telescope_rank_one_q4t9z g S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hsplitq q hq]
    ring
  have hPPsplit : ∏ p ∈ PP, (1 - g p) = (∏ p ∈ S, (1 - g p)) * ∏ p ∈ R, (1 - g p) := by
    rw [hS, hR, Finset.prod_filter_mul_prod_filter_not]
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hfirst, hSe]
    simp only [Finset.prod_empty, sub_self, mul_zero]
    rw [hPPsplit, hSe]
    simp only [Finset.prod_empty, one_mul]
    exact mul_nonneg hVRnn (by linarith)
  · set q0 := S.min' hSne with hq0def
    have hq0S : q0 ∈ S := S.min'_mem hSne
    have hq0PP : q0 ∈ PP := (Finset.mem_filter.mp hq0S).1
    have hq0prime : q0.Prime := (hPP q0 hq0PP).1
    have hq0two : 2 ≤ (q0 : ℝ) := by
      have := hq0prime.two_le
      exact_mod_cast this
    have hq0lt : (q0 : ℝ) < Real.sqrt D := (hPP q0 hq0PP).2
    have hSeven : S = PP.filter (fun p : ℕ => q0 ≤ p) := by
      ext p
      simp only [hS, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hDp⟩
        refine ⟨hp, ?_⟩
        by_contra hlt
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hDp⟩
        exact hlt (S.min'_le p hpS)
      · rintro ⟨hp, hqp⟩
        refine ⟨hp, ?_⟩
        have hDq : D ≤ (q0 : ℝ) ^ 3 := (Finset.mem_filter.mp hq0S).2
        have hqpR : (q0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
        have := pow_le_pow_left₀ (Nat.cast_nonneg q0) hqpR 3
        linarith
    have hA := hA2 (q0 : ℝ) hq0two hq0lt
    have hfilt : PP.filter (fun p : ℕ => (q0 : ℝ) ≤ (p : ℝ)) = S := by
      rw [hSeven]
      apply Finset.filter_congr
      intro p
      simp
    rw [hfilt, Finset.prod_inv_distrib] at hA
    have hlogq0_pos : 0 < Real.log (q0 : ℝ) := Real.log_pos (by linarith)
    have hlogq0_ge : Real.log D / 3 ≤ Real.log (q0 : ℝ) := by
      have hDq : D ≤ (q0 : ℝ) ^ 3 := (Finset.mem_filter.mp hq0S).2
      have h := Real.log_le_log hDpos hDq
      have hpow : Real.log ((q0 : ℝ) ^ 3) = 3 * Real.log (q0 : ℝ) := by
        rw [show (q0 : ℝ) ^ 3 = (q0 : ℝ) ^ (3 : ℕ) by norm_num]
        rw [Real.log_pow]
        norm_num
      linarith
    have hratio : Real.log (Real.sqrt D) / Real.log (q0 : ℝ) ≤ 3 / 2 := by
      rw [hlogz, div_le_iff₀ hlogq0_pos]
      nlinarith [hlogq0_ge, hlogD]
    have hAle : (∏ p ∈ S, (1 - g p))⁻¹ ≤ 3 / 2 * (1 + K / Real.log (q0 : ℝ)) := by
      calc (∏ p ∈ S, (1 - g p))⁻¹
          ≤ Real.log (Real.sqrt D) / Real.log (q0 : ℝ) * (1 + K / Real.log (q0 : ℝ)) := hA
        _ ≤ 3 / 2 * (1 + K / Real.log (q0 : ℝ)) := by gcongr
    have hKe : K / Real.log (q0 : ℝ) ≤ 3 * K / Real.log D := by
      rw [div_le_iff₀ hlogq0_pos]
      have hcoef : 0 ≤ 3 * K / Real.log D := div_nonneg (by positivity) hlogD.le
      calc K = (3 * K / Real.log D) * (Real.log D / 3) := by field_simp
        _ ≤ (3 * K / Real.log D) * Real.log (q0 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogq0_ge hcoef
    have hlog9 : 27 * K / (2 * ε) ≤ Real.log D := by
      rw [← Real.log_exp (27 * K / (2 * ε))]
      exact Real.log_le_log (Real.exp_pos _) hDe
    have hlog9b : 27 * K ≤ 2 * ε * Real.log D := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hlog9
      nlinarith [h]
    have hmain : 9 * K / (2 * Real.log D) ≤ ε / 3 := by
      have h2 : 0 < 2 * Real.log D := by positivity
      rw [div_le_iff₀ h2]
      nlinarith [hlog9b, hK, hε, hlogD]
    have hAle2 : (∏ p ∈ S, (1 - g p))⁻¹ ≤ 3 / 2 + ε / 3 := by
      have hm : (3 / 2 : ℝ) * (K / Real.log (q0 : ℝ)) ≤ 9 * K / (2 * Real.log D) := by
        calc (3 / 2 : ℝ) * (K / Real.log (q0 : ℝ))
            ≤ (3 / 2 : ℝ) * (3 * K / Real.log D) :=
              mul_le_mul_of_nonneg_left hKe (by norm_num)
          _ = 9 * K / (2 * Real.log D) := by
              field_simp
              ring
      linarith [hAle, hm, hmain]
    have hineq : 1 - ∏ p ∈ S, (1 - g p) ≤
        (∏ p ∈ S, (1 - g p)) * (1 / 2 + ε / 3) := by
      have hm := mul_le_mul_of_nonneg_left hAle2 hVSpos.le
      have hleft : (∏ p ∈ S, (1 - g p)) * (∏ p ∈ S, (1 - g p))⁻¹ = 1 := by
        field_simp
      rw [hleft] at hm
      nlinarith [hm]
    rw [hfirst, hPPsplit]
    calc (∏ p ∈ R, (1 - g p)) * (1 - ∏ p ∈ S, (1 - g p))
        ≤ (∏ p ∈ R, (1 - g p)) * ((∏ p ∈ S, (1 - g p)) * (1 / 2 + ε / 3)) :=
          mul_le_mul_of_nonneg_left hineq hVRnn
      _ = ((∏ p ∈ S, (1 - g p)) * ∏ p ∈ R, (1 - g p)) * (1 / 2 + ε / 3) := by ring

open Classical in
/-- LEAF: the tail of the Buchstab sum over the nonempty even chains T of rank at least
three is bounded by (e^γ - 3/2 + 2ε/3) times the product V = ∏_{p ∈ PP} (1 - g p).
This is the inductive estimate for the remaining failing chains. -/
theorem leaf118TwoB_tail_bound (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          (Real.exp Real.eulerMascheroniConstant - 3 / 2 + 2 * ε / 3) := by
  sorry

open Classical in
private theorem buchstab_split_leaf118TwoB (D : ℝ) (g : ℕ → ℝ) (PP : Finset ℕ) :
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
/-- Assembly of leaf118TwoB_buchstab_sum from the rank-one bound and the tail bound. -/
theorem leaf118TwoB_buchstab_sum_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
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
  obtain ⟨D1, h1⟩ := leaf118TwoB_rank_one_bound K hK ε hε
  obtain ⟨D2, h2⟩ := leaf118TwoB_tail_bound K hK ε hε
  refine ⟨max D1 D2, fun D hD PP hPP g hg hA2 => ?_⟩
  have h1' := h1 D (le_trans (le_max_left _ _) hD) PP hPP g hg hA2
  have h2' := h2 D (le_trans (le_max_right _ _) hD) PP hPP g hg hA2
  rw [buchstab_split_leaf118TwoB D g PP]
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2
    linarith)
  calc (∏ p ∈ PP, (1 - g p)) +
        ((∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
            (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) +
          ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) +
        ((∏ p ∈ PP, (1 - g p)) * (1 / 2 + ε / 3) +
          (∏ p ∈ PP, (1 - g p)) *
            (Real.exp Real.eulerMascheroniConstant - 3 / 2 + 2 * ε / 3)) := by
        linarith [h1', h2']
    _ = (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by ring

end LeanLab.Cai2002

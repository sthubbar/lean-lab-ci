/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
Express the three coupled conditions as four comparisons of bounded
integers. The product interval uses one comparison for each endpoint. -/
theorem upper_half_case_three_coordinates (N : ℕ) (D V : ℝ) :
    ∃ cuts : List ((ℕ → ℕ) × (ℕ → ℕ)), cuts.length = 4 ∧
      (∀ p ∈ cuts, ∀ e ∈ Finset.Icc 1 N, p.1 e ≤ N + 1) ∧
      (∀ p ∈ cuts, ∀ f ∈ Finset.Icc 1 N, p.2 f ≤ N + 1) ∧
      ∀ e f : ℕ, e ∈ Finset.Icc 1 N → f ∈ Finset.Icc 1 N → 1 < e → 1 < f →
        ((∀ p ∈ cuts, p.1 e < p.2 f) ↔
          (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
          D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
          ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q) := by
  let top (f : ℕ) := f.primeFactors.sup id
  let ceilCap (U : ℝ) (e : ℕ) := min (N + 1) ⌈U / (e : ℝ)⌉₊
  let cuts : List ((ℕ → ℕ) × (ℕ → ℕ)) :=
    [(ceilCap D, fun f => f + 1),
      (fun e => N + 1 - ceilCap (2 * D) e, fun f => N + 1 - f),
      (fun e => N + 1 - e.minFac, fun f => N + 1 - top f),
      (ceilCap V, fun f => top f + 1)]
  have htop (f : ℕ) : top f ≤ f := by
    refine Finset.sup_le ?_
    intro q hq
    obtain ⟨-, hd, h0⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
  refine ⟨cuts, rfl, ?_, ?_, ?_⟩
  · intro p hp e he
    dsimp only [cuts] at hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact min_le_left _ _
    · exact Nat.sub_le _ _
    · exact Nat.sub_le _ _
    · exact min_le_left _ _
  · intro p hp f hf
    dsimp only [cuts] at hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Nat.succ_le_succ (Finset.mem_Icc.mp hf).2
    · exact Nat.sub_le _ _
    · exact Nat.sub_le _ _
    · exact Nat.succ_le_succ ((htop f).trans (Finset.mem_Icc.mp hf).2)
  · intro e f he hf he1 hf1
    have heN := (Finset.mem_Icc.mp he).2
    have hfN := (Finset.mem_Icc.mp hf).2
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hC (U : ℝ) (n : ℕ) (hn : n ≤ N) :
        ceilCap U e < n + 1 ↔ U ≤ (e : ℝ) * n := by
      have heq : (min (N + 1) ⌈U / (e : ℝ)⌉₊ < n + 1) ↔ ⌈U / (e : ℝ)⌉₊ ≤ n := by omega
      dsimp only [ceilCap]
      rw [heq, Nat.ceil_le, div_le_iff₀ he0, mul_comm]
    have hU :
        N + 1 - ceilCap (2 * D) e < N + 1 - f ↔ ((e * f : ℕ) : ℝ) < 2 * D := by
      have hb : ceilCap (2 * D) e ≤ N + 1 := min_le_left _ _
      have ht : ceilCap (2 * D) e ≤ f ↔ 2 * D ≤ (e : ℝ) * f := by
        simpa only [Nat.lt_succ_iff] using hC (2 * D) f hfN
      calc
        _ ↔ ¬ceilCap (2 * D) e ≤ f := by omega
        _ ↔ _ := by rw [ht, not_le, Nat.cast_mul]
    obtain ⟨q, hq, hqtop⟩ : ∃ q ∈ f.primeFactors, top f = q := by
      have hne : f.primeFactors.Nonempty :=
        ⟨f.minFac, Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
      obtain ⟨q, hq, heq⟩ := f.primeFactors.exists_mem_eq_sup hne id
      exact ⟨q, hq, heq⟩
    have hq' := Nat.mem_primeFactors.mp hq
    have hqle (r : ℕ) (hr : r.Prime) (hrf : r ∣ f) : r ≤ top f :=
      Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hr, hrf, by omega⟩)
    have hOrder :
        N + 1 - e.minFac < N + 1 - top f ↔
          ∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p := by
      have hmin := (Nat.minFac_le (show 0 < e by omega)).trans heN
      have hmax := (htop f).trans hfN
      have heq : (N + 1 - e.minFac < N + 1 - top f) ↔ top f < e.minFac := by omega
      rw [heq]
      constructor
      · intro h p r hp hr hpe hrf
        exact (lt_of_le_of_lt (hqle r hr hrf) h).trans_le (Nat.minFac_le_of_dvd hp.two_le hpe)
      · intro h
        rw [hqtop]
        exact h e.minFac q (Nat.minFac_prime (by omega)) hq'.1 (Nat.minFac_dvd _) hq'.2.1
    have hCross : (V ≤ (e : ℝ) * (top f : ℝ)) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q := by
      constructor
      · rw [hqtop]
        exact fun h => ⟨q, hq'.1, hq'.2.1, h⟩
      · rintro ⟨r, hr, hrf, hV⟩
        exact hV.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hqle r hr hrf) he0.le)
    simp only [cuts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [hC D f hfN, hU, hOrder, hC V (top f) ((htop f).trans hfN), hCross, Nat.cast_mul]
    tauto

end LeanLab.KumchevLiu2007.BlockSplit628

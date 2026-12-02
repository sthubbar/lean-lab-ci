/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- LEAF. Class EASY. P0088 page 10 Lemma 3.3 and page 12 Case 3.
A strict comparison of integers below twice a positive cutoff splits into
the crossing comparison and the comparison of residues within each half.
The two signs project onto pairs in the same half. -/
theorem upper_half_order_cut_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M m k : ℕ) (hm : m < 2 * M) (hk : k < 2 * M) (v : E) :
    (if m < k then v else 0) =
      (if m < M ∧ M ≤ k then v else 0) +
      (1 / 2 : ℂ) • ((if m % M < k % M then v else 0) +
        (if m % M < k % M then
          ((if m < M then (1 : ℂ) else -1) * (if k < M then (1 : ℂ) else -1)) • v
          else 0)) := by
  have mod_of_ge (n : ℕ) (hlo : M ≤ n) (hhi : n < 2 * M) : n % M = n - M := by
    rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega : n - M < M)]
  by_cases hml : m < M <;> by_cases hkl : k < M
  · simp only [hml, hkl, Nat.mod_eq_of_lt hml, Nat.mod_eq_of_lt hkl, ite_true, one_mul,
      one_smul, Nat.not_le_of_lt hkl, and_false, ite_false, zero_add]
    split <;> simp_all
    module
  · have hmk : m < k := by omega
    simp only [hml, hkl, hmk, ite_true, ite_false, one_mul, neg_one_smul,
      Nat.le_of_not_gt hkl, and_true]
    split <;> simp
  · have hmk : ¬m < k := by omega
    simp only [hml, hkl, hmk, ite_true, ite_false, mul_one, neg_one_smul, false_and]
    split <;> simp
  · have hres : m - M < k - M ↔ m < k := by omega
    simp only [hml, hkl, mod_of_ge m (by omega) hm, mod_of_ge k (by omega) hk, hres,
      ite_false, false_and, neg_mul_neg, one_mul, one_smul, zero_add]
    split <;> simp_all
    module

/-- LEAF. Class MEDIUM. P0088 page 10 Lemma 3.3 and page 12 Case 3.
Removing one order cut in a finite sum with separated coefficients costs at
most the binary length of the comparison coordinates in norm. The new
coefficients are bounded by the original ones. The norm may be a window
L2 norm, so the coefficients can be chosen for the whole window at once. -/
theorem upper_half_order_cut_bound {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset ι) (T : Finset κ) (F : ι → κ → E) (J : ℕ)
    (l : ι → ℕ) (r : κ → ℕ) (hl : ∀ i ∈ S, l i < 2 ^ J) (hr : ∀ k ∈ T, r k < 2 ^ J)
    (a : ι → ℂ) (b : κ → ℂ) :
    ∃ (a' : ι → ℂ) (b' : κ → ℂ), (∀ i, ‖a' i‖ ≤ ‖a i‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ‖∑ i ∈ S, ∑ k ∈ T, if l i < r k then (a i * b k) • F i k else 0‖ ≤
        (J : ℝ) * ‖∑ i ∈ S, ∑ k ∈ T, (a' i * b' k) • F i k‖ := by
  classical
  induction J generalizing l r a b with
  | zero =>
    refine ⟨a, b, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
    have he : (∑ i ∈ S, ∑ k ∈ T, if l i < r k then (a i * b k) • F i k else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk => ?_
      have h₁ := hl i hi
      have h₂ := hr k hk
      simp only [pow_zero] at h₁ h₂
      simp only [show ¬l i < r k by omega, ite_false]
    simp [he]
  | succ J ih =>
    let M : ℕ := 2 ^ J
    let low (i : ι) := if l i < M then a i else 0
    let high (k : κ) := if r k < M then 0 else b k
    let sign (n : ℕ) : ℂ := if n < M then 1 else -1
    let aS (i : ι) := sign (l i) * a i
    let bS (k : κ) := sign (r k) * b k
    let full (u : ι → ℂ) (v : κ → ℂ) := ∑ i ∈ S, ∑ k ∈ T, (u i * v k) • F i k
    let cut (u : ι → ℂ) (v : κ → ℂ) :=
      ∑ i ∈ S, ∑ k ∈ T, if l i % M < r k % M then (u i * v k) • F i k else 0
    have hlow (i : ι) : ‖low i‖ ≤ ‖a i‖ := by
      dsimp only [low]
      split <;> simp
    have hhigh (k : κ) : ‖high k‖ ≤ ‖b k‖ := by
      dsimp only [high]
      split <;> simp
    have haS (i : ι) : ‖aS i‖ = ‖a i‖ := by
      dsimp only [aS, sign]
      split <;> simp
    have hbS (k : κ) : ‖bS k‖ = ‖b k‖ := by
      dsimp only [bS, sign]
      split <;> simp
    have hM : 0 < M := by dsimp [M]; positivity
    have hmod (n : ℕ) : n % M < 2 ^ J := Nat.mod_lt _ hM
    obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ :=
      ih (fun i => l i % M) (fun k => r k % M) (fun i _ => hmod _) (fun k _ => hmod _) a b
    obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ :=
      ih (fun i => l i % M) (fun k => r k % M) (fun i _ => hmod _) (fun k _ => hmod _) aS bS
    let B := max ‖full low high‖ (max ‖full a₁ b₁‖ ‖full a₂ b₂‖)
    have hpeak : ∃ (u : ι → ℂ) (v : κ → ℂ), (∀ i, ‖u i‖ ≤ ‖a i‖) ∧ (∀ k, ‖v k‖ ≤ ‖b k‖) ∧ ‖full u v‖ = B := by
      rcases le_total (max ‖full a₁ b₁‖ ‖full a₂ b₂‖) ‖full low high‖ with h | h
      · exact ⟨low, high, hlow, hhigh, (max_eq_left h).symm⟩
      rcases le_total ‖full a₂ b₂‖ ‖full a₁ b₁‖ with h' | h'
      · exact ⟨a₁, b₁, ha₁, hb₁, by simp only [B, max_eq_right h, max_eq_left h']⟩
      · exact ⟨a₂, b₂, fun i => (ha₂ i).trans_eq (haS i), fun k => (hb₂ k).trans_eq (hbS k),
          by simp only [B, max_eq_right h, max_eq_right h']⟩
    obtain ⟨u, v, hu, hv, hB⟩ := hpeak
    refine ⟨u, v, hu, hv, ?_⟩
    change _ ≤ (↑(J + 1) : ℝ) * ‖full u v‖
    have he :
        (∑ i ∈ S, ∑ k ∈ T, if l i < r k then (a i * b k) • F i k else 0) =
          full low high + (1 / 2 : ℂ) • (cut a b + cut aS bS) := by
      simp only [full, cut, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
      have hm : l i < 2 * M := by simpa [M, pow_succ, mul_comm] using hl i hi
      have hk' : r k < 2 * M := by simpa [M, pow_succ, mul_comm] using hr k hk
      rw [upper_half_order_cut_step M (l i) (r k) hm hk']
      congr 1
      · dsimp only [low, high]
        by_cases hli : l i < M <;> by_cases hrk : r k < M <;>
          simp [hli, hrk, Nat.le_of_not_gt]
      · congr 1
        split
        · dsimp only [aS, bS, sign]
          rw [smul_smul]
          congr 1
          ac_rfl
        · rfl
    rw [he, hB]
    have h₁' : ‖cut a b‖ ≤ (J : ℝ) * B :=
      h₁.trans (mul_le_mul_of_nonneg_left
        ((le_max_left ‖full a₁ b₁‖ ‖full a₂ b₂‖).trans (le_max_right _ _)) (Nat.cast_nonneg _))
    have h₂' : ‖cut aS bS‖ ≤ (J : ℝ) * B :=
      h₂.trans (mul_le_mul_of_nonneg_left
        ((le_max_right ‖full a₁ b₁‖ ‖full a₂ b₂‖).trans (le_max_right _ _)) (Nat.cast_nonneg _))
    have hnorm (w : E) : ‖(1 / 2 : ℂ) • w‖ = (1 / 2 : ℝ) * ‖w‖ := by
      rw [norm_smul, norm_div]
      norm_num
    calc
      _ ≤ ‖full low high‖ + (1 / 2 : ℝ) * ‖cut a b + cut aS bS‖ := by
        rw [← hnorm]
        exact norm_add_le _ _
      _ ≤ B + (1 / 2 : ℝ) * ((J : ℝ) * B + (J : ℝ) * B) :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add h₁' h₂')) (by norm_num))
      _ = _ := by push_cast; ring

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
Several ordered comparisons can be removed in succession. Each comparison
costs at most J in norm when both coordinates are below 2 to the J. -/
theorem upper_half_order_cuts_bound {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset ι) (T : Finset κ) (F : ι → κ → E) (J : ℕ)
    (cuts : List ((ι → ℕ) × (κ → ℕ)))
    (hl : ∀ p ∈ cuts, ∀ i ∈ S, p.1 i < 2 ^ J)
    (hr : ∀ p ∈ cuts, ∀ k ∈ T, p.2 k < 2 ^ J)
    (a : ι → ℂ) (b : κ → ℂ) :
    ∃ (a' : ι → ℂ) (b' : κ → ℂ), (∀ i, ‖a' i‖ ≤ ‖a i‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ‖∑ i ∈ S, ∑ k ∈ T, if ∀ p ∈ cuts, p.1 i < p.2 k then (a i * b k) • F i k else 0‖ ≤
        (J : ℝ) ^ cuts.length * ‖∑ i ∈ S, ∑ k ∈ T, (a' i * b' k) • F i k‖ := by
  classical
  induction cuts generalizing a b with
  | nil => exact ⟨a, b, fun _ => le_rfl, fun _ => le_rfl, by simp⟩
  | cons p cuts ih =>
    let G i k := if ∀ q ∈ cuts, q.1 i < q.2 k then F i k else 0
    obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := upper_half_order_cut_bound S T G J p.1 p.2
      (hl p List.mem_cons_self) (hr p List.mem_cons_self) a b
    obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ := ih
      (fun q h => hl q (List.mem_cons_of_mem p h))
      (fun q h => hr q (List.mem_cons_of_mem p h)) a₁ b₁
    have hh (u : ι → ℂ) (v : κ → ℂ) (i : ι) (k : κ) :
        (u i * v k) • G i k =
          if ∀ q ∈ cuts, q.1 i < q.2 k then (u i * v k) • F i k else 0 := by
      dsimp [G]
      split <;> simp
    simp only [hh, ← ite_and, List.forall_mem_cons] at h₁ ⊢
    refine ⟨a₂, b₂, fun i => (ha₂ i).trans (ha₁ i), fun k => (hb₂ k).trans (hb₁ k), ?_⟩
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg J)).trans_eq (by
      rw [List.length_cons, pow_succ]
      ring))

end LeanLab.KumchevLiu2007.BlockSplit628

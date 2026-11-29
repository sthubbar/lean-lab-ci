/-
Pintz and Althöfer page 8, display 4.14. Residue class summation for the negative frequencies.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.DQLemma9Decisions

namespace LeanLab.ExceptionalSet.PeriodicEnergy741

open Finset

/-- Sum an inverse square tail with a periodic nonnegative weight of bounded mass per period. -/
theorem negative_energy_of_period (q : ℕ) (hq : 1 ≤ q) {B H : ℝ}
    (hB : 0 < B) (hqB : (q : ℝ) * B ≤ 1) (hH : 0 ≤ H)
    (W : ℕ → ℝ) (hW : ∀ r, 0 ≤ W r) (hperiod : ∑ r ∈ range q, W r ≤ (q : ℝ) ^ 2)
    (F : ℤ → ℂ) (hF : ∀ n : ℤ, n < 0 →
      ‖F n‖ ^ 2 ≤ W ((-n).toNat % q) *
        min ((1 / B) ^ 2) ((H / (|(n : ℝ)| * B ^ 2)) ^ 2)) :
    (∑' n : ℤ, if n < 0 then ‖F n‖ ^ 2 else 0) ≤ (3 + H ^ 2) * q / B ^ 3 := by
  classical
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let T := 1 / ((q : ℝ) * B)
  have hT : 1 ≤ T := (le_div_iff₀ (mul_pos hqr hB)).mpr (by simpa using hqB)
  let K := ⌈T⌉₊
  have hK : T ≤ (K : ℝ) := Nat.le_ceil _
  have hK' : (K : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ T)).le
  let U := (H / ((q : ℝ) * B ^ 2)) ^ 2
  let V (j : ℕ) := if j ≤ K then (1 / B) ^ 2 else U * (1 / (j : ℝ) ^ 2)
  have hU : 0 ≤ U := sq_nonneg _
  have hV (j : ℕ) : 0 ≤ V j := by dsimp [V]; split_ifs <;> positivity
  have hsum (L : ℕ) : ∑ j ∈ range L, V j ≤ (3 + H ^ 2) / ((q : ℝ) * B ^ 3) := by
    have hp (j : ℕ) : V j = (if j ≤ K then (1 / B) ^ 2 else 0) +
        U * (if K < j then 1 / (j : ℝ) ^ 2 else 0) := by
      by_cases h : j ≤ K
      · simp [V, h, not_lt.mpr h]
      · simp [V, h, Nat.lt_of_not_ge h]
    simp_rw [hp]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter]
    have hcard : ((range L).filter (fun j => j ≤ K)).card ≤ K + 1 := by
      simpa using card_le_card (show (range L).filter (fun j => j ≤ K) ⊆ range (K + 1) from
        fun j hj => mem_range.mpr (by have := (mem_filter.mp hj).2; omega))
    rw [sum_const, nsmul_eq_mul]
    have htail := DQLemma9.partial_inv_sq_l9 K L
    have hrec : 1 / ((K : ℝ) + 1 / 2) ≤ (q : ℝ) * B := by
      have ht : 0 < T := by linarith
      calc _ ≤ 1 / T := one_div_le_one_div_of_le ht (by linarith)
        _ = _ := by dsimp [T]; field_simp
    calc _ ≤ ((K : ℝ) + 1) * (1 / B) ^ 2 + U * ((q : ℝ) * B) :=
            add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _))
              (mul_le_mul_of_nonneg_left (htail.trans hrec) hU)
      _ ≤ (3 * T) * (1 / B) ^ 2 + U * ((q : ℝ) * B) := by gcongr; linarith
      _ = _ := by dsimp [T, U]; field_simp <;> ring
  apply Real.tsum_le_of_sum_le (fun n => by split_ifs <;> positivity)
  intro s
  rw [← sum_filter]
  let S := s.filter (fun n => n < 0)
  let idx (n : ℤ) := ((-n).toNat / q, (-n).toNat % q)
  let L := S.sup (fun n => (idx n).1) + 1
  have hmap : S.image idx ⊆ range L ×ˢ range q := by
    rintro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun n => (idx n).1) hn)),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  have hinj : Set.InjOn idx S := by
    intro m hm n hn he
    have hm0 := (mem_filter.mp hm).2
    have hn0 := (mem_filter.mp hn).2
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp only [idx] at he1 he2
    have h := Nat.mod_add_div (-m).toNat q
    rw [he1, he2, Nat.mod_add_div] at h
    omega
  have hbound (n : ℤ) (hn : n ∈ S) : ‖F n‖ ^ 2 ≤ V (idx n).1 * W (idx n).2 := by
    have hn0 := (mem_filter.mp hn).2
    rw [mul_comm]
    refine (hF n hn0).trans (mul_le_mul_of_nonneg_left ?_ (hW _))
    dsimp only [V, idx]
    split_ifs with hj
    · exact min_le_left _ _
    · apply (min_le_right _ _).trans
      let j := (-n).toNat / q
      have hjp : 0 < j := by dsimp [j]; omega
      have hmo : (q : ℝ) * j ≤ |(n : ℝ)| := by
        rw [abs_of_neg (by exact_mod_cast hn0)]
        have he : ((-n).toNat : ℝ) = -(n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -n)
        rw [← he]
        exact_mod_cast (Nat.mul_div_le (-n).toNat q)
      have hpos : (0 : ℝ) < j := by exact_mod_cast hjp
      have hd := div_le_div_of_nonneg_left hH (mul_pos (mul_pos hqr hpos) (sq_pos_of_pos hB))
        (mul_le_mul_of_nonneg_right hmo (sq_nonneg B))
      refine (pow_le_pow_left₀ (by positivity) hd 2).trans_eq ?_
      dsimp only [U, j]; ring
  change ∑ n ∈ S, ‖F n‖ ^ 2 ≤ _
  calc _ ≤ ∑ p ∈ range L ×ˢ range q, V p.1 * W p.2 :=
          sum_le_sum_of_injOn idx hinj hmap hbound (fun p _ _ => mul_nonneg (hV _) (hW _))
    _ = (∑ j ∈ range L, V j) * ∑ r ∈ range q, W r := by rw [sum_mul_sum, sum_product]
    _ ≤ ((3 + H ^ 2) / ((q : ℝ) * B ^ 3)) * (q : ℝ) ^ 2 :=
      mul_le_mul (hsum L) hperiod (sum_nonneg fun _ _ => hW _) (by positivity)
    _ = _ := by field_simp <;> ring

#print axioms negative_energy_of_period

end LeanLab.ExceptionalSet.PeriodicEnergy741

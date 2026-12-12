/-
P0088 page 10 Lemma 3.2 with divisor exponents at most two.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeII628
import LeanLab.KumchevLiu2007.SPLIT_upper_half_bilinear_reindex

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 and display 41 for a positive divisor exponent
at most two. Reindex the product sum and apply the proved Type II bound
for both coefficients bounded by the square of the divisor count. -/
theorem lemma32_divisor_exponent_le_two (A c : ℝ) (hA : 0 < A) (hc : 0 < c) (hc2 : c ≤ 2) :
    type_of% (Prep1122KLLemma31Cases.lemma32 A c hA hc) := by
  obtain ⟨B0, hB0, h⟩ := cofactor_typeII628 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x y hx hy hyx α q a hcop hqlo hqhi hα am bk ham hbk M hM hMcap
  have hxpos : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hMpos : 0 < M := (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).trans_le hM
  let trim (w : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else w n
  have htrim (w : ℕ → ℂ) (hw : ∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ) ^ c) (n : ℕ) :
      ‖trim w n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simp [trim, hn]
    have hcard : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    simp only [trim, hn, ite_false]
    rw [← Real.rpow_natCast]
    exact (hw n hn).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hcard) hc2)
  have henergy := h x y hx hy hyx α q a hcop hqlo hqhi hα M hM hMcap
    (trim am) (trim bk) (htrim am ham) (htrim bk hbk)
  unfold quadraticEnergy at henergy
  refine (le_of_eq (intervalIntegral.integral_congr fun t ht => ?_)).trans henergy
  rw [Set.uIcc_of_le hxx] at ht
  let R := (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let P (n : ℕ) : Prop := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let g (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hR (m : ℕ) : m ∈ R ↔ M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M := by
    refine ⟨fun hm => (Finset.mem_filter.mp hm).2, fun hm => Finset.mem_filter.mpr ⟨?_, hm⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hm.2.le))
  have hR0 (m : ℕ) (hm : m ∈ R) : 0 < m := by
    exact_mod_cast hMpos.trans_le (hR m |>.mp hm).1
  have hP (n : ℕ) (hn : P n) : 0 < n ∧ n ≤ N := by
    have h2 : (n : ℝ) ^ 2 ≤ 3 * x := by dsimp [P] at hn; linarith only [hn.2, ht.2, hyx]
    refine ⟨?_, Nat.le_floor (Real.le_sqrt_of_sq_le h2)⟩
    by_contra! hn0
    have hnz : n = 0 := by omega
    have hlt := hn.1
    rw [hnz] at hlt
    norm_num at hlt
    linarith only [hlt, ht.1, hxpos]
  change ‖∑ m ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
      am m * bk k * g (m * k)‖ ^ 2 =
    ‖∑ n ∈ (Finset.range (N + 1)).filter P,
      (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
        trim am m * trim bk (n / m)) * g n‖ ^ 2
  apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
  rw [upper_half_bilinear_reindex R N am bk g P hR0 hP]
  simp only [hR]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := (Finset.mem_filter.mp hm).1
  have hm0 := Nat.pos_of_mem_divisors hd
  have hquot := Nat.div_pos (Nat.divisor_le hd) hm0
  simp only [trim, ite_eq_right hm0.ne', ite_eq_right hquot.ne']

end LeanLab.KumchevLiu2007.BlockSplit628

/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_overlap_quotient
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_overlap_shift
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_second_bound

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex LeanLab.PNTPort.LargeSieve
open scoped BigOperators Classical

set_option maxHeartbeats 1500000 in
/-- Liu and Zhan 1997 page 382, applied to P0088 page 10 Lemma 3.2.
Sum the diagonal and shifted overlap expansions over the first
variable. The second coefficient depends only on the shift and
quotient, so it factors outside the sum over the first variable. -/
theorem type_two_overlap_sum_eq (x y M α : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hM : 1 ≤ M) (b : ℕ → ℂ) :
    let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
    let D := (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
    let K := ⌊2 * Real.sqrt x / M⌋₊
    let R := ⌊y / (M * Real.sqrt x)⌋₊
    let D₀ := ⌊2 * M⌋₊
    let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    let f (m n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then b (n / m) * phase n else 0
    let Q (m n : ℕ) := Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
    (∑ m ∈ D, ∑ n ∈ S, ∑ k ∈ S,
      max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|) * (f m n * (starRingEnd ℂ) (f m k)).re) =
      y * (∑ m ∈ D, ∑ n ∈ Finset.Icc 1 K, if Q m n then ‖b n‖ ^ 2 else 0) +
        2 * (∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K,
          b (n + r) * (starRingEnd ℂ) (b n) *
            ∑ m ∈ Finset.Icc 1 D₀, typeTwoShiftWeight x y M α m r n).re := by
  dsimp only
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let D := (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let K := ⌊2 * Real.sqrt x / M⌋₊
  let R := ⌊y / (M * Real.sqrt x)⌋₊
  let D₀ := ⌊2 * M⌋₊
  let T := Finset.Icc 1 R
  let U := Finset.Icc 1 K
  let D' := Finset.Icc 1 D₀
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f (m n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then b (n / m) * phase n else 0
  let Q (m n : ℕ) := Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
  let A := typeTwoShiftWeight x y M α
  let E (m : ℕ) := ∑ n ∈ S, ∑ k ∈ S,
    max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|) * (f m n * (starRingEnd ℂ) (f m k)).re
  let d (m : ℕ) := ∑ n ∈ U, if Q m n then ‖b n‖ ^ 2 else 0
  let c (r n : ℕ) := b (n + r) * (starRingEnd ℂ) (b n)
  let Z (m r n : ℕ) := (c r n * A m r n).re
  change (∑ m ∈ D, E m) = y * (∑ m ∈ D, d m) +
    2 * (∑ r ∈ T, ∑ n ∈ U, c r n * ∑ m ∈ D', A m r n).re
  have hM0 : 0 < M := by linarith
  have hD : D = D'.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) := by
    ext m
    simp only [D, D', D₀, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hm, hBand⟩
      exact ⟨⟨by exact_mod_cast (hM.trans hBand.1 : (1 : ℝ) ≤ m), hm⟩, hBand⟩
    · rintro ⟨⟨_, hm⟩, hBand⟩
      exact ⟨hm, hBand⟩
  have hEach (m : ℕ) (hm : m ∈ D) : E m = y * d m + 2 * ∑ r ∈ T, ∑ n ∈ U, Z m r n := by
    have hBand := (Finset.mem_filter.mp hm).2
    apply (type_two_overlap_quotient x M y α hx hM0 m hBand.1 b).trans
    have hs := type_two_overlap_shift x M y α hx hM0 hy hyx m hBand.1 b
    refine hs.trans ?_
    dsimp only [d, Z, c, A]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ => ?_
    have hn : (n : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + r by omega)
    have hmul := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)
    have hCond :
        Q m n ∧ Q m (n + r) ↔
          Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) := by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.1, h₂.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, hmul.trans h₂⟩, ⟨h₁.trans_le hmul, h₂⟩⟩
    simp only [typeTwoShiftWeight, hBand, true_and]
    by_cases hp : Q m n ∧ Q m (n + r)
    · have hp' := hCond.mp hp
      dsimp only [Q] at hp
      rw [ite_eq_left hp, ite_eq_left hp']
    · have hp' : ¬(Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x)) :=
        fun hh => hp (hCond.mpr hh)
      dsimp only [Q] at hp
      rw [ite_eq_right hp, ite_eq_right hp']
  have hA (r n : ℕ) : (∑ m ∈ D, A m r n) = ∑ m ∈ D', A m r n := by
    rw [hD]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro m hm hm'
    have hb : ¬(M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) := fun hb => hm' (Finset.mem_filter.mpr ⟨hm, hb⟩)
    simp [A, typeTwoShiftWeight, hb]
  have hSwap :
      (∑ m ∈ D, ∑ r ∈ T, ∑ n ∈ U, Z m r n) =
        (∑ r ∈ T, ∑ n ∈ U, c r n * ∑ m ∈ D', A m r n).re := by
    rw [Finset.sum_comm (s := D)]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm (s := D)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← hA, Finset.mul_sum, Complex.re_sum]
  calc
    _ = ∑ m ∈ D, (y * d m + 2 * ∑ r ∈ T, ∑ n ∈ U, Z m r n) := Finset.sum_congr rfl hEach
    _ = y * (∑ m ∈ D, d m) + 2 * ∑ m ∈ D, ∑ r ∈ T, ∑ n ∈ U, Z m r n := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hSwap]

end LeanLab.KumchevLiu2007.BlockSplit628

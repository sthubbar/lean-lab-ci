import LeanLab.LanguascoPintzZaccagnini2007.DecompJ218

/-!
P0045 journal page 773, the binary coefficient used in the dissection of display 4.
The full coefficient is independent of the cutoff once the cutoff is at least its index.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- Journal page 773, the full coefficient R of display 4.
For n at most X, every positive summand of a pair with sum n lies in the cutoff. -/
theorem weightedPair_eq_convolution758 {X n : ℕ} (hnX : n ≤ X) :
    weightedPair131 X n = weightedConvolution131 n := by
  classical
  unfold weightedPair131 weightedConvolution131
  have hinner (a : ℕ) (_ : a ∈ Icc 1 X) :
      (∑ b ∈ Icc 1 X, if a + b = n then Λ a * Λ b else 0) =
        if a < n then Λ a * Λ (n - a) else 0 := by
    by_cases han : a < n
    · have htarget : n - a ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, by omega⟩
      rw [ite_eq_left han]
      refine sum_eq_single_of_mem (n - a) htarget (fun b hb hne => ?_) |>.trans ?_
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right han]
      exact sum_eq_zero fun b hb => ite_eq_right (by have := (mem_Icc.mp hb).1; omega)
  calc
    _ = ∑ a ∈ Icc 1 X, if a < n then Λ a * Λ (n - a) else 0 := sum_congr rfl hinner
    _ = ∑ a ∈ Ico 1 n, Λ a * Λ (n - a) := by
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter, mem_Icc, mem_Ico]
      omega
    _ = ∑ a ∈ range n, Λ a * Λ (n - a) := by
      refine sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        exact mem_range.mpr (mem_Ico.mp ha).2
      · intro a ha
        have ha' := mem_sdiff.mp ha
        have ha0 : a = 0 := by
          have hn := mem_range.mp ha'.1
          have hnot := ha'.2
          simp only [mem_Ico] at hnot
          omega
        subst a
        simp

/-- The sentence after display 3 on journal page 773. The weighted binary count at
index zero is zero at every cutoff. -/
theorem weightedPair_zero758 (X : ℕ) : weightedPair131 X 0 = 0 := by
  rw [weightedPair_eq_convolution758 (Nat.zero_le X)]
  simp [weightedConvolution131]


/-- Journal page 773, display 4. The binary major and minor arc integrals together give the
full coefficient for n at most X. Thus their sum is independent of the cutoff and the arcs. -/
theorem binary_arc_split_eq_convolution758 {X n : ℕ} {P : ℝ} (hnX : n ≤ X)
    (hX : 0 < X) (hP : 0 < P) (hQ : P + 2 ≤ arcQ131 X P) :
    binaryMajor131 X n P + minorContribution131 0 X n P = weightedConvolution131 n := by
  rw [binaryMajor131, arc_split131 0 X n P hX hP hQ, ← weightedPair_eq_convolution758 hnX]
  simp [truncatedCount131, weightedPair131]

end LeanLab.LPZ2007

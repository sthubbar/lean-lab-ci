/-
Split of the paired second moment leaf paired_second_moment396.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.LZPowersOfTwo.Decomp396d

open Real Finset MeasureTheory Filter
noncomputable section
namespace LeanLab.LZPowersOfTwo

/-- LEAF: the Fourier expansion and the rational-lattice reduction rewrite the paired integral as eta times the finite sum over the solutions of the linear equation. -/
theorem leaf_paired_moment_eq_solutions396
    (l m L η ε X : ℝ) (r : ℚ) (hl : l ≠ 0) (hm : m ≠ 0)
    (hr : (r : ℝ) = l / m) (hη : 0 < η) (hη' : η < |l / r.num|) :
    (∫ α : ℝ, pairedMoment396 l m L η ε X α) =
      η * ∑ m1 ∈ Icc 1 ⌊L⌋₊, ∑ m2 ∈ Icc 1 ⌊L⌋₊,
        ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
  sorry

/-- LEAF: for a fixed equal power index m1, the solution sum collapses to the diagonal prime sum. -/
theorem leaf_diagonal_solution396 (l ε X : ℝ) (hl : l ≠ 0) :
    (∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
      ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        if l * ((p1 : ℝ) - p2) = 0 then log p1 * log p2 else 0) =
      ∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log p * log p := by
  sorry

/-- LEAF: the diagonal contribution with the prime number theorem is at most log 2 times X times the square of the cutoff. -/
theorem leaf_diagonal_bound396 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ)
    (hM : 0 < ∑ i : Fin s, |μ i|) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      (⌊cutoff293 s μ ε X⌋₊ : ℝ) *
        (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          log p * log p) ≤
      log 2 * X * (cutoff293 s μ ε X) ^ 2 := by
  sorry

/-- LEAF: the off-diagonal solution sum is at most bigC times Sprime of the reduced denominator times X times the square of the cutoff. -/
theorem leaf_offdiagonal_bound396 (s : ℕ) (μ : ℕ → ℝ) (l m ε : ℝ)
    (hM : 0 < ∑ i : Fin s, |μ i|) (hl : l ≠ 0) (hm : m ≠ 0)
    (r : ℚ) (hr : (r : ℝ) = l / m) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      (∑ m1 ∈ Icc 1 ⌊cutoff293 s μ ε X⌋₊,
        ∑ m2 ∈ (Icc 1 ⌊cutoff293 s μ ε X⌋₊).erase m1,
          ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
            if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
              then log p1 * log p2 else 0) ≤
      bigC * Sprime r.den * X * (cutoff293 s μ ε X) ^ 2 := by
  sorry

/-- Assembly of the paired second moment bound from the four split leaves. -/
theorem paired_second_moment396_split (s : ℕ) (μ : ℕ → ℝ) (l m η ε : ℝ)
    (hM : 0 < ∑ i : Fin s, |μ i|) (hl : l ≠ 0) (hm : m ≠ 0)
    (r : ℚ) (hr : (r : ℝ) = l / m) (hη : 0 < η) (hη' : η < |l / r.num|)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      (∫ α : ℝ, pairedMoment396 l m (cutoff293 s μ ε X) η ε X α) ≤
        (log 2 + bigC * Sprime r.den) * η * X * (cutoff293 s μ ε X) ^ 2 := by
  filter_upwards [leaf_diagonal_bound396 s μ ε hM hε hε',
    leaf_offdiagonal_bound396 s μ l m ε hM hl hm r hr hε hε'] with X hdiag hoff
  set L := cutoff293 s μ ε X
  set N := ⌊L⌋₊
  let box : Finset ℕ :=
    (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ))
  have hdiag' : (N : ℝ) * (∑ p ∈ box, log p * log p) ≤ log 2 * X * L ^ 2 := by
    simpa [L, N, box] using hdiag
  have hoff' : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).erase m1,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) ≤
      bigC * Sprime r.den * X * L ^ 2 := by
    simpa [L, N, box] using hoff
  have hsplit : ∀ m1 ∈ Icc 1 N,
      (∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) =
      (∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
            then log p1 * log p2 else 0) +
      ∑ m2 ∈ (Icc 1 N).erase m1,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
    intro m1 hm1
    exact (add_sum_erase (Icc 1 N)
      (fun m2 => ∑ p1 ∈ box, ∑ p2 ∈ box,
        if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
          then log p1 * log p2 else 0) hm1).symm
  have hdiagSol : ∀ m1 ∈ Icc 1 N,
      (∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
            then log p1 * log p2 else 0) =
      ∑ p ∈ box, log p * log p := by
    intro m1 _
    have h : ∀ p1 p2 : ℕ,
        (if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
          then log p1 * log p2 else 0) =
        (if l * ((p1 : ℝ) - p2) = 0 then log p1 * log p2 else 0) := by
      intro p1 p2
      simp
    simp_rw [h]
    simpa [box] using leaf_diagonal_solution396 l ε X hl
  have hsum : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) =
      (N : ℝ) * (∑ p ∈ box, log p * log p) +
      ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).erase m1,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
    rw [sum_congr rfl hsplit, sum_add_distrib]
    congr 1
    calc (∑ m1 ∈ Icc 1 N, ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
            then log p1 * log p2 else 0)
        = ∑ m1 ∈ Icc 1 N, ∑ p ∈ box, log p * log p := by
          apply sum_congr rfl
          intro m1 hm1
          exact hdiagSol m1 hm1
      _ = (N : ℝ) * (∑ p ∈ box, log p * log p) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hsumBound : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) ≤
      (log 2 + bigC * Sprime r.den) * X * L ^ 2 := by
    rw [hsum]
    calc (N : ℝ) * (∑ p ∈ box, log p * log p) +
          (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).erase m1,
            ∑ p1 ∈ box, ∑ p2 ∈ box,
              if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
                then log p1 * log p2 else 0)
        ≤ log 2 * X * L ^ 2 + bigC * Sprime r.den * X * L ^ 2 :=
          add_le_add hdiag' hoff'
      _ = (log 2 + bigC * Sprime r.den) * X * L ^ 2 := by ring
  rw [leaf_paired_moment_eq_solutions396 l m L η ε X r hl hm hr hη hη']
  calc η * (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0)
      ≤ η * ((log 2 + bigC * Sprime r.den) * X * L ^ 2) :=
        mul_le_mul_of_nonneg_left hsumBound hη.le
    _ = (log 2 + bigC * Sprime r.den) * η * X * L ^ 2 := by ring

end LeanLab.LZPowersOfTwo

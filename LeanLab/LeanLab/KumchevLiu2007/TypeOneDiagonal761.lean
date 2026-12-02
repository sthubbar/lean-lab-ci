/-
The diagonal term in P0088 page 10 Lemma 3.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Task674
open scoped BigOperators Topology Classical

/-- P0088 page 10 Lemma 3.1 at length equal to square root x.
The single coefficient at one gives a diagonal lower bound. Use x equal
to the square of four times N and the N squares from four N plus one
through five N. Their short intervals are disjoint. -/
theorem type_one_diagonal_lower (N : ℕ) (hN : 0 < N) (α : ℝ) (S : Finset ℕ)
    (hS : Finset.Ioc (4 * N) (5 * N) ⊆ S) :
    let x : ℝ := (4 * (N : ℝ)) ^ 2
    let y : ℝ := 4 * (N : ℝ)
    y ^ 2 / 4 ≤ ∫ t in x..2 * x,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
  let y : ℝ := 4 * (N : ℝ)
  let x : ℝ := y ^ 2
  let c (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let ov (m n : ℕ) := max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
    max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - y))
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx : 0 ≤ x := sq_nonneg y
  have hDiag (n : ℕ) : (c n * (starRingEnd ℂ) (c n)).re = 1 := by
    have hn : ‖c n‖ = 1 := Circle.norm_coe _
    calc
      _ = Complex.normSq (c n) := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.mul_conj (c n))
      _ = 1 := by rw [← Complex.sq_norm, hn]; norm_num
  have hOff' (m n : ℕ) (hmn : m < n) : ov m n = 0 := by
    have hm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hn : (n : ℝ) ≤ y
    · have hnX : (n : ℝ) ^ 2 ≤ x := pow_le_pow_left₀ hn0 hn 2
      dsimp [ov]
      rw [max_eq_left]
      exact sub_nonpos.mpr (((min_le_right _ _).trans (min_le_right _ _)).trans
        (hnX.trans (le_max_left _ _)))
    · have hny : y < (n : ℝ) := lt_of_not_ge hn
      apply short_overlap_eq_zero_of_separated
      rw [abs_sub_comm, sq_sub_sq, abs_of_nonneg (by nlinarith : 0 ≤
        ((n : ℝ) + m) * ((n : ℝ) - m))]
      exact (by linarith : y ≤ (n : ℝ) + m).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
  have hOff (m n : ℕ) (hmn : m ≠ n) : ov m n = 0 := by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hOff' m n h
    · simpa only [ov, min_comm ((n : ℝ) ^ 2), max_comm ((n : ℝ) ^ 2)] using hOff' n m h
  have hInside (n : ℕ) (hn : n ∈ Finset.Ioc (4 * N) (5 * N)) : ov n n = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have ha : y + 1 ≤ (n : ℝ) := by dsimp [y]; exact_mod_cast hlo
    have hb : (n : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hhi
    have hlow : x ≤ (n : ℝ) ^ 2 - y := by
      dsimp [x]
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ y + 1) ha 2]
    have hhigh : (n : ℝ) ^ 2 ≤ 2 * x := by
      dsimp [x, y]
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n) hb 2]
    simp only [ov, min_self, max_self, min_eq_right hhigh, max_eq_right hlow,
      sub_sub_cancel, max_eq_right hy]
  change y ^ 2 / 4 ≤ ∫ t in x..2 * x,
    ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), c n‖ ^ 2
  rw [short_sum_energy_eq_pairs S c y x (2 * x) (by linarith)]
  change y ^ 2 / 4 ≤ ∑ m ∈ S, ∑ n ∈ S, ov m n * (c m * (starRingEnd ℂ) (c n)).re
  have he : (∑ m ∈ S, ∑ n ∈ S, ov m n * (c m * (starRingEnd ℂ) (c n)).re) =
      ∑ m ∈ S, ov m m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_eq_single_of_mem m hm, hDiag, mul_one]
    intro n _ hn
    rw [hOff m n (Ne.symm hn), zero_mul]
  rw [he]
  calc
    _ = ∑ n ∈ Finset.Ioc (4 * N) (5 * N), y := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 5 * N - 4 * N = N by omega]
      dsimp [y]
      ring
    _ = ∑ n ∈ Finset.Ioc (4 * N) (5 * N), ov n n :=
      Finset.sum_congr rfl (fun n hn => (hInside n hn).symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => le_max_left _ _)

end LeanLab.KumchevLiu2007.BlockSplit628

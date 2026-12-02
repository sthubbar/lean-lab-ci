/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIProgressions628
import LeanLab.KumchevLiu2007.CofactorTypeIICauchy628
import LeanLab.KumchevLiu2007.Kernel634Base

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 383 before display 17. Pair the two orientations
in the off-diagonal sum and use the positive product gaps. -/
theorem cofactor_offDiagonal_by_gap (N : ℕ) (H α a b : ℝ) (c : ℕ → ℂ) :
    quadraticOffDiagonal (Finset.range N) H α a b c =
      2 * (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r),
        quadraticOverlap H a b (n + r) n •
          (c (n + r) * (starRingEnd ℂ) (c n) *
            e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))).re := by
  let f (n : ℕ) := c n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let F (m n : ℕ) := quadraticOverlap H a b m n * (f m * (starRingEnd ℂ) (f n)).re
  let D (m n : ℕ) := if m = n then 0 else F m n
  have hF (m n : ℕ) : F m n = F n m := by
    have hW : quadraticOverlap H a b m n = quadraticOverlap H a b n m := by
      unfold quadraticOverlap
      rw [min_comm ((m : ℝ) ^ 2), max_comm ((m : ℝ) ^ 2)]
    dsimp only [F]
    rw [hW]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hD (m n : ℕ) : D m n = D n m := by
    by_cases h : m = n
    · subst n
      rfl
    · simp [D, h, Ne.symm h, hF m n]
  have he : quadraticOffDiagonal (Finset.range N) H α a b c =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, D m n := by
    unfold quadraticOffDiagonal
    change (∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).erase m, F m n) = _
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : m = n <;> simp [D, h, eq_comm]
  rw [he, Task674.sum_symmetric_pairs_by_gap D N hD]
  have hdiag : (∑ m ∈ Finset.range N, D m m) = 0 := by simp [D]
  rw [hdiag, zero_add]
  simp only [Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun n _ => ?_))
  have hr0 := (Finset.mem_Icc.mp hr).1
  have hn : n ≠ n + r := by omega
  rw [show D n (n + r) = F (n + r) n by simp only [D, hn, ite_false, hF]]
  dsimp only [F, f]
  rw [Task556d.fourier_nat_eq_e, Task556d.fourier_nat_eq_e]
  simp only [Nat.cast_pow, map_mul]
  rw [← e_neg, ← mul_assoc, mul_right_comm (c (n + r)), mul_assoc, ← e_add]
  have hphase : (((n + r : ℕ) : ℝ) ^ 2 * α + -((n : ℝ) ^ 2 * α)) =
      α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) := by ring
  rw [hphase]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Liu and Zhan 1997 page 384 display 17. At fixed positive gap,
expanding the two type I coefficients leaves the two divisor congruences. -/
theorem cofactor_typeI_gap_reindex (x H α R : ℝ) (hx : 0 < x) (c : ℕ → ℂ) (N r : ℕ)
    (hr : 0 < r) :
    (∑ n ∈ Finset.range (N - r), quadraticOverlap H x (2 * x) (n + r) n •
      (cofactorTypeIWeight R c (n + r) * (starRingEnd ℂ) (cofactorTypeIWeight R c n) *
        e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))) =
    ∑ m₁ ∈ cofactorTypeIIBlock R, ∑ m₂ ∈ cofactorTypeIIBlock R,
      (c m₁ * (starRingEnd ℂ) (c m₂)) *
        ∑ n ∈ (Finset.range (N - r)).filter (fun n => m₁ ∣ n + r ∧ m₂ ∣ n),
          quadraticOverlap H x (2 * x) (n + r) n •
            e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
  let M := cofactorTypeIIBlock R
  let Q (n : ℕ) : ℂ := quadraticOverlap H x (2 * x) (n + r) n •
    e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
  let C (a b : ℕ) := c a * (starRingEnd ℂ) (c b)
  have hW (n : ℕ) (hn : n ≠ 0) : cofactorTypeIWeight R c n = ∑ m ∈ M, if m ∣ n then c m else 0 := by
    have he := cofactor_typeII_reindex R c (fun _ => 1) n
    simp only [mul_one] at he
    change cofactorTypeIWeight R c n = _ at he
    rw [he]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : m ∣ n <;> simp [cofactorTypeIIFactor, h, hn]
  have hQ0 : quadraticOverlap H x (2 * x) r 0 = 0 := by
    refine le_antisymm (le_of_not_gt (fun h => ?_)) (le_max_left _ _)
    have h' := ((cofactor_overlap_gap_positive (H := H) hx 0 r).1 (by simpa only [zero_add] using h)).1
    norm_num at h'
    linarith
  have hterm (n : ℕ) : quadraticOverlap H x (2 * x) (n + r) n •
      (cofactorTypeIWeight R c (n + r) * (starRingEnd ℂ) (cofactorTypeIWeight R c n) *
        e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))) =
      ∑ a ∈ M, ∑ b ∈ M, if a ∣ n + r ∧ b ∣ n then C a b * Q n else 0 := by
    by_cases hn : n = 0
    · subst n
      simp [Q, hQ0]
    · rw [hW (n + r) (by omega), hW n hn, map_sum, Complex.real_smul, Finset.sum_mul_sum]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases ha : a ∣ n + r <;> by_cases hb : b ∣ n <;>
        simp [ha, hb, C, Q, Complex.real_smul]
      ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m₂ _ => ?_)
  rw [Finset.mul_sum, Finset.sum_filter]

end LeanLab.KumchevLiu2007.BlockSplit628

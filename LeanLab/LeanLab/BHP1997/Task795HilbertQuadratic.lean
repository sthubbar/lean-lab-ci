/-
Montgomery and Vaughan 1974 pages 80 and 81, the real line scalar bound for T6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task795HilbertMixed

namespace LeanLab.BHP1997.Task795

open Classical
open scoped BigOperators

variable {ι : Type*}

noncomputable def squaredGapKernel (lam : ι → ℝ) (r s : ι) : ℝ :=
  1 / (lam r - lam s) ^ 2

private theorem squaredGapKernel_symm (lam : ι → ℝ) (r s : ι) :
    squaredGapKernel lam r s = squaredGapKernel lam s r := by
  unfold squaredGapKernel
  rw [show (lam r - lam s) ^ 2 = (lam s - lam r) ^ 2 by ring]

variable [Fintype ι] [DecidableEq ι]

private theorem mixed_gap_kernel_sum (lam δ : ι → ℝ) (s t : ι)
    (hδ : ∀ r, 0 < δ r) (hgap : ∀ r u, r ≠ u → δ r ≤ |lam r - lam u|) :
    (∑ r, δ r * squaredGapKernel lam r s * squaredGapKernel lam r t) ≤
      if s = t then 4 / δ s ^ 3 else
        4 * (1 / δ s + 1 / δ t) * squaredGapKernel lam s t := by
  have hdiag (r : ι) : squaredGapKernel lam r r = 0 := by simp [squaredGapKernel]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ s), hdiag, mul_zero, zero_mul, add_zero]
  by_cases hst : s = t
  · subst t
    rw [ite_eq_left rfl]
    have h := weighted_inverse_fourth_gap_bound Finset.univ lam δ s (Finset.mem_univ s)
      (fun r _ => hδ r) (fun r _ u _ => hgap r u)
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro r _
    unfold squaredGapKernel
    rw [show |lam r - lam s| ^ 4 = ((lam r - lam s) ^ 2) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]]
    simp only [div_eq_mul_inv, one_mul, ← inv_pow]
    ring
  · rw [ite_eq_right hst]
    have ht : t ∈ Finset.univ.erase s := by simp [Ne.symm hst]
    rw [← Finset.sum_erase_add (Finset.univ.erase s) _ ht, hdiag, mul_zero, add_zero]
    have h := weighted_mixed_inverse_gap_bound Finset.univ lam δ s t (Finset.mem_univ s)
      (Finset.mem_univ t) hst (fun r _ => hδ r) (fun r _ u _ => hgap r u)
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · apply Finset.sum_congr rfl
      intro r _
      simp only [squaredGapKernel, div_eq_mul_inv, one_mul, mul_inv, mul_assoc]
    · unfold squaredGapKernel
      ring

/-- Montgomery and Vaughan 1974 pages 80 and 81, real line T6 estimate.
The symmetric mixed coefficient form is at most seventeen times the
spacing weighted energy. -/
theorem weighted_squared_gap_quadratic_bound (lam δ z : ι → ℝ)
    (hδ : ∀ r, 0 < δ r) (hgap : ∀ r u, r ≠ u → δ r ≤ |lam r - lam u|)
    (hz : ∀ r, 0 ≤ z r) :
    (∑ r, ∑ s, z r * z s * (δ r + δ s) * squaredGapKernel lam r s) ≤
      17 * ∑ r, z r ^ 2 / δ r := by
  let K := squaredGapKernel lam
  let N : ℝ := ∑ r, z r ^ 2 / δ r
  let u (r : ι) := δ r * z r
  let Q (r : ι) := ∑ s, u s * K r s
  let T : ℝ := ∑ r, z r * Q r
  have hK (r s : ι) : 0 ≤ K r s := by unfold K squaredGapKernel; positivity
  have hN : 0 ≤ N := Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (hδ r).le
  have hu (r : ι) : 0 ≤ u r := mul_nonneg (hδ r).le (hz r)
  have hQ (r : ι) : 0 ≤ Q r := Finset.sum_nonneg fun s _ => mul_nonneg (hu s) (hK _ _)
  have hT : 0 ≤ T := Finset.sum_nonneg fun r _ => mul_nonneg (hz r) (hQ r)
  have hTsum : T = ∑ r, ∑ s, z r * z s * δ s * K r s := by
    simp only [T, Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [u]
    ring
  have hswap : (∑ r, ∑ s, z r * z s * δ r * K r s) = T := by
    rw [Finset.sum_comm, hTsum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [K]
    rw [squaredGapKernel_symm lam s r]
    ring
  have htotal : (∑ r, ∑ s, z r * z s * (δ r + δ s) * K r s) = 2 * T := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    rw [hswap, ← hTsum]
    ring
  have hcs : T ^ 2 ≤ N * ∑ r, δ r * Q r ^ 2 := by
    let a (r : ι) := z r / Real.sqrt (δ r)
    let b (r : ι) := Real.sqrt (δ r) * Q r
    have hsqrt (r : ι) : Real.sqrt (δ r) ≠ 0 := (Real.sqrt_pos.mpr (hδ r)).ne'
    have h₁ (r : ι) : a r * b r = z r * Q r := by
      dsimp only [a, b]
      field_simp [hsqrt r]
    have h₂ (r : ι) : a r ^ 2 = z r ^ 2 / δ r := by
      dsimp only [a]
      rw [div_pow, Real.sq_sqrt (hδ r).le]
    have h₃ (r : ι) : b r ^ 2 = δ r * Q r ^ 2 := by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (hδ r).le]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) a b
    simpa only [h₁, h₂, h₃, T, N] using h
  have hexpand : (∑ r, δ r * Q r ^ 2) =
      ∑ s, ∑ t, u s * u t * (∑ r, δ r * K r s * K r t) := by
    simp_rw [Q, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hQbound : (∑ r, δ r * Q r ^ 2) ≤ 4 * N + 8 * T := by
    rw [hexpand]
    calc
      _ ≤ ∑ s, ∑ t, ((if s = t then 4 * (z s ^ 2 / δ s) else 0) +
          4 * (z s * z t * (δ s + δ t) * K s t)) := by
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro t _
        have he := mul_le_mul_of_nonneg_left (mixed_gap_kernel_sum lam δ s t hδ hgap)
          (mul_nonneg (hu s) (hu t))
        refine he.trans_eq ?_
        by_cases hst : s = t
        · subst t
          simp only [ite_true, K, squaredGapKernel, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, div_zero, mul_zero, add_zero, u]
          field_simp [(hδ s).ne']
        · rw [ite_eq_right hst, ite_eq_right hst, zero_add]
          have hs0 := (hδ s).ne'
          have ht0 := (hδ t).ne'
          dsimp only [u, K]
          field_simp [hs0, ht0]
          ring
      _ = 4 * N + 8 * T := by
        have hDiagSum : (∑ s : ι, ∑ t : ι, if s = t then 4 * (z s ^ 2 / δ s) else 0) =
            4 * N := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, N, Finset.mul_sum]
        have hOffSum : (∑ s, ∑ t, 4 * (z s * z t * (δ s + δ t) * K s t)) = 8 * T := by
          simpa only [Finset.mul_sum] using (show
            4 * (∑ s, ∑ t, z s * z t * (δ s + δ t) * K s t) = 8 * T by
            rw [htotal]
            ring)
        simp only [Finset.sum_add_distrib, hDiagSum, hOffSum]
  have hquad := hcs.trans (mul_le_mul_of_nonneg_left hQbound hN)
  rw [htotal]
  by_contra hn
  have h := lt_of_not_ge hn
  have hp : 0 < (2 * T - 17 * N) * (2 * T + N) :=
    mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith [sq_nonneg N]

end LeanLab.BHP1997.Task795

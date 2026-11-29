import LeanLab.ExceptionalSet.State1539Data264

/-! Endpoint audit for the finite window in the formal statement of P0082 Lemma 8.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open BrudernPerelli1998 (F)
open U1539 (nu calE)
open scoped Classical

/-- At scales zero and one every candidate lies in the window and in its fractional boundary. -/
theorem boundary_small_scales (γ κ : ℝ) (hγ : 1 < γ) (hγ' : γ < 3 / 2)
    (N : ℕ) (hN : N ≤ 1) :
    (((Finset.range (2 * N + 1)).filter (fun n : ℕ =>
      F γ N / 2 < nu γ n ∧ (nu γ n : ℝ) ≤ F γ N)).filter (fun n : ℕ =>
      Int.fract (F γ n) < calE γ κ N ^ (-(1 / 8 : ℝ)) ∨
        1 - calE γ κ N ^ (-(1 / 8 : ℝ)) < Int.fract (F γ n))) =
      Finset.range (2 * N + 1) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hp : 3 - 2 * γ ≠ 0 := by linarith
  have hFzero : F γ 0 = 1 := by simp [F, Real.zero_rpow hγ0]
  have hFone : F γ 1 = 1 := by simp [F, Real.zero_rpow hγ0]
  have hFN : F γ N = 1 := by
    interval_cases N
    · simpa using hFzero
    · simpa using hFone
  have hE : calE γ κ N = 1 := by interval_cases N <;> simp [calE, Real.zero_rpow hp]
  have hν (n : ℕ) (hn : n < 2 * N + 1) : nu γ n = 1 := by
    have hn2 : n ≤ 2 := by omega
    interval_cases n
    · simp [nu, hFzero]
    · simp [nu, hFone]
    · apply Int.floor_eq_iff.mpr
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow := Real.rpow_lt_self_of_lt_one hlog (by linarith [Real.log_two_lt_d9]) hγ
      change ((1 : ℤ) : ℝ) ≤ Real.exp (Real.log (2 : ℝ) ^ γ) ∧
        Real.exp (Real.log (2 : ℝ) ^ γ) < ((1 : ℤ) : ℝ) + 1
      constructor
      · simpa using Real.one_le_exp (Real.rpow_nonneg hlog.le γ)
      · norm_num
        exact (Real.exp_lt_exp.mpr hpow).trans_eq (Real.exp_log (by norm_num))
  rw [Finset.filter_filter]
  apply Finset.filter_true_of_mem
  intro n hn
  simp only [hFN, hν n (Finset.mem_range.mp hn), Int.cast_one, hE, Real.one_rpow]
  exact ⟨⟨by norm_num, le_rfl⟩, Or.inl (Int.fract_lt_one _)⟩

end LeanLab.ExceptionalSet.Task737

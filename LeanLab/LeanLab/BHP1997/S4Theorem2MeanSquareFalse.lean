/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: the unconditional refutation of the printed Theorem 2 in mean square form.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4RoughCharSum
import LeanLab.BHP1997.S4RoughCount
import LeanLab.BHP1997.Theorem2False512

namespace LeanLab.BHP1997.S4Rough
open Classical Complex Thm2 LeanLab.BHP1997.Section2MS

/-- Counterexample to P0069 Theorem 2 page 3 as printed, hypothesis iii for
a = roughSeq: the sieve level exceeds every power of log x, so a vanishes on every k with a
prime factor below (log x)^A, for large x. Class MEDIUM. PROVED fable-20261129 S4. -/
theorem roughSeq_support (ε : ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : ℕ,
      Nat.gcd k (primorialBelow (Real.log x ^ A)) ≠ 1 → roughSeq ε x k = 0 := by
  intro A hA
  refine ⟨Real.exp (Real.exp (A + 2)), fun x hx k hk => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlx : Real.exp (A + 2) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hlx0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlx
  have hL : A + 2 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hlx0]; exact hlx
  obtain ⟨p, hp, hpk, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hk
  unfold primorialBelow at hpP
  rw [hp.prime.dvd_finsetProd_iff] at hpP
  obtain ⟨r, hr, hpr⟩ := hpP
  rw [Finset.mem_filter] at hr
  have hpreq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr.2.1).mp hpr
  have hpw : (p : ℝ) < Real.log x ^ A := by rw [hpreq]; exact hr.2.2
  have hw : Real.log x ^ A = Real.exp (A * Real.log (Real.log x)) := by
    rw [Real.rpow_def_of_pos hlx0, mul_comm]
  have hAL : 0 ≤ A * Real.log (Real.log x) := mul_nonneg hA.le (by linarith)
  have h1 : 1 ≤ Real.exp (A * Real.log (Real.log x)) := Real.one_le_exp hAL
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : Real.exp (A * Real.log (Real.log x) + 1) ≤
      Real.exp (Real.log (Real.log x) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (by linarith : (0:ℝ) ≤ Real.log (Real.log x))]
  rw [Real.exp_add] at h3
  have hple : ((p + 1 : ℕ) : ℝ) ≤ Real.exp (Real.log (Real.log x) ^ 2) := by
    push_cast
    nlinarith
  have hlev : p < level x := by
    unfold level
    exact Nat.lt_of_succ_le (Nat.le_floor hple)
  unfold roughSeq
  rw [if_neg]
  intro hR
  exact hR p hlev hp hpk

/-- FALSE, proved: P0069 Theorem 2 as printed on page 3, in the lab form Theorem2With with
the mean square conclusion MeanSquare of page 6, fails. The rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512 holds for a = roughSeq. -/
theorem theorem2_meanSquare_false :
    ¬ (∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v _ => MeanSquare ε a b u v)) := by
  apply theorem2_meanSquare_false_of_rough512
  intro ε hε hε1
  refine ⟨roughSeq ε, roughSeq_hyp_i ε hε hε1, ?_, roughSeq_support ε,
    roughSeq_convolution_lower ε hε hε1⟩
  intro x k
  unfold roughSeq
  split_ifs
  · rw [Complex.norm_exp]
    simp
  · simp

end LeanLab.BHP1997.S4Rough

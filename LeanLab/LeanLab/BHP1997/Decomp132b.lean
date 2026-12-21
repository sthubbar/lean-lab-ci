/-
P0069, Lemma 9, pages 22 and 23. The Perron and contour estimates use the checked exact statement in DecompC165a.
The finite fourth-power assembly uses PerronFourthPower and Lemma9.
AI wrote the Lean code. CODEX task132, 2026-10-26. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165a

namespace LeanLab.BHP1997.Decomp132b
open Classical Complex MeanValue132

/-- LEAF. Pages 22 and 23, formula 3.36 and the following fourth moment
estimate for J. Sources outside P0069: Perron's formula from Titchmarsh,
reference 30, Lemma 3.19, book p. 70, from Lemma 3.12, book p. 60;
P0069 page 22 prints it as Theorem 3.19, checked U-1745 2026-11-22; the Dirichlet L fourth moment from Ramachandra,
reference 26, as cited in Lemma 7; Rademacher, reference 28, via Lemma 8.
The extra log x on the first contour error costs only an absolute constant
since x is at least 2. The exact checked estimate is in DecompC165a. -/
theorem perron_input :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ x N T : ℝ, ∀ q : ℕ,
      ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x →
      Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        ∃ J : ℝ × DirichletCharacter ℂ q → ℂ,
          (∑ p ∈ S, ‖J p‖ ^ 4) ≤ C * ((q : ℝ) * T * Real.log x ^ B) ∧
          ∀ p ∈ S, ‖partialSum N p.2 p.1‖ ≤ ‖J p‖ +
            C * Real.log x * (Real.sqrt q / Real.sqrt T) +
            C * Real.log x * (Real.sqrt N / T) +
            C * (if p.2 = 1 then Real.sqrt N / (1 + |p.1|) else 0) := by
  exact DecompC165a.perron_input

/-- Lemma 9, pages 22 and 23, from the Perron estimate and the fourth powers of the errors. -/
theorem lemma9 : MeanValue132.Lemma9 := by
  obtain ⟨B, C, hB, hC, hinput⟩ := perron_input
  refine ⟨B, 64 * max C (C ^ 4), hB, by positivity, ?_⟩
  intro x N T q S hx hN hNx hT hTx hq hqx hspace htimes
  obtain ⟨J, hJ, hpoint⟩ := hinput x N T q S hx hN hNx hT hTx hq hqx hspace htimes
  have hs := fourth_moment_sum S (fun p => partialSum N p.2 p.1) J
    (fun _ => C * Real.log x * (Real.sqrt q / Real.sqrt T))
    (fun _ => C * Real.log x * (Real.sqrt N / T))
    (fun p => C * (if p.2 = 1 then Real.sqrt N / (1 + |p.1|) else 0)) hpoint
  rw [error_sum x N T C (by linarith) (by linarith) S] at hs
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmain : 0 ≤ (q : ℝ) * T * Real.log x ^ B := by positivity
  have hrem : 0 ≤ remainder x N T S := by
    unfold remainder
    apply add_nonneg
    · positivity
    · apply mul_nonneg (sq_nonneg _)
      apply Finset.sum_nonneg
      intro p hp
      split_ifs <;> positivity
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C (C ^ 4)) hmain
  have h2 := mul_le_mul_of_nonneg_right (le_max_right C (C ^ 4)) hrem
  nlinarith

end LeanLab.BHP1997.Decomp132b

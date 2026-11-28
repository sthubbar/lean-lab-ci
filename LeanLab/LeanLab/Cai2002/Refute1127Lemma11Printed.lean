/-
Refute1127Lemma11Printed: BJS Lemma 11 as printed, with the c_n of Table 2, page 7, fails at
the instance of Refute1124Lemma11Step.lean. Bordignon, Johnston and Starichkova,
arXiv 2207.09452v6, papers/P0009.pdf, Lemma 11, pages 10 and 11, displays 29 to 31.
Page 10 says the lemma reduces the uniformity in the parameters compared with Nathanson
Theorem 9.5, and display 29 is printed for 1 < u < z with the single upper end z.
At P = {47, 967, 9973}, g 47 = 3/7, g 967 = 1/4, g 9973 = 2/3, z = D = 10 ^ 12, n = 3, s = 1,
display 29 holds with every K ≥ 1, while T_3(D, z) ≥ V(z) / 2 and
V(z) (f_3(1) + ε τ_3 e ^ 2 h(1)) ≤ V(z) (2/5 + 100 ε) < V(z) / 2 for every 0 < ε ≤ 1/2000,
with τ_3 built from bjsC306, the c_n of Table 2. Unlike Refute1124, no display 18 enters.
The lab definitions rosserT306, bjsF306 and bjsTau306 stand for the paper's T_n, f_n and
τ_n; bjsTau306 carries the γ question of notes/burst-20261122/Cai2002-theorem6-repair.md.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Refute1124Lemma11Step

open Finset Real
noncomputable section

namespace LeanLab.Cai2002
namespace Refute1127

open Refute1124

theorem xi_le5_bjs (γ κ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 4) (hκ : κ ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 1000) : bjsXi306 γ κ ε 1 0.33 3 ≤ 5 := by
  unfold bjsXi306; nlinarith

/-- τ_2 with the c_n of BJS Table 2: positive and at most 15 for 0 < ε ≤ 1/1000. -/
theorem tau2_bjs (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    0 < bjsTau306 bjsC306 ε 2 ∧ bjsTau306 bjsC306 ε 2 ≤ 15 := by
  have he1 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  simp only [bjsTau306, bjsC306]
  norm_num
  refine ⟨Or.inl (Or.inl (Or.inl ?_)), ?_⟩
  · unfold bjsXi306; positivity
  · have key : ∀ γ κ : ℝ, 0 ≤ γ → γ ≤ 4 → κ ≤ 1 → 3 * bjsXi306 γ κ ε 1 (33/100) 3 ≤ 15 :=
      fun γ κ a b c => by have := xi_le5_bjs γ κ ε a b c hε0.le hε; norm_num at this; linarith
    simp only [mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 3 by norm_num), max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> apply key <;>
      first | exact exp_le4 _ (by norm_num) | positivity | linarith | norm_num

/-- τ_3 with the c_n of BJS Table 2 is at most 100 for 0 < ε ≤ 1/1000. -/
theorem tau3_bjs (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    bjsTau306 bjsC306 ε 3 ≤ 100 := by
  obtain ⟨ht0, ht⟩ := tau2_bjs ε hε0 hε
  have he1 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have e3 : bjsTau306 bjsC306 ε 3 = bjsTau306 bjsC306 ε 2 *
      max (bjsXi306 (4 * exp 1 / 3) 0.8349 ε (bjsC306 2 ^ 1) (bjsC306 3 ^ 2) (bjsTau306 bjsC306 ε 2))
        (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * (bjsC306 2 ^ 1) / bjsTau306 bjsC306 ε 2 +
          2 * (2 + ε) * (bjsC306 3 ^ 2) / bjsTau306 bjsC306 ε 2) := by
    rw [bjsTau306]; simp [show ¬ Even 3 by decide]
  rw [e3]
  set t := bjsTau306 bjsC306 ε 2
  have c2 : bjsC306 2 = 0.33 := by simp [bjsC306]
  have c3 : bjsC306 3 = 0.39 := by simp [bjsC306]
  rw [c2, c3, mul_max_of_nonneg _ _ ht0.le]
  unfold bjsXi306
  apply max_le
  · rw [show t * (0.8349 + (4 * exp 1 / 3 + 0.8349) * ε + 2 * (4 * exp 1 / 3) * 0.33 ^ 1 / t
        + 2 * 0.39 ^ 2 / t) = t * 0.8349 + t * (4 * exp 1 / 3 + 0.8349) * ε
        + 2 * (4 * exp 1 / 3) * 0.33 ^ 1 + 2 * 0.39 ^ 2 by field_simp]
    have : t * (4 * exp 1 / 3 + 0.8349) * ε ≤ 15 * 5 * 1 := by
      have h1 : 4 * exp 1 / 3 + 0.8349 ≤ 5 := by linarith
      have h2 : 0 ≤ 4 * exp 1 / 3 + 0.8349 := by positivity
      calc t * (4 * exp 1 / 3 + 0.8349) * ε ≤ 15 * 5 * ε := by gcongr
        _ ≤ 15 * 5 * 1 := by nlinarith
    nlinarith
  · rw [show t * (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * 0.33 ^ 1 / t
        + 2 * (2 + ε) * 0.39 ^ 2 / t) = t * (0.9214 + (5 + 4 * ε) * ε)
        + 6 * (1 + ε) * 0.33 ^ 1 + 2 * (2 + ε) * 0.39 ^ 2 by field_simp]
    have : (5 + 4 * ε) * ε ≤ 1 := by nlinarith
    nlinarith

/-- BJS Lemma 11 as printed, pages 10 and 11, fails at n = 3: at P = {47, 967, 9973},
g 47 = 3/7, g 967 = 1/4, g 9973 = 2/3, z = D = 10 ^ 12, display 29 holds for every K ≥ 1,
and for every 0 < ε ≤ 1/2000 the printed bound V(z) (f_3(s) + ε τ_3 e ^ 2 h(s)), with τ_3 from
display 31 and the c_n of Table 2, is strictly below T_3(D, z). Here s = 1. -/
theorem lemma11_printed_fails_1127 (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2000) :
    (∀ K : ℝ, 1 ≤ K → ∀ u : ℝ, 1 < u → u < (10 : ℝ) ^ 12 →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn ({47, 967, 9973} : Set ℕ) ((10 : ℝ) ^ 12)).filter
        (fun p : ℕ => u ≤ (p : ℝ)), (1 - ArithmeticFunction.prodPrimeFactors cexGv p)⁻¹ ≤
          K * (log ((10 : ℝ) ^ 12) / log u)) ∧
    log ((10 : ℝ) ^ 12) / log ((10 : ℝ) ^ 12) = 1 ∧
    (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn ({47, 967, 9973} : Set ℕ) ((10 : ℝ) ^ 12),
        (1 - ArithmeticFunction.prodPrimeFactors cexGv p)) *
      (bjsF306 3 (log ((10 : ℝ) ^ 12) / log ((10 : ℝ) ^ 12)) +
        ε * bjsTau306 bjsC306 ε 3 * exp 2 *
          LeanLab.ChenExplicit.hSieve (log ((10 : ℝ) ^ 12) / log ((10 : ℝ) ^ 12))) <
      rosserT306 ({47, 967, 9973} : Set ℕ)
        (ArithmeticFunction.prodPrimeFactors cexGv) ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12) 3 := by
  have hs1 : log ((10 : ℝ) ^ 12) / log ((10 : ℝ) ^ 12) = 1 :=
    div_self (log_pos (by norm_num)).ne'
  refine ⟨fun K hK => cex_h29 K hK, hs1, ?_⟩
  rw [hs1, cex_V, mul_assoc _ (exp 2), lemma11step_exp_hSieve_one]
  have hT := cex_T
  have ht := tau3_bjs ε hε0 (by linarith)
  have hf := cex_f3_le_1124
  nlinarith

end Refute1127
end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.Refute1127.xi_le5_bjs
#print axioms LeanLab.Cai2002.Refute1127.tau2_bjs
#print axioms LeanLab.Cai2002.Refute1127.tau3_bjs
#print axioms LeanLab.Cai2002.Refute1127.lemma11_printed_fails_1127

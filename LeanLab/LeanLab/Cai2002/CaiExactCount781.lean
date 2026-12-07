/-
Cai 2002 pages 597 and 598. The eventual representation count uses a
prime or semiprime summand, with its unit case removed at the same cutoff.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.CaiMainWu781
import LeanLab.AlmostPrimeSums.Chen1973Own

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- Cai display 1.2 and the bound on page 598. The second summand
is a prime or a product of two primes with multiplicity.
CONDITIONAL ON Cai page 599 Lemma 4 from Wu 1993. -/
theorem cai_exact_count_of_wu_lemma4_781 (hWu : WuLemma4Stmt) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      0.01 * C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2 <
        ((Finset.filter (fun p : ℕ =>
          p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) ∧
            LeanLab.AlmostPrimeSums.Chen1973Own.ChenRep (N - p)) (Finset.range N)).card : ℝ) := by
  obtain ⟨n, hn⟩ := cai_main_of_wu_lemma4_781 hWu
  refine ⟨max n (2 ^ 20), fun N he hN => ?_⟩
  have h2 : (2 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) := by
    exact_mod_cast (le_max_right n (2 ^ 20)).trans hN
  have hN4 : (4 : ℝ) ≤ N := (show (4 : ℝ) ≤ 2 ^ (20 : ℕ) by norm_num).trans h2
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : (2 : ℝ) ≤ (N : ℝ) ^ (0.05 : ℝ) := by
    calc
      _ = ((2 : ℝ) ^ (20 : ℕ)) ^ (0.05 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) h2 (by norm_num)
  have hprod : (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (0.05 : ℝ) = N := by
    rw [← rpow_add hNpos]
    norm_num
  have hpmax : (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_left hs (rpow_nonneg hNpos.le (0.95 : ℝ))
    linarith only [h, hprod]
  have hCount : ((Finset.range N).filter (fun p : ℕ =>
      p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) ∧
        LeanLab.AlmostPrimeSums.Chen1973Own.ChenRep (N - p))).card = S N 0.95 := by
    unfold S
    congr 1
    apply Finset.filter_congr
    intro p hp
    have hpN := Finset.mem_range.mp hp
    rw [LeanLab.AlmostPrimeSums.Chen1973Own.chenRep_iff]
    constructor
    · rintro ⟨hpp, hpc, hpa, _⟩
      exact ⟨hpp, hpc, hpa⟩
    · rintro ⟨hpp, hpc, hpa⟩
      refine ⟨hpp, hpc, hpa, fun heq => ?_⟩
      have hp' : (p : ℝ) + 1 = N := by exact_mod_cast (show p + 1 = N by omega)
      linarith only [hpc, hpmax, hp', hN4]
  rw [hCount]
  exact hn N he ((le_max_left n (2 ^ 20)).trans hN)

end LeanLab.Cai2002

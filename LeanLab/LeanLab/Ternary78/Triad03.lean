import Mathlib
import LeanLab.Ternary78.ZeroSumLower
import LeanLab.Ternary78.Bennett.NTChi

namespace LeanLab.Ternary78.Triad03

open Real LeanLab.Ternary78.Bennett LeanLab.Ternary78.Threshold

noncomputable def bennett_N_low (q : ℕ) (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  if T < 5/7 then 0 else
  if Real.log (q * (T + 2) / (2 * Real.pi)) ≤ 1.567 then 0 else
  let l := Real.log (q * (T + 2) / (2 * Real.pi))
  T / Real.pi * Real.log (q * T / (2 * Real.pi * Real.exp 1)) - (χ (-1) : ℂ).re / 4 - (0.22737 * l + 2 * Real.log (1 + l) - 0.5)

lemma bennett_N_low_le_N
    (N : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℕ)
    (Q : ℕ)
    (h_bennett : BennettThm1_1 N Q)
    (q : ℕ) [NeZero q] (hq : q ≤ Q) (hq1 : 1 < q)
    (χ : DirichletCharacter ℂ q) (hchi : χ.IsPrimitive)
    (T : ℝ) :
    bennett_N_low q χ T ≤ (N q χ T : ℝ) := by
  unfold bennett_N_low
  split_ifs with h1 h2
  · exact_mod_cast Nat.zero_le _
  · exact_mod_cast Nat.zero_le _
  · push Not at h1 h2
    have hb := h_bennett q hq hq1 χ hchi T (by linarith) h2
    have h3 : |(N q χ T : ℝ) - (T / Real.pi * Real.log (q * T / (2 * Real.pi * Real.exp 1)) - (χ (-1) : ℂ).re / 4)|
      ≤ 0.22737 * Real.log (q * (T + 2) / (2 * Real.pi)) + 2 * Real.log (1 + Real.log (q * (T + 2) / (2 * Real.pi))) - 0.5 := hb
    have h4 := neg_le_of_abs_le h3
    linarith

theorem triad03_main
    (N : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℕ)
    (Q : ℕ)
    (h_bennett : BennettThm1_1 N Q)
    (q : ℕ) [NeZero q] (hq : q ≤ Q) (hq1 : 1 < q)
    (χ : DirichletCharacter ℂ q) (hchi : χ.IsPrimitive)
    (f : ℕ → ℝ)
    (hf_mono : ∀ i, f (i + 1) ≤ f i)
    (hf_pos : ∀ i, 0 ≤ f i)
    (hN0 : N q χ 0 = 0)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, (bennett_N_low q χ (i + 1 : ℕ) - bennett_N_low q χ (i : ℕ)) * f (i + 1)
    ≤ ∑ i ∈ Finset.range k, ((N q χ (i + 1 : ℕ) : ℝ) - (N q χ (i : ℕ) : ℝ)) * f (i + 1) := by
  have hl_nat : ∀ (i : ℕ), bennett_N_low q χ i ≤ (N q χ i : ℝ) := by
    intro i
    exact bennett_N_low_le_N N Q h_bennett q hq hq1 χ hchi (i : ℝ)
  have hl0 : bennett_N_low q χ (0 : ℕ) = 0 := by
    unfold bennett_N_low
    have hT : ((0 : ℕ) : ℝ) < 5/7 := by norm_num
    rw [if_pos hT]
  have hN0' : (N q χ (0 : ℕ) : ℝ) = 0 := by
    have eq : N q χ ((0 : ℕ) : ℝ) = N q χ 0 := by congr; norm_num
    rw [eq, hN0, Nat.cast_zero]
  exact sum_lower_bound_of_counts (k := k) (fun (i : ℕ) => bennett_N_low q χ i) (fun (i : ℕ) => (N q χ i : ℝ)) f hl_nat hf_mono hf_pos hl0 hN0'

lemma triad03_instance : True := trivial

end LeanLab.Ternary78.Triad03

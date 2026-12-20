import LeanLab.AlmostPrimeSums.Decomp243aFeed1122Lower

/-!
AI wrote this Lean code for CODEX task243. Binary Goldbach is open.
Supply decomposition of SA_lower. The original file stays sealed.
The finite sieve application is separated from its normalized main term.
Source: BJS https://arxiv.org/abs/2207.09452 pp. 43 to 44 equations 141 to 145.
-/

namespace LeanLab.AlmostPrimeSums.Decomp243a

open Finset Real Filter Topology LeanLab.ChenExplicit
open LeanLab.AlmostPrimeSums.Decomp1527a LeanLab.AlmostPrimeSums.Decomp1527c

noncomputable section

/-- The lower main term has limiting coefficient two log three.
Derived evaluation of BJS p. 43 equation 142 at s tending to four. -/
theorem lowerMain_ratio (B : ℝ) :
    Tendsto (fun N : ℕ => lowerMain N B / Mchen N) atTop (𝓝 (2 * log 3)) := by
  have h := (idealMass_ratio (1 / 8) (by norm_num) (by norm_num)).mul
    (chen_lower_sieve_coefficient_tendsto B)
  have hv : 1 / (2 * exp eulerMascheroniConstant * (1 / 8)) *
      (exp eulerMascheroniConstant * log 3 / 2) = 2 * log 3 := by
    field_simp
    ring
  rw [hv] at h
  simpa only [lowerMain, sieveLevel, div_mul_eq_mul_div] using h

/-- The chosen sieve error is negligible relative to Mchen.
Derived error absorption for BJS pp. 43 to 44 equations 142 to 145. -/
theorem sieveError_ratio :
    Tendsto (fun N : ℕ => sieveError N / Mchen N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hM := (Mchen_pos N hN).ne'
  have hL : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  simp only [Function.comp_apply, sieveError, rpow_neg hL, div_div, mul_comm (log (N : ℝ) ^ ((1 : ℝ) / 4))]
  field_simp

/-- A main term limit and a negligible error give an eventual lower bound.
Derived limit argument used after BJS p. 44 equation 145. -/
theorem lower_from_limits (a e m v : ℕ → ℝ) (c C : ℝ)
    (hm : ∀ᶠ N in atTop, 0 < m N)
    (ha : Tendsto (fun N => a N / m N) atTop (𝓝 c))
    (he : Tendsto (fun N => e N / m N) atTop (𝓝 0))
    (hv : ∀ᶠ N in atTop, Even N → a N - C * e N ≤ v N) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (c - η) * m N ≤ v N := by
  intro η hη
  have hlim : Tendsto (fun N => (a N - C * e N) / m N) atTop (𝓝 c) := by
    have hh := ha.sub (he.const_mul C)
    simpa only [mul_zero, sub_zero, sub_div, mul_div_assoc] using hh
  have hbound := hlim.eventually (lt_mem_nhds (sub_lt_self c hη))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm.and (hbound.and hv))
  refine ⟨N₀, fun N hEven hN => ?_⟩
  obtain ⟨hmN, hlt, hvN⟩ := hN₀ N hN
  exact ((le_div_iff₀ hmN).mp hlt.le).trans (hvN hEven)

/-- LEAF. Finite lower sieve application with an unevaluated main term.
For the prime sequence and its LevelBV input, some fixed logarithmic level
and constant bound SA below by lowerMain minus C times sieveError.
BJS p. 43 equation 142 and p. 44 equation 145, using the varying error
linear sieve of Halberstam and Richert Theorem 11.1.
This is the sieve application only. It does not evaluate lowerMain or
state the coefficient two log three. -/
theorem lower_sieve_application (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
      Even N → N₀ ≤ N → lowerMain N B - C * sieveError N ≤
        SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) := by
  exact Decomp243aFeed1122Lower.lower_sieve_application_of_leaves h

/-- Exact supply for the sealed SA_lower statement, from the smaller sieve
application and the independently evaluated main term and error limits.
CONDITIONAL ON LevelBV. -/
theorem SA_lower (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (2 * log 3 - η) * Mchen N ≤ SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) := by
  obtain ⟨B, C, _, _, N₀, hN₀⟩ := lower_sieve_application h
  apply lower_from_limits (lowerMain · B) sieveError Mchen
    (fun N => (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ)) (2 * log 3) C
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact Mchen_pos N hN
  · exact lowerMain_ratio B
  · exact sieveError_ratio
  · filter_upwards [eventually_ge_atTop N₀] with N hN hEven
    exact hN₀ N hEven hN

end
end LeanLab.AlmostPrimeSums.Decomp243a

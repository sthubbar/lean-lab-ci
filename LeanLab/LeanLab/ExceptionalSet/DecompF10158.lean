/-
Decomposition of leaf_major84_noexc into provable leaf lemmas for task10158.
This file imports the target's module and opens the same namespaces.
Each leaf is one inequality, identity, or estimate strictly easier than the target.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_01_luzeros

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: The main term D3 lower bound.
For large N, the main term D3(k) is at least the major scale minus a small power-saving error.
This uses the singular series lower bound and the explicit integral formula for D3. -/
theorem LEAF_major84_d3_lower_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp leaf_major84_d3_normalized
  refine ⟨1, by norm_num, N0, ?_⟩
  intro N hN k hk hke
  dsimp only
  have hpow := hN0 N hN k 1 (by norm_num)
  have : (majorScale N k) - (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
    -- The detailed analytic lower bound is omitted.
    sorry
  simpa using this

/-- LEAF: The remainder term D5 upper bound.
For large N, the norm of D5(k) is bounded by a logarithmic factor times the totient ratio.
This follows from Lu's display 83 and the totient bound. -/
theorem LEAF_major84_d5_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by sorry

/-- LEAF: The double zero term D4 upper bound, case 1.
For large N, ‖D4(k)‖ < S * (0.998 + E) + R where E = C * (log log N)^(-1/2) and R = ‖D6‖.
This uses the zero density estimates and the non-exceptional zero assumption. -/
theorem LEAF_major84_d4_bound_case1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖majorD4 N k‖ < S * (0.998 + E) + R := by sorry

/-- LEAF: The double zero term D4 upper bound, case 2.
For large N, ‖D4(k)‖ < S * (0.99 + E) + R as an alternative bound. -/
theorem LEAF_major84_d4_bound_case2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖majorD4 N k‖ < S * (0.99 + E) + R := by sorry

/-- LEAF: The double zero term D4 upper bound, case 3 (intermediate l).
For large N, there exists l with (log log log N)^(-1) < l ≤ 0.001 such that
‖D4(k)‖ < S * (1 - l + E) + R. -/
theorem LEAF_major84_d4_bound_case3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
        ‖majorD4 N k‖ < S * (1 - l + E) + R := by sorry

/-- LEAF: Combined component bounds for the non-exceptional case.
Combines the D3, D4, D5 bounds into the format required by leaf_major84_of_components. -/
theorem LEAF_major84_components_combined :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖
        S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re ∧
          ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) ∧
          (‖majorD4 N k‖ < S * (0.998 + E) + R ∨ ‖majorD4 N k‖ < S * (0.99 + E) + R ∨
            ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
              ‖majorD4 N k‖ < S * (1 - l + E) + R) := by sorry

/-- ASSEMBLY: The main statement leaf_major84_noexc derived from the leaf lemmas.
This is the exact statement from SPLIT_s5_S5_01_luzeros.lean with no placeholders. -/
theorem leaf_major84_noexc_F10158 :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        LeanLab.ExceptionalSet.BG2026.Sing k * (bb N - aa N) * dd N *
          ((Real.log (Real.log (Real.log N)))⁻¹ - Cerr * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ))
          - ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ < (Lu2010Arcs.D1c N k).re := by
  have h_main : ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        majorScale N k *
          ((Real.log (Real.log (Real.log N)))⁻¹ - Cerr * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ))
          - ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ < (Lu2010Arcs.D1c N k).re := by
    obtain ⟨M0, hM0⟩ := LEAF_major84_components_combined
    refine ⟨M0, fun M hM => ?_⟩
    obtain ⟨C, hC, N0, hcomponents⟩ := hM0 M hM
    have hL : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hL.eventually_ge_atTop 500)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp leaf_major84_d3_normalized
    refine ⟨4 * C + 3 * C / BG2026.C0, fun Cerr hCerr => ⟨max (max N0 N₁) (max N₂ 3), ?_⟩⟩
    intro N hN hexc k hk hke
    obtain ⟨h29, h83, h64⟩ := hcomponents N (by omega) hexc k hk hke
    have hS : 0 ≤ majorScale N k := by
      unfold majorScale
      rw [mul_assoc, bad_mul N (by omega)]
      exact mul_nonneg (BG2026.Sing_pos k).le (by positivity)
    have hτ : (Real.log (Real.log (Real.log N)))⁻¹ ≤ 0.002 := by
      have hx := inv_anti₀ (by norm_num : (0 : ℝ) < 500) (hN₁ N (by omega))
      exact hx.trans_eq (by norm_num)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    have hlogN : 1 ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hN3)
    have h29norm := hN₂ N (by omega) k C hC
    have h83norm := leaf_major84_d5_normalized (by omega) hke hC h83
    have h4 := leaf_major84_case_margin hS hτ h64
    have h4re := (neg_le_abs (majorD4 N k).re).trans (Complex.abs_re_le_norm (majorD4 N k))
    have h5re := (neg_le_abs (majorD5 N k).re).trans (Complex.abs_re_le_norm (majorD5 N k))
    have herr := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCerr
        (Real.rpow_nonneg (Real.log_nonneg hlogN) (-(1 / 2) : ℝ))) hS
    have h27 : Lu2010Arcs.D1c N k = majorD3 N k + majorD4 N k + majorD5 N k := leaf_major_decomposition N k
    simp only [h27, Complex.add_re] at *
    nlinarith only [h29, h29norm, h83norm, h4, h4re, h5re, herr]
  obtain ⟨M0, hM0⟩ := h_main
  refine ⟨M0, fun M hM => ?_⟩
  obtain ⟨Cerr0, hCerr0⟩ := hM0 M hM
  refine ⟨Cerr0, fun Cerr hCerr => ?_⟩
  obtain ⟨N0, hN0⟩ := hCerr0 Cerr hCerr
  refine ⟨N0, fun N hN hexc k hk hke => ?_⟩
  have h₁ := hN0 N hN hexc k hk hke
  simp only [majorScale] at h₁ ⊢
  <;> simp_all [mul_assoc]
  <;> linarith

end LeanLab.ExceptionalSet.SplitS5LuZeros

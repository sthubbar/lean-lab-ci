/-
Split of the zero-free region input `zero_free_input` from
`LeanLab.Languasco2004.Decomp489a` into its principal-character and
nonprincipal-character cases, further separating nonreal from real zeros.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Languasco2004.Decomp489a

namespace LeanLab.Languasco2004.Decomp489a
open Finset Real MeasureTheory Decomp279b
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: principal-character step of the zero-free region, excluding only
the pole point at `s = 1` and reducing the principal character to the zeta
zero-free estimate away from that point. -/
theorem principal_character_zero_free :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
      ∀ s : ℂ, s ≠ 1 →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s ≠ 0 := by
  sorry

/-- LEAF: nonprincipal nonreal-zero step of the zero-free region, giving the
uniform zero-free estimate for characters different from the principal one
at zeros with nonzero imaginary part. -/
theorem nonprincipal_nonreal_zero_free :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, s.im ≠ 0 →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
  sorry

/-- LEAF: nonprincipal real-zero step of the zero-free region, covering all
real zeros of characters different from the principal one, including the
exceptional real zero bound and the point `s = 1`. -/
theorem nonprincipal_real_zero_free :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, s.im = 0 →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
  intro ε hε
  obtain ⟨cs, hcs, hsiegel⟩ :=
    LeanLab.PNTPort.DirichletZF.zero_free_siegel ε hε
  have hZ1 : (1 : ℝ) ≤ LeanLab.PNTPort.DirichletZF.Z :=
    LeanLab.PNTPort.DirichletZF.one_le_Z
  have hZpos : (0 : ℝ) < LeanLab.PNTPort.DirichletZF.Z :=
    LeanLab.PNTPort.DirichletZF.Z_pos
  have hlog6Z_nonneg : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := by
    apply Real.log_nonneg
    linarith
  let K : ℝ := Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) + 1 / ε
  have hKpos : 0 < K := by
    dsimp [K]
    have h1 : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    linarith
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have hlog6 : (1 : ℝ) ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := by
      have hexp : Real.exp 1 < 6 * LeanLab.PNTPort.DirichletZF.Z := by
        have he := Real.exp_one_lt_d9
        linarith
      have hpos : (0 : ℝ) < 6 * LeanLab.PNTPort.DirichletZF.Z := by positivity
      exact (Real.lt_log_iff_exp_lt hpos).mpr hexp |>.le
    have h1 : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    linarith
  refine ⟨cs / (2 * K), by positivity, ?_⟩
  intro q hq χ hχ s hs hre hzero
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq1
  have hlog2pow_lt_one : Real.log (|s.im| + 2) ^ (4 / 5 : ℝ) < 1 := by
    rw [hs]
    simp only [abs_zero, zero_add]
    exact Real.rpow_lt_one (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      (by linarith [Real.log_two_lt_d9]) (by norm_num : (0 : ℝ) < 4 / 5)
  have hqpow1 : 1 ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq1 hε.le
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hqpos ε
  have hmax_eq :
      max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) = (q : ℝ) ^ ε :=
    max_eq_left (le_of_lt (lt_of_lt_of_le hlog2pow_lt_one hqpow1))
  have hBt_eq :
      LeanLab.PNTPort.DirichletZF.Bt q s.im =
        6 * (q : ℝ) * LeanLab.PNTPort.DirichletZF.Z := by
    unfold LeanLab.PNTPort.DirichletZF.Bt
    rw [hs]
    simp only [abs_zero, zero_add]
    ring
  have hlogBt_bound :
      Real.log (LeanLab.PNTPort.DirichletZF.Bt q s.im) ≤ K * (q : ℝ) ^ ε := by
    rw [hBt_eq, show 6 * (q : ℝ) * LeanLab.PNTPort.DirichletZF.Z =
        (6 * LeanLab.PNTPort.DirichletZF.Z) * (q : ℝ) by ring,
      Real.log_mul (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hZpos.ne') hqpos.ne']
    have hlogq : Real.log (q : ℝ) ≤ 1 / ε * (q : ℝ) ^ ε := by
      have h := Real.log_le_rpow_div hqpos.le hε
      calc Real.log (q : ℝ) ≤ (q : ℝ) ^ ε / ε := h
        _ = 1 / ε * (q : ℝ) ^ ε := by ring
    have hlog6Z_le :
        Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) ≤
          Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) * (q : ℝ) ^ ε := by
      calc Real.log (6 * LeanLab.PNTPort.DirichletZF.Z)
          = Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) * 1 := (mul_one _).symm
        _ ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) * (q : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hqpow1 hlog6Z_nonneg
    dsimp [K]
    linarith
  have hlogBt_pos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q s.im) := by
    have h1 := LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := q) s.im
    linarith
  have hsz := hsiegel q χ hχ s hzero
  have hc_le_cs : cs / (2 * K) ≤ cs := by
    have h2K : (1 : ℝ) ≤ 2 * K := by linarith
    have h := div_le_div_of_nonneg_left hcs.le zero_lt_one h2K
    simpa using h
  have hc_le_div : cs / (2 * K) ≤ cs / K := by
    have hK2 : K ≤ 2 * K := by linarith
    exact div_le_div_of_nonneg_left hcs.le hKpos hK2
  have hA : cs / (2 * K) / (q : ℝ) ^ ε ≤
      cs / Real.log (LeanLab.PNTPort.DirichletZF.Bt q s.im) := by
    calc cs / (2 * K) / (q : ℝ) ^ ε
        ≤ cs / K / (q : ℝ) ^ ε :=
          div_le_div_of_nonneg_right hc_le_div hqpow_pos.le
      _ = cs / (K * (q : ℝ) ^ ε) := by field_simp
      _ ≤ cs / Real.log (LeanLab.PNTPort.DirichletZF.Bt q s.im) :=
          div_le_div_of_nonneg_left hcs.le hlogBt_pos hlogBt_bound
  have hB : cs / (2 * K) / (q : ℝ) ^ ε ≤ cs * (q : ℝ) ^ (-ε) := by
    calc cs / (2 * K) / (q : ℝ) ^ ε
        ≤ cs / (q : ℝ) ^ ε :=
          div_le_div_of_nonneg_right hc_le_cs hqpow_pos.le
      _ = cs * (q : ℝ) ^ (-ε) := by
          rw [Real.rpow_neg hqpos.le, div_eq_mul_inv]
  have hmin := le_min hA hB
  have hsr : s.re ≤ 1 - cs / (2 * K) / (q : ℝ) ^ ε := by linarith
  rw [hmax_eq] at hre
  linarith

/-- Assembly of the zero-free region from the principal-character and
nonprincipal-character leaves, splitting on the character and on whether
the zero is real. -/
theorem zero_free_input_split : CharacterZeroFreeRegion := by
  intro ε hε
  obtain ⟨c1, hc1pos, h1⟩ := principal_character_zero_free ε hε
  obtain ⟨c2, hc2pos, h2⟩ := nonprincipal_nonreal_zero_free ε hε
  obtain ⟨c3, hc3pos, h3⟩ := nonprincipal_real_zero_free ε hε
  refine ⟨min c1 (min c2 c3), lt_min hc1pos (lt_min hc2pos hc3pos), ?_⟩
  intro q hq χ s hns hre
  let d : ℝ := max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ))
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpow : (0 : ℝ) < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hqpos ε
  have hdnn : 0 ≤ d := le_trans hqpow.le (le_max_left _ _)
  have hreg : ∀ ci : ℝ, min c1 (min c2 c3) ≤ ci →
      1 - ci / d < s.re := by
    intro ci hci
    have hdiv : min c1 (min c2 c3) / d ≤ ci / d :=
      div_le_div_of_nonneg_right hci hdnn
    have hre' : 1 - min c1 (min c2 c3) / d < s.re := by simpa [d] using hre
    linarith
  by_cases hχ : χ = 1
  · have hs1 : s ≠ 1 := by
      rcases hns with h | h
      · exact absurd hχ h
      · exact h
    have hreg1 := hreg c1 (min_le_left _ _)
    rw [hχ]
    exact h1 q hq s hs1 hreg1
  · by_cases him : s.im = 0
    · exact h3 q hq χ hχ s him
        (hreg c3 (le_trans (min_le_right _ _) (min_le_right _ _)))
    · exact h2 q hq χ hχ s him
        (hreg c2 (le_trans (min_le_right _ _) (min_le_left _ _)))

end
end LeanLab.Languasco2004.Decomp489a

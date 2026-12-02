import LeanLab.LanguascoPintzZaccagnini2007.Audit1608
import LeanLab.LanguascoPintzZaccagnini2007.Minor131

/-!
P0045 journal pages 773 to 775. The elementary energy bound for the binary major arc
integral keeps a logarithm. The comparison on powers of two shows the loss in the
absolute estimate that Corollary 4.2 requires.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open MeasureTheory
open scoped Interval

/-- The dissection on journal page 773 and Parseval give this logarithmic bound
uniformly in the Fourier index. -/
theorem binaryMajor_le_energy758 {X : ℕ} {P : ℝ} (hX : 0 < X) (hP : 0 < P)
    (hQ : P + 2 ≤ arcQ131 X P) (n : ℕ) :
    |binaryMajor131 X n P| ≤ 6 * (X : ℝ) * Real.log X := by
  let s := 1 / arcQ131 X P
  have hsub : majorArcs131 X P ⊆ Set.Icc s (s + 1) := majorArcs_subset131 hX hP hQ
  let f (α : ℝ) := primeSum131 X α ^ 2 * phase131 (-(n : ℝ) * α)
  have hnorm (α : ℝ) : ‖f α‖ = ‖primeSum131 X α‖ ^ 2 := by
    dsimp [f]
    rw [norm_mul, norm_pow, phase_norm131, mul_one]
  have hf : Continuous (fun α : ℝ => ‖primeSum131 X α‖ ^ 2) :=
    (primeSum_continuous131 X).norm.pow 2
  calc
    |binaryMajor131 X n P| ≤ ‖∫ α in majorArcs131 X P, f α‖ := by
      simpa only [binaryMajor131, majorContribution131, pow_zero, mul_one, f]
        using Complex.abs_re_le_norm (∫ α in majorArcs131 X P, f α)
    _ ≤ ∫ α in majorArcs131 X P, ‖f α‖ := norm_integral_le_integral_norm _
    _ = ∫ α in majorArcs131 X P, ‖primeSum131 X α‖ ^ 2 := by simp_rw [hnorm]
    _ ≤ ∫ α in Set.Icc s (s + 1), ‖primeSum131 X α‖ ^ 2 :=
      setIntegral_mono_set hf.integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hsub.eventuallyLE
    _ = ∫ α in s..s + 1, ‖primeSum131 X α‖ ^ 2 := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ 6 * (X : ℝ) * Real.log X := primeSum_energy131 X s

/-- Comparison with the last sentence of Corollary 4.2 on journal page 775.
The elementary energy upper bound exceeds every fixed multiple of the required
scale along some powers of two in the published window. -/
theorem binaryMajor_energy_bound_too_large758 (A : ℝ) (hA : 0 ≤ A) :
    ∃ X : ℕ, X ∈ evenJ131 X ∧
      A * (X : ℝ) * Sing X < 6 * (X : ℝ) * Real.log X := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨a, ha⟩ := exists_nat_gt (max 1 (A / (3 * Real.log 2)))
  have ha₀ : 1 ≤ a := by
    exact_mod_cast (le_max_left 1 _).trans (le_of_lt ha)
  have ha₁ : A / (3 * Real.log 2) < (a : ℝ) := (le_max_right _ _).trans_lt ha
  have ha₂ : A < (a : ℝ) * (3 * Real.log 2) := (div_lt_iff₀ (by positivity)).mp ha₁
  refine ⟨2 ^ a, two_pow_mem1608 ha₀, ?_⟩
  have hX : (0 : ℝ) < (2 ^ a : ℕ) := by positivity
  have hS := mul_le_mul_of_nonneg_left (Sing_two_pow_le1608 a) hA
  have hlogX : Real.log ((2 ^ a : ℕ) : ℝ) = (a : ℝ) * Real.log 2 := by
    push_cast
    exact Real.log_pow _ _
  have hscale : A * Sing (2 ^ a) < 6 * Real.log ((2 ^ a : ℕ) : ℝ) := by
    rw [hlogX]
    linarith only [hS, ha₂]
  calc A * ((2 ^ a : ℕ) : ℝ) * Sing (2 ^ a) = (A * Sing (2 ^ a)) * (2 ^ a : ℕ) := by ring
    _ < (6 * Real.log ((2 ^ a : ℕ) : ℝ)) * (2 ^ a : ℕ) :=
      mul_lt_mul_of_pos_right hscale hX
    _ = _ := by ring

end LeanLab.LPZ2007

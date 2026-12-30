import LeanLab.KumchevLiu2007.HuxleyZeroWindow874
import LeanLab.KumchevLiu2007.P15FormulaCore947

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open LeanLab.HelfgottMajor.ZeroCount1623 (stripZeros stripZeros_finite)

/-- CONDITIONAL on the same fixed-modulus density bound and Prachar region
as the P15 nonprincipal estimate and on the truncated zeta explicit formula
in Davenport chapter 17 displays 9 and 10. At modulus one the Dirichlet L function
is zeta, and the exact total count supplies the lower density range. -/
theorem psc_leaf_huxley_short_of_P15_and_formula
    (hDensity : type_of% @LeanLab.Perelli1996.Decomp582a.leaf_zero_density)
    (hPrachar : LeanLab.Perelli1996.PracharRegion1801.PracharSatz62)
    (hFormula : ∃ K : ℝ, 0 < K ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ (stripZeros_finite (1 : DirichletCharacter ℂ 1) T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        K * (x / T * Real.log x ^ 2)) :
    type_of% @psc_leaf_huxley_short := by
  classical
  let Z (T : ℝ) := (stripZeros_finite (1 : DirichletCharacter ℂ 1) T).toFinset
  let m (ρ : ℂ) := analyticOrderNatAt riemannZeta ρ
  let χ : DirichletCharacter ℂ 1 := 1
  have hz {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ Z T) :
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    simpa only [Z, Set.Finite.mem_toFinset, stripZeros, Set.mem_ofPred_eq,
      DirichletCharacter.LFunction_modOne_eq] using hρ
  refine psc_leaf_huxley_short_of_zero_bounds Z m (fun _ _ hρ => (hz hρ).2.1.le) ?_ ?_ ?_
  · obtain ⟨c, X0, hc, _, hZF⟩ := p15_L_zero_free_uniform_of_prachar hPrachar 1 one_pos
    refine ⟨c, 5 / 6, hc, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop X0,
      Filter.eventually_ge_atTop (Real.exp 1)] with X hX he T hTX ρ hρ
    have hX0 : 0 < X := (Real.exp_pos _).trans_le he
    have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr he
    obtain ⟨hzero, hleft, hright, him⟩ := hz hρ
    have h := hZF X hX 1 (by simpa using hL) χ ρ
      (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero)
      hleft hright (him.trans hTX)
    simpa only [Real.rpow_neg (show 0 ≤ Real.log X by linarith), div_eq_mul_inv] using h
  · obtain ⟨D, hD, hdens⟩ := hDensity 3 (by norm_num)
    obtain ⟨K, hK, hcnt⟩ := p15_L_zero_count
    refine ⟨max D K, 22, hD.trans_le (le_max_left _ _), by norm_num, ?_⟩
    intro T σ hT hσ
    have hT2 : 2 ≤ T := by linarith
    have hT0 : 0 < T := by linarith
    have hL : 1 ≤ Real.log T :=
      (Real.le_log_iff_exp_le hT0).mpr (Real.exp_one_lt_three.le.trans hT)
    by_cases hσhalf : 1 / 2 ≤ σ
    · let W := (Z T).filter (fun ρ => σ ≤ ρ.re)
      have hqT : ((1 : ℕ) : ℝ) ≤ T ^ (4 - (3 : ℝ)) := by
        norm_num
        linarith
      have hsum := hdens 1 T σ hT2 hqT hσhalf hσ.2 (fun _ => W) (fun ψ ρ hρ => by
        obtain ⟨hρZ, hσρ⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hzero, _, hright, him⟩ := hz hρZ
        simpa only [DirichletCharacter.LFunction_modOne_eq] using ⟨hzero, hσρ, hright, him⟩)
      have hsingle :
          (∑ ρ ∈ W, (m ρ : ℝ)) ≤
            ∑ ψ : DirichletCharacter ℂ 1, ∑ ρ ∈ W, (analyticOrderNatAt ψ.LFunction ρ : ℝ) := by
        simpa only [m, DirichletCharacter.LFunction_modOne_eq] using
          (Finset.single_le_sum
            (f := fun ψ : DirichletCharacter ℂ 1 =>
              ∑ ρ ∈ W, (analyticOrderNatAt ψ.LFunction ρ : ℝ))
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ χ))
      change (∑ ρ ∈ W, (m ρ : ℝ)) ≤ _
      refine (hsingle.trans hsum).trans ?_
      simp only [Nat.cast_one, one_mul, ← Real.rpow_natCast]
      rw [show 12 * (1 - σ) / 5 = (12 / 5) * (1 - σ) by ring, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith : 0 ≤ Real.log T) _)) (Real.rpow_nonneg hT0.le _)
    · have htotal : (∑ ρ ∈ Z T, (m ρ : ℝ)) ≤ K * T * Real.log T := by
        simpa only [m, DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul] using
          hcnt 1 χ (by simpa only [χ] using DirichletCharacter.isPrimitive_one_level_one)
            T hT2 (Z T) (fun ρ hρ => by
              simpa only [DirichletCharacter.LFunction_modOne_eq] using hz hρ)
      have hpow : T ≤ T ^ ((12 / 5) * (1 - σ)) := calc
        _ = T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hlogPow : Real.log T ≤ Real.log T ^ (22 : ℝ) := calc
        _ = Real.log T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      calc
        _ ≤ ∑ ρ ∈ Z T, (m ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
        _ ≤ K * T * Real.log T := htotal
        _ = K * Real.log T * T := by ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul (le_max_right _ _) hlogPow (by linarith) (by positivity))
          hpow hT0.le (by positivity)
  · exact hFormula

end LeanLab.KumchevLiu2007.Task556a

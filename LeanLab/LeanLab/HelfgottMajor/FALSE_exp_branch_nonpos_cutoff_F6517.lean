import LeanLab.HelfgottMajor.SPLIT_tail_mass_exp_branch_F6517
import LeanLab.HelfgottMajor.Tail733HighZero

/-!
Refutation of the LEAF `exp_branch_nonpos_cutoff_F6517`, conditional on the leaf's
own hypothesis `BookZeroCount`. At cutoff zero the Lean tail integral vanishes because
its integrand carries the non-integrable term `1/(4t)` near zero, while a Hardy
critical-line zeta zero above 100 gives a strictly positive summand in the one-sided
zero sum.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.F6517ExpFalseK7q2

open Real Filter Topology MeasureTheory
open LeanLab.HelfgottMajor.MainTail123
open LeanLab.HelfgottMajor.TailIntegral123

/-- A zero of `L(·, χ)` inside the open strip has multiplicity at least one. -/
private theorem one_le_mult_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (h1 : ρ.re < 1) :
    1 ≤ ZeroCount1623.mult χ ρ := by
  have hne1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro s hs
    exact (χ.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hρmem : ρ ∈ ({1}ᶜ : Set ℂ) := by simpa using hne1
  have h2 : analyticOrderAt (DirichletCharacter.LFunction χ) (2 : ℂ) ≠ ⊤ := by
    have hz : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (s := 2)
        (Or.inr (by norm_num)) (by norm_num)
    have hzero : analyticOrderAt (DirichletCharacter.LFunction χ) (2 : ℂ) = 0 :=
      (han 2 h2mem).analyticOrderAt_eq_zero.mpr hz
    rw [hzero]; exact ENat.zero_ne_top
  have hρtop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected hpc h2mem hρmem h2
  have hρzero : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
    have ha := han ρ hρmem
    rw [ha.analyticOrderAt_ne_zero, hρ]
  have hcast : (ZeroCount1623.mult χ ρ : ℕ∞) =
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ :=
    Nat.cast_analyticOrderNatAt hρtop
  have hge : (1 : ℕ∞) ≤ analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
    rcases eq_or_ne (analyticOrderAt (DirichletCharacter.LFunction χ) ρ) 0 with h | h
    · exact absurd h hρzero
    · exact Order.one_le_iff_ne_zero.mpr h
  have : (1 : ℕ∞) ≤ (ZeroCount1623.mult χ ρ : ℕ∞) := by rw [hcast]; exact hge
  exact_mod_cast this

/-- The exponential tail integral from zero vanishes in Lean, because its integrand
is not integrable near zero: the density carries the term `1/(4t)`. -/
private theorem expTailIntegral_zero_k7q2 (q : ℕ) [NeZero q] :
    TailIntegral123.expTailIntegral q 0 = 0 := by
  unfold TailIntegral123.expTailIntegral
  apply integral_undef
  intro hint
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hI : IntervalIntegrable
      (fun t : ℝ => exp (-0.1598 * t) * TailIntegral123.countDensity q t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact IntegrableOn.mono_set hint Set.Ioc_subset_Ioi_self
  have hlog : IntervalIntegrable
      (fun t : ℝ => exp (-0.1598 * t) * (1 / (2 * π) * log (q * t / (2 * π))))
        volume 0 1 := by
    have h0 : IntervalIntegrable (fun t : ℝ => log t) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun t : ℝ => log (q * t / (2 * π))) volume 0 1 := by
      have hc : IntervalIntegrable (fun t : ℝ => log (q / (2 * π)) + log t) volume 0 1 :=
        intervalIntegrable_const.add h0
      refine (intervalIntegrable_congr (fun t ht => ?_)).mp hc
      have ht0 : 0 < t := by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact ht.1
      have hq2 : (0 : ℝ) < q / (2 * π) := by positivity
      show log (q / (2 * π)) + log t = log (q * t / (2 * π))
      rw [show (q : ℝ) * t / (2 * π) = (q / (2 * π)) * t by ring,
        Real.log_mul hq2.ne' ht0.ne']
    have h2 := h1.const_mul (1 / (2 * π))
    exact h2.continuousOn_mul (by fun_prop)
  have hsub := hI.sub hlog
  have hrecip : IntervalIntegrable (fun t : ℝ => exp (-0.1598 * t) * (1 / (4 * t)))
      volume 0 1 := by
    refine (intervalIntegrable_congr (fun t _ => ?_)).mp hsub
    simp only [TailIntegral123.countDensity]
    ring
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    have hscaled : IntervalIntegrable
        (fun t : ℝ => (4 * exp (0.1598)) * (exp (-0.1598 * t) * (1 / (4 * t)))) volume 0 1 :=
      hrecip.const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hscaled ⊢
    refine hscaled.mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    have he : exp (0.1598) * exp (-0.1598 * t) ≥ 1 := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have : (4 * exp (0.1598)) * (exp (-0.1598 * t) * (1 / (4 * t)))
        = (exp (0.1598) * exp (-0.1598 * t)) * t⁻¹ := by
      field_simp
    rw [this]
    have hti : 0 < t⁻¹ := inv_pos.mpr ht0
    nlinarith
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h | h
  · norm_num at h
  · exact h (Set.left_mem_uIcc)

/-- Conditional refutation of `exp_branch_nonpos_cutoff_F6517` from its own hypothesis
`BookZeroCount`. -/
theorem not_exp_branch_nonpos_cutoff_F6517 (hB : MainHyps123.BookZeroCount) :
    ¬ (type_of% @exp_branch_nonpos_cutoff_F6517) := by
  intro hleaf
  obtain ⟨γ, hγ, hzero⟩ := Task733.exists_critical_line_zero_above 100
  let χ : DirichletCharacter ℂ 1 := 1
  let z : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
  have hprim : χ.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ (0 : ℝ) < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) :=
    exp_branch_summable_F6517 hB 1 χ hprim 0
  have hle_raw := hleaf hB 1 χ hprim 0 le_rfl hsum
  have hle : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ (0 : ℝ) < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) ≤
      TailIntegral123.expTailIntegral (1 : ℝ) 0 := by
    simpa only [Nat.cast_one] using hle_raw
  have hzero_int : TailIntegral123.expTailIntegral (1 : ℝ) 0 = 0 := by
    simpa using expTailIntegral_zero_k7q2 1
  rw [hzero_int] at hle
  have hL : DirichletCharacter.LFunction χ z = 0 := by
    dsimp [χ, z]
    exact DirichletCharacter.LFunction_modOne_eq.symm ▸ hzero
  have hre : z.re = 1 / 2 := by simp [z]
  have him : z.im = γ := by simp [z]
  have h0 : 0 < z.re := by rw [hre]; norm_num
  have h1 : z.re < 1 := by rw [hre]; norm_num
  have himpos : 0 < z.im := by rw [him]; linarith
  let z' : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ (0 : ℝ) < ρ.im} :=
    ⟨z, hL, h0, h1, himpos, himpos⟩
  have hterm := hsum.le_tsum z' (fun _ _ => by positivity)
  have hm : 1 ≤ ZeroCount1623.mult χ z := one_le_mult_k7q2 χ hL h1
  have hmR : (1 : ℝ) ≤ (ZeroCount1623.mult χ z : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (ZeroCount1623.mult χ z'.val : ℝ) * Real.exp (-0.1598 * z'.val.im) := by
    apply mul_pos (by linarith) (Real.exp_pos _)
  have hle0 : (ZeroCount1623.mult χ z'.val : ℝ) * Real.exp (-0.1598 * z'.val.im) ≤ 0 :=
    hterm.trans hle
  exact absurd hle0 (not_le.mpr hpos)

end LeanLab.HelfgottMajor.F6517ExpFalseK7q2

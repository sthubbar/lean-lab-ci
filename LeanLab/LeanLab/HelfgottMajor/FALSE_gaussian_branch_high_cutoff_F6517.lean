import LeanLab.HelfgottMajor.SPLIT_tail_mass_gaussian_branch_F6517
import LeanLab.HelfgottMajor.Tail733HighZero

/-!
Refutation of the LEAF `gaussian_branch_high_cutoff_F6517`, conditional on the leaf's
own hypothesis `BookZeroCount`.  At modulus one, with a Hardy critical-line zero
above 100 and the cutoff just below its ordinate and the shift its reciprocal, the
single zero outweighs the Gaussian tail integral, as bounded by P0014 display 4.41.
AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.F6517GaussianFalse

open Real Filter Topology
open LeanLab.HelfgottMajor.MainTail123
open LeanLab.HelfgottMajor.TailIntegral123

/-- A zero of `L(·, χ)` inside the open strip has multiplicity at least one. -/
private theorem one_le_mult_m8q3z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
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

/-- Conditional refutation of `gaussian_branch_high_cutoff_F6517` from its own
hypothesis `BookZeroCount`. -/
theorem not_gaussian_branch_high_cutoff_F6517 (hB : MainHyps123.BookZeroCount) :
    ¬ (type_of% @gaussian_branch_high_cutoff_F6517) := by
  intro hleaf
  obtain ⟨γ, hγ, hzero⟩ := Task733.exists_critical_line_zero_above 100
  let χ : DirichletCharacter ℂ 1 := 1
  let z : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
  let δ : ℝ := 1 / γ
  have hγ0 : 0 < γ := by linarith
  have hδ : 0 < δ := one_div_pos.mpr hγ0
  have hδcut : 4 * π ^ 2 * |δ| ≤ 100 := by
    rw [abs_of_pos hδ]
    change 4 * π ^ 2 * (1 / γ) ≤ 100
    rw [mul_one_div, div_le_iff₀ hγ0]
    have hπ : π ^ 2 ≤ 16 := by nlinarith [pi_lt_four, pi_pos]
    linarith
  let w : ℝ → ℝ := fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2)
  have hcont : Continuous w := by dsimp [w]; fun_prop
  have hstrict : 0.18787 * w γ < w γ := by
    nlinarith [show 0 < w γ from exp_pos _]
  have hweight : ∀ᶠ t in 𝓝[<] γ, 0.18787 * w t < w γ :=
    ((continuous_const.mul hcont).tendsto γ).eventually (eventually_lt_nhds hstrict)
      |>.filter_mono nhdsWithin_le_nhds
  have habove : ∀ᶠ t in 𝓝[<] γ, 100 < t :=
    (eventually_gt_nhds hγ).filter_mono nhdsWithin_le_nhds
  have hbelow : ∀ᶠ t in 𝓝[<] γ, t < γ := self_mem_nhdsWithin
  obtain ⟨T, hT, hTγ, hw⟩ := (habove.and (hbelow.and hweight)).exists
  have hcut : max (4 * π ^ 2 * |δ|) 100 ≤ T :=
    (max_le hδcut le_rfl).trans hT.le
  have hlog : log (T / (2 * π)) ≤ γ := by
    have hT0 : 0 < T := by linarith
    have hdiv : T / (2 * π) ≤ T := div_le_self hT0.le (by linarith [pi_gt_three])
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hcoef : 0.18787 * |δ| * log ((1 : ℝ) * T / (2 * π)) ≤ (0.18787 : ℝ) := by
    rw [one_mul, abs_of_pos hδ]
    calc
      _ ≤ 0.18787 * δ * γ := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by dsimp [δ]; field_simp [hγ0.ne']
  have hprim : χ.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have hsum_g : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) :=
    gaussian_branch_summable_F6517 hB 1 χ hprim δ T
  have hle_raw := hleaf hB 1 χ hprim δ T hδ.ne' hcut hsum_g
  have hle : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤
      TailIntegral123.gaussianTailIntegral (1 : ℝ) δ T := by
    simpa only [Nat.cast_one] using hle_raw
  have hL : DirichletCharacter.LFunction χ z = 0 := by
    dsimp [χ, z]
    exact DirichletCharacter.LFunction_modOne_eq.symm ▸ hzero
  have hre : z.re = 1 / 2 := by simp [z]
  have him : z.im = γ := by simp [z]
  have h0 : 0 < z.re := by rw [hre]; norm_num
  have h1 : z.re < 1 := by rw [hre]; norm_num
  have himpos : 0 < z.im := by rw [him]; linarith
  have hne : δ ≠ 0 := hδ.ne'
  let z' : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} :=
    ⟨z, hL, h0, h1, himpos, by rw [him]; exact hTγ⟩
  have hterm := hsum_g.le_tsum z' (fun _ _ => by simp only [hne, ite_false]; positivity)
  have hm : 1 ≤ ZeroCount1623.mult χ z := one_le_mult_m8q3z χ hL h1
  have hmR : (1 : ℝ) ≤ (ZeroCount1623.mult χ z : ℝ) := by exact_mod_cast hm
  have hFz : w γ ≤ (ZeroCount1623.mult χ z'.val : ℝ) *
      (if δ = 0 then 0 else Real.exp (-0.1065 * (z'.val.im / (π * |δ|)) ^ 2)) := by
    simp only [z', hne, ite_false]
    change w γ ≤ (ZeroCount1623.mult χ z : ℝ) *
      Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)
    rw [show z.im = γ by simp [z]]
    change Real.exp (-0.1065 * (γ / (π * |δ|)) ^ 2) ≤
      (ZeroCount1623.mult χ z : ℝ) * Real.exp (-0.1065 * (γ / (π * |δ|)) ^ 2)
    exact (one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hmR (Real.exp_pos _).le)
  have hbound_raw := TailIntegral123.gaussian_integral_bound (1 : ℕ) δ T hδ.ne' hcut
  have hbound : TailIntegral123.gaussianTailIntegral (1 : ℝ) δ T ≤
      0.18787 * |δ| * Real.log (T / (2 * π)) *
        Real.exp (-0.1065 * (T / (π * |δ|)) ^ 2) := by
    simpa only [Nat.cast_one, one_mul] using hbound_raw
  have hbound' : TailIntegral123.gaussianTailIntegral (1 : ℝ) δ T ≤ 0.18787 * w T := by
    refine hbound.trans ?_
    have hcoef2 : 0.18787 * |δ| * Real.log (T / (2 * π)) ≤ 0.18787 := by
      simpa only [one_mul] using hcoef
    have hEpos : 0 ≤ Real.exp (-0.1065 * (T / (π * |δ|)) ^ 2) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hcoef2 hEpos
    calc 0.18787 * |δ| * Real.log (T / (2 * π)) *
          Real.exp (-0.1065 * (T / (π * |δ|)) ^ 2)
        = (0.18787 * |δ| * Real.log (T / (2 * π))) *
          Real.exp (-0.1065 * (T / (π * |δ|)) ^ 2) := by ring
      _ ≤ 0.18787 * Real.exp (-0.1065 * (T / (π * |δ|)) ^ 2) := hmul
      _ = 0.18787 * w T := by dsimp [w]
  have hUpper : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤
      0.18787 * w γ := by
    calc _ ≤ TailIntegral123.gaussianTailIntegral (1 : ℝ) δ T := hle
      _ ≤ 0.18787 * w T := hbound'
      _ ≤ 0.18787 * w γ := by linarith [hw]
  have hLower : w γ ≤ (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) :=
    hFz.trans hterm
  have hwpos : 0 < w γ := Real.exp_pos _
  nlinarith [hLower.trans hUpper, hwpos]

end LeanLab.HelfgottMajor.F6517GaussianFalse

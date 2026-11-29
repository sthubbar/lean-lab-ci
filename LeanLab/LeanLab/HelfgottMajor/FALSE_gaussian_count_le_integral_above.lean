import LeanLab.HelfgottMajor.SPLIT_gaussian_count_le_integral
import LeanLab.HelfgottMajor.Tail733HighZero

/-!
A refutation of the untruncated Gaussian counting comparison in SPLIT_tail_mass_integral.
The integral is bounded using P0014 Lemma 4.5 on page 42.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp269c

open Real Filter Set
open scoped Topology

/-- A single strip zero at absolute height above 100 obstructs the untruncated Gaussian count
comparison of the split of display 4.35. Take a small nonzero shift, then a cutoff sufficiently
close to the ordinate from below. The contribution of the one zero exceeds the entire integral. -/
theorem not_gaussian_count_le_integral_of_high_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : DirichletCharacter.LFunction χ z = 0)
    (hre0 : 0 < z.re) (hre1 : z.re < 1) (hγ : 100 < |z.im|) :
    ¬ (∀ δ T : ℝ, max (4 * π ^ 2 * |δ|) 100 ≤ T →
        Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
              if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) ∧
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
              if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) ≤
          gaussianTailIntegral q δ T) := by
  intro hcount
  let γ : ℝ := |z.im|
  let L : ℝ := |log ((q : ℝ) * γ / (2 * π))| + 1
  let δ : ℝ := min 1 (1 / L)
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ : 0 < δ := lt_min one_pos (one_div_pos.mpr hL)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hscale : δ * L ≤ 1 := (le_div_iff₀ hL).mp (min_le_right _ _)
  have hδcut : 4 * π ^ 2 * |δ| ≤ 100 := by
    rw [abs_of_pos hδ]
    have hπ : π ^ 2 ≤ 16 := by nlinarith [pi_lt_four, pi_pos]
    calc
      _ ≤ 4 * π ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ _ := by linarith
  let w : ℝ → ℝ := fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hevent : ∀ᶠ t in 𝓝[<] γ, (0.18787 : ℝ) * w t < w γ := by
    have hlt : (0.18787 : ℝ) * w γ < w γ := by
      have hp : 0 < w γ := exp_pos _
      nlinarith
    have he : ∀ᶠ t in 𝓝 γ, (0.18787 : ℝ) * w t < w γ :=
      ((continuous_const.mul hw).tendsto γ).eventually (eventually_lt_nhds hlt)
    exact he.filter_mono nhdsWithin_le_nhds
  have hbelow : ∀ᶠ t in 𝓝[<] γ, t < γ := self_mem_nhdsWithin
  have habove : ∀ᶠ t in 𝓝[<] γ, 100 < t :=
    (eventually_gt_nhds hγ).filter_mono nhdsWithin_le_nhds
  obtain ⟨T, hTlow, hTγ, hweight⟩ := (habove.and (hbelow.and hevent)).exists
  have hT : max (4 * π ^ 2 * |δ|) 100 ≤ T :=
    (max_le hδcut le_rfl).trans hTlow.le
  obtain ⟨hs, hsum⟩ := hcount δ T hT
  let ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} := ⟨z, hz, hre0, hre1, hTγ⟩
  have hlower := hs.le_tsum ρ (fun _ _ => by simp [hδ.ne', Real.exp_nonneg])
  have hwle : w γ ≤ gaussianTailIntegral q δ T := by
    exact (by simpa [ρ, γ, w, hδ.ne'] using hlower.trans hsum)
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog : log ((q : ℝ) * T / (2 * π)) ≤ L := by
    calc
      _ ≤ log ((q : ℝ) * γ / (2 * π)) := by
        apply Real.log_le_log (by positivity : 0 < (q : ℝ) * T / (2 * π))
        gcongr
      _ ≤ L := by
        dsimp [L]
        linarith [le_abs_self (log ((q : ℝ) * γ / (2 * π)))]
  have hcoef : 0.18787 * |δ| * log ((q : ℝ) * T / (2 * π)) ≤ (0.18787 : ℝ) := by
    rw [abs_of_pos hδ, mul_assoc]
    calc
      _ ≤ 0.18787 * (δ * L) := by gcongr
      _ ≤ _ := by linarith
  have hupper := gaussian_integral_bound q δ T hδ.ne' hT
  have hwT : 0 ≤ w T := (exp_pos _).le
  exact (not_lt_of_ge (hwle.trans (hupper.trans
    (mul_le_mul_of_nonneg_right hcoef hwT)))) hweight

/-- The Gaussian counting assertion of SPLIT_tail_mass_integral fails at conductor one.
Hardy's high zero supplies the witness to the one-zero obstruction. -/
theorem gaussian_count_le_integral_false :
    ¬ (type_of% @gaussian_count_le_integral) := by
  intro hcount
  obtain ⟨γ, hγ, hzeta⟩ := Task733.exists_critical_line_zero_above 100
  let z : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
  let χ : DirichletCharacter ℂ 1 := 1
  have hz : DirichletCharacter.LFunction χ z = 0 :=
    DirichletCharacter.LFunction_modOne_eq.symm ▸ hzeta
  have hre : z.re = 1 / 2 := by simp [z]
  have him : z.im = γ := by simp [z]
  have ht : 100 < |z.im| := by
    rw [him, abs_of_pos (by linarith : 0 < γ)]
    exact hγ
  exact not_gaussian_count_le_integral_of_high_zero χ z hz
    (by rw [hre]; norm_num) (by rw [hre]; norm_num) ht (hcount 1 χ)

/-- The quantitative leaf of the Gaussian counting split of display 4.35 is also false.
Its nonzero-shift summability input holds by the existing Gaussian convergence proof. -/
theorem gaussian_count_tsum_le_false :
    ¬ (type_of% @gaussian_count_tsum_le) := by
  intro h
  apply gaussian_count_le_integral_false
  intro q _ χ δ T hT
  by_cases hδ : δ = 0
  · exact gaussian_count_zero_shift q χ δ T hδ
  · have hs := gaussian_count_summable q χ δ T hδ hT
    simpa only [hδ, ite_false] using And.intro hs (h q χ δ T hδ hT hs)

end LeanLab.HelfgottMajor.Decomp269c

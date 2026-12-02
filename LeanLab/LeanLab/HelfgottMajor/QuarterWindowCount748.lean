import LeanLab.HelfgottMajor.QuarterWindowDisk748
import LeanLab.HelfgottMajor.S2G4BoxFalseOf

/-!
A disk certificate for the multiplicity sums in the four negative quarter windows.
The interval tests use the ordinary L function. They require no parity hypothesis.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Complex Metric Set ZeroCount1623

/-- A disk in a counted window with smaller center norm than boundary norms
forces the multiplicity sum to exceed every budget strictly below one. -/
theorem window_count_exceeds_budget_of_disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c : ℂ} {r a b T B : ℝ} (hr : 0 < r) (hreal : r ≤ c.re ∧ c.re + r < 1)
    (hwindow : a ≤ c.im - r ∧ c.im + r ≤ b) (hcut : |c.im| + r ≤ T)
    (hbudget : B < 1) (hcircle : ∀ z ∈ sphere c r, ‖χ.LFunction c‖ < ‖χ.LFunction z‖) :
    B < ∑' ρ : ZeroIdx χ T, Set.indicator {ρ | a ≤ ρ.val.im ∧ ρ.val.im < b}
      (fun ρ => (mult χ ρ.val : ℝ)) ρ := by
  have hsep (z : ℂ) (hz : z ∈ ball c r) :
      |z.re - c.re| < r ∧ |z.im - c.im| < r := by
    rw [mem_ball, dist_eq_norm] at hz
    exact ⟨(abs_re_le_norm (z - c)).trans_lt hz, (abs_im_le_norm (z - c)).trans_lt hz⟩
  have hdiff : DiffContOnCl ℂ χ.LFunction (ball c r) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hne : z ≠ 1 := by
      intro heq
      subst z
      have hz' := closure_ball_subset_closedBall hz
      rw [mem_closedBall, dist_eq_norm] at hz'
      have h := (le_abs_self ((1 : ℂ) - c).re).trans ((abs_re_le_norm (1 - c)).trans hz')
      simp only [sub_re, one_re] at h
      linarith [hreal.2]
    exact (χ.differentiableAt_LFunction z (Or.inl hne)).differentiableWithinAt
  obtain ⟨z, hz, hzero⟩ := exists_zero_in_ball_of_norm_lt_on_sphere hr hdiff hcircle
  obtain ⟨hx, hy⟩ := hsep z hz
  obtain ⟨hxlo, hxhi⟩ := abs_lt.mp hx
  obtain ⟨hylo, hyhi⟩ := abs_lt.mp hy
  have hzre : 0 < z.re ∧ z.re < 1 := ⟨by linarith [hreal.1], by linarith [hreal.2]⟩
  have hzim : |z.im| ≤ T := by
    have h := abs_add_le (z.im - c.im) c.im
    rw [sub_add_cancel] at h
    linarith
  let ρ : ZeroIdx χ T := ⟨z, hzero, hzre.1, hzre.2, hzim⟩
  let W : Set (ZeroIdx χ T) := {u | a ≤ u.val.im ∧ u.val.im < b}
  let f := W.indicator (fun u => (mult χ u.val : ℝ))
  have hρ : ρ ∈ W := ⟨by change a ≤ z.im; linarith [hwindow.1],
    by change z.im < b; linarith [hwindow.2]⟩
  have hz1 : z ≠ 1 := by
    intro h
    simpa [h] using hzre.2
  have hterm : (1 : ℝ) ≤ f ρ := by
    dsimp only [f]
    rw [Set.indicator_of_mem hρ]
    exact_mod_cast DecompJ1153.one_le_analyticOrderNatAt_LFunction q χ z hz1 hzero
  exact hbudget.trans_le (hterm.trans ((summable_zeroIdx χ T f).le_tsum ρ
    (fun u _ => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) u)))

end LeanLab.HelfgottMajor

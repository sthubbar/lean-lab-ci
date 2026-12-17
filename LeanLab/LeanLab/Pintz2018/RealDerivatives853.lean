import LeanLab.Pintz2018.Certificates117Core

/-!
# Iterated derivatives of the real Pintz transform

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018

open Filter MeasureTheory Set
open scoped Interval

private noncomputable def signedIntegrand (n : ℕ) (x u : ℝ) : ℝ :=
  (-u)^n * Real.exp (-x*u) * gP u

/-- The signed Laplace moment is the transform of the kernel times a power of minus u. -/
noncomputable def signedLaplaceMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2, signedIntegrand n x u

/-- Differentiating a signed Laplace moment raises its order by one. -/
theorem signedLaplaceMoment_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (signedLaplaceMoment n) (signedLaplaceMoment (n+1) x) x := by
  have hd (y u : ℝ) : HasDerivAt (fun w => signedIntegrand n w u)
      (signedIntegrand (n+1) y u) y := by
    have h := (((((hasDerivAt_id y).neg).mul_const u).exp).const_mul ((-u)^n)).mul_const (gP u)
    convert h using 1
    · rfl
    · simp only [signedIntegrand, pow_succ, Pi.neg_apply, id_eq, neg_one_mul]
      ring
  have hc (k : ℕ) (y : ℝ) : Continuous (signedIntegrand k y) := by
    unfold signedIntegrand gP
    fun_prop
  let K : Set (ℝ × ℝ) := Icc (x-1) (x+1) ×ˢ Icc 0 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous (fun p : ℝ × ℝ => signedIntegrand (n+1) p.1 p.2) := by
    unfold signedIntegrand gP
    fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := signedIntegrand n) (F' := signedIntegrand (n+1))
    (x₀ := x) (s := Metric.ball x 1) (bound := fun _ => C)
    (a := (0 : ℝ)) (b := 2) (μ := volume)
    (Metric.ball_mem_nhds x (by norm_num))
    (Eventually.of_forall fun y => (hc n y).aestronglyMeasurable)
    ((hc n x).intervalIntegrable _ _) (hc (n+1) x).aestronglyMeasurable
    ?_ intervalIntegrable_const
    (Eventually.of_forall fun u _ y _ => hd y u)).2
  apply Eventually.of_forall
  intro u hu y hy
  have hu' : u ∈ Ioc (0 : ℝ) 2 := by
    simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using hu
  have hy' : |y-x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy'
  exact hC (y,u) ⟨⟨by linarith, by linarith⟩, ⟨hu'.1.le, hu'.2⟩⟩

/-- Every real derivative in display 6.3 is its corresponding signed Laplace moment. -/
theorem GR_iteratedDeriv_eq (n : ℕ) (x : ℝ) : iteratedDeriv n GR x = signedLaplaceMoment n x := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero, GR, signedLaplaceMoment, signedIntegrand]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (signedLaplaceMoment_hasDerivAt n x).deriv

/-- The alternating strict signs of the real-transform derivatives in display 6.3. -/
theorem GR_iteratedDeriv_alternating (n : ℕ) (x : ℝ) : 0 < (-1 : ℝ)^n * iteratedDeriv n GR x := by
  rw [GR_iteratedDeriv_eq, signedLaplaceMoment, ← intervalIntegral.integral_const_mul]
  have hpoint : (fun u : ℝ => (-1 : ℝ)^n * signedIntegrand n x u) =
      fun u => u^n * Real.exp (-x*u) * gP u := by
    funext u
    unfold signedIntegrand
    rw [show (-1 : ℝ)^n * ((-u)^n * Real.exp (-x*u) * gP u) =
      ((-1 : ℝ)^n * (-u)^n) * Real.exp (-x*u) * gP u by ring,
      ← mul_pow, neg_one_mul, neg_neg]
  rw [hpoint]
  have hcont : Continuous (fun u => u^n * Real.exp (-x*u) * gP u) := by
    unfold gP
    fun_prop
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
    ?_ (by norm_num)
  intro u hu
  have hu₀ : 0 < u := hu.1
  have hu₂ : 0 < 2-u := sub_pos.mpr hu.2
  unfold gP
  positivity

/-- The derivative of the normalized transform is the quotient formula in display 6.5. -/
theorem normalized_transform_hasDerivAt (x t : ℝ) :
    let z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
    HasDerivAt (fun y : ℝ => (Gc ((y : ℂ)+(t : ℂ)*Complex.I)).re / GR y)
      (((deriv Gc z).re * GR x - (Gc z).re * deriv GR x) / (GR x)^2) x := by
  let z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  have h := Gc_hasDerivAt_integral z
  have hn : HasDerivAt (fun y : ℝ => (Gc ((y : ℂ)+(t : ℂ)*Complex.I)).re)
      (deriv Gc z).re x := by
    simpa only [Function.comp_apply, id_eq, mul_one, h.deriv] using
      (h.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const ((t : ℂ)*Complex.I))).real_of_complex
  have hg := GR_hasDerivAt_integral x
  have hg' : HasDerivAt GR (deriv GR x) x := hg.deriv.symm ▸ hg
  exact hn.div hg' (GR_pos x).ne'

/-- The normalized transform increases strictly on the real interval of Lemma 1. -/
theorem normalized_transform_strictMono_large (t : ℝ) (ht : 14 ≤ |t|) :
    StrictMonoOn (fun y : ℝ => (Gc ((y : ℂ)+(t : ℂ)*Complex.I)).re / GR y) (Icc 0 13) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun y _ => (normalized_transform_hasDerivAt y t).continuousAt.continuousWithinAt)
  intro y hy
  have hu := interior_subset hy
  have hphi := lemma1_phi_bound y t hu.1 hu.2 ht
  rw [(normalized_transform_hasDerivAt y t).deriv]
  exact div_pos (hphi.2.trans hphi.1) (pow_pos (GR_pos y) 2)

end LeanLab.Pintz2018

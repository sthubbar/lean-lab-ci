import LeanLab.BhowmikGrimmelt2026.Decomp508a
import LeanLab.BhowmikGrimmelt2026.PrimitivePsiEstimates592
import LeanLab.BhowmikGrimmelt2026.SPLIT_davenport_integer_formula592
import LeanLab.DERZ1997.Decomp1529b2
import LeanLab.PNTPort.ExplicitPsi1.ZeroSum
import LeanLab.PNTPort.ZetaZeros.LeftHalf

/-!
# The truncated explicit formula for `psi` at a good height, made importable

The block below is the private development of
`BhowmikGrimmelt2026/SPLIT_primitive_psi_zero_expansion508.lean` lines 26 to 572, transplanted here
unchanged except for its namespace, because that file keeps the truncated formula `private` and no
other module can cite it. Nothing is reproved: the four private theorems are

* `logDeriv_all_gen`, the horizontal log derivative bound on the strip `-1/2 <= Re <= 2`;
* `horizontal_gen`, the two horizontal segments at `+-T`;
* `contour_gen`, the contour shift for the Perron integral;
* `explicit_gen508`, the truncated explicit formula itself.

The public theorem `psi_explicit_formula_truncated` at the bottom is `explicit_gen508` with a new
name and the same statement. The ingredients the block uses are public:
`DERZ1997.Zeta. perron_error_arbitrary266`, `zetaZeros`, `zetaMult`, and Mathlib.

AI wrote the original block in BhowmikGrimmelt2026; this transplant wrote no new mathematics.
Binary Goldbach is OPEN.
-/

namespace LeanLab.Cai2002

open LeanLab.BhowmikGrimmelt2026

/-- PROVED from character_zero_finset504 with T equal to X.
This produces no zero avoidance estimate. Step 1, the height and the zero list: for a primitive `χ` of modulus `q` and any
`X ≥ 2` there is a height `T` between `X` and `2X` and a finset `Z` of complex numbers whose
members are exactly the zeros of the `L`-function of `χ` in the open strip with imaginary part
of absolute value at most `T`. This is the finiteness and the selection step; it produces no
estimate at all, and leaves (2) and (3) only use the characterisation it gives. -/
theorem zero_set_window508 {X q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hX : 2 ≤ X) (hprim : χ.IsPrimitive) :
    ∃ T ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)), ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) := by
  refine ⟨(X : ℝ), ⟨le_rfl, ?_⟩, ?_⟩
  · nlinarith only [show (0 : ℝ) ≤ (X : ℝ) from Nat.cast_nonneg X]
  · exact character_zero_finset504 χ (X : ℝ)

/-! ### Auxiliary development for the principal leaf

The truncated sharp explicit formula for `ζ` at any good height `T ≥ 5`, together with the
zero count, the reciprocal zero sum and the strip bound it needs. These are private helpers;
only `principal_psi_zero_bound508` below uses them. -/

section PrimitivePsiZeroAux508

open Complex Set Filter Topology MeasureTheory

open LeanLab.DERZ1997.Decomp1529b LeanLab.DERZ1997.Decomp1529a LeanLab.DERZ1997.Decomp1529b2

/-- The horizontal log-derivative bound of `Decomp1529b.perron_logDeriv_all197`, with the
separation hypothesis replaced by explicit bounds on the strip `-1/2 <= σ <= 2`
(the shape produced by `PNTPort.ExplicitPsi1.good_height_pm`). -/
private theorem logDeriv_all_gen :
    ∃ C : ℝ, 0 < C ∧ ∀ {T C₀ : ℝ}, 5 ≤ T → 0 ≤ C₀ →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ C₀ * Real.log T ^ 2) →
      ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
            C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
  obtain ⟨A, hA, hleft⟩ := LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_left_region
  refine ⟨1 + ‖deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)‖ + 3 * A + 2, by positivity,
    ?_⟩
  intro T C₀ hT hC₀ hstrip σ hσ y hy
  set M : ℝ := ‖deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)‖ with hMdef
  set C : ℝ := 1 + M + 3 * A + 2 with hCdef
  have hM : 0 ≤ M := norm_nonneg _
  have hC : 0 < C := by rw [hCdef]; positivity
  have hT0 : 0 < T := by linarith
  have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_pos hT0]
  have hy1 : 1 ≤ |y| := by rw [hyT]; linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith [Real.exp_one_lt_d9]
  have hL2 : 1 ≤ Real.log T ^ 2 := by nlinarith
  have hLle : Real.log T ≤ Real.log T ^ 2 := by nlinarith
  have hσ1 : 1 ≤ 1 + |σ| := by linarith [abs_nonneg σ]
  have hC1 : 1 + C₀ ≤ 1 + C₀ := le_rfl
  have hCpos : 0 ≤ 1 + C₀ := by linarith
  have hCC1 : C₀ ≤ C * (1 + C₀) := by
    nlinarith [hC₀, mul_nonneg hC.le hCpos, abs_nonneg σ]
  by_cases hneg : σ < -1 / 2
  · obtain ⟨hne, hb⟩ := hleft σ y hneg.le hy1
    refine ⟨hne, ?_⟩
    have hlog : Real.log (|y| + 3) ≤ 2 * Real.log T := by
      have h3 : (|y| : ℝ) + 3 ≤ T ^ 2 := by rw [hyT]; nlinarith
      calc Real.log (|y| + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h3
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlogA := mul_le_mul_of_nonneg_left hlog hA.le
    have hnegσ : -σ = |σ| := (abs_of_neg (by linarith)).symm
    have hCC : 3 * A + 1 ≤ C := by rw [hCdef]; nlinarith
    have hinner : A * Real.log (|y| + 3) - σ + A ≤
        (3 * A + 1) * Real.log T ^ 2 * (1 + |σ|) := by
      rw [sub_eq_add_neg, hnegσ]
      nlinarith [mul_nonneg hA.le (by positivity : (0:ℝ) ≤ Real.log T ^ 2 * |σ|),
        mul_nonneg hA.le (by positivity : (0:ℝ) ≤ Real.log T ^ 2), mul_nonneg hA.le (by linarith : (0:ℝ) ≤ Real.log T)]
    refine hb.trans (hinner.trans ?_)
    have hstep : (3 * A + 1) * Real.log T ^ 2 * (1 + |σ|) ≤
        C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [hCpos, hCC]
    exact hstep
  · have hσlo : -1 / 2 ≤ σ := le_of_not_gt hneg
    by_cases hσhi : σ ≤ 2
    · obtain ⟨hne, hb⟩ := hstrip σ ⟨hσlo, hσhi⟩ y hy
      refine ⟨hne, ?_⟩
      calc ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖
          ≤ C₀ * Real.log T ^ 2 := hb
        _ ≤ C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
            have h1 : C₀ * Real.log T ^ 2 ≤ C * (1 + C₀) * Real.log T ^ 2 := by
              apply mul_le_mul_of_nonneg_right hCC1 (by positivity)
            nlinarith [h1, mul_nonneg (mul_nonneg hC.le hCpos)
              (by positivity : (0:ℝ) ≤ Real.log T ^ 2), mul_nonneg (abs_nonneg σ)
              (by positivity : (0:ℝ) ≤ C * (1 + C₀) * Real.log T ^ 2), sq_nonneg (Real.log T)]
    · have hσ2 : 2 < σ := lt_of_not_ge hσhi
      by_cases hσ3 : 3 / 2 ≤ σ
      · have hne : riemannZeta ((σ : ℂ) + y * I) ≠ 0 := by
          apply riemannZeta_ne_zero_of_one_lt_re
          simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, I_im, mul_one]
          linarith
        refine ⟨hne, ?_⟩
        have hb : ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ M := by
          have hre : ((σ : ℂ) + y * I).re = σ := by simp
          exact LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_right_le (u := (σ : ℂ) + y * I)
            (by rw [hre]; linarith)
        refine hb.trans ?_
        have hMC : M ≤ C := by rw [hCdef]; nlinarith
        calc M ≤ C := hMC
          _ ≤ C * Real.log T ^ 2 := le_mul_of_one_le_right hC.le hL2
          _ ≤ C * (1 + C₀) * Real.log T ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              nlinarith [hCpos, hC.le]
          _ ≤ C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) :=
              le_mul_of_one_le_right (by positivity) hσ1
      · exact absurd hσ2 (by linarith)

open LeanLab.Routes.Decomp1551a in
/-- The horizontal-edge integral bound of `Decomp1529b.perron_horizontal_bound197`, with the
separation hypothesis replaced by explicit `riemannZeta'/riemannZeta` bounds. -/
private theorem horizontal_gen {x T B : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T) (hB : 0 ≤ B)
    (hln : ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
          B * Real.log T ^ 2 * (1 + |σ|)) :
    ∀ a : ℝ, a ≤ 0 → ∀ y ∈ ({T, -T} : Set ℝ),
      IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a
          (1 + 1 / Real.log x) ∧
      ‖∫ u in a..(1 + 1 / Real.log x), fK x ((u : ℂ) + y * I)‖ ≤
        39 * B * (x * Real.log T ^ 2 / T) := by
  have hnegative {a : ℝ} (ha : a ≤ 0) :
      ∫ u in a..0, Real.exp (u / 2) * (1 - u) ≤ 6 := by
    have hd (u : ℝ) : HasDerivAt (fun v : ℝ => (6 - 2 * v) * Real.exp (v / 2))
        (Real.exp (u / 2) * (1 - u)) u := by
      have h1 : HasDerivAt (fun v : ℝ => 6 - 2 * v) (-2) u := by
        convert (hasDerivAt_const u (6 : ℝ)).sub ((hasDerivAt_id u).const_mul 2) using 1
        · funext v
          simp [id]
        · norm_num
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (u / 2) / 2) u := by
        convert ((hasDerivAt_id u).div_const 2).exp using 1
        · funext v
          simp [id, div_eq_mul_inv]
        · simp [id, div_eq_mul_inv]
      convert h1.mul h2 using 1 <;> ring
    have hi : IntervalIntegrable (fun u : ℝ => Real.exp (u / 2) * (1 - u)) volume a 0 :=
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2) * (1 - u))).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
    rw [heq]
    have hp : 0 ≤ (6 - 2 * a) * Real.exp (a / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    norm_num only [mul_zero, sub_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  intro a ha y hy
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hLx : 1 / 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have := Real.log_two_gt_d9
    linarith
  have hLx0 : 0 < Real.log x := by linarith
  let c : ℝ := 1 + 1 / Real.log x
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc3 : c ≤ 3 := by
    have hh : 1 / Real.log x ≤ 2 := (div_le_iff₀ hLx0).mpr (by linarith)
    dsimp [c]
    linarith
  have hxc : x ^ c ≤ 3 * x := by
    have heq : x ^ c = x * Real.exp 1 := by
      dsimp [c]
      rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
      congr 1
      rw [mul_one_div_cancel hLx0.ne']
    rw [heq]
    nlinarith [Real.exp_one_lt_three]
  let D : ℝ := B * Real.log T ^ 2 / T
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_pos hT0]
  have hy0 : y ≠ 0 := by intro hh; rw [hh, abs_zero] at hyT; linarith
  have hbound : ∀ u : ℝ, u ≤ 3 →
      riemannZeta ((u : ℂ) + y * I) ≠ 0 ∧
      ‖deriv riemannZeta ((u : ℂ) + y * I) / riemannZeta ((u : ℂ) + y * I)‖ ≤
        B * Real.log T ^ 2 * (1 + |u|) := by
    intro u hu
    exact hln u hu y hy
  have hpoint {u : ℝ} (hu : u ≤ 3) :
      ‖fK x ((u : ℂ) + y * I)‖ ≤ D * x ^ u * (1 + |u|) := by
    let z : ℂ := (u : ℂ) + y * I
    have hden : T ≤ ‖z‖ := by
      have hh := Complex.abs_im_le_norm z
      simpa [z, hyT] using hh
    have hn := (hbound u hu).2
    change ‖-logDeriv riemannZeta z * (x : ℂ) ^ z / z‖ ≤ _
    rw [norm_div, norm_mul, norm_neg, logDeriv_apply,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : z.re = u := by simp [z]
    rw [hre]
    calc
      _ ≤ (B * Real.log T ^ 2 * (1 + |u|)) * x ^ u / ‖z‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (norm_nonneg _)
      _ ≤ (B * Real.log T ^ 2 * (1 + |u|)) * x ^ u / T :=
        div_le_div_of_nonneg_left (by positivity) hT0 hden
      _ = _ := by dsimp [D]; ring
  have hcont : ContinuousOn (fun u : ℝ => fK x ((u : ℂ) + y * I)) (Set.Icc a c) := by
    intro u hu
    have hzne := (hbound u (by linarith [hu.2])).1
    have hz0 : (u : ℂ) + y * I ≠ 0 := by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hy0 hi
    have hz1 : (u : ℂ) + y * I ≠ 1 := by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hy0 hi
    have hcA : ContinuousAt (fK x) ((u : ℂ) + y * I) :=
      (perron_integrand_analytic197 hx0 hz0 hz1 hzne).continuousAt
    have hcB : ContinuousAt (fun v : ℝ => (v : ℂ) + y * I) u := by fun_prop
    have hcC : ContinuousAt (fun v : ℝ => fK x ((v : ℂ) + y * I)) u :=
      ContinuousAt.comp (g := fK x) (f := fun v : ℝ => (v : ℂ) + y * I) hcA hcB
    exact hcC.continuousWithinAt
  have hac : a ≤ c := by linarith
  have hint : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a c :=
    hcont.intervalIntegrable_of_Icc hac
  refine ⟨hint, ?_⟩
  have hi0 : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a 0 :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hc0.le)).intervalIntegrable_of_Icc ha
  have h0i : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume 0 c :=
    (hcont.mono (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hc0.le
  have hneg : ‖∫ u in a..0, fK x ((u : ℂ) + y * I)‖ ≤ 6 * D := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun u : ℝ => fK x ((u : ℂ) + y * I))
      (g := fun u : ℝ => D * (Real.exp (u / 2) * (1 - u))) ha
      (Filter.Eventually.of_forall (fun u hu => by
        have hu0 : u ≤ 0 := hu.2
        have hxp : x ^ u ≤ Real.exp (u / 2) := by
          rw [Real.rpow_def_of_pos hx0]
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonpos_right hLx hu0
          nlinarith
        calc
          _ ≤ D * x ^ u * (1 + |u|) := hpoint (by linarith)
          _ = D * (x ^ u * (1 - u)) := by rw [abs_of_nonpos hu0]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxp (by linarith)) hD))
      ((by fun_prop : Continuous (fun u : ℝ => D * (Real.exp (u / 2) * (1 - u)))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (by have := mul_le_mul_of_nonneg_left (hnegative ha) hD; nlinarith)
  have hpos : ‖∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I)‖ ≤ 36 * D * x := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := c) (C := 12 * D * x) (fun u hu => by
        rw [Set.uIoc_of_le hc0.le] at hu
        have hu0 : 0 ≤ u := hu.1.le
        have hpow : x ^ u ≤ 3 * x :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2).trans hxc
        have hab : 1 + |u| ≤ 4 := by rw [abs_of_nonneg hu0]; linarith [hu.2]
        calc
          _ ≤ D * x ^ u * (1 + |u|) := hpoint (by linarith [hu.2])
          _ ≤ D * (3 * x) * 4 := mul_le_mul (mul_le_mul_of_nonneg_left hpow hD) hab
            (by positivity) (by positivity)
          _ = _ := by ring)
    rw [sub_zero, abs_of_pos hc0] at hh
    exact hh.trans (by have := mul_le_mul_of_nonneg_left hc3 (show 0 ≤ 12 * D * x by positivity); nlinarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 h0i]
  have hh := norm_add_le (∫ u in a..0, fK x ((u : ℂ) + y * I))
    (∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I))
  have hscale := mul_le_mul_of_nonneg_left hx hD
  have hsum : ‖(∫ u in a..0, fK x ((u : ℂ) + y * I)) +
      (∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I))‖ ≤ 39 * D * x :=
    hh.trans (by nlinarith)
  convert hsum using 1 <;> dsimp [D] <;> ring

open LeanLab.Routes.Decomp1551a in
/-- The contour shift of `Decomp1529b.contour_shift` with the separation hypothesis replaced by
explicit `riemannZeta'/riemannZeta` bounds on `[-1/2, 2] x {±iT}` (the shape produced by
`PNTPort.ExplicitPsi1.good_height_pm`), uniformly in `x` and `T`. -/
private theorem contour_gen :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖perronPsi x (1 + 1 / Real.log x) T -
          ((x : ℂ) - ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ
            - Real.log (2 * Real.pi) - (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)))‖ ≤
        C * (1 + B) * (x * Real.log T ^ 2 / T) := by
  obtain ⟨Cl, hClpos, hCl⟩ := logDeriv_all_gen
  refine ⟨2 * (39 * Cl) + 2, by positivity, ?_⟩
  intro x T B hx hT hB hstrip hfin
  set B' : ℝ := Cl * (1 + B) with hB'def
  have hB'0 : 0 ≤ B' := by rw [hB'def]; positivity
  have hB' : ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
          B' * Real.log T ^ 2 * (1 + |σ|) := by
    intro σ hσ y hy
    exact hCl (C₀ := B) (by linarith) hB hstrip σ hσ y hy
  have hhor := horizontal_gen (x := x) (T := T) (B := B') hx (by linarith) hB'0 hB'
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  let c : ℝ := 1 + 1 / Real.log x
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hlog]
  have hc3 : c ≤ 3 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    have : 1/2 ≤ Real.log x := by linarith [Real.log_two_gt_d9]
    have : 1 / Real.log x ≤ 2 := (div_le_iff₀ hlog).mpr (by linarith)
    dsimp [c]; linarith
  let V (a : ℝ) : ℂ := ∫ t in -T..T, fK x ((a:ℂ)+t*I)
  let H (a b y : ℝ) : ℂ := ∫ u in a..b, fK x ((u:ℂ)+y*I)
  let r : ℂ := 1/(2*Real.pi)
  let s : ℂ := 1/(2*Real.pi*I)
  let Q : ℂ := (x:ℂ) - ∑ ρ ∈ hfin.toFinset, (zetaMult ρ:ℂ)*(x:ℂ)^ρ/ρ - Real.log (2*Real.pi)
  have hbound : ∀ u : ℝ, u ≤ 3 → ∀ y ∈ ({T,-T}:Set ℝ), riemannZeta ((u:ℂ)+y*I) ≠ 0 := by
    intro u hu y hy
    exact (hB' u hu y hy).1
  have hbd : ∀z ∈ RectangleBorder ⟨-1/2,-T⟩ ⟨c,T⟩, riemannZeta z ≠ 0 := by
    intro z hz
    have hzR := rectangleBorder_subset_rectangle _ _ hz
    have hmem := (LeanLab.PNTPort.ExplicitPsi1.mem_rect
      (by linarith : (-1/2:ℝ) ≤ c) hT0.le).mp hzR
    rcases LeanLab.PNTPort.ExplicitPsi1.border_cases hz with h | h | h | h
    · have he : z = (z.re:ℂ)+(-T:ℝ)*I := by apply Complex.ext <;> simp [h]
      rw [he]; exact hbound z.re (by linarith [hmem.1.2]) (-T) (by simp)
    · have he : z = (-1/2:ℂ)+z.im*I := by apply Complex.ext <;> simp [h]
      rw [he]; simpa using LeanLab.PNTPort.ZetaZeros.zeta_left_ne z.im
    · have he : z = (z.re:ℂ)+T*I := by apply Complex.ext <;> simp [h]
      rw [he]; exact hbound z.re (by linarith [hmem.1.2]) T (by simp)
    · exact riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hcentral : RectangleIntegral' (fK x) ⟨-1/2,-T⟩ ⟨c,T⟩ = Q := by
    have hrect := perron_rect_explicit197 hx0 hc hT0 hbd
    have hset : (LeanLab.PNTPort.ExplicitPsi1.zeros_rect_finite c T).toFinset =
        hfin.toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset]
      rw [perron_zeros_rect197 hc hT0.le]
    rw [hset] at hrect
    rw [hrect]
    dsimp [Q]
    simp only [zetaMult, mul_div_assoc]
    ring
  have hr : ‖r‖ ≤ 1 := by
    norm_num [r, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simpa [mul_inv, mul_comm] using (inv_le_one₀ (by positivity : (0:ℝ) < 2 * Real.pi)).mpr
      (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have hs : ‖s‖ ≤ 1 := by
    have he : s = r / I := by dsimp [r,s]; field_simp
    rw [he, norm_div, norm_I, div_one]
    exact hr
  have hP : perronPsi x c T = r * V c := perronPsi_eq_logDeriv197 hc
  have hK : ∀ K : ℕ, 1 ≤ K →
      ‖perronPsi x c T - (Q + (TrivU x K:ℂ))‖ ≤
        ‖V (-2*(K:ℝ)-1/2)‖ + 2*(39*B')*(x*Real.log T^2/T) := by
    intro K hK
    let a : ℝ := -2*(K:ℝ)-1/2
    have ha : a ≤ 0 := by dsimp [a]; have := Nat.cast_nonneg (α:=ℝ) K; linarith
    have hi (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) := (hhor a ha y hy).1
    have hi0 (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) := (hhor (-1/2) (by norm_num) y hy).1
    have hadj (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) : H a (-1/2) y + H (-1/2) c y = H a c y := by
      exact intervalIntegral.integral_add_adjacent_intervals ((hi y hy).trans (hi0 y hy).symm) (hi0 y hy)
    have hl := perron_rect_left197 hx0 hK hT0
    rw [perron_triv_sum197] at hl
    rw [perron_rect_decomp197] at hl hcentral
    change r*(V (-1/2)-V a)+s*(H a (-1/2) (-T)-H a (-1/2) T) = _ at hl
    change r*(V c-V (-1/2))+s*(H (-1/2) c (-T)-H (-1/2) c T) = Q at hcentral
    have heq : perronPsi x c T - (Q+(TrivU x K:ℂ)) =
        r*V a-s*(H a c (-T)-H a c T) := by
      rw [hP]
      linear_combination hcentral + hl - s*(hadj (-T) (by simp)) + s*(hadj T (by simp))
    rw [heq]
    calc
      _ ≤ ‖r*V a‖ + ‖s*(H a c (-T)-H a c T)‖ := norm_sub_le _ _
      _ ≤ ‖V a‖ + (‖H a c (-T)‖+‖H a c T‖) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr)
          ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (norm_sub_le _ _))
      _ ≤ _ := by
        have h1 := (hhor a ha (-T) (by simp)).2
        have h2 := (hhor a ha T (by simp)).2
        change ‖H a c (-T)‖ ≤ _ at h1
        change ‖H a c T‖ ≤ _ at h2
        linarith
  have hU : Tendsto (fun K:ℕ => (TrivU x K:ℂ)) atTop (nhds (TrivInf x:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (trivU_tendsto x hx1)
  have hleft := perron_left_edge_limit197 hx1 hT0
  have hlim1 : Tendsto (fun K:ℕ => ‖perronPsi x c T - (Q+(TrivU x K:ℂ))‖) atTop
      (nhds ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.add hU)).norm
  have hlim2 : Tendsto (fun K:ℕ => ‖V (-2*(K:ℝ)-1/2)‖ + 2*(39*B')*(x*Real.log T^2/T)) atTop
      (nhds (0 + 2*(39*B')*(x*Real.log T^2/T))) := by
    simpa only [norm_zero] using hleft.norm.add_const (2*(39*B')*(x*Real.log T^2/T))
  have hfinal : ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖ ≤ 0 + 2*(39*B')*(x*Real.log T^2/T) :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.eventually_atTop.2 ⟨1,hK⟩)
  have hconst : 2 * (39 * B') * (x * Real.log T ^ 2 / T) ≤
      (2 * (39 * Cl) + 2) * (1 + B) * (x * Real.log T ^ 2 / T) := by
    have h0 : 0 ≤ x * Real.log T ^ 2 / T := by positivity
    have h1 : B' = Cl * (1 + B) := hB'def
    have h2 : 2 * (39 * B') ≤ (2 * (39 * Cl) + 2) * (1 + B) := by
      rw [h1]; nlinarith [hClpos.le, hB, mul_nonneg hClpos.le hB]
    exact mul_le_mul_of_nonneg_right h2 h0
  have hfin2 : ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖ ≤
      2 * (39 * B') * (x * Real.log T ^ 2 / T) := by
    simpa using hfinal
  exact (hfin2.trans hconst) |> fun h => by
    simpa [c,Q,TrivInf,zpow_neg,sub_eq_add_neg, mul_assoc] using h

/-- The sharp truncated explicit formula for `riemannZeta` at a good height, valid at **every** height
`5 <= T` (the `T <= x` restriction of `Decomp1529b2.explicit_formula_good266` is dropped: there it
only compared `log T` with `log x`). -/
private theorem explicit_gen508 :
    ∃ A : ℝ, 0 < A ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ n : ℕ, (n : ℝ) ≠ x) →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖(Chebyshev.psi x : ℂ) - x +
          ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T) := by
  obtain ⟨C, hCpos, hcont⟩ := contour_gen
  refine ⟨432 + 2 * C + 2 * (|Real.log (2 * Real.pi)| + 1) + 1, by positivity, ?_⟩
  intro x T B hx hT hB hxn hstrip hfin
  set K : ℝ := |Real.log (2 * Real.pi)| + 1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set a : ℝ := x * Real.log x ^ 2 / T with hadef
  set b : ℝ := Real.log x with hbdef
  set cc : ℝ := x * Real.log T ^ 2 / T with hccdef
  have ha0 : 0 ≤ a := by rw [hadef]; exact div_nonneg (by positivity) hT0.le
  have hb0 : 0 ≤ b := by rw [hbdef]; linarith [Real.log_pos (by linarith : (1:ℝ) < x)]
  have hc0 : 0 ≤ cc := by rw [hccdef]; exact div_nonneg (by positivity) hT0.le
  have hsum0 : 0 ≤ a + b + cc := by linarith
  have hbhalf : (1 / 2 : ℝ) ≤ b := by
    rw [hbdef]
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hper := perron_error_arbitrary266 (x := x) (T := T) hx (by linarith) hxn
  have hcontb := hcont hx hT hB hstrip hfin
  have hw : 1 / 2 ≤ 1 - x ^ (-2 : ℤ) := by
    have hs : 2 ≤ x ^ 2 := by nlinarith
    have hi : (x ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs
    simp only [zpow_neg, zpow_ofNat] at *
    norm_num at hi
    linarith
  have hw1 : 1 - x ^ (-2 : ℤ) ≤ 1 := by
    have : 0 ≤ x ^ (-2 : ℤ) := by positivity
    linarith
  have hcorr : |Real.log (1 - x ^ (-2 : ℤ))| ≤ 1 := by
    have hlo := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - x ^ (-2 : ℤ))
    have hi : (1 - x ^ (-2 : ℤ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw
    have hhi := Real.log_nonpos (by linarith : 0 ≤ 1 - x ^ (-2 : ℤ)) hw1
    rw [abs_of_nonpos hhi]
    norm_num only [one_div, inv_inv] at hi
    linarith
  have hcorrection : ‖(Real.log (2 * Real.pi) : ℂ) +
      (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ ≤ K := by
    rw [hKdef]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ ≤ 1 / 2 := by
      have hval : ‖(1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ =
          (1 / 2) * |Real.log (1 - x ^ (-2 : ℤ))| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [hval]
      nlinarith [hcorr]
    have h1 : ‖(Real.log (2 * Real.pi) : ℂ)‖ = |Real.log (2 * Real.pi)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    linarith
  set Z : ℂ := ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ with hZdef
  have heq : (Chebyshev.psi x : ℂ) - x + Z =
      ((Chebyshev.psi x : ℂ) - perronPsi x (1 + 1 / Real.log x) T) +
        (perronPsi x (1 + 1 / Real.log x) T -
          ((x : ℂ) - Z - Real.log (2 * Real.pi) -
            (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)))) -
        ((Real.log (2 * Real.pi) : ℂ) + (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))) := by
    ring
  -- the arithmetic bookkeeping
  set A : ℝ := 432 + 2 * C + 2 * K + 1 with hAdef
  have hA432 : (432 : ℝ) ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hAC : C ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hA2K : 2 * K ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ 1 + B := by linarith
  have hAB : (1 / 2 : ℝ) ≤ (1 + B) * (a + b + cc) := by
    have h1 : (1 : ℝ) ≤ 1 + B := by linarith
    have h2 : (1 / 2 : ℝ) ≤ a + b + cc := by linarith
    calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
      _ ≤ (1 + B) * (a + b + cc) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have htotal : 432 * (a + b) + C * (1 + B) * cc + K ≤ A * (1 + B) * (a + b + cc) := by
    have h1B : (1 : ℝ) ≤ 1 + B := by linarith
    have e1 : 432 * (a + b) ≤ 432 * (1 + B) * (a + b + cc) := by
      have h : a + b ≤ a + b + cc := by linarith
      have h2 : 432 * (a + b) ≤ 432 * (a + b + cc) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      have h3 : 432 * (a + b + cc) ≤ 432 * (1 + B) * (a + b + cc) := by
        have h4 : (432 : ℝ) ≤ 432 * (1 + B) := by nlinarith
        calc 432 * (a + b + cc) ≤ (432 * (1 + B)) * (a + b + cc) :=
              mul_le_mul_of_nonneg_right h4 hsum0
          _ = 432 * (1 + B) * (a + b + cc) := by ring
      linarith
    have e2 : C * (1 + B) * cc ≤ C * (1 + B) * (a + b + cc) := by
      have h : cc ≤ a + b + cc := by linarith
      apply mul_le_mul_of_nonneg_left h
      positivity
    have e3 : K ≤ 2 * K * (1 + B) * (a + b + cc) := by
      have h2 : (1 : ℝ) ≤ 2 * (1 + B) * (a + b + cc) := by
        have h3 : (1 / 2 : ℝ) ≤ a + b + cc := by linarith
        nlinarith [hB0, h3]
      calc K ≤ K * 1 := le_of_eq (mul_one K).symm
        _ ≤ K * (2 * (1 + B) * (a + b + cc)) := mul_le_mul_of_nonneg_left h2 hK0
        _ = 2 * K * (1 + B) * (a + b + cc) := by ring
    have hsum : 432 * (1 + B) * (a + b + cc) + C * (1 + B) * (a + b + cc) +
        2 * K * (1 + B) * (a + b + cc) =
        (432 + C + 2 * K) * (1 + B) * (a + b + cc) := by ring
    have hle : (432 + C + 2 * K) * (1 + B) * (a + b + cc) ≤
        A * (1 + B) * (a + b + cc) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hB0
      rw [hAdef]; linarith
    linarith [e1, e2, e3, hsum, hle]
  set T1 : ℂ := (Chebyshev.psi x : ℂ) - perronPsi x (1 + 1 / Real.log x) T with hT1
  set T2 : ℂ := perronPsi x (1 + 1 / Real.log x) T -
    ((x : ℂ) - Z - Real.log (2 * Real.pi) - (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))) with hT2
  set T3 : ℂ := (Real.log (2 * Real.pi) : ℂ) + (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)) with hT3
  have hper1 : ‖T1‖ ≤ 432 * (a + b) := by
    have h1 : 432 * (x * Real.log x ^ 2 / T + Real.log x) = 432 * (a + b) := by
      rw [hadef, hbdef]
    rw [h1] at hper
    simpa [hT1] using hper
  have hcont1 : ‖T2‖ ≤ C * (1 + B) * cc := by
    have h2 : C * (1 + B) * (x * Real.log T ^ 2 / T) = C * (1 + B) * cc := by rw [hccdef]
    rw [h2] at hcontb
    simpa [hT2] using hcontb
  have hcorr1 : ‖T3‖ ≤ K := by simpa [hT3] using hcorrection
  have hgoal : A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T)
      = A * (1 + B) * (a + b + cc) := by rw [hadef, hbdef, hccdef]
  rw [heq, hgoal]
  have hstep : ‖T1 + T2 - T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add (norm_add_le _ _) le_rfl
  exact hstep.trans (by linarith [hper1, hcont1, hcorr1, htotal])

end PrimitivePsiZeroAux508

open LeanLab.DERZ1997.Decomp1529a

/-- The truncated explicit formula for `psi` at a good height: for `2 <= x` and `5 <= T`, if no zero
of zeta lies on the horizontal segments `Im = +-T` of the strip `-1/2 <= Re <= 2` and the
logarithmic derivative there is at most `B log^2 T`, then `psi x - x + sum over the zeros with
|Im| <= T of x^rho / rho` is at most `A (1 + B) (x log^2 x / T + log x + x log^2 T / T)`, the
statement of the private `explicit_gen508` of `SPLIT_primitive_psi_zero_expansion508.lean`, made
public so that another unit can import it. -/
theorem psi_explicit_formula_truncated :
    ∃ A : ℝ, 0 < A ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ n : ℕ, (n : ℝ) ≠ x) →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * Complex.I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * Complex.I) /
            riemannZeta ((σ : ℂ) + y * Complex.I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T) :=
  explicit_gen508

end LeanLab.Cai2002

import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_signed_fourier_large_translate

/-!
Split of `U1539.leaf_square_wave_trig_approx`, burst-20261124 unit S6-10b,
P0082 Bruedern and Perelli 1998, section 7, page 370, display (40).

The leaf is split into its two analytic ingredients:

* `leaf_smoothed_square_wave_series`, MEDIUM: the square wave `(-1) ^ ⌊x⌋` smoothed at scale
  `Δ` has an absolutely convergent Fourier series in the frequencies `h / 2` with
  `c_h ≪ min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))`, and equals `(-1) ^ ⌊x⌋` at distance at least `Δ`
  from the integers.
* `leaf_square_wave_weight_sums`, EASY: the weight `min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))` sums to
  `≪ 1 + log (1 / Δ)` over `|h| ≤ H` and to `≪ Δ ^ (-1) H ^ (-1)` over any finite set of `|h| > H`.

`leaf_square_wave_trig_approx_of_split` proves the parent statement verbatim from them.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

/-- The coefficient weight of display (40) for the square wave: `1` at `h = 0`, else
`min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))`. -/
noncomputable def sqW (Δ : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 1 else min (1 / |(h : ℝ)|) (1 / (Δ * (h : ℝ) ^ 2))

/-- `exp` of a purely imaginary number has norm one. -/
private theorem norm_exp_pure_imag (r x : ℝ) :
    ‖Complex.exp ((r : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
  have h : (r : ℂ) * Complex.I * (x : ℂ) = ((r * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- `∫ exp (c x) dx = (exp (c b) - exp (c a)) / c` for `c ≠ 0`. -/
private theorem integral_exp_mul {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Complex.exp (c * x) = (Complex.exp (c * b) - Complex.exp (c * a)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (Complex.exp (c * x)) x := by
    intro x _
    have hin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
      simpa using hin.const_mul c
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (Complex.exp (c * x) * c) x :=
      hmul.cexp
    have h := hexp.div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * x)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The antiderivative form of `∫ (α + β x) exp (c x)`. -/
private theorem integral_affine_mul_exp {c : ℂ} (hc : c ≠ 0) (α β a b : ℝ) :
    ∫ x in a..b, (((α : ℂ) + (β : ℂ) * (x : ℂ)) * Complex.exp (c * x))
      = Complex.exp (c * b) * (((α : ℂ) + (β : ℂ) * (b : ℂ)) / c - (β : ℂ) / c ^ 2)
        - Complex.exp (c * a) * (((α : ℂ) + (β : ℂ) * (a : ℂ)) / c - (β : ℂ) / c ^ 2) := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ =>
      Complex.exp (c * y) * (((α : ℂ) + (β : ℂ) * (y : ℂ)) / c - (β : ℂ) / c ^ 2))
      (((α : ℂ) + (β : ℂ) * (x : ℂ)) * Complex.exp (c * x)) x := by
    intro x _
    have hin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
      simpa using hin.const_mul c
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (Complex.exp (c * x) * c) x :=
      hmul.cexp
    have hlin : HasDerivAt (fun y : ℝ => ((α : ℂ) + (β : ℂ) * (y : ℂ)) / c - (β : ℂ) / c ^ 2)
        ((β : ℂ) / c) x := by
      have h1 : HasDerivAt (fun y : ℝ => (α : ℂ) + (β : ℂ) * (y : ℂ)) (β : ℂ) x := by
        simpa using (hin.const_mul (β : ℂ)).const_add (α : ℂ)
      have h2 : HasDerivAt (fun y : ℝ => ((α : ℂ) + (β : ℂ) * (y : ℂ)) / c) ((β : ℂ) / c) x :=
        h1.div_const c
      exact h2.sub_const _
    have hprod := hexp.mul hlin
    convert hprod using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ =>
      ((α : ℂ) + (β : ℂ) * (x : ℂ)) * Complex.exp (c * x)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- The piecewise trapezoid, on its rising ramp at `0`. -/
private theorem trap_one {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    {x : ℝ} (h : x ≤ Δ) : F x = ((x / Δ : ℝ) : ℂ) := by
  rw [hF, if_pos h]

/-- The trapezoid on its plateau at `1`. -/
private theorem trap_two {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) {x : ℝ} (h1 : Δ ≤ x) (h2 : x ≤ 1 - Δ) : F x = 1 := by
  rw [hF]
  by_cases h : x ≤ Δ
  · rw [if_pos h]
    have hx : x = Δ := le_antisymm h h1
    rw [hx, div_self hΔ.ne']
    norm_num
  · rw [if_neg h, if_pos h2]

/-- The trapezoid on its descending ramp at `1`. -/
private theorem trap_three {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) {x : ℝ} (h1 : 1 - Δ ≤ x) (h2 : x ≤ 1 + Δ) :
    F x = (((1 - x) / Δ : ℝ) : ℂ) := by
  rw [hF, if_neg (by linarith : ¬ x ≤ Δ)]
  by_cases h : x ≤ 1 - Δ
  · rw [if_pos h]
    have hx : x = 1 - Δ := le_antisymm h h1
    rw [hx]
    push_cast
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hΔ
    field_simp
    ring
  · rw [if_neg h, if_pos h2]

/-- The trapezoid on its plateau at `-1`. -/
private theorem trap_four {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) {x : ℝ} (h1 : 1 + Δ ≤ x) (h2 : x ≤ 2 - Δ) :
    F x = -1 := by
  rw [hF, if_neg (by linarith : ¬ x ≤ Δ), if_neg (by linarith : ¬ x ≤ 1 - Δ)]
  by_cases h : x ≤ 1 + Δ
  · rw [if_pos h]
    have hx : x = 1 + Δ := le_antisymm h h1
    rw [hx]
    push_cast
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hΔ
    field_simp
    ring
  · rw [if_neg h, if_pos h2]

/-- The trapezoid on its rising ramp at `2`. -/
private theorem trap_five {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) {x : ℝ} (h : 2 - Δ ≤ x) :
    F x = (((x - 2) / Δ : ℝ) : ℂ) := by
  rw [hF, if_neg (by linarith : ¬ x ≤ Δ), if_neg (by linarith : ¬ x ≤ 1 - Δ),
    if_neg (by linarith : ¬ x ≤ 1 + Δ)]
  by_cases h' : x ≤ 2 - Δ
  · rw [if_pos h']
    have hx : x = 2 - Δ := le_antisymm h' h
    rw [hx]
    push_cast
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hΔ
    field_simp
    ring
  · rw [if_neg h']

private theorem trap_zero {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) : F 0 = 0 := by
  rw [trap_one hF (x := 0) hΔ.le]
  push_cast
  ring

private theorem trap_at_two {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) : F 2 = 0 := by
  rw [trap_five hF hΔ hΔ4 (x := 2) (by linarith)]
  push_cast
  ring

private theorem trap_continuousOn {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) : ContinuousOn F (Set.Icc 0 2) := by
  have h1 : ContinuousOn F (Set.Icc 0 Δ) :=
    ContinuousOn.congr (by fun_prop : ContinuousOn (fun x : ℝ => ((x / Δ : ℝ) : ℂ))
      (Set.Icc 0 Δ)) (fun x hx => trap_one hF hx.2)
  have h2 : ContinuousOn F (Set.Icc Δ (1 - Δ)) :=
    ContinuousOn.congr (by fun_prop : ContinuousOn (fun _ : ℝ => (1 : ℂ))
      (Set.Icc Δ (1 - Δ))) (fun x hx => trap_two hF hΔ hx.1 hx.2)
  have h3 : ContinuousOn F (Set.Icc (1 - Δ) (1 + Δ)) :=
    ContinuousOn.congr (by fun_prop : ContinuousOn (fun x : ℝ => (((1 - x) / Δ : ℝ) : ℂ))
      (Set.Icc (1 - Δ) (1 + Δ))) (fun x hx => trap_three hF hΔ hΔ4 hx.1 hx.2)
  have h4 : ContinuousOn F (Set.Icc (1 + Δ) (2 - Δ)) :=
    ContinuousOn.congr (by fun_prop : ContinuousOn (fun _ : ℝ => (-1 : ℂ))
      (Set.Icc (1 + Δ) (2 - Δ))) (fun x hx => trap_four hF hΔ hΔ4 hx.1 hx.2)
  have h5 : ContinuousOn F (Set.Icc (2 - Δ) 2) :=
    ContinuousOn.congr (by fun_prop : ContinuousOn (fun x : ℝ => (((x - 2) / Δ : ℝ) : ℂ))
      (Set.Icc (2 - Δ) 2)) (fun x hx => trap_five hF hΔ hΔ4 hx.1)
  have hu1 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hu2 := hu1.union_of_isClosed h3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have hu3 := hu2.union_of_isClosed h4
    ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
  have hu4 := hu3.union_of_isClosed h5
    (((isClosed_Icc.union isClosed_Icc).union isClosed_Icc).union isClosed_Icc) isClosed_Icc
  have hset : ((Set.Icc (0:ℝ) Δ ∪ Set.Icc Δ (1 - Δ)) ∪ Set.Icc (1 - Δ) (1 + Δ)) ∪
      Set.Icc (1 + Δ) (2 - Δ) ∪ Set.Icc (2 - Δ) 2 = Set.Icc (0:ℝ) 2 := by
    have e1 : Δ ≤ 1 - Δ := by linarith
    have e2 : 1 - Δ ≤ 1 + Δ := by linarith
    have e3 : 1 + Δ ≤ 2 - Δ := by linarith
    rw [Set.Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ Δ by linarith) e1,
      Set.Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 1 - Δ by linarith) e2,
      Set.Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 1 + Δ by linarith) e3,
      Set.Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 2 - Δ by linarith)
        (show (2:ℝ) - Δ ≤ 2 by linarith)]
  rw [hset] at hu4
  exact hu4

/-- The Fourier integral of the trapezoid, in closed form. -/
private theorem trap_integral {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) {c : ℂ} (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..2, F x * Complex.exp (c * x)
      = -(1 / (Δ * c ^ 2)) * ((Complex.exp (c * Δ) - 1)
          - (Complex.exp (c * (1 + Δ)) - Complex.exp (c * (1 - Δ)))
          + (Complex.exp (c * 2) - Complex.exp (c * (2 - Δ)))) := by
  have hcont : ContinuousOn F (Set.Icc 0 2) := trap_continuousOn hF hΔ hΔ4
  have hexp : Continuous (fun x : ℝ => Complex.exp (c * x)) := by fun_prop
  have hI : IntervalIntegrable (fun x : ℝ => F x * Complex.exp (c * x))
      MeasureTheory.volume 0 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact hcont.mul hexp.continuousOn
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 →
      IntervalIntegrable (fun x : ℝ => F x * Complex.exp (c * x)) MeasureTheory.volume a b := by
    intro a b ha hab hb
    refine hI.mono_set ?_
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the split into the five linear pieces
  have s1 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 Δ (by linarith) (by linarith) (by linarith))
      (hsub Δ (1 - Δ) (by linarith) (by linarith) (by linarith))).symm
  have s2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 (1 - Δ) (by linarith) (by linarith) (by linarith))
      (hsub (1 - Δ) (1 + Δ) (by linarith) (by linarith) (by linarith))).symm
  have s3 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 (1 + Δ) (by linarith) (by linarith) (by linarith))
      (hsub (1 + Δ) (2 - Δ) (by linarith) (by linarith) (by linarith))).symm
  have s4 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 (2 - Δ) (by linarith) (by linarith) (by linarith))
      (hsub (2 - Δ) 2 (by linarith) (by linarith) (by linarith))).symm
  -- the five pieces
  have p1 : ∫ x in (0 : ℝ)..Δ, F x * Complex.exp (c * x)
      = Complex.exp (c * Δ) * ((((0 : ℝ) : ℂ) + ((1 / Δ : ℝ) : ℂ) * ((Δ : ℝ) : ℂ)) / c
          - ((1 / Δ : ℝ) : ℂ) / c ^ 2)
        - Complex.exp (c * 0) * ((((0 : ℝ) : ℂ) + ((1 / Δ : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) / c
          - ((1 / Δ : ℝ) : ℂ) / c ^ 2) := by
    have hcongr : ∫ x in (0 : ℝ)..Δ, F x * Complex.exp (c * x)
        = ∫ x in (0 : ℝ)..Δ, (((0 : ℂ) + ((1 / Δ : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (c * x)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le hΔ.le] at hx
      rw [trap_one hF hx.2]
      congr 1
      push_cast
      ring
    rw [hcongr]
    simpa using integral_affine_mul_exp hc (0 : ℝ) (1 / Δ) (0 : ℝ) Δ
  have p2 : ∫ x in (Δ : ℝ)..(1 - Δ), F x * Complex.exp (c * x)
      = Complex.exp (c * (1 - Δ)) * ((((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ((1 - Δ : ℝ) : ℂ)) / c
          - ((0 : ℝ) : ℂ) / c ^ 2)
        - Complex.exp (c * Δ) * ((((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ((Δ : ℝ) : ℂ)) / c
          - ((0 : ℝ) : ℂ) / c ^ 2) := by
    have hcongr : ∫ x in (Δ : ℝ)..(1 - Δ), F x * Complex.exp (c * x)
        = ∫ x in (Δ : ℝ)..(1 - Δ), (((1 : ℂ) + ((0 : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (c * x)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith : Δ ≤ 1 - Δ)] at hx
      rw [trap_two hF hΔ hx.1 hx.2]
      congr 1
      push_cast
      ring
    rw [hcongr]
    simpa using integral_affine_mul_exp hc (1 : ℝ) (0 : ℝ) Δ (1 - Δ)
  have p3 : ∫ x in (1 - Δ : ℝ)..(1 + Δ), F x * Complex.exp (c * x)
      = Complex.exp (c * (1 + Δ)) * ((((1 / Δ : ℝ) : ℂ)
            + ((-1 / Δ : ℝ) : ℂ) * ((1 + Δ : ℝ) : ℂ)) / c - ((-1 / Δ : ℝ) : ℂ) / c ^ 2)
        - Complex.exp (c * (1 - Δ)) * ((((1 / Δ : ℝ) : ℂ)
            + ((-1 / Δ : ℝ) : ℂ) * ((1 - Δ : ℝ) : ℂ)) / c - ((-1 / Δ : ℝ) : ℂ) / c ^ 2) := by
    have hcongr : ∫ x in (1 - Δ : ℝ)..(1 + Δ), F x * Complex.exp (c * x)
        = ∫ x in (1 - Δ : ℝ)..(1 + Δ),
            ((((1 / Δ : ℝ) : ℂ) + ((-1 / Δ : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (c * x)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith : 1 - Δ ≤ 1 + Δ)] at hx
      rw [trap_three hF hΔ hΔ4 hx.1 hx.2]
      congr 1
      push_cast
      ring
    rw [hcongr]
    simpa using integral_affine_mul_exp hc (1 / Δ) (-1 / Δ) (1 - Δ) (1 + Δ)
  have p4 : ∫ x in (1 + Δ : ℝ)..(2 - Δ), F x * Complex.exp (c * x)
      = Complex.exp (c * (2 - Δ)) * ((((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ((2 - Δ : ℝ) : ℂ)) / c
          - ((0 : ℝ) : ℂ) / c ^ 2)
        - Complex.exp (c * (1 + Δ)) * ((((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ((1 + Δ : ℝ) : ℂ)) / c
          - ((0 : ℝ) : ℂ) / c ^ 2) := by
    have hcongr : ∫ x in (1 + Δ : ℝ)..(2 - Δ), F x * Complex.exp (c * x)
        = ∫ x in (1 + Δ : ℝ)..(2 - Δ), (((-1 : ℂ) + ((0 : ℝ) : ℂ) * (x : ℂ))
            * Complex.exp (c * x)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith : 1 + Δ ≤ 2 - Δ)] at hx
      rw [trap_four hF hΔ hΔ4 hx.1 hx.2]
      congr 1
      push_cast
      ring
    rw [hcongr]
    simpa using integral_affine_mul_exp hc (-1 : ℝ) (0 : ℝ) (1 + Δ) (2 - Δ)
  have p5 : ∫ x in (2 - Δ : ℝ)..2, F x * Complex.exp (c * x)
      = Complex.exp (c * 2) * ((((-2 / Δ : ℝ) : ℂ)
            + ((1 / Δ : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) / c - ((1 / Δ : ℝ) : ℂ) / c ^ 2)
        - Complex.exp (c * (2 - Δ)) * ((((-2 / Δ : ℝ) : ℂ)
            + ((1 / Δ : ℝ) : ℂ) * ((2 - Δ : ℝ) : ℂ)) / c - ((1 / Δ : ℝ) : ℂ) / c ^ 2) := by
    have hcongr : ∫ x in (2 - Δ : ℝ)..2, F x * Complex.exp (c * x)
        = ∫ x in (2 - Δ : ℝ)..2, ((((-2 / Δ : ℝ) : ℂ) + ((1 / Δ : ℝ) : ℂ) * (x : ℂ))
            * Complex.exp (c * x)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith : 2 - Δ ≤ 2)] at hx
      rw [trap_five hF hΔ hΔ4 hx.1]
      congr 1
      push_cast
      ring
    rw [hcongr]
    simpa using integral_affine_mul_exp hc (-2 / Δ) (1 / Δ) (2 - Δ) 2
  simp only [s4, s3, s2, s1, p1, p2, p3, p4, p5]
  push_cast
  simp only [Complex.exp_zero, mul_zero, add_zero, zero_mul, zero_div, sub_zero]
  set E0 := Complex.exp (c * Δ) with hE0
  set E1 := Complex.exp (c * (1 - Δ)) with hE1
  set E2 := Complex.exp (c * (1 + Δ)) with hE2
  set E3 := Complex.exp (c * 2) with hE3
  set E4 := Complex.exp (c * (2 - Δ)) with hE4
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hΔ
  field_simp
  ring

/-- The difference of two values of `exp (c ·)` across an interval of length `b - a`. -/
private theorem exp_sub_norm_le {c : ℂ} (hc : c ≠ 0)
    (hre : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    ‖Complex.exp (c * b) - Complex.exp (c * a)‖ ≤ ‖c‖ * (b - a) := by
  have h := integral_exp_mul hc a b
  have hc' : Complex.exp (c * b) - Complex.exp (c * a) = c * ∫ x in a..b, Complex.exp (c * x) := by
    rw [h]
    field_simp
  rw [hc', norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => Complex.exp (c * x)) (a := a) (b := b) (C := 1)
    (fun x _ => le_of_eq (hre x))
  simpa [abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)] using this

/-- The difference of two values of `exp (c ·)` is at most `2`. -/
private theorem exp_sub_norm_le_two {c : ℂ} (hre : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1)
    (a b : ℝ) : ‖Complex.exp (c * b) - Complex.exp (c * a)‖ ≤ 2 := by
  have h := norm_sub_le (Complex.exp (c * b)) (Complex.exp (c * a))
  rw [hre b, hre a] at h
  linarith

/-- The two bounds for the Fourier integral of the trapezoid. -/
private theorem trap_integral_bound {Δ : ℝ} {F : ℝ → ℂ}
    (hF : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) {c : ℂ} (hc : c ≠ 0)
    (hre : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1) :
    ‖∫ x in (0 : ℝ)..2, F x * Complex.exp (c * x)‖ ≤ 4 / ‖c‖ ∧
      ‖∫ x in (0 : ℝ)..2, F x * Complex.exp (c * x)‖ ≤ 6 / (Δ * ‖c‖ ^ 2) := by
  have hc0 : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have key := trap_integral hF hΔ hΔ4 hc
  set I := ∫ x in (0 : ℝ)..2, F x * Complex.exp (c * x) with hI
  set D1 := Complex.exp (c * Δ) - 1 with hD1
  set D3 := Complex.exp (c * (1 + Δ)) - Complex.exp (c * (1 - Δ)) with hD3
  set D5 := Complex.exp (c * 2) - Complex.exp (c * (2 - Δ)) with hD5
  have e1 : ‖D1‖ ≤ ‖c‖ * Δ := by
    have h : ‖Complex.exp (c * Δ) - Complex.exp (c * 0)‖ ≤ ‖c‖ * (Δ - 0) :=
      exp_sub_norm_le hc hre (a := 0) (b := Δ) hΔ.le
    simpa [hD1] using h
  have e3 : ‖D3‖ ≤ ‖c‖ * (2 * Δ) := by
    have h : ‖Complex.exp (c * (1 + Δ)) - Complex.exp (c * (1 - Δ))‖
        ≤ ‖c‖ * (2 * Δ) := by
      have h' := exp_sub_norm_le hc hre (a := 1 - Δ) (b := 1 + Δ) (by linarith)
      have h2 : (1 + Δ) - (1 - Δ) = 2 * Δ := by ring
      rw [h2] at h'
      push_cast at h' ⊢
      exact h'
    simpa [hD3] using h
  have e5 : ‖D5‖ ≤ ‖c‖ * Δ := by
    have h : ‖Complex.exp (c * 2) - Complex.exp (c * (2 - Δ))‖
        ≤ ‖c‖ * Δ := by
      have h' := exp_sub_norm_le hc hre (a := 2 - Δ) (b := 2) (by linarith)
      have h2 : 2 - (2 - Δ) = Δ := by ring
      rw [h2] at h'
      push_cast at h' ⊢
      exact h'
    simpa [hD5] using h
  have e1' : ‖D1‖ ≤ 2 := exp_sub_norm_le_two hre 0 Δ |> fun h => by simpa [hD1] using h
  have e3' : ‖D3‖ ≤ 2 := exp_sub_norm_le_two hre (1 - Δ) (1 + Δ) |> fun h => by
    simpa [hD3] using h
  have e5' : ‖D5‖ ≤ 2 := exp_sub_norm_le_two hre (2 - Δ) 2 |> fun h => by simpa [hD5] using h
  have hIval : I = -(1 / (Δ * c ^ 2)) * (D1 - D3 + D5) := by
    rw [hI, hD1, hD3, hD5]
    exact key
  have hnorm : ‖I‖ ≤ (1 / (Δ * ‖c‖ ^ 2)) * (‖D1‖ + ‖D3‖ + ‖D5‖) := by
    rw [hIval, norm_mul]
    have h2 : ‖-(1 / (Δ * c ^ 2))‖ = 1 / (Δ * ‖c‖ ^ 2) := by
      have hΔn : ‖(Δ : ℂ)‖ = Δ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, hΔn]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : ‖D1 - D3‖ ≤ ‖D1‖ + ‖D3‖ := norm_sub_le _ _
    have h4 : ‖D1 - D3 + D5‖ ≤ ‖D1 - D3‖ + ‖D5‖ := norm_add_le _ _
    linarith
  have key2 : ‖I‖ ≤ 1 / (Δ * ‖c‖ ^ 2) * (‖D1‖ + ‖D3‖ + ‖D5‖) := hnorm
  constructor
  · refine le_trans key2 ?_
    calc (1 / (Δ * ‖c‖ ^ 2)) * (‖D1‖ + ‖D3‖ + ‖D5‖)
        ≤ (1 / (Δ * ‖c‖ ^ 2)) * (‖c‖ * Δ + ‖c‖ * (2 * Δ) + ‖c‖ * Δ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 4 / ‖c‖ := by
          have h1 : ‖c‖ * Δ + ‖c‖ * (2 * Δ) + ‖c‖ * Δ = 4 * (‖c‖ * Δ) := by ring
          rw [h1]
          have h2 : (1 / (Δ * ‖c‖ ^ 2)) * (4 * (‖c‖ * Δ)) = 4 / ‖c‖ := by
            field_simp
          exact h2
  · refine le_trans key2 ?_
    calc (1 / (Δ * ‖c‖ ^ 2)) * (‖D1‖ + ‖D3‖ + ‖D5‖)
        ≤ (1 / (Δ * ‖c‖ ^ 2)) * (2 + 2 + 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 6 / (Δ * ‖c‖ ^ 2) := by
          field_simp
          ring

/-- The trapezoid is bounded by one on `[0, 2]`. -/
private theorem trap_abs_le_one {Δ : ℝ} {F : ℝ → ℂ}
    (hFpt : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)))
    (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) {x : ℝ} (hx : x ∈ Set.Icc 0 2) : ‖F x‖ ≤ 1 := by
  rw [hFpt]
  by_cases h1 : x ≤ Δ
  · rw [if_pos h1, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hΔ]
    rw [div_le_one hΔ, abs_of_nonneg hx.1]; linarith
  rw [if_neg h1]
  by_cases h2 : x ≤ 1 - Δ
  · rw [if_pos h2]; norm_num
  rw [if_neg h2]
  by_cases h3 : x ≤ 1 + Δ
  · rw [if_pos h3, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hΔ]
    rw [div_le_one hΔ, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  rw [if_neg h3]
  by_cases h4 : x ≤ 2 - Δ
  · rw [if_pos h4]; norm_num
  rw [if_neg h4, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hΔ]
  rw [div_le_one hΔ, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- LEAF: P0082 page 370 display (40), the Fourier series of the smoothed square wave. Class
MEDIUM. For `0 < Δ ≤ 1 / 4` the square wave `(-1) ^ ⌊x⌋` convolved with a kernel of width `Δ`,
for example the trapezoid with ramps of width `2 Δ` around the integers, has coefficients `c_h`
in the frequencies `h / 2` with `|c_h| ≤ C min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))`, its Fourier
series converges to it at every `x`, and it equals `(-1) ^ ⌊x⌋` when `Δ ≤ {x} ≤ 1 - Δ`. -/
theorem leaf_smoothed_square_wave_series :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      ∃ c : ℤ → ℂ, (∀ h : ℤ, ‖c h‖ ≤ C * sqW Δ h) ∧
        ∀ x : ℝ, ∃ T : ℂ,
          (Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ → T = (-1 : ℂ) ^ ⌊x⌋) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T := by
  refine ⟨6, by norm_num, fun Δ hΔ hΔ4 => ?_⟩
  classical
  haveI : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
  set F : ℝ → ℂ := fun x => (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)) with hF
  have hFpt : ∀ x : ℝ, F x = (if x ≤ Δ then ((x / Δ : ℝ) : ℂ) else if x ≤ 1 - Δ then 1
      else if x ≤ 1 + Δ then (((1 - x) / Δ : ℝ) : ℂ) else if x ≤ 2 - Δ then -1
      else (((x - 2) / Δ : ℝ) : ℂ)) := fun x => by simp only [hF]
  have hF02 : F 0 = F (0 + 2) := by
    rw [zero_add, trap_zero hFpt hΔ, trap_at_two hFpt hΔ hΔ4]
  have hFcont : Continuous (AddCircle.liftIco 2 0 F) :=
    AddCircle.liftIco_continuous hF02 (by rw [zero_add]; exact trap_continuousOn hFpt hΔ hΔ4)
  set f : C(AddCircle 2, ℂ) := ⟨AddCircle.liftIco 2 0 F, hFcont⟩ with hf
  have hfapp : ⇑f = AddCircle.liftIco 2 0 F := rfl
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hInt0 : ‖∫ x in (0 : ℝ)..2, F x‖ ≤ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F x) (a := (0 : ℝ)) (b := 2) (C := 1) (fun x hx => ?_)
    · simpa using h
    · rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
      exact trap_abs_le_one hFpt hΔ hΔ4 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound : ∀ h : ℤ, ‖fourierCoeff (⇑f) h‖ ≤ 6 * sqW Δ h := by
    intro h
    by_cases hh : h = 0
    · -- zero frequency
      subst hh
      have hval0 : fourierCoeff (⇑f) 0 = (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..2, F x := by
        rw [hfapp, fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
        have hcongr : ∀ x : ℝ,
            (fourier (-(0 : ℤ))) (x : AddCircle ((0:ℝ) + 2 - 0)) • F x = F x := by
          intro x
          rw [show (-(0 : ℤ)) = 0 from rfl, fourier_zero, one_smul]
        simp only [hcongr]
        norm_num
      have hsq0 : sqW Δ 0 = 1 := by simp [sqW]
      rw [hval0, hsq0, norm_mul]
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12]
      nlinarith [norm_nonneg (∫ x in (0 : ℝ)..2, F x)]
    · -- nonzero frequency
      set c : ℂ := -(↑(Real.pi * (h : ℝ)) * Complex.I) with hcdef
      have hcne : c ≠ 0 := by
        intro h0
        have him : c.im = 0 := by rw [h0]; simp
        have him2 : c.im = -(Real.pi * (h : ℝ)) := by simp [hcdef]
        rw [him2] at him
        have : (h : ℝ) = 0 := by nlinarith
        exact hh (by exact_mod_cast this)
      have hnormc : ‖c‖ = Real.pi * |(h : ℝ)| := by
        rw [hcdef, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, abs_mul, abs_of_pos hpi]
      have hre : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
        intro x
        have hcast : c * (x : ℂ) = (-(Real.pi * (h : ℝ) * x) : ℝ) * Complex.I := by
          rw [hcdef]; push_cast; ring
        rw [hcast, Complex.norm_exp_ofReal_mul_I]
      have hfour : ∀ x : ℝ, (fourier (-h)) (x : AddCircle ((0:ℝ) + 2 - 0)) = Complex.exp (c * (x : ℂ)) := by
        intro x
        rw [fourier_coe_apply, hcdef]
        congr 1
        push_cast
        ring
      have hcoef : fourierCoeff (⇑f) h
          = (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..2, F x * Complex.exp (c * (x : ℂ)) := by
        rw [hfapp, fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
        have hcongr : ∀ x : ℝ,
            (fourier (-h)) (x : AddCircle ((0:ℝ) + 2 - 0)) • F x = F x * Complex.exp (c * (x : ℂ)) := by
          intro x
          rw [hfour x, smul_eq_mul, mul_comm]
        simp only [hcongr]
        norm_num
      obtain ⟨hI1, hI2⟩ := trap_integral_bound hFpt hΔ hΔ4 hcne hre
      have hI1' : ‖∫ x in (0 : ℝ)..2, F x * Complex.exp (c * (x : ℂ))‖
          ≤ 4 / (Real.pi * |(h : ℝ)|) := by rw [← hnormc]; exact hI1
      have hI2' : ‖∫ x in (0 : ℝ)..2, F x * Complex.exp (c * (x : ℂ))‖
          ≤ 6 / (Δ * (Real.pi * |(h : ℝ)|) ^ 2) := by rw [← hnormc]; exact hI2
      have hpos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
      have hA : (1 / 2) * ‖∫ x in (0 : ℝ)..2, F x * Complex.exp (c * (x : ℂ))‖
          ≤ 6 / |(h : ℝ)| := by
        have hkey := mul_le_mul_of_nonneg_left hI1' (by norm_num : (0:ℝ) ≤ 1/2)
        have h2 : (1 / 2) * (4 / (Real.pi * |(h : ℝ)|)) = 2 / (Real.pi * |(h : ℝ)|) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        rw [h2] at hkey
        have h3 : 2 / (Real.pi * |(h : ℝ)|) ≤ 6 / |(h : ℝ)| := by
          rw [div_le_div_iff₀ (by positivity) hpos]
          have hp : (2 : ℝ) ≤ 6 * Real.pi := by nlinarith [Real.pi_gt_three]
          calc (2 : ℝ) * |(h : ℝ)| ≤ (6 * Real.pi) * |(h : ℝ)| :=
                mul_le_mul_of_nonneg_right hp (abs_nonneg _)
            _ = 6 * (Real.pi * |(h : ℝ)|) := by ring
        linarith
      have hB : (1 / 2) * ‖∫ x in (0 : ℝ)..2, F x * Complex.exp (c * (x : ℂ))‖
          ≤ 6 / (Δ * (h : ℝ) ^ 2) := by
        have hkey := mul_le_mul_of_nonneg_left hI2' (by norm_num : (0:ℝ) ≤ 1/2)
        have h2 : (1 / 2) * (6 / (Δ * (Real.pi * |(h : ℝ)|) ^ 2))
            = 3 / (Δ * (Real.pi * |(h : ℝ)|) ^ 2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        rw [h2] at hkey
        have h3 : (Δ * (Real.pi * |(h : ℝ)|) ^ 2) = Real.pi ^ 2 * (Δ * (h : ℝ) ^ 2) := by
          rw [mul_pow, sq_abs]; ring
        rw [h3] at hkey
        have h4 : 3 / (Real.pi ^ 2 * (Δ * (h : ℝ) ^ 2)) ≤ 6 / (Δ * (h : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp : (1 / 2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          calc (3 : ℝ) * (Δ * (h : ℝ) ^ 2)
              = (6 * (1 / 2)) * (Δ * (h : ℝ) ^ 2) := by ring
            _ ≤ (6 * Real.pi ^ 2) * (Δ * (h : ℝ) ^ 2) := by
                apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 6 * (Real.pi ^ 2 * (Δ * (h : ℝ) ^ 2)) := by ring
        linarith
      rw [hcoef, norm_mul]
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12]
      have hsq : sqW Δ h = min (1 / |(h : ℝ)|) (1 / (Δ * (h : ℝ) ^ 2)) := by
        unfold sqW
        rw [if_neg hh]
      rw [hsq]
      have h6 : ∀ x y : ℝ, 6 * min x y = min (6 * x) (6 * y) := by
        intro x y
        rcases le_total x y with hxy | hxy
        · rw [min_eq_left hxy, min_eq_left (by linarith)]
        · rw [min_eq_right hxy, min_eq_right (by linarith)]
      rw [h6]
      have h6a : 6 * (1 / |(h : ℝ)|) = 6 / |(h : ℝ)| := by ring
      have h6b : 6 * (1 / (Δ * (h : ℝ) ^ 2)) = 6 / (Δ * (h : ℝ) ^ 2) := by ring
      rw [h6a, h6b]
      exact le_min hA hB
  -- summability of the coefficients
  have hsumm : Summable (fourierCoeff (⇑f)) := by
    have hs : Summable (fun h : ℤ => 1 / ((h : ℝ) ^ 2)) :=
      Real.summable_one_div_int_pow.mpr (by norm_num : (1 : ℕ) < 2)
    have hbase : Summable (fun h : ℤ => (6 / Δ) * (1 / ((h : ℝ) ^ 2))) :=
      hs.mul_left _
    refine Summable.of_norm_bounded_eventually hbase ?_
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with h hh
    have hb := hbound h
    have hsq : sqW Δ h = min (1 / |(h : ℝ)|) (1 / (Δ * (h : ℝ) ^ 2)) := by
      unfold sqW; rw [if_neg hh]
    have hle : sqW Δ h ≤ 1 / (Δ * (h : ℝ) ^ 2) := by
      rw [hsq]; exact min_le_right _ _
    have h5 : 6 * sqW Δ h ≤ 6 / (Δ * (h : ℝ) ^ 2) := by
      have h6 : 6 * (1 / (Δ * (h : ℝ) ^ 2)) = 6 / (Δ * (h : ℝ) ^ 2) := by ring
      linarith
    have he : (6 / Δ) * (1 / ((h : ℝ) ^ 2)) = 6 / (Δ * (h : ℝ) ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [he]
    linarith
  -- the pointwise value and the Fourier series
  have hval : ∀ x : ℝ, Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ →
      f ((x : ℝ) : AddCircle (2:ℝ)) = (-1 : ℂ) ^ ⌊x⌋ := by
    intro x hx1 hx2
    set n : ℤ := ⌊x⌋ with hn
    set t : ℝ := Int.fract x with ht
    have hxt : (n : ℝ) + t = x := by
      rw [hn, ht]; exact Int.floor_add_fract x
    have ht0 : 0 ≤ t := by rw [ht]; exact Int.fract_nonneg x
    have ht1 : t < 1 := by rw [ht]; exact Int.fract_lt_one x
    have htA : Δ ≤ t := by rw [ht]; exact hx1
    have htB : t ≤ 1 - Δ := by rw [ht]; exact hx2
    have hfval : f ((x : ℝ) : AddCircle (2:ℝ))
        = AddCircle.liftIco 2 0 F ((x : ℝ) : AddCircle (2:ℝ)) := rfl
    rw [hfval]
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hpt : ((t : ℝ) : AddCircle (2:ℝ)) = ((x : ℝ) : AddCircle (2:ℝ)) := by
        have hsub : x = (k : ℤ) • (2 : ℝ) + t := by
          rw [← hxt, hk]; push_cast; ring
        have hzero : (((k : ℤ) • (2 : ℝ) + t : ℝ) : AddCircle (2:ℝ)) = ((t : ℝ) : AddCircle (2:ℝ)) := by
          rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, zero_add]
        rw [hsub, ← hzero]
      rw [← hpt, AddCircle.liftIco_coe_apply (x := t) (by
        rw [Set.mem_Ico]; exact ⟨ht0, by linarith⟩)]
      rw [trap_two hFpt hΔ htA htB, Even.neg_one_zpow (⟨k, hk⟩ : Even n)]
    · have hpt : (((t + 1) : ℝ) : AddCircle (2:ℝ)) = ((x : ℝ) : AddCircle (2:ℝ)) := by
        have hsub : x = (k : ℤ) • (2 : ℝ) + (t + 1) := by
          rw [← hxt, hk]; push_cast; ring
        have hzero : (((k : ℤ) • (2 : ℝ) + (t + 1) : ℝ) : AddCircle (2:ℝ))
            = (((t + 1) : ℝ) : AddCircle (2:ℝ)) := by
          rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, zero_add]
        rw [hsub, ← hzero]
      rw [← hpt, AddCircle.liftIco_coe_apply (x := t + 1) (by
        rw [Set.mem_Ico]; exact ⟨by linarith, by linarith⟩)]
      rw [trap_four hFpt hΔ hΔ4 (by linarith) (by linarith),
        Odd.neg_one_zpow (⟨k, hk⟩ : Odd n)]
  refine ⟨fun h => fourierCoeff (⇑f) h, hbound, fun x => ?_⟩
  refine ⟨f ((x : ℝ) : AddCircle (2:ℝ)), fun hx1 hx2 => hval x hx1 hx2, ?_⟩
  have hHas := has_pointwise_sum_fourier_series_of_summable (f := f) hsumm
    ((x : ℝ) : AddCircle (2:ℝ))
  convert hHas using 1
  · funext h
    rw [smul_eq_mul]
    congr 1
    rw [fourier_coe_apply]
    unfold eC
    congr 1
    push_cast
    ring

/-- `sqW` is even. -/
private theorem sqW_neg (Δ : ℝ) (h : ℤ) : sqW Δ (-h) = sqW Δ h := by
  unfold sqW
  rcases eq_or_ne h 0 with h0 | h0
  · rw [h0, neg_zero]
  · rw [if_neg (neg_ne_zero.mpr h0), if_neg h0]
    have hc : ((-h : ℤ) : ℝ) = -(h : ℝ) := by push_cast; ring
    rw [hc, abs_neg, neg_sq]

/-- `sqW` is nonnegative for `Δ > 0`. -/
private theorem sqW_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (h : ℤ) : 0 ≤ sqW Δ h := by
  unfold sqW
  split_ifs with h0
  · norm_num
  · exact le_min (div_nonneg zero_le_one (abs_nonneg _))
      (div_nonneg zero_le_one (mul_nonneg hΔ.le (sq_nonneg _)))

/-- The first half of the coefficient weight: `sqW Δ h ≤ 1 / |h|`. -/
private theorem sqW_le_inv_abs {Δ : ℝ} {h : ℤ} (h0 : h ≠ 0) :
    sqW Δ h ≤ 1 / |(h : ℝ)| := by
  unfold sqW
  rw [if_neg h0]
  exact min_le_left _ _

/-- The second half of the coefficient weight: `sqW Δ h ≤ 1 / (Δ h ^ 2)`. -/
private theorem sqW_le_inv_sq {Δ : ℝ} {h : ℤ} (h0 : h ≠ 0) :
    sqW Δ h ≤ 1 / (Δ * (h : ℝ) ^ 2) := by
  unfold sqW
  rw [if_neg h0]
  exact min_le_right _ _

/-- Reindex a nonnegative integer interval of `ℤ` by the natural numbers. -/
private theorem sum_Icc_intCast_eq (f : ℤ → ℝ) (a b : ℕ) (_hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), f k = ∑ n ∈ Finset.Icc a b, f (n : ℤ) := by
  refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · rw [Int.le_toNat (le_trans (by exact_mod_cast Nat.zero_le a : (0 : ℤ) ≤ (a : ℤ)) hk.1)]
      exact_mod_cast hk.1
    · rw [Int.toNat_le]; exact_mod_cast hk.2
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_Icc] at hk1 hk2
    have h1 : (0 : ℤ) ≤ k1 := le_trans (by exact_mod_cast Nat.zero_le a) hk1.1
    have h2 : (0 : ℤ) ≤ k2 := le_trans (by exact_mod_cast Nat.zero_le a) hk2.1
    calc k1 = ((k1.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h1).symm
      _ = ((k2.toNat : ℕ) : ℤ) := by rw [heq]
      _ = k2 := Int.toNat_of_nonneg h2
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ⟨(n : ℤ), by simp only [Finset.mem_Icc]; exact_mod_cast hn, Int.toNat_natCast n⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have h1 : (0 : ℤ) ≤ k := le_trans (by exact_mod_cast Nat.zero_le a) hk.1
    show f k = f ((k.toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg h1]

/-- Reindex a nonpositive integer interval of `ℤ` by the natural numbers. -/
private theorem sum_Icc_intNeg_eq (f : ℤ → ℝ) (a b : ℕ) (_hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (-(b : ℤ)) (-(a : ℤ)), f k = ∑ n ∈ Finset.Icc a b, f (-(n : ℤ)) := by
  refine Finset.sum_bij (fun k _ => (-k).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    have h0 : (0 : ℤ) ≤ -k := by omega
    constructor
    · rw [Int.le_toNat h0]; exact_mod_cast (show ((a : ℤ)) ≤ -k by omega)
    · rw [Int.toNat_le]; exact_mod_cast (show -k ≤ ((b : ℤ)) by omega)
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_Icc] at hk1 hk2
    have h1 : (0 : ℤ) ≤ -k1 := by omega
    have h2 : (0 : ℤ) ≤ -k2 := by omega
    have e1 := Int.toNat_of_nonneg h1
    have e2 := Int.toNat_of_nonneg h2
    calc k1 = -(-k1) := by ring
      _ = -(((-k1).toNat : ℕ) : ℤ) := by rw [e1]
      _ = -(((-k2).toNat : ℕ) : ℤ) := by rw [heq]
      _ = -(-k2) := by rw [e2]
      _ = k2 := by ring
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ⟨-(n : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]; omega
    · show ((-(-(n : ℤ))).toNat) = n
      rw [neg_neg, Int.toNat_natCast]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have h0 : (0 : ℤ) ≤ -k := by omega
    show f k = f (-(((-k).toNat : ℕ) : ℤ))
    rw [Int.toNat_of_nonneg h0, neg_neg]

/-- `∑_{n < K} f (n + 1) = ∑_{1 ≤ j ≤ K} f j`. -/
private theorem sum_range_succ_eq (f : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ Finset.range K, f (n + 1)) = ∑ j ∈ Finset.Icc 1 K, f j := by
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc (a := 1) (b := K),
    Finset.sum_Ico_add' f 0 K 1]

/-- `∑_{n < K} 1 / (n + 1) = H_K`, the `K`-th harmonic number. -/
private theorem sum_range_inv_succ (K : ℕ) :
    (∑ n ∈ Finset.range K, ((n : ℝ) + 1)⁻¹) = ∑ j ∈ Finset.Icc 1 K, (j : ℝ)⁻¹ := by
  rw [← sum_range_succ_eq (fun j : ℕ => (j : ℝ)⁻¹) K]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  push_cast
  ring

/-- The finite harmonic sum is at most `1 + log (1 / Δ)`. -/
private theorem sum_Icc_one_inv_le (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) :
    (∑ j ∈ Finset.Icc 1 ⌊1 / Δ⌋₊, (j : ℝ)⁻¹) ≤ 1 + Real.log (1 / Δ) := by
  have hy1 : (1 : ℝ) ≤ 1 / Δ := by
    rw [one_le_div hΔ]; linarith
  have h := harmonic_floor_le_one_add_log (1 / Δ) hy1
  have heq : (harmonic ⌊1 / Δ⌋₊ : ℝ) = ∑ j ∈ Finset.Icc 1 ⌊1 / Δ⌋₊, (j : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← heq]
  exact h

/-- The coefficient weight summed over the first `H` positive frequencies: at most
`1 + log (1 / Δ)` from the harmonic part and at most `2` from the tail beyond `|h| = 1 / Δ`. -/
private theorem sqW_range_sum_le (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (H : ℕ) :
    (∑ n ∈ Finset.range H, sqW Δ ((n : ℤ) + 1)) ≤ 3 * (1 + Real.log (1 / Δ)) := by
  have hy0 : (0 : ℝ) < 1 / Δ := by positivity
  have hy4 : (4 : ℝ) ≤ 1 / Δ := by
    rw [le_div_iff₀ hΔ]; linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (1 / Δ) := by
    have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp.le
      _ ≤ Real.log (1 / Δ) := Real.log_le_log (by norm_num) hy4
  set m : ℕ := ⌊1 / Δ⌋₊ with hm
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ 1 / Δ := by rw [one_le_div hΔ]; linarith
    rw [hm]
    exact Nat.le_floor (by exact_mod_cast h1)
  have hmy : (m : ℝ) ≤ 1 / Δ := by rw [hm]; exact Nat.floor_le hy0.le
  have hmy' : 1 / Δ < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hne : ∀ n : ℕ, ((n : ℤ) + 1) ≠ 0 := by
    intro n h
    have hc : ((((n : ℤ) + 1 : ℤ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [h] at hc
    push_cast at hc
    linarith
  have hcast : ∀ n : ℕ, ((((n : ℤ) + 1 : ℤ)) : ℝ) = (n : ℝ) + 1 := by
    intro n; push_cast; ring
  have hsmall : ∀ n : ℕ, (n : ℝ) + 1 ≤ 1 / Δ →
      sqW Δ ((n : ℤ) + 1) ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n _
    refine le_trans (sqW_le_inv_abs (hne n)) ?_
    rw [hcast, abs_of_nonneg (by positivity)]
    exact le_of_eq (one_div _)
  have hbig : ∀ n : ℕ, 1 / Δ ≤ (n : ℝ) + 1 →
      sqW Δ ((n : ℤ) + 1) ≤ (Δ * ((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro n _
    refine le_trans (sqW_le_inv_sq (hne n)) ?_
    rw [hcast]
    exact le_of_eq (one_div _)
  rcases le_total H m with hHm | hmH
  · calc (∑ n ∈ Finset.range H, sqW Δ ((n : ℤ) + 1))
        ≤ ∑ n ∈ Finset.range H, ((n : ℝ) + 1)⁻¹ := by
          refine Finset.sum_le_sum (fun n hn => hsmall n ?_)
          rw [Finset.mem_range] at hn
          have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
            have : n + 1 ≤ m := by omega
            exact_mod_cast this
          linarith
      _ = ∑ j ∈ Finset.Icc 1 H, (j : ℝ)⁻¹ := sum_range_inv_succ H
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
          exact Finset.Icc_subset_Icc_right hHm
      _ ≤ 1 + Real.log (1 / Δ) := by
          rw [hm]; exact sum_Icc_one_inv_le hΔ hΔ4
      _ ≤ 3 * (1 + Real.log (1 / Δ)) := by linarith
  · have hsplit : Finset.range H = Finset.range m ∪ Finset.Ico m H := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hmH]
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m H) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico] at hx'
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : (∑ n ∈ Finset.range m, sqW Δ ((n : ℤ) + 1)) ≤ 1 + Real.log (1 / Δ) := by
      calc (∑ n ∈ Finset.range m, sqW Δ ((n : ℤ) + 1))
          ≤ ∑ n ∈ Finset.range m, ((n : ℝ) + 1)⁻¹ := by
            refine Finset.sum_le_sum (fun n hn => hsmall n ?_)
            rw [Finset.mem_range] at hn
            have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
              have : n + 1 ≤ m := by omega
              exact_mod_cast this
            linarith
        _ = ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ := sum_range_inv_succ m
        _ ≤ 1 + Real.log (1 / Δ) := by rw [hm]; exact sum_Icc_one_inv_le hΔ hΔ4
    have hpart2 : (∑ n ∈ Finset.Ico m H, sqW Δ ((n : ℤ) + 1)) ≤ 2 := by
      have h1 : (∑ n ∈ Finset.Ico m H, sqW Δ ((n : ℤ) + 1))
          ≤ ∑ n ∈ Finset.Ico m H, (Δ * ((n : ℝ) + 1) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum (fun n hn => hbig n ?_)
        rw [Finset.mem_Ico] at hn
        have h2 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        linarith
      have h2 : (∑ n ∈ Finset.Ico m H, (Δ * ((n : ℝ) + 1) ^ 2)⁻¹)
          = (1 / Δ) * ∑ n ∈ Finset.Ico m H, ((((n : ℤ) + 1 : ℤ)) : ℝ)⁻¹ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [hcast, mul_inv, ← inv_pow, one_div]
      have h3 : (∑ n ∈ Finset.Ico m H, ((((n : ℤ) + 1 : ℤ)) : ℝ)⁻¹ ^ 2)
          = ∑ j ∈ Finset.Icc (m + 1) H, ((j : ℝ) ^ 2)⁻¹ := by
        have hstep : ∀ n : ℕ, ((((n : ℤ) + 1 : ℤ)) : ℝ)⁻¹ ^ 2
            = (((((n + 1 : ℕ)) : ℤ) : ℝ))⁻¹ ^ 2 := by
          intro n; push_cast; ring_nf
        simp only [hstep]
        rw [Finset.sum_Ico_add' (fun x : ℕ => ((((x : ℤ)) : ℝ))⁻¹ ^ 2) m H 1,
          Finset.Ico_add_one_right_eq_Icc]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [inv_pow]
        push_cast
        rfl
      have h4 : (∑ j ∈ Finset.Icc (m + 1) H, ((j : ℝ) ^ 2)⁻¹) ≤ (m : ℝ)⁻¹ := by
        rw [Finset.Icc_add_one_left_eq_Ioc]
        refine le_trans (sum_Ioc_inv_sq_le_sub (k := m) (n := H) (by omega) hmH) ?_
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg H))
      have h5 : (1 / Δ) * (m : ℝ)⁻¹ ≤ 2 := by
        have h6 : (1 / 2) * (1 / Δ) ≤ (m : ℝ) := by linarith
        calc (1 / Δ) * (m : ℝ)⁻¹ ≤ (1 / Δ) * ((1 / 2) * (1 / Δ))⁻¹ := by gcongr
          _ = 2 := by
              rw [mul_inv]
              field_simp
      rw [h2, h3] at h1
      have h7 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / Δ by positivity)
      have h8 : (∑ n ∈ Finset.Ico m H, sqW Δ ((n : ℤ) + 1)) ≤ 2 := by linarith
      linarith
    linarith

/-- The coefficient weight summed over `[-H, H]`: at most `8 (1 + log (1 / Δ))`. -/
private theorem sqW_Icc_sum_le (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (H : ℕ) (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), sqW Δ h) ≤ 8 * (1 + Real.log (1 / Δ)) := by
  have hpos : (∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), sqW Δ h)
      = ∑ n ∈ Finset.Icc 1 H, sqW Δ (n : ℤ) :=
    sum_Icc_intCast_eq (fun h => sqW Δ h) 1 H hH
  have hneg : (∑ h ∈ Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)), sqW Δ h)
      = ∑ n ∈ Finset.Icc 1 H, sqW Δ (n : ℤ) := by
    rw [sum_Icc_intNeg_eq (fun h => sqW Δ h) 1 H hH]
    exact Finset.sum_congr rfl (fun n _ => sqW_neg Δ (n : ℤ))
  have hrange : (∑ n ∈ Finset.Icc 1 H, sqW Δ (n : ℤ))
      = ∑ n ∈ Finset.range H, sqW Δ ((n : ℤ) + 1) := by
    rw [← sum_range_succ_eq (fun j : ℕ => sqW Δ (j : ℤ)) H]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 1
  have hsplit : Finset.Icc (-(H : ℤ)) (H : ℤ)
      = insert 0 (Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)) ∪ Finset.Icc (1 : ℤ) (H : ℤ)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)))
      (Finset.Icc (1 : ℤ) (H : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    omega
  have h0 : (0 : ℤ) ∉ Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)) ∪ Finset.Icc (1 : ℤ) (H : ℤ) := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsq0 : sqW Δ 0 = 1 := by simp [sqW]
  have hlog0 : (0 : ℝ) ≤ Real.log (1 / Δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hΔ]; linarith
  have hr := sqW_range_sum_le Δ hΔ hΔ4 H
  rw [hsplit, Finset.sum_insert h0, Finset.sum_union hdisj, hneg, hpos, hrange, hsq0]
  linarith

/-- The tail of the coefficient weight beyond `[-H, H]`: at most `2 / (Δ H)`. -/
private theorem sqW_tail_sum_le (Δ : ℝ) (hΔ : 0 < Δ) (H : ℕ) (hH : 1 ≤ H) (S : Finset ℤ)
    (hS : Disjoint S (Finset.Icc (-(H : ℤ)) (H : ℤ))) :
    (∑ h ∈ S, sqW Δ h) ≤ 8 / (Δ * H) := by
  have hH0 : (0 : ℕ) < H := hH
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH0
  have hcent : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have h0S : ∀ h ∈ S, h ≠ 0 := by
    intro h hh h0
    rw [h0] at hh
    exact Finset.disjoint_left.mp hS hh hcent
  set M : ℕ := max (S.sup (fun h : ℤ => h.natAbs)) (H + 1) with hM
  have hHM : H + 1 ≤ M := le_max_right _ _
  have hle : ∀ h ∈ S, h.natAbs ≤ M := fun h hh =>
    le_trans (Finset.le_sup hh) (le_max_left _ _)
  have hmem : ∀ h ∈ S,
      h ∈ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)) := by
    intro h hh
    have hnot : h ∉ Finset.Icc (-(H : ℤ)) (H : ℤ) := fun hc =>
      Finset.disjoint_left.mp hS hh hc
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : (h.natAbs : ℤ) = |h| := Int.natCast_natAbs h
    have hup : |h| ≤ (M : ℤ) := by rw [← habs]; exact_mod_cast hle h hh
    have hb := abs_le.mp hup
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rcases hnot with h1 | h1
    · right
      constructor
      · omega
      · omega
    · left
      constructor
      · omega
      · omega
  have hsumdiff : (∑ h ∈ S, (Δ * (h : ℝ) ^ 2)⁻¹)
      = (1 / Δ) * ∑ h ∈ S, (((h : ℝ) ^ 2))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [mul_inv]
    ring
  have hnonneg : ∀ h ∈ (Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪
      Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ))), h ∉ S → 0 ≤ (((h : ℝ) ^ 2))⁻¹ :=
    fun h _ _ => by positivity
  have hsubset : S ⊆ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪
      Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)) := fun h hh => hmem h hh
  have hpos_eq : (∑ h ∈ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ), (((h : ℝ) ^ 2))⁻¹)
      = ∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹ :=
    sum_Icc_intCast_eq (fun h => (((h : ℝ) ^ 2))⁻¹) (H + 1) M hHM
  have hneg_eq : (∑ h ∈ Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)), (((h : ℝ) ^ 2))⁻¹)
      = ∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹ := by
    rw [sum_Icc_intNeg_eq (fun h => (((h : ℝ) ^ 2))⁻¹) (H + 1) M hHM]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast
    ring
  have htail : (∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹) ≤ (H : ℝ)⁻¹ := by
    rw [Finset.Icc_add_one_left_eq_Ioc]
    refine le_trans (sum_Ioc_inv_sq_le_sub (k := H) (n := M) (by omega) (by omega)) ?_
    exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
  calc (∑ h ∈ S, sqW Δ h)
      ≤ ∑ h ∈ S, (Δ * (h : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum (fun h hh => by
          simpa only [one_div] using sqW_le_inv_sq (Δ := Δ) (h0S h hh))
    _ = (1 / Δ) * ∑ h ∈ S, (((h : ℝ) ^ 2))⁻¹ := hsumdiff
    _ ≤ (1 / Δ) * ∑ h ∈ (Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪
          Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ))), (((h : ℝ) ^ 2))⁻¹ := by
        have h6 := Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (1 / Δ) * ((∑ h ∈ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ), (((h : ℝ) ^ 2))⁻¹)
          + ∑ h ∈ Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)), (((h : ℝ) ^ 2))⁻¹) := by
        rw [Finset.sum_union (show Disjoint (Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ))
          (Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ))) from by
            rw [Finset.disjoint_left]
            intro x hx hx'
            simp only [Finset.mem_Icc] at hx hx'
            omega)]
    _ = (1 / Δ) * (2 * ∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹) := by
        rw [hpos_eq, hneg_eq]; ring
    _ ≤ (1 / Δ) * (2 * (H : ℝ)⁻¹) := by gcongr
    _ = 2 / (Δ * (H : ℝ)) := by field_simp
    _ ≤ 8 / (Δ * (H : ℝ)) := by gcongr; norm_num

/-- LEAF: the two elementary sums of the weight `sqW`. Class EASY. For `0 < Δ ≤ 1 / 4` and
`H ≥ 1`, the sum over `|h| ≤ H` is at most `C (1 + log (1 / Δ))`, splitting at `|h| = 1 / Δ`,
and the sum over any finite set of integers disjoint from `[-H, H]` is at most `C / (Δ H)`. -/
theorem leaf_square_wave_weight_sums :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h) ≤ C * (1 + Real.log (1 / Δ)) ∧
      ∀ S : Finset ℤ, Disjoint S (Finset.Icc (-(H : ℤ)) H) →
        (∑ h ∈ S, sqW Δ h) ≤ C / (Δ * H) := by
  refine ⟨8, by norm_num, fun Δ hΔ hΔ4 H hH => ⟨?_, ?_⟩⟩
  · exact sqW_Icc_sum_le Δ hΔ hΔ4 H hH
  · exact sqW_tail_sum_le Δ hΔ H hH

private theorem eC_norm_sw (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Proved: the tail of a convergent series past a finite set `I` is bounded by any bound on
the norms over finite sets disjoint from `I`. -/
theorem norm_sub_partial_le_of_hasSum_sw {g : ℤ → ℂ} {T : ℂ} (hg : HasSum g T) (I : Finset ℤ)
    (B : ℝ) (hB : ∀ S : Finset ℤ, Disjoint S I → (∑ h ∈ S, ‖g h‖) ≤ B) :
    ‖T - ∑ h ∈ I, g h‖ ≤ B := by
  have ht : Filter.Tendsto (fun s : Finset ℤ => ‖(∑ h ∈ s, g h) - ∑ h ∈ I, g h‖)
      Filter.atTop (nhds ‖T - ∑ h ∈ I, g h‖) :=
    ((hg.sub_const (∑ h ∈ I, g h))).norm
  refine le_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop I] with s hs
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (hB _ Finset.sdiff_disjoint)

/-- Proved: `leaf_square_wave_trig_approx` verbatim, CONDITIONAL ON
`leaf_smoothed_square_wave_series` and `leaf_square_wave_weight_sums`. -/
theorem leaf_square_wave_trig_approx_of_split :
    ∃ A : ℝ, 0 < A ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      ∃ c : ℤ → ℂ, (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ x : ℝ, Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ →
          ‖(-1 : ℂ) ^ ⌊x⌋ - ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)‖
            ≤ A / (Δ * H) := by
  obtain ⟨C1, hC1, hser⟩ := leaf_smoothed_square_wave_series
  obtain ⟨C2, hC2, hsum⟩ := leaf_square_wave_weight_sums
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun Δ hΔ hΔ4 H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser Δ hΔ hΔ4
  obtain ⟨hs1, hs2⟩ := hsum Δ hΔ hΔ4 H hH
  refine ⟨c, ?_, fun x hx1 hx2 => ?_⟩
  · calc (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖)
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C1 * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h := by rw [Finset.mul_sum]
      _ ≤ C1 * (C2 * (1 + Real.log (1 / Δ))) := mul_le_mul_of_nonneg_left hs1 hC1.le
      _ = C1 * C2 * (1 + Real.log (1 / Δ)) := by ring
  obtain ⟨T, hTeq, hTs⟩ := hx x
  rw [← hTeq hx1 hx2]
  refine norm_sub_partial_le_of_hasSum_sw hTs _ _ (fun S hS => ?_)
  calc (∑ h ∈ S, ‖c h * eC ((h : ℝ) / 2 * x)‖)
      = ∑ h ∈ S, ‖c h‖ := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [norm_mul, eC_norm_sw, mul_one]
    _ ≤ ∑ h ∈ S, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
    _ = C1 * ∑ h ∈ S, sqW Δ h := by rw [Finset.mul_sum]
    _ ≤ C1 * (C2 / (Δ * H)) := mul_le_mul_of_nonneg_left (hs2 S hS) hC1.le
    _ = C1 * C2 / (Δ * H) := by ring

end LeanLab.ExceptionalSet.U1539

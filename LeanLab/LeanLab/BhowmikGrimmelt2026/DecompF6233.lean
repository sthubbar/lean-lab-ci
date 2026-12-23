/-
Split of `zero_mode_large_frequency508_F1255`. The large frequency regime `1 ≤ |β| X`
adds a square-root frequency factor. Each LEAF carries one open input; the assembly
`zero_mode_large_frequency508_F1255_F6233` restates the sealed estimate and uses no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.DecompF1255
import LeanLab.BhowmikGrimmelt2026.AbelLargeFrequency902

namespace LeanLab.BhowmikGrimmelt2026

/-- The norm of a natural number raised to a complex power of positive real part. -/
private theorem norm_natCast_cpow_F6233 {ρ : ℂ} (hρ0 : 0 < ρ.re) (n : ℕ) :
    ‖(n : ℂ) ^ ρ‖ = (n : ℝ) ^ ρ.re := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Nat.cast_zero, Complex.zero_cpow hρne]
    simpa using (Real.zero_rpow (ne_of_gt hρ0)).symm
  · rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]

/-- The phase increment of one step factors the frequency out. -/
private theorem ee_shift_F6233 (n : ℕ) (β : ℝ) :
    ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β) =
      ee ((n : ℝ) * β) * (ee β - 1) := by
  rw [show (((n + 1 : ℕ) : ℝ) * β) = (n : ℝ) * β + β by push_cast; ring, ee_add150]
  ring

/-- LEAF: The Abel form identity for the zero mode expression. -/
theorem LEAF_abel_form_F6233 {ρ : ℂ} (hρ : ρ ≠ 0) (X : ℕ) (β : ℝ) :
    (X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)) =
      ((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ := by
  have hsum : ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
        (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)) =
      (ee β - 1) * (∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ee_shift_F6233 n β]
    ring
  rw [hsum]
  ring

/-- LEAF: The norm of the sum ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)
is bounded by X * X ^ ρ.re. -/
theorem LEAF_sum_norm_bound_F6233 {ρ : ℂ} (hρ0 : 0 < ρ.re) (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤ (X : ℝ) * (X : ℝ) ^ ρ.re := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.range X,
      ‖(n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤ (X : ℝ) ^ ρ.re := by
    intro n hn
    rw [norm_mul, norm_ee150, mul_one, norm_natCast_cpow_F6233 hρ0]
    exact Real.rpow_le_rpow (Nat.cast_nonneg n)
      (by exact_mod_cast (Finset.mem_range.mp hn).le) hρ0.le
  refine (Finset.sum_le_sum hterm).trans ?_
  simp

/-- LEAF: The norm of the first term ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β)‖ = X ^ ρ.re. -/
theorem LEAF_first_term_norm_F6233 {ρ : ℂ} (hρ0 : 0 < ρ.re) (X : ℕ) (β : ℝ) :
    ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β)‖ = (X : ℝ) ^ ρ.re := by
  rw [norm_mul, norm_ee150, mul_one, norm_natCast_cpow_F6233 hρ0]

/-- LEAF: The norm of the phase difference ‖ee β - 1‖ ≤ 2 * Real.pi * |β|. -/
theorem LEAF_phase_diff_bound_F6233 (β : ℝ) :
    ‖ee β - 1‖ ≤ 2 * Real.pi * |β| :=
  norm_ee_sub_one_le502 β

/-- The additive character of an integer is one. -/
private theorem ee_int_F6233 (k : ℤ) : ee ((k : ℝ)) = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)
      = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- `ee (n β)` depends on `β` only modulo one. -/
private theorem ee_nat_mod_int_F6233 (n : ℕ) (β : ℝ) (k : ℤ) :
    ee ((n : ℝ) * (β - (k : ℝ))) = ee ((n : ℝ) * β) := by
  have h : (n : ℝ) * β = (n : ℝ) * (β - (k : ℝ)) + (((n : ℤ) * k : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, ee_add150, ee_int_F6233, mul_one]

/-- Summation by parts: the Abel numerator of one zero mode is the sum of the first
differences `n ^ ρ - (n - 1) ^ ρ` against the unshifted phase.  This is the form every
sharp large-frequency bound starts from; with it, a real `ρ` gives the numerator bound by
telescoping, and the remaining content is the oscillating case. -/
private theorem abel_diff_F6233 {ρ : ℂ} (hρ : ρ ≠ 0) (X : ℕ) (β : ℝ) :
    (X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)) =
      ∑ n ∈ Finset.range X, (((n + 1 : ℕ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) *
        ee (((n + 1 : ℕ) : ℝ) * β) := by
  induction X with
  | zero => simp [Complex.zero_cpow hρ]
  | succ X ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast at ih ⊢
      linear_combination ih

/-- `LEAF_numerator_bound_large_F6233` in the regime where the frequency reduces modulo one
to `|β'| X ≤ 1`.  Then the trivial termwise bound already gives `(1 + 2π) X ^ ρ.re`, which is
below `8 X ^ ρ.re` and hence below the claimed bound because `√ (|β| X) ≥ 1`.
The remaining regime is `1 ≤ |β'| X` with `|β'| ≤ 1 / 2`, where a cancellation estimate is
needed. -/
private theorem numerator_bound_small_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ))
    (k : ℤ) (hβ' : |β - (k : ℝ)| * (X : ℝ) ≤ 1) :
    ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤
      8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) := by
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hσ0 : (0 : ℝ) ≤ (X : ℝ) ^ ρ.re := Real.rpow_nonneg (by linarith) _
  have hs1 : (1 : ℝ) ≤ Real.sqrt (|β| * (X : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hπ : (1 : ℝ) + 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_d2]
  have heeβ : ee β = ee (β - (k : ℝ)) := by
    conv_lhs => rw [show β = (β - (k : ℝ)) + (k : ℝ) by ring]
    rw [ee_add150, ee_int_F6233, mul_one]
  have hsum : ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β) =
      ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * (β - (k : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ee_nat_mod_int_F6233 n β k]
  have hXterm : ee ((X : ℝ) * β) = ee ((X : ℝ) * (β - (k : ℝ))) := by
    rw [← ee_nat_mod_int_F6233 X β k]
  rw [hsum, heeβ, hXterm]
  have h1 : ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * (β - (k : ℝ)))‖ = (X : ℝ) ^ ρ.re :=
    LEAF_first_term_norm_F6233 hρ0 X (β - (k : ℝ))
  have h2 : ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * (β - (k : ℝ)))‖
      ≤ (X : ℝ) * (X : ℝ) ^ ρ.re :=
    LEAF_sum_norm_bound_F6233 hρ0 X (β - (k : ℝ))
  have h3 : ‖(ee (β - (k : ℝ)) - 1) *
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * (β - (k : ℝ)))‖
      ≤ 2 * Real.pi * |β - (k : ℝ)| * ((X : ℝ) * (X : ℝ) ^ ρ.re) := by
    rw [norm_mul]
    refine mul_le_mul (norm_ee_sub_one_le502 _) h2 (norm_nonneg _) (by positivity)
  have hβk : 2 * Real.pi * |β - (k : ℝ)| * (X : ℝ) ≤ 2 * Real.pi := by
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith [hβ', Real.pi_pos]
  calc ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * (β - (k : ℝ))) -
        (ee (β - (k : ℝ)) - 1) *
          ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * (β - (k : ℝ)))‖
      ≤ ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * (β - (k : ℝ)))‖ +
        ‖(ee (β - (k : ℝ)) - 1) *
          ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * (β - (k : ℝ)))‖ :=
        norm_sub_le _ _
    _ ≤ (X : ℝ) ^ ρ.re + 2 * Real.pi * |β - (k : ℝ)| * ((X : ℝ) * (X : ℝ) ^ ρ.re) := by
        rw [h1]; linarith
    _ = (1 + 2 * Real.pi * |β - (k : ℝ)| * (X : ℝ)) * (X : ℝ) ^ ρ.re := by ring
    _ ≤ (1 + 2 * Real.pi) * (X : ℝ) ^ ρ.re := by
        refine mul_le_mul_of_nonneg_right ?_ hσ0
        linarith
    _ ≤ 8 * (X : ℝ) ^ ρ.re := mul_le_mul_of_nonneg_right hπ hσ0
    _ ≤ 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) := by
        calc (8 : ℝ) * (X : ℝ) ^ ρ.re = 8 * (X : ℝ) ^ ρ.re * 1 := by ring
          _ ≤ 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hs1 (by positivity)

/-- LEAF: Combined numerator bound for large frequency. The norm of
(X : ℂ) ^ ρ * ee ((X : ℝ) * β) - (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)
is at most 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * X). -/
theorem LEAF_numerator_bound_large_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤
      8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) := by
  sorry

/-- LEAF: The final bound after dividing by ‖ρ‖ and using X ^ ρ.re ≤ X ^ Θ. -/
theorem LEAF_final_bound_large_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) (hρne : ρ ≠ 0) :
    ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖ ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  have hnum := LEAF_numerator_bound_large_F6233 hΘ1 hX hρ0 hρΘ hβ
  have hd : (0 : ℝ) < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXσΘ : (X : ℝ) ^ ρ.re ≤ (X : ℝ) ^ Θ :=
    Real.rpow_le_rpow_of_exponent_le hXr hρΘ
  have hs : (0 : ℝ) ≤ Real.sqrt (|β| * (X : ℝ)) := Real.sqrt_nonneg _
  have hstep : (8 : ℝ) * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) ≤
      8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hXσΘ hs
    calc (8 : ℝ) * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))
        = 8 * ((X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))) := by ring
      _ ≤ 8 * ((X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ))) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) := by ring
  calc ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖
      = ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ / ‖ρ‖ :=
        norm_div _ _
    _ ≤ 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) / ‖ρ‖ :=
        div_le_div_of_nonneg_right hnum hd.le
    _ ≤ 8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) / ‖ρ‖ :=
        div_le_div_of_nonneg_right hstep hd.le
    _ = 8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by ring

/-- Assembly theorem: restates `zero_mode_large_frequency508_F1255` with no sorry. -/
theorem zero_mode_large_frequency508_F1255_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  have h₁ : (X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
      ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
        (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)) =
      ((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ := by
    apply LEAF_abel_form_F6233 hρne X β
  rw [h₁]
  have h₂ : ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
      (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖ ≤
    8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
    apply LEAF_final_bound_large_F6233 hΘ1 hX hρ0 hρΘ hβ hρne
  exact h₂

/-- `LEAF_numerator_bound_large_F6233` is false: it implies the unrestricted large frequency
bound refuted by `not_zero_mode_large_frequency902` at `X = 139`, `β = 1/2`, `Θ = 1/2`,
`ρ = 1/2 + (6383429 / 4) * I`. -/
theorem not_LEAF_numerator_bound_large_F6233_t11990 :
    ¬ (∀ {Θ : ℝ}, 1 / 2 ≤ Θ → ∀ {X : ℕ}, 1 ≤ X →
      ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ Θ → ∀ {β : ℝ}, 1 ≤ |β| * (X : ℝ) →
        ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
            (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤
          8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))) := by
  intro h
  refine not_zero_mode_large_frequency902 fun {Θ} hΘ1 {X} hX {ρ} hρ0 hρΘ {β} hβ => ?_
  have hρne : ρ ≠ 0 := by
    intro h0
    rw [h0] at hρ0
    simp at hρ0
  rw [LEAF_abel_form_F6233 hρne X β]
  have hnum := h hΘ1 hX hρ0 hρΘ hβ
  have hd : (0 : ℝ) < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXσΘ : (X : ℝ) ^ ρ.re ≤ (X : ℝ) ^ Θ :=
    Real.rpow_le_rpow_of_exponent_le hXr hρΘ
  have hs : (0 : ℝ) ≤ Real.sqrt (|β| * (X : ℝ)) := Real.sqrt_nonneg _
  have hstep : (8 : ℝ) * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) ≤
      8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hXσΘ hs
    calc (8 : ℝ) * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))
        = 8 * ((X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))) := by ring
      _ ≤ 8 * ((X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) := by ring
  calc ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖
      = ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ / ‖ρ‖ :=
        norm_div _ _
    _ ≤ 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) / ‖ρ‖ :=
        div_le_div_of_nonneg_right hnum hd.le
    _ ≤ 8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) / ‖ρ‖ :=
        div_le_div_of_nonneg_right hstep hd.le
    _ = 8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by ring

end LeanLab.BhowmikGrimmelt2026
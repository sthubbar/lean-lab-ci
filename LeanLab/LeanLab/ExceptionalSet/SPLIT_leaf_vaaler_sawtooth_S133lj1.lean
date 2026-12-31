import LeanLab.ExceptionalSet.SPLIT_leaf_vaaler_sawtooth_S133base
import LeanLab.ExceptionalSet.VaalerCoeffNatAbs940
import LeanLab.ExceptionalSet.Feed1122p3_S133_vaaler_lj1

/-!
Split of `leaf_vaaler_sawtooth_S133lj1` into a coefficient norm bound, a Fourier
identity for the explicit Vaaler trigonometric polynomial, and its pointwise
error estimate. The assembly theorem below recovers the target statement
character for character from the three leaves. AI wrote the Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553c

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)

/-- LEAF: coefficient norm bound for the explicit Vaaler polynomial
coefficients on the range `|m| ≤ H`. This is the step that produces a
sequence bounded by one on the whole index range. -/
theorem leaf_vaaler_coeff_bound_S133lj1 (H : ℕ) (hH : 1 ≤ H) :
    ∀ m ∈ Finset.Icc (-(H : ℤ)) H,
      ‖(if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1))))‖ ≤ 1 := by
  exact LeanLab.ExceptionalSet.Decomp553b.vaaler_coeff_bound_natAbs940 H hH

private theorem sum_Icc_symm_z6r2q (H : ℕ) (f : ℤ → ℂ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f m) =
      f 0 + ∑ j ∈ Finset.Icc (1 : ℕ) H, (f (j : ℤ) + f (-(j : ℤ))) := by
  induction H with
  | zero => simp
  | succ H ih =>
      have hset : Finset.Icc (-(((H + 1 : ℕ) : ℤ))) (((H + 1 : ℕ) : ℤ)) =
          insert (-(((H + 1 : ℕ) : ℤ))) (insert (((H + 1 : ℕ) : ℤ))
            (Finset.Icc (-(H : ℤ)) (H : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1 : (-(((H + 1 : ℕ) : ℤ))) ∉ insert (((H + 1 : ℕ) : ℤ))
            (Finset.Icc (-(H : ℤ)) (H : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have h2 : (((H + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih]
      rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ H + 1)]
      push_cast
      ring

private theorem re_eC_z6r2q (x : ℝ) : (eC x).re = Real.cos (2 * Real.pi * x) := by
  simp only [eC]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- Bridge: the real part of the weighted symmetric exponential sum is the cosine
Fejer kernel expression. -/
private theorem K_re_eq_z6r2q (H : ℕ) (u : ℝ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
      ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u)).re
      = 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
          (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u) := by
  let f : ℤ → ℂ := fun m =>
    ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * u)
  change (∑ m ∈ Finset.Icc (-(H : ℤ)) H, f m).re = _
  rw [sum_Icc_symm_z6r2q H f, Complex.add_re, Complex.re_sum]
  have h0 : (f 0).re = 1 := by
    dsimp only [f]
    have hc : ((1 - |((0 : ℤ) : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) = 1 := by norm_num
    rw [hc]
    have he0 : eC (((0 : ℤ) : ℝ) * u) = 1 := by
      rw [show ((0 : ℤ) : ℝ) * u = 0 by ring]
      simp [eC]
    rw [he0, one_mul]
    simp
  rw [h0]
  have hp : ∀ j ∈ Finset.Icc (1 : ℕ) H,
      (f (j : ℤ) + f (-(j : ℤ))).re =
        2 * ((1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * u)) := by
    intro j hj
    rw [Complex.add_re]
    dsimp only [f]
    have hjR : ((j : ℤ) : ℝ) = (j : ℝ) := by push_cast; ring
    have hjnegR : ((-(j : ℤ) : ℤ) : ℝ) = -(j : ℝ) := by push_cast; ring
    rw [hjR, hjnegR]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.zero_le j)
    rw [abs_of_nonneg hj0, abs_neg, abs_of_nonneg hj0]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, re_eC_z6r2q,
      zero_mul, sub_zero]
    have harg : 2 * Real.pi * (-(j : ℝ) * u) = -(2 * Real.pi * (j : ℝ) * u) := by ring
    rw [harg, Real.cos_neg]
    push_cast
    ring
  rw [Finset.sum_congr rfl hp, Finset.mul_sum]

/-- The target coefficient formula agrees with the base coefficient formula on `[-H, H]`. -/
private theorem coeff_eq_z6r2q (H : ℕ) (hH : 1 ≤ H) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(H : ℤ)) H) :
    (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1))))
    = (if m = 0 then (0 : ℂ) else if |(m : ℝ)| ≤ (H : ℝ) then (Complex.I / (2 * ((H : ℂ) + 1))) * (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) * (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ) + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) / (2 * (Real.pi : ℂ) * ((H : ℂ) + 1)) else (0 : ℂ)) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  have hmabs : |(m : ℝ)| ≤ (H : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  by_cases hz : m = 0
  · simp [hz]
  rw [ite_eq_right hz, ite_eq_right hz, ite_eq_left hmabs]
  have hHr : (H : ℝ) + 1 ≠ 0 := by positivity
  have hHc : (H : ℂ) + 1 ≠ 0 := by exact_mod_cast hHr
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hnat : ((Int.natAbs m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hshift :
      ((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)
        = if (0 : ℤ) < m then (2 : ℝ) else -2 := by
    simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_sub, Int.cast_one]
    by_cases hmpos : (0 : ℤ) < m
    · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
      rw [if_pos hmpos, abs_of_nonneg (by linarith : (0 : ℝ) <= (m : ℝ) + 1),
        abs_of_nonneg (by linarith : (0 : ℝ) <= (m : ℝ) - 1)]
      ring
    · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ (-1 : ℤ) by omega)
      rw [if_neg hmpos, abs_of_nonpos (by linarith : (m : ℝ) + 1 ≤ 0),
        abs_of_nonpos (by linarith : (m : ℝ) - 1 ≤ 0)]
      ring
  rw [hnat]
  have hshiftC :
      (((Int.natAbs (m + 1) : ℕ) : ℂ) - ((Int.natAbs (m - 1) : ℕ) : ℂ))
        = if (0 : ℤ) < m then (2 : ℂ) else (-2 : ℂ) := by
    have hh := congrArg Complex.ofReal hshift
    push_cast at hh
    rw [show (((if (0 : ℤ) < m then (2 : ℝ) else (-2 : ℝ) : ℝ) : ℂ))
        = (if (0 : ℤ) < m then (2 : ℂ) else (-2 : ℂ)) by split_ifs <;> norm_num] at hh
    exact hh
  push_cast
  rw [hshiftC]
  by_cases hmpos : (0 : ℤ) < m <;> simp only [hmpos, ite_true, ite_false]
  all_goals
    field_simp [hHc, hπc]
    ring

/-- LEAF: Fourier identity expressing the degree `H` exponential sum with
the explicit coefficients as the Vaaler polynomial written with Fejer
kernels at the shifted points `k/(H+1)`. This is the algebraic expansion
step converting the coefficient sum into the cosine expression. -/
theorem leaf_vaaler_identity_S133lj1 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t)) =
      (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ) := by
  have hcoef : (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t))
      = (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ) else if |(m : ℝ)| ≤ (H : ℝ) then (Complex.I / (2 * ((H : ℂ) + 1))) * (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) * (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ) + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) / (2 * (Real.pi : ℂ) * ((H : ℂ) + 1)) else (0 : ℂ)) * eC ((m : ℝ) * t)) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [coeff_eq_z6r2q H hH m hm]
  rw [hcoef]
  rw [LeanLab.ExceptionalSet.Decomp553b.leaf_vaaler_poly_eq_explicit H hH t]
  rw [Complex.ofReal_inj]
  have h1 : (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (∑ m ∈ Finset.Icc (-(H : ℤ)) H, ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re)
        = ∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [K_re_eq_z6r2q H (t - (k : ℝ) / ((H : ℝ) + 1))]
  have h2 : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * t)).re
        = 1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t) :=
    K_re_eq_z6r2q H t
  rw [h1, h2]


/-- LEAF: pointwise error estimate for the explicit Vaaler polynomial
expression, bounded by the Fejer kernel divided by `2(H+1)`. This is the
one-sided approximation step for the sawtooth. -/
theorem leaf_vaaler_error_bound_S133lj1 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ)‖ ≤
      1 / (2 * ((H : ℝ) + 1)) *
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * π * j * t)) := by
  have h1 : (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
        = ∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (∑ m ∈ Finset.Icc (-(H : ℤ)) H, ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [K_re_eq_z6r2q H (t - (k : ℝ) / ((H : ℝ) + 1))]
  have h2 : (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t))
        = (∑ m ∈ Finset.Icc (-(H : ℤ)) H, ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * eC ((m : ℝ) * t)).re :=
    (K_re_eq_z6r2q H t).symm
  rw [h1]
  conv_lhs => rw [h2]
  rw [LeanLab.ExceptionalSet.Decomp553b.leaf_vaaler_fejer_identity H t]
  exact LeanLab.ExceptionalSet.Decomp553b.leaf_vaaler_error_bound H hH t


/-- Assembly: the split theorem has the target statement verbatim and follows
from the coefficient bound, Fourier identity and pointwise error bound above,
without using the target theorem. -/
theorem leaf_vaaler_sawtooth_S133lj1_split : ∀ H : ℕ, 1 ≤ H →
    ∃ v : ℤ → ℂ, (∀ m, ‖v m‖ ≤ 1) ∧ ∀ t : ℝ,
      ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - ∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)‖ ≤
        1 / (2 * ((H : ℝ) + 1)) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * π * j * t)) := by
  intro H hH
  let v : ℤ → ℂ := fun m =>
    if m ∈ Finset.Icc (-(H : ℤ)) H then (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) else 0
  refine ⟨v, ?_, ?_⟩
  · intro m
    by_cases hm : m ∈ Finset.Icc (-(H : ℤ)) H
    · have hb := leaf_vaaler_coeff_bound_S133lj1 H hH m hm
      simp only [v]
      rw [if_pos hm]
      exact hb
    · simp only [v]
      rw [if_neg hm]
      simp
  · intro t
    have hid := leaf_vaaler_identity_S133lj1 H hH t
    have hV : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)) =
        (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ) := by
      have hsum : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)) =
          ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        simp only [v]
        rw [if_pos hm]
      rw [hsum]
      exact hid
    rw [hV]
    exact leaf_vaaler_error_bound_S133lj1 H hH t

end LeanLab.ExceptionalSet.Decomp553c

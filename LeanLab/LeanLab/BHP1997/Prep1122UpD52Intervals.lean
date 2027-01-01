/-
P0069 pages 43 and 44. Shared principal-tail integral estimates for the Lemma 34 blocks.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.Prep1122KeptLemma33Pieces52

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Reduction for the g-big leaf: if the one-prime coefficient c of the big part of g_m
satisfies the well-spaced block bound in the shape of `kept52_wellspaced`, then display 5.2 on
page 43 holds for it. PROVED by the same unit-block and consecutive-block summation as
`kept52_of_leaves`; the well-spaced bound is the only analytic content left. No new definition,
no existing statement changed. AI wrote the Lean code. Goldbach is open. -/
theorem upD52_gbig_of_wellspaced {ε : ℝ} (c : ℝ → ℕ → ℝ)
    (hws : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧ b ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧ b ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := hws A hA
  refine ⟨max (12 * max C 0) (max C 1), fun x hx q hq1 hqQ => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans (hx.trans' (le_max_right _ _))
  have hx1 : 1 ≤ x := (le_max_right C 1).trans (hx.trans' (le_max_right _ _))
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set Y := x ^ (11 / 20 + ε) with hYdef
  set T0 := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0def
  set T2 := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hT2def
  set Lg := Real.log x ^ (-A) with hLg
  set F : ℝ → ℝ := fun t => ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
    with hFdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL0 : 0 ≤ Lg := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hQ1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hqQ
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hT2 : 0 < T2 := by rw [hT2def]; positivity
  have hT0 : 0 ≤ T0 := (Real.exp_pos _).le
  have hFc : Continuous F := kept52_continuous ε x q (c x)
  have hF0 : ∀ t, 0 ≤ F t := fun t => sq_nonneg _
  set M := max C 0 with hM
  have hV : 0 ≤ 2 * (M * Y * Lg) := by positivity
  have hblock : ∀ a b : ℝ, a ≤ b → b - a ≤ T2 →
      ((T0 ≤ a ∧ b ≤ Y) ∨ (-Y ≤ a ∧ b ≤ -T0)) → ∫ t in a..b, F t ≤ 2 * (M * Y * Lg) := by
    intro a b hab hba hrange
    have h1 := kept52_block_le_two_wellspaced F hFc hF0 hab
      (hC x hxC q hq1 hqQ a b hab hba hrange)
    have h2 : C * Y * Lg ≤ M * Y * Lg :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY0.le) hL0
    linarith
  have hpos : ∫ t in T0..Y, F t / (T2 ^ 2 + t ^ 2) ≤ 3 * (2 * (M * Y * Lg)) / T2 ^ 2 :=
    kept52_block_sum F hFc hF0 hT0 hT2 hV fun a b ha hab hb hba =>
      hblock a b hab hba (Or.inl ⟨ha, hb⟩)
  have hneg : ∫ t in -Y..-T0, F t / (T2 ^ 2 + t ^ 2) ≤ 3 * (2 * (M * Y * Lg)) / T2 ^ 2 := by
    have hc := intervalIntegral.integral_comp_neg (a := T0) (b := Y)
      (fun t => F t / (T2 ^ 2 + t ^ 2))
    simp only [neg_sq] at hc
    rw [← hc]
    refine kept52_block_sum (fun t => F (-t)) (hFc.comp continuous_neg) (fun t => hF0 _)
      hT0 hT2 hV fun a b ha hab hb hba => ?_
    have hc2 := intervalIntegral.integral_comp_neg (a := a) (b := b) F
    rw [hc2]
    exact hblock (-b) (-a) (by linarith) (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
  have hmain : 3 * (2 * (M * Y * Lg)) / T2 ^ 2 + 3 * (2 * (M * Y * Lg)) / T2 ^ 2 =
      12 * M * (Y / T2 ^ 2) * Lg := by ring
  have hfin : 12 * M * (Y / T2 ^ 2) * Lg ≤ max (12 * M) (max C 1) * (Y / T2 ^ 2) * Lg :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hL0
  calc _ ≤ 3 * (2 * (M * Y * Lg)) / T2 ^ 2 + 3 * (2 * (M * Y * Lg)) / T2 ^ 2 :=
        add_le_add hneg hpos
    _ = 12 * M * (Y / T2 ^ 2) * Lg := hmain
    _ ≤ _ := hfin

/-- The window integrand of 5.2 is interval integrable on any range that avoids t = 0. -/
theorem upD52_intble (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0) (χ : ℕ → ℂ) (c : ℕ → ℝ)
    (T a d : ℝ) (h0 : ∀ t ∈ Set.uIcc a d, t ≠ 0) :
    IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S, (c m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) MeasureTheory.volume a d := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ (fun m hm => ?_))) 2
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hS m hm
    refine Continuous.div continuous_const (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hm0 h.1
  · exact (by fun_prop : Continuous fun t : ℝ => T ^ 2 + t ^ 2).continuousOn
  · intro t ht
    have := h0 t ht
    positivity

/-- One t range of 5.2: if b = f - g1 - g2 on S, then the window integral of b is at most
three times the sum of those of f, g1 and g2, by |u - v - w|^2 <= 3(|u|^2 + |v|^2 + |w|^2).
PROVED. -/
theorem upD52_interval (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0) (χ : ℕ → ℂ)
    (b f g1 g2 : ℕ → ℝ) (hb : ∀ m ∈ S, b m = f m - g1 m - g2 m) (T a d : ℝ) (had : a ≤ d)
    (h0 : ∀ t ∈ Set.uIcc a d, t ≠ 0) :
    (∫ t in a..d, ‖∑ m ∈ S, (b m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤
      3 * (∫ t in a..d, ‖∑ m ∈ S, (f m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      3 * (∫ t in a..d, ‖∑ m ∈ S, (g1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      3 * (∫ t in a..d, ‖∑ m ∈ S, (g2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) := by
  have If := upD52_intble S hS χ f T a d h0
  have I1 := upD52_intble S hS χ g1 T a d h0
  have I2 := upD52_intble S hS χ g2 T a d h0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (If.const_mul 3) (I1.const_mul 3),
    ← intervalIntegral.integral_add ((If.const_mul 3).add (I1.const_mul 3)) (I2.const_mul 3)]
  refine intervalIntegral.integral_mono_on had (upD52_intble S hS χ b T a d h0)
    (((If.const_mul 3).add (I1.const_mul 3)).add (I2.const_mul 3)) (fun t _ => ?_)
  have hsum : (∑ m ∈ S, (b m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (∑ m ∈ S, (f m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (∑ m ∈ S, (g1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (∑ m ∈ S, (g2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hb m hm]
    push_cast
    ring
  rw [hsum]
  set u := ∑ m ∈ S, (f m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  set v := ∑ m ∈ S, (g1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  set w := ∑ m ∈ S, (g2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  have htri : ‖u - v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    calc ‖u - v - w‖ ≤ ‖u - v‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith [norm_sub_le u v]
  have hsq : ‖u - v - w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    have h0' : 0 ≤ ‖u - v - w‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖),
      norm_nonneg u, norm_nonneg v, norm_nonneg w]
  have hd : 0 ≤ T ^ 2 + t ^ 2 := by positivity
  calc ‖u - v - w‖ ^ 2 / (T ^ 2 + t ^ 2)
      ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) / (T ^ 2 + t ^ 2) := by gcongr
    _ = 3 * (‖u‖ ^ 2 / (T ^ 2 + t ^ 2)) + 3 * (‖v‖ ^ 2 / (T ^ 2 + t ^ 2)) +
        3 * (‖w‖ ^ 2 / (T ^ 2 + t ^ 2)) := by ring

/-- A window integral of 5.2 taken with reversed limits is at most 0. PROVED. -/
theorem upD52_reversed (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t) (a d : ℝ) (hda : d ≤ a) :
    (∫ t in a..d, F t) ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hda (fun t _ => hF t)
  linarith

end LeanLab.BHP1997.DecompC165d

/-
CLOUD S5, burst fable-20261129, unit z0-harman. PROOF of the LEAF
`DQSub519Principal.leaf_harman_mean_z0` of `DQSub519PrincipalSplit.lean`.
Source: P0069 Baker Harman Pintz 1997, page 44, the display after 5.4, "by a variant of [8],
Lemma 2" plus the kernel bound, rerun on page 52 for the principal character at
`z0 = 1/T0^2` with `T2` replaced by `T0^2`.

Steps:
* `mellin_mean_value_interval_z0`: the variant of Harman 1982 Lemma 2 on an arbitrary `t`
  interval `[lo, hi]`, from the PROVED `S72MellinMV.mellin_mean_value_of_leaves` on `[-T, T]`
  by the shift `t = c + u`, `c` the midpoint, and `|y^(ic)| = 1`;
* `tail_mean_generic`: the mean square of the Perron integral over `T ≤ |t| ≤ Y` for any
  continuous `G` and `z = 1/T^2`, with `DQLeaf518HarmanLemma2S129.diff_factor` and the kernel
  bound `DQLeaf518Split.lemma29_ineq_six` at height `T^2`;
* `leaf_harman_mean_z0_closed`: exactly the type of `leaf_harman_mean_z0`, threshold
  `x ≥ exp 729`, where `T0 ≤ Y`.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.DQSub519PrincipalSplit
import LeanLab.BHP1997.S72MellinMeanValue
import LeanLab.BHP1997.DQLeaf518HarmanLemma2S129

namespace LeanLab.BHP1997.Fable1129Z0Harman
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-- P0069 page 44, tacit: the Mellin type integral `∫_{lo}^{hi} H(t) y^(1/2+it) dt` is
continuous in `y` on `[a, ∞)` for `a > 0`. PROVED. -/
theorem mellin_interval_contOn (H : ℝ → ℂ) (hH : Continuous H) (lo hi a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => ∫ t in lo..hi, H t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      (Set.Ici a) := by
  have hF : Continuous (Function.uncurry fun (y : ℝ) (t : ℝ) =>
      H t * ((max y a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    show Continuous fun p : ℝ × ℝ =>
      H p.2 * ((max p.1 a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)
    refine (hH.comp continuous_snd).mul (Continuous.cpow (by fun_prop) (by fun_prop) ?_)
    intro p
    exact Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le ha (le_max_right _ _))
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := lo) (μ := volume) hF (continuous_const (y := hi))
  refine hcont.continuousOn.congr (fun y hy => ?_)
  have : max y a = y := max_eq_left hy
  simp only [this]

/-- `y^(1/2 + i(u+c)) = y^(ic) y^(1/2+iu)` for `y ≠ 0`. PROVED. -/
theorem cpow_shift {y : ℂ} (hy0 : y ≠ 0) (c u : ℝ) :
    y ^ ((1 / 2 : ℂ) + ((u + c : ℝ) : ℂ) * I) =
      y ^ ((c : ℂ) * I) * y ^ ((1 / 2 : ℂ) + (u : ℂ) * I) := by
  rw [← Complex.cpow_add _ _ hy0]
  congr 1
  push_cast
  ring

/-- P0069 page 44, "by a variant of [8], Lemma 2", Harman 1982 p. 339, on an arbitrary
interval of `t`: for `Y > 0`, `lo ≤ hi` and continuous `g`,
`∫_{Y/2}^{3Y} |∫_{lo}^{hi} g(t) y^(1/2+it) dt|^2 dy ≤ K Y^2 ∫_{lo}^{hi} |g|^2`.
PROVED from `S72MellinMV.mellin_mean_value_of_leaves` by translation in `t`. -/
theorem mellin_mean_value_interval_z0 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 0 < Y → ∀ lo hi : ℝ, lo ≤ hi → ∀ g : ℝ → ℂ, Continuous g →
      ∫ y in (Y / 2)..(3 * Y),
          ‖∫ t in lo..hi, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        K * Y ^ 2 * ∫ t in lo..hi, ‖g t‖ ^ 2 := by
  obtain ⟨K, hK, h⟩ := S72MellinMV.mellin_mean_value_of_leaves
  refine ⟨K, hK, fun Y hY lo hi hle g hg => ?_⟩
  have hT : 0 ≤ (hi - lo) / 2 := by linarith
  have hlo : -((hi - lo) / 2) + (lo + hi) / 2 = lo := by ring
  have hhi : (hi - lo) / 2 + (lo + hi) / 2 = hi := by ring
  have hg' : Continuous fun u => g (u + (lo + hi) / 2) := by fun_prop
  have h1 := h Y hY ((hi - lo) / 2) hT (fun u => g (u + (lo + hi) / 2)) hg'
  have hR : (∫ u in (-((hi - lo) / 2))..((hi - lo) / 2), ‖g (u + (lo + hi) / 2)‖ ^ 2) =
      ∫ t in lo..hi, ‖g t‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖g t‖ ^ 2) ((lo + hi) / 2), hlo, hhi]
  have hL : (∫ y in (Y / 2)..(3 * Y),
        ‖∫ t in lo..hi, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) =
      ∫ y in (Y / 2)..(3 * Y), ‖∫ u in (-((hi - lo) / 2))..((hi - lo) / 2),
        g (u + (lo + hi) / 2) * (y : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have key : (∫ t in lo..hi, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        ∫ u in (-((hi - lo) / 2))..((hi - lo) / 2), g (u + (lo + hi) / 2) *
          (y : ℂ) ^ ((1 / 2 : ℂ) + ((u + (lo + hi) / 2 : ℝ) : ℂ) * I) := by
      rw [intervalIntegral.integral_comp_add_right
        (fun t : ℝ => g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) ((lo + hi) / 2), hlo, hhi]
    have hfac : ∀ u : ℝ, g (u + (lo + hi) / 2) *
          (y : ℂ) ^ ((1 / 2 : ℂ) + ((u + (lo + hi) / 2 : ℝ) : ℂ) * I) =
        (y : ℂ) ^ ((((lo + hi) / 2 : ℝ) : ℂ) * I) *
          (g (u + (lo + hi) / 2) * (y : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I)) := fun u => by
      rw [cpow_shift hyc]; ring
    show ‖_‖ ^ 2 = ‖_‖ ^ 2
    rw [key]
    simp only [hfac]
    rw [intervalIntegral.integral_const_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    simp
  rw [hL, ← hR]
  exact h1

/-- P0069 page 44, the display after 5.4, for a general continuous `G` and `z = 1/T^2`,
`1 ≤ T ≤ Y`: the mean square over `y ∈ [Y/2, 3Y]` of the Perron integral over `T ≤ |t| ≤ Y`
is at most `648 K Y^2 ∫_{T ≤ |t| ≤ Y} |G|^2 / (T^4 + t^2)`. PROVED from the interval Mellin
mean value bound, `diff_factor` and the kernel bound `lemma29_ineq_six` at height `T^2`. -/
theorem tail_mean_generic {K : ℝ} (hK : 0 ≤ K)
    (hMV : ∀ Y : ℝ, 0 < Y → ∀ lo hi : ℝ, lo ≤ hi → ∀ g : ℝ → ℂ, Continuous g →
      ∫ y in (Y / 2)..(3 * Y),
          ‖∫ t in lo..hi, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        K * Y ^ 2 * ∫ t in lo..hi, ‖g t‖ ^ 2)
    (G : ℝ → ℂ) (hG : Continuous G) {Y T z : ℝ} (hY : 0 < Y) (hT1 : 1 ≤ T) (hTY : T ≤ Y)
    (hzdef : z = 1 / T ^ 2) :
    ∫ y in (Y / 2)..(3 * Y),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-Y)..(-T), G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in T..Y, G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2 ≤
      648 * K * Y ^ 2 *
        ((∫ t in (-Y)..(-T), ‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2)) +
          (∫ t in T..Y, ‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2))) := by
  have hT0 : 0 < T := by linarith
  have hT2 : 0 < T ^ 2 := by positivity
  have hT21 : 1 ≤ T ^ 2 := by nlinarith
  have hz : 0 ≤ z := by rw [hzdef]; positivity
  have hzle1 : z ≤ 1 := by rw [hzdef, div_le_one hT2]; exact hT21
  have hzT : z ≤ 6 / T ^ 2 := by
    rw [hzdef]; exact div_le_div_of_nonneg_right (by norm_num) hT2.le
  have hs0 : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  set Hf : ℝ → ℂ := fun t => G t *
      ((Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1) /
        ((1 / 2 : ℂ) + (t : ℂ) * I)) with hHf
  have hHc : Continuous Hf :=
    hG.mul (Continuous.div (by fun_prop) (by fun_prop) hs0)
  have hab : Y / 2 ≤ 3 * Y := by linarith
  -- the integrand in Mellin form
  have hint : ∀ y : ℝ, 0 < y → ∀ lo hi : ℝ,
      (∫ t in lo..hi, G t *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        ∫ t in lo..hi, Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    intro y hy lo hi
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hHf]
    rw [DQLeaf518HarmanLemma2S129.diff_factor (t := t) hy hz, Complex.cpow_add _ _ hy0]
    ring
  -- pointwise bound
  have hpt : ∀ y : ℝ, y ∈ Set.Icc (Y / 2) (3 * Y) →
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-Y)..(-T), G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in T..Y, G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2 ≤
        2 * ‖∫ t in (-Y)..(-T), Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
          2 * ‖∫ t in T..Y, Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [hint y hy0, hint y hy0, norm_mul, mul_pow]
    have hc : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have hc0 : 0 ≤ ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ := norm_nonneg _
    have hc2 : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ^ 2 ≤ 1 := by nlinarith
    set A := ∫ t in (-Y)..(-T), Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
    set B := ∫ t in T..Y, Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
    have htri : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
    have hAB : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
      nlinarith [norm_nonneg (A + B), norm_nonneg A, norm_nonneg B, sq_nonneg (‖A‖ - ‖B‖)]
    calc ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ^ 2 * ‖A + B‖ ^ 2 ≤ 1 * ‖A + B‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ ≤ _ := by linarith
  -- continuity of the two majorants
  have hcA : ∀ lo hi : ℝ, ContinuousOn (fun y : ℝ =>
      2 * ‖∫ t in lo..hi, Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
      (Set.uIcc (Y / 2) (3 * Y)) := by
    intro lo hi
    rw [Set.uIcc_of_le hab]
    have h1 := ((mellin_interval_contOn Hf hHc lo hi (Y / 2) (by positivity)).mono
      (show Set.Icc (Y / 2) (3 * Y) ⊆ Set.Ici (Y / 2) from fun y hy => hy.1)).norm
    exact continuousOn_const.mul (h1.pow 2)
  have hiA := (hcA (-Y) (-T)).intervalIntegrable (μ := volume)
  have hiB := (hcA T Y).intervalIntegrable (μ := volume)
  have hstep : (∫ y in (Y / 2)..(3 * Y),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-Y)..(-T), G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in T..Y, G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2) ≤
      2 * (∫ y in (Y / 2)..(3 * Y),
          ‖∫ t in (-Y)..(-T), Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
        2 * (∫ y in (Y / 2)..(3 * Y),
          ‖∫ t in T..Y, Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hiA hiB]
    by_cases hi : IntervalIntegrable (fun y : ℝ =>
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-Y)..(-T), G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in T..Y, G t *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        volume (Y / 2) (3 * Y)
    · exact intervalIntegral.integral_mono_on hab hi (hiA.add hiB) (fun y hy => hpt y hy)
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg hab (fun y _ => by positivity)
  -- the kernel bound under the `t` integral
  have hn0 : ∀ t : ℝ, ‖(1 / 2 + t * I : ℂ)‖ ^ 2 ≠ 0 := fun t => by
    have := hs0 t
    positivity
  have hden : ∀ t : ℝ, 0 < (T ^ 2) ^ 2 + t ^ 2 := fun t => by positivity
  have hr : Continuous fun t : ℝ => ‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t => (hden t).ne')
  have hl : Continuous fun t : ℝ => ‖Hf t‖ ^ 2 := by fun_prop
  have hker : ∀ lo hi : ℝ, lo ≤ hi → (∫ t in lo..hi, ‖Hf t‖ ^ 2) ≤
      324 * ∫ t in lo..hi, ‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2) := by
    intro lo hi hle
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle (hl.intervalIntegrable _ _)
      ((hr.const_mul 324).intervalIntegrable _ _) (fun t _ => ?_)
    have hk := LeanLab.BHP1997.DQLeaf518Split.lemma29_ineq_six (t := t) hz hzle1 hT2 hzT
    have hGn : 0 ≤ ‖G t‖ ^ 2 := by positivity
    have hnorm : ‖Hf t‖ ^ 2 = ‖G t‖ ^ 2 *
        (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
          ‖(1 / 2 + t * I : ℂ)‖ ^ 2) := by
      simp only [hHf, norm_mul, norm_div, mul_pow, div_pow]
    rw [hnorm]
    calc ‖G t‖ ^ 2 * (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
          ‖(1 / 2 + t * I : ℂ)‖ ^ 2) ≤ ‖G t‖ ^ 2 * (324 / ((T ^ 2) ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hk hGn
      _ = 324 * (‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2)) := by ring
  have hKY : 0 ≤ K * Y ^ 2 := by positivity
  have e1 := (hMV Y hY (-Y) (-T) (by linarith) Hf hHc).trans
    (mul_le_mul_of_nonneg_left (hker (-Y) (-T) (by linarith)) hKY)
  have e2 := (hMV Y hY T Y hTY Hf hHc).trans
    (mul_le_mul_of_nonneg_left (hker T Y hTY) hKY)
  refine hstep.trans ?_
  calc _ ≤ 2 * (K * Y ^ 2 * (324 * ∫ t in (-Y)..(-T), ‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2))) +
        2 * (K * Y ^ 2 * (324 * ∫ t in T..Y, ‖G t‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2))) := by
        linarith
    _ = _ := by ring

/-- P0069 page 44, the display after 5.4, rerun on page 52 for `χ0` at `z0 = 1/T0^2` with `T2`
replaced by `T0^2`. PROVED: exactly the statement of
`DQSub519Principal.leaf_harman_mean_z0`, threshold `x ≥ exp 729`, constant `648 K`. -/
theorem leaf_harman_mean_z0_closed (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2 ≤
        K * (x ^ (11 / 20 + ε)) ^ 2 *
          ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((perronT0 x ^ 2) ^ 2 + t ^ 2)) +
            (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((perronT0 x ^ 2) ^ 2 + t ^ 2))) := by
  obtain ⟨K, hK, hMV⟩ := mellin_mean_value_interval_z0
  refine ⟨648 * K, by positivity, Real.exp 729, ?_⟩
  intro x hx q _ _
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hTY := DQSub519Principal.perronT0_le_window hε hx
  have hT1 : 1 ≤ perronT0 x := Sub519.one_le_perronT0 hx1
  have hG : Continuous fun t : ℝ => ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    DQLeaf518Split.dirichlet_poly_continuous (rightInterval ε x)
      (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
  exact tail_mean_generic hK hMV _ hG hY hT1 hTY rfl

/-- The closed form has exactly the type of the leaf. -/
example : type_of% @leaf_harman_mean_z0_closed =
    type_of% @LeanLab.BHP1997.DQSub519Principal.leaf_harman_mean_z0 := rfl

end LeanLab.BHP1997.Fable1129Z0Harman

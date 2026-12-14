/-
Burst 2026-11-24, session S4, burst-20261124, unit S4-21. SPLIT of the LEAF
`DQLowerExceptionalMeanSquare.Sub519.leaf_char_principal_z0` of `DQSub519Split.lean`.
Source: P0069 Baker Harman Pintz 1997, page 52, display 5.19, "the same argument yields (5.19)",
the argument being the proof of Lemma 29 on pages 43 and 44 for the principal character, with
`T2` replaced by `T0^2` and `z' = z0 = 1/T0^2`.

The cut follows the paper and the lab split `DQLeaf518SplitFeed1122` of the companion leaf
`leaf_char_nonprincipal`:
* `leaf_perron_window_z0`, HARD, CITED [30] Lemma 3.19, Titchmarsh 1986 book p. 70: the window
  sum is the Perron integral at height `Y` up to `O(Y^(1/100))`; the part `|t| ≤ T0` is the
  subtracted main term, so what is left is the Perron integral over `T0 ≤ |t| ≤ Y`;
* `leaf_harman_mean_z0`, HARD, CITED variant of [8] Lemma 2, Harman 1982 p. 339, with the kernel
  bound `|((1+z0)^s - 1)/s|^2 ≪ 1/(T0^4 + t^2)`: the mean square of that Perron integral;
* `leaf_window_integrable_z0`, MEDIUM, tacit in the paper: both integrands are interval
  integrable in `y`.
`perronT0_le_window` is PROVED, and `leaf_char_principal_z0_of_leaves` has exactly the type of
`leaf_char_principal_z0`, checked by the `example` at the end, and is PROVED from the three
leaves with `DQLeaf518SplitFeed1122.sq_norm_integral_le`.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.DQSub519Split
import LeanLab.BHP1997.DQLeaf518SplitFeed1122Lemma29

namespace LeanLab.BHP1997.DQSub519Principal
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-- LEAF: page 43, first step of the proof of Lemma 29, rerun on page 52 for `χ0` at
`z0 = 1/T0^2`. Class HARD, CITED [30] Lemma 3.19, Titchmarsh 1986 book p. 70. P0069 Baker
Harman Pintz 1997: the window sum `Σ_{m ∈ J_y} b(m) χ0(m)` equals
`(1/2πi) ∫_{1/2-iY}^{1/2+iY} G(s, χ0) ((y+yz0)^s - y^s)/s ds + O(Y^ε)`, here with `ε = 1/100`.
Splitting `[-Y, Y]` at `±T0`, the window sum minus the `|t| ≤ T0` part minus the Perron
integral over `T0 ≤ |t| ≤ Y` is `O(Y^(1/100))`, so its mean square over `y ∈ [Y/2, 3Y]` is at
most a constant times `Y^(1+1/50)`. -/
theorem leaf_perron_window_z0 (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖((∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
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
        K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
  sorry

/-- LEAF: page 44, the display after 5.4, rerun on page 52 for `χ0` at `z0 = 1/T0^2` with `T2`
replaced by `T0^2`. Class HARD, CITED variant of [8] Lemma 2, Harman 1982 p. 339, with the
kernel bound `|((1+z0)^(1/2+it) - 1)/(1/2+it)|^2 ≪ 1/(T0^4 + t^2)`, which holds since
`z0 = 1/T0^2`. P0069 Baker Harman Pintz 1997: the mean square over `y ∈ [Y/2, 3Y]` of the Perron
integral over `T0 ≤ |t| ≤ Y` is `≪ Y^2 ∫_{T0 ≤ |t| ≤ Y} |G(1/2+it, χ0)|^2 / (T0^4 + t^2) dt`;
the form without the factor `L` follows by Plancherel after `y = e^v`, see NOTE U-1744 in
`DQSub519Split`. -/
theorem leaf_harman_mean_z0 (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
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
  have cpow_shift : ∀ {y : ℂ}, y ≠ 0 → ∀ c u : ℝ,
      y ^ ((1 / 2 : ℂ) + ((u + c : ℝ) : ℂ) * I) =
        y ^ ((c : ℂ) * I) * y ^ ((1 / 2 : ℂ) + (u : ℂ) * I) := by
    intro y hy0 c u
    rw [← Complex.cpow_add _ _ hy0]
    congr 1
    push_cast
    ring
  obtain ⟨K, hK, hMV⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 0 < Y → ∀ lo hi : ℝ, lo ≤ hi →
      ∀ g : ℝ → ℂ, Continuous g →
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
  have mellin_interval_contOn : ∀ (H : ℝ → ℂ), Continuous H → ∀ lo hi a : ℝ, 0 < a →
      ContinuousOn (fun y : ℝ => ∫ t in lo..hi, H t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
        (Set.Ici a) := by
    intro H hH lo hi a ha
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
  have htail : ∀ (J : Finset ℕ) (c1 : ℕ → ℂ) {Y T z : ℝ}, 0 < Y → 1 ≤ T → T ≤ Y →
      z = 1 / T ^ 2 →
      ∫ y in (Y / 2)..(3 * Y),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-Y)..(-T), (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in T..Y, (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2 ≤
        648 * K * Y ^ 2 *
          ((∫ t in (-Y)..(-T), ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2)) +
            (∫ t in T..Y, ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((T ^ 2) ^ 2 + t ^ 2))) := by
    intro J c1 Y T z hY hT1 hTY hzdef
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
    set G : ℝ → ℂ := fun t => ∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hGdef
    have hG : Continuous G := DQLeaf518Split.dirichlet_poly_continuous J c1
    set Hf : ℝ → ℂ := fun t => G t *
        ((Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)) with hHf
    have hHc : Continuous Hf :=
      hG.mul (Continuous.div (by fun_prop) (by fun_prop) hs0)
    have hab : Y / 2 ≤ 3 * Y := by linarith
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
      have hc2 : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (((2 * Real.pi : ℝ) : ℂ)⁻¹)]
      set A := ∫ t in (-Y)..(-T), Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
      set B := ∫ t in T..Y, Hf t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
      have hAB : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
        nlinarith [norm_nonneg (A + B), norm_nonneg A, norm_nonneg B, sq_nonneg (‖A‖ - ‖B‖),
          norm_add_le A B]
      calc ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ^ 2 * ‖A + B‖ ^ 2 ≤ 1 * ‖A + B‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ ≤ _ := by linarith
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
  refine ⟨648 * K, by positivity, Real.exp 729, ?_⟩
  intro x hx q hq1 hqQ
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hT1 : 1 ≤ perronT0 x := Sub519.one_le_perronT0 hx1
  have hL : 729 ≤ Real.log x := by
    rw [← Real.log_exp 729]; exact Real.log_le_log (Real.exp_pos _) hx
  have hT4 := Sub519.perronT0_pow4_le hxpos hL
  have hTT : perronT0 x ≤ perronT0 x ^ 4 := by
    calc perronT0 x = perronT0 x ^ 1 := (pow_one _).symm
      _ ≤ perronT0 x ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have hxY : x ^ (1 / 20 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hTY : perronT0 x ≤ x ^ (11 / 20 + ε) := by linarith
  exact htail (J := rightInterval ε x)
    (c1 := fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (Y := x ^ (11 / 20 + ε)) (T := perronT0 x) (z := perronZ0 x)
    hY hT1 hTY rfl

/-- LEAF: pages 43 to 44 and 52, tacit in the paper, class MEDIUM. P0069 Baker Harman Pintz
1997: the squared Perron error and the squared Perron integral over `T0 ≤ |t| ≤ Y` are interval
integrable in `y` on `[Y/2, 3Y]`; the window sum is piecewise constant in `y` and the Perron
integrals are continuous in `y > 0`. -/
theorem leaf_window_integrable_z0 (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      IntervalIntegrable (fun y : ℝ =>
        ‖((∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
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
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
      IntervalIntegrable (fun y : ℝ =>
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
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  sorry

/-- PROVED. `T0 ≤ Y` once `log x ≥ 729`: `T0 ≤ T0^4 ≤ x^(1/20) ≤ x^(11/20+ε)`. -/
theorem perronT0_le_window {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 729 ≤ x) :
    perronT0 x ≤ x ^ (11 / 20 + ε) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hL : 729 ≤ Real.log x := by
    rw [← Real.log_exp 729]; exact Real.log_le_log (Real.exp_pos _) hx
  have hT1 : 1 ≤ perronT0 x := Sub519.one_le_perronT0 hx1
  have hT4 := Sub519.perronT0_pow4_le hxpos hL
  have hTT : perronT0 x ≤ perronT0 x ^ 4 := by
    calc perronT0 x = perronT0 x ^ 1 := (pow_one _).symm
      _ ≤ perronT0 x ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have hxY : x ^ (1 / 20 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  linarith

/-- PROVED from the three LEAFs above, CONDITIONAL ON them: exactly the statement of
`Sub519.leaf_char_principal_z0`. The Perron error and the Perron integral over
`T0 ≤ |t| ≤ Y` are combined by `∫ ‖f‖^2 ≤ 2 ∫ ‖f - g‖^2 + 2 ∫ ‖g‖^2`. -/
theorem leaf_char_principal_z0_of_leaves (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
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
                ((perronT0 x ^ 2) ^ 2 + t ^ 2))) +
        K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
  obtain ⟨K1, hK1, C1, hC1⟩ := leaf_perron_window_z0 b hε hb
  obtain ⟨K2, hK2, C2, hC2⟩ := leaf_harman_mean_z0 b hε hb
  obtain ⟨C3, hC3⟩ := leaf_window_integrable_z0 b hε hb
  refine ⟨2 * (K1 + K2), by positivity, max (max C1 C2) (max C3 (Real.exp 729)), ?_⟩
  intro x hx q hq1 hqQ
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : Real.exp 729 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx4
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hTY := perronT0_le_window hε hx4
  have hT0 : 0 ≤ perronT0 x := (Real.exp_pos _).le
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  obtain ⟨hi1, hi2⟩ := hC3 x hx3 q hq1 hqQ
  have e1 := hC1 x hx1 q hq1 hqQ
  have e2 := hC2 x hx2 q hq1 hqQ
  refine (DQLeaf518SplitFeed1122.sq_norm_integral_le hab hi1 hi2).trans ?_
  have hG1 : 0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
  have hG2 : 0 ≤ ∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_nonneg hTY (fun t _ => by positivity)
  have hE : 0 ≤ x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by positivity
  have hYG : 0 ≤ (x ^ (11 / 20 + ε)) ^ 2 * ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2)) +
      (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2))) := by positivity
  nlinarith [mul_nonneg hK1 hYG, mul_nonneg hK2 hE]

/-- PROVED. The assembly has the exact type of the LEAF `Sub519.leaf_char_principal_z0`. -/
example : type_of% @Sub519.leaf_char_principal_z0 := @leaf_char_principal_z0_of_leaves

end LeanLab.BHP1997.DQSub519Principal

#print axioms LeanLab.BHP1997.DQSub519Principal.perronT0_le_window
#print axioms LeanLab.BHP1997.DQSub519Principal.leaf_char_principal_z0_of_leaves

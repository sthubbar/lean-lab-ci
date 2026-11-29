/-
P0069 pages 43 and 44, proof of Lemma 29. CODEX task712.
Existing sealed Harman mean square declarations moved below their elementary dependencies.
The completed Gaussian estimate supplies the multiplicative Fourier input.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Gallagher712
import LeanLab.BHP1997.SieveConditionsC165
import LeanLab.BHP1997.Lemma29

namespace LeanLab.BHP1997.DQLeaf518HarmanLemma2S129
open Complex MeasureTheory

/-- For `y > 0`, `z ≥ 0`: `(y+yz)^s - y^s = y^(1/2) y^(it) (e^(s log(1+z)) - 1)`, P0069 page 44.
PROVED. -/
theorem diff_factor {y z t : ℝ} (hy : 0 < y) (hz : 0 ≤ z) :
    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ ((t : ℂ) * I) *
        (Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1) := by
  have h1 : (((y + y * z : ℝ)) : ℂ) = (y : ℂ) * ((1 + z : ℝ) : ℂ) := by push_cast; ring
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz1 : ((1 + z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + z : ℝ) ≠ 0)
  rw [h1, Complex.mul_cpow_ofReal_nonneg hy.le (by linarith), Complex.cpow_add _ _ hy0,
    Complex.cpow_def_of_ne_zero hz1, Complex.ofReal_log (by linarith)]
  ring_nf

/-- `y ↦ ∫_{-T}^{T} H(t) y^(it) dt` is continuous on `[a, ∞)` for `a > 0`, `H` continuous.
PROVED. -/
theorem mellin_contOn (H : ℝ → ℂ) (hH : Continuous H) (T a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => ∫ t in (-T)..T, H t * (y : ℂ) ^ ((t : ℂ) * I)) (Set.Ici a) := by
  have hF : Continuous (Function.uncurry fun (y : ℝ) (t : ℝ) =>
      H t * ((max y a : ℝ) : ℂ) ^ ((t : ℂ) * I)) := by
    show Continuous fun p : ℝ × ℝ => H p.2 * ((max p.1 a : ℝ) : ℂ) ^ ((p.2 : ℂ) * I)
    refine (hH.comp continuous_snd).mul (Continuous.cpow (by fun_prop) (by fun_prop) ?_)
    intro p
    exact Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le ha (le_max_right _ _))
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := -T) (μ := volume) hF (continuous_const (y := T))
  refine hcont.continuousOn.congr (fun y hy => ?_)
  have : max y a = y := max_eq_left hy
  simp only [this]
end LeanLab.BHP1997.DQLeaf518HarmanLemma2S129

namespace LeanLab.BHP1997.DQLeaf518HarmanMeanS129
open Classical Complex DecompC165b
open scoped BigOperators
open MeasureTheory

/-- LEAF: page 44, the display after 5.4 before the kernel bound, class HARD, CITED variant of
[8] Harman 1982 Lemma 2 p. 339. P0069 Baker Harman Pintz 1997: for `y > 0` one has
`(y+yz)^s - y^s = y^(1/2) y^(it) ((1+z)^s - 1)`, and after `y = e^v`, `dy ≤ 3Y dv`, a finite range
Plancherel inequality in `v` over `[log(Y/2), log 3Y]` gives that the mean square over
`y ∈ [Y/2, 3Y]` of the Perron integral is `≪ Y^2 ∫_{-Y}^{Y} |G(1/2+it, χ)|^2 |((1+z)^s - 1)/s|^2 dt`,
with `(1+z)^s = e^(s log(1+z))`. -/
theorem leaf_harman_plancherel (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                  (∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
            K * (x ^ (11 / 20 + ε)) ^ 2 *
              (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 *
                  (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
                    ‖(1 / 2 + t * I : ℂ)‖ ^ 2)) := by
  obtain ⟨K, hK, hL⟩ := DQLeaf518HarmanLemma2S129.leaf_harman_lemma2
  refine ⟨3 * K, by positivity, 1, ?_⟩
  intro x hx q hq1 hqQ z hz1 hz2 χ hχ
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz : 0 ≤ z := le_trans (by positivity) hz1
  set Y := x ^ (11 / 20 + ε) with hYdef
  set G : ℝ → ℂ := fun t => ∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hGdef
  have hs0 : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hG : Continuous G := by
    refine continuous_finsetSum _ (fun m hm => ?_)
    have hm0 : (m : ℂ) ≠ 0 := by
      simp only [rightInterval, Finset.mem_Ioc] at hm
      exact_mod_cast (by omega : m ≠ 0)
    refine continuous_const.div ((by fun_prop : Continuous fun t : ℝ =>
      (1 / 2 : ℂ) + (t : ℂ) * I).const_cpow (Or.inl hm0)) ?_
    intro t
    exact Complex.cpow_ne_zero_iff.2 (Or.inl hm0)
  set Hf : ℝ → ℂ := fun t => G t * ((Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1) /
      ((1 / 2 : ℂ) + (t : ℂ) * I)) with hHf
  have hHc : Continuous Hf :=
    hG.mul (Continuous.div (by fun_prop) (by fun_prop) hs0)
  have hLx := hL Hf hHc Y Y hY hY
  have hnorm : ∀ t : ℝ, ‖Hf t‖ ^ 2 = ‖G t‖ ^ 2 *
      (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2) := by
    intro t; simp only [hHf, norm_mul, norm_div, mul_pow, div_pow]
  have hRint : (∫ t in (-Y)..Y, ‖Hf t‖ ^ 2) = ∫ t in (-Y)..Y, ‖G t‖ ^ 2 *
      (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2) :=
    intervalIntegral.integral_congr (fun t _ => hnorm t)
  rw [← hRint]
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hpt : ∀ y : ℝ, Y / 2 ≤ y → y ≤ 3 * Y →
      ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-Y)..Y, G t *
              ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
        3 * Y * ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 := by
    intro y hy1 hy2
    have hy : 0 < y := by linarith
    have heq : (∫ t in (-Y)..Y, G t *
              ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        (y : ℂ) ^ (1 / 2 : ℂ) * ∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [hHf]
      rw [DQLeaf518HarmanLemma2S129.diff_factor (t := t) hy hz]
      field_simp
    rw [heq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [hre]
    have hsq : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hy.le]
    have hc : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have hc0 : 0 ≤ ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ := norm_nonneg _
    have hI0 : 0 ≤ ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 := by positivity
    rw [mul_pow, mul_pow, hsq]
    have hc2 : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ^ 2 * (y *
          ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2) ≤ 1 * (y *
          ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ ≤ 3 * Y * ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 := by nlinarith
  have hRc : ContinuousOn (fun y : ℝ => 3 * Y * ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2)
      (Set.uIcc (Y / 2) (3 * Y)) := by
    rw [Set.uIcc_of_le hab]
    have h1 := ((DQLeaf518HarmanLemma2S129.mellin_contOn Hf hHc Y (Y / 2) (by positivity)).mono
      (show Set.Icc (Y / 2) (3 * Y) ⊆ Set.Ici (Y / 2) from fun y hy => hy.1)).norm
    exact continuousOn_const.mul (h1.pow 2)
  have hIn : 0 ≤ ∫ y in (Y / 2)..(3 * Y), ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun y _ => by positivity)
  have hRn : 0 ≤ ∫ t in (-Y)..Y, ‖Hf t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
  have hstep : (∫ y in (Y / 2)..(3 * Y),
      ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-Y)..Y, G t *
              ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
      3 * Y * ∫ y in (Y / 2)..(3 * Y), ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    by_cases hi : IntervalIntegrable (fun y : ℝ => ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-Y)..Y, G t *
              ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2)
          volume (Y / 2) (3 * Y)
    · exact intervalIntegral.integral_mono_on hab hi (hRc.intervalIntegrable)
        (fun y hy => hpt y hy.1 hy.2)
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg hab (fun y _ => by positivity)
  calc _ ≤ 3 * Y * ∫ y in (Y / 2)..(3 * Y), ‖∫ t in (-Y)..Y, Hf t * (y : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 :=
        hstep
    _ ≤ 3 * Y * (K * Y * ∫ t in (-Y)..Y, ‖Hf t‖ ^ 2) := mul_le_mul_of_nonneg_left hLx (by positivity)
    _ = 3 * K * Y ^ 2 * ∫ t in (-Y)..Y, ‖Hf t‖ ^ 2 := by ring

/-- Page 3, the definition of Q: `Q ≤ Y^(1/16)` when `Y ≥ 1`. Same proof as
`DecompC165b.sieveQ_le_sixteenth_power`, outside this file's import closure. PROVED. -/
theorem sieveQ_le_sixteenth518 {ε x : ℝ} (hY : 1 ≤ x ^ (11 / 20 + ε)) :
    (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := by linarith
  unfold sieveQ
  calc
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      div_le_self (by positivity) (by norm_num)
    _ = (x ^ (11 / 20 + ε)) ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) := by
      rw [← Real.rpow_mul hY0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)

/-- For `x ≥ 65536` the window parameter satisfies `6 q Q ≤ Y`, so `z ≤ 1` in the range of
1.9. PROVED. -/
theorem six_qQ_le_Y {ε x : ℝ} (hε : 0 < ε) (hx : 65536 ≤ x) {q : ℕ} (hqQ : q ≤ sieveQ ε x) :
    6 * (q : ℝ) * sieveQ ε x ≤ x ^ (11 / 20 + ε) := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hYge : x ^ (1 / 2 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsq : (256 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY : (256 : ℝ) ≤ Y := le_trans hsq hYge
  have hY0 : 0 ≤ Y := by linarith
  have hQ := sieveQ_le_sixteenth518 (ε := ε) (x := x) (by linarith)
  set u := Y ^ (1 / 16 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hY0 _
  have hu16 : u ^ 16 = Y := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hY0]; norm_num
  have hu2 : 2 ≤ u ^ 2 := by
    by_contra h
    rw [not_le] at h
    have : (u ^ 2) ^ 8 < 2 ^ 8 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← pow_mul] at this
    norm_num at this
    linarith
  have hq : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hqQ2 : (q : ℝ) * sieveQ ε x ≤ u ^ 2 := by
    calc (q : ℝ) * sieveQ ε x ≤ (sieveQ ε x : ℝ) * sieveQ ε x :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ u * u := mul_le_mul hQ hQ (by positivity) hu0
      _ = u ^ 2 := by ring
  have h8 : 6 * u ^ 2 ≤ u ^ 16 := by
    have hv : 2 ≤ u ^ 2 := hu2
    have : u ^ 16 = u ^ 2 * (u ^ 2) ^ 7 := by ring
    rw [this]
    have h7 : (2 : ℝ) ^ 7 ≤ (u ^ 2) ^ 7 := pow_le_pow_left₀ (by norm_num) hv 7
    nlinarith
  nlinarith

end LeanLab.BHP1997.DQLeaf518HarmanMeanS129

namespace LeanLab.BHP1997.DQLeaf518SplitFeed1122
open Classical Complex DecompC165b
open scoped BigOperators
open MeasureTheory

/-- LEAF: page 44, display after 5.4, class HARD, CITED variant of [8] Lemma 2, Harman 1982
p. 339, with the kernel bound `lemma29_ineq_six`. P0069 Baker Harman Pintz 1997: the mean
square over `y ∈ [Y/2, 3Y]` of the Perron integral is
`≪ Y^2 ∫_{-Y}^{Y} |G(1/2+it, χ)|^2 / (T2^2 + t^2) dt`, with `T2 = Y / qQ`; the form without
the factor `L` follows by Plancherel after `y = e^v`, see NOTE U-1744 in `DQLeaf518Split`. -/
theorem leaf_harman_mean (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                  (∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
            K * (x ^ (11 / 20 + ε)) ^ 2 *
              (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                  ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
  obtain ⟨K, hK, C, hC⟩ := DQLeaf518HarmanMeanS129.leaf_harman_plancherel b hε hb
  refine ⟨324 * K, by positivity, max C 65536, ?_⟩
  intro x hx q hq1 hqQ z hz1 hz2 χ hχ
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hx6 : (65536 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast le_trans hq1 hqQ
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hz : 0 ≤ z := le_trans (by positivity) hz1
  have h6 := DQLeaf518HarmanMeanS129.six_qQ_le_Y hε hx6 hqQ
  have hzle1 : z ≤ 1 := by
    refine hz2.trans ?_
    rw [div_le_one hY]; linarith
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hT
  have hTpos : 0 < T := by positivity
  have hzT : z ≤ 6 / T := by
    refine hz2.trans (le_of_eq ?_)
    rw [hT]; field_simp
  refine (hC x hxC q hq1 hqQ z hz1 hz2 χ hχ).trans ?_
  set G : ℝ → ℂ := fun t => ∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hGdef
  have hs0 : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hG : Continuous G := by
    refine continuous_finsetSum _ (fun m hm => ?_)
    have hm0 : (m : ℂ) ≠ 0 := by
      simp only [rightInterval, Finset.mem_Ioc] at hm
      exact_mod_cast (by omega : m ≠ 0)
    refine continuous_const.div ((by fun_prop : Continuous fun t : ℝ =>
      (1 / 2 : ℂ) + (t : ℂ) * I).const_cpow (Or.inl hm0)) ?_
    intro t
    exact Complex.cpow_ne_zero_iff.2 (Or.inl hm0)
  have hn0 : ∀ t : ℝ, ‖(1 / 2 + t * I : ℂ)‖ ^ 2 ≠ 0 := fun t => by
    have := hs0 t
    positivity
  have hk : Continuous fun t : ℝ =>
      ‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) hn0
  have hden : ∀ t : ℝ, 0 < T ^ 2 + t ^ 2 := fun t => by positivity
  have hr : Continuous fun t : ℝ => ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t => (hden t).ne')
  have hl : Continuous fun t : ℝ => ‖G t‖ ^ 2 *
      (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2) := (by fun_prop : Continuous fun t => ‖G t‖ ^ 2).mul hk
  have hYab : -x ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) := by linarith
  have hmono : (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 *
      (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2)) ≤
      324 * ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hYab (hl.intervalIntegrable _ _)
      ((hr.const_mul 324).intervalIntegrable _ _) (fun t _ => ?_)
    have hker : ‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2 ≤ 324 / (T ^ 2 + t ^ 2) := by
      have hT6 : 0 < T / 6 := by positivity
      have hzT6 : z ≤ 1 / (T / 6) := by
        convert hzT using 1 <;> field_simp
      have hkernel := Lemma29.lemma29_ineq (t := t) hz hzle1 hT6 hzT6
      refine hkernel.trans ?_
      have hd6 : 0 < (T / 6) ^ 2 + t ^ 2 := by positivity
      have hd : 0 < T ^ 2 + t ^ 2 := by positivity
      apply (div_le_div_iff₀ hd6 hd).mpr
      nlinarith [sq_nonneg t]
    have hGn : 0 ≤ ‖G t‖ ^ 2 := by positivity
    calc ‖G t‖ ^ 2 * (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
          ‖(1 / 2 + t * I : ℂ)‖ ^ 2) ≤ ‖G t‖ ^ 2 * (324 / (T ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hker hGn
      _ = 324 * (‖G t‖ ^ 2 / (T ^ 2 + t ^ 2)) := by ring
  have hY2 : 0 ≤ K * (x ^ (11 / 20 + ε)) ^ 2 := by positivity
  calc K * (x ^ (11 / 20 + ε)) ^ 2 * (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖G t‖ ^ 2 * (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
          ‖(1 / 2 + t * I : ℂ)‖ ^ 2))
      ≤ K * (x ^ (11 / 20 + ε)) ^ 2 *
          (324 * ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono hY2
    _ = 324 * K * (x ^ (11 / 20 + ε)) ^ 2 *
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) := by ring

end LeanLab.BHP1997.DQLeaf518SplitFeed1122

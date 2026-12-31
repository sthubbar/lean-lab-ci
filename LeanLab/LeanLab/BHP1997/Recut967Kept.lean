/-
Baker, Harman and Pintz 1997, pages 3, 19, 43, 44, 48 and 53.
Apply the central-height reduction to the kept coefficient of page 53.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Recut955_SPLIT_P04_upper_slack
import LeanLab.BHP1997.ShortWindowEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex DecompC165b MeasureTheory

/-- P0069 page 53. The absolute kept coefficient is bounded by eighteen cubed
on the right interval. Each prime in a selected triple is at least Y to the c1. -/
theorem p04_kept_abs_le {ε x : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 2 ≤ x ^ (11 / 20 + ε)) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    |upperKept ε (x ^ (11 / 20 + ε)) m| ≤ (18 : ℝ) ^ 3 := by
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hmhi : (m : ℝ) ≤ 2 * Y := (upslack_del_mem_bounds hm).2.1
  have hcard (n : ℕ) (hn : n ∣ m) (P : ℕ → Prop) :
      (n.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ P p)).card ≤ 18 := by
    apply p04_large_prime_card_le hε8 hY hm0 hmhi
    · intro p hp
      exact Nat.primeFactors_mono hn hm0 (Finset.mem_filter.mp hp).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.1
  have hdiv {n p : ℕ} (hp : p ∈ n.primeFactors) : n / p ∣ n :=
    Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1
  have hbound : 0 ≤ upperKept ε Y m ∧
      upperKept ε Y m ≤ (18 : ℕ) * ((18 : ℕ) * ((18 : ℕ) * 1)) := by
    unfold upperKept
    apply p04_sum_bound (by positivity) (hcard m dvd_rfl _)
    intro p1 hp1
    have h1 := hdiv (Finset.mem_filter.mp hp1).1
    apply p04_sum_bound (by positivity) (hcard (m / p1) h1 _)
    intro p2 hp2
    have h2 := hdiv (Finset.mem_filter.mp hp2).1
    apply p04_sum_bound (by positivity) (hcard (m / p1 / p2) (h2.trans h1) _)
    intro p3 _
    split_ifs
    · exact ⟨upperRough_nonneg _ _, p04_rough_le_one _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  rw [abs_of_nonneg hbound.1]
  norm_num at hbound ⊢
  exact hbound.2

/-- CONDITIONAL on the central part of display 5.1 for the kept coefficient
of page 53 and the exceptional count on pages 3 and 19. Lemma 29 on pages 43
and 44 gives the conclusion of p04_piece_kept_mean_square. -/
theorem p04_kept_window_of_central_51 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hcentral :
      ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
        ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
          1 ≤ q → q ≤ sieveQ ε x →
          let Y := x ^ (11 / 20 + ε)
          let P := (q : ℝ) * sieveQ ε x
          let T := Y / Real.sqrt (sieveQ ε x)
          ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-T)..T,
              ‖∑ m ∈ rightInterval ε x, (upperKept ε Y m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
            C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact p04_window_of_central_51 hε (fun x m => upperKept ε (x ^ (11 / 20 + ε)) m)
    (fun _ hx _ hm => p04_kept_abs_le hε8 (p04_Y_ge_two hε hx) hm)
    (p04_kept_divisor_growth ε) hcentral

/-- P0069 page 3 display 1.9 and page 53. Coefficient energy gives
the kept window bound at scale P squared times Y over all characters. -/
theorem p04_kept_window_without_saving {ε x z : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 2 ≤ x ^ (11 / 20 + ε)) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hz : 0 ≤ z) (hz' : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    let Y := x ^ (11 / 20 + ε)
    (∑ χ : DirichletCharacter ℂ q, ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (upperKept ε Y m : ℂ) * χ (m : ZMod q)‖ ^ 2) ≤
      (480 * (18 : ℝ) ^ 6) * ((q : ℝ) * sieveQ ε x) ^ 2 * Y := by
  let Y := x ^ (11 / 20 + ε)
  let J := rightInterval ε x
  have hY0 : 0 < Y := (by norm_num : (0 : ℝ) < 2).trans_le hY
  have hcard : (J.card : ℝ) ≤ 2 * Y := by
    have hn : J.card ≤ ⌊2 * Y⌋₊ := (Nat.card_Ioc _ _).trans_le (Nat.sub_le _ _)
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have henergy : ∑ m ∈ J, ‖(upperKept ε Y m : ℂ)‖ ^ 2 ≤ (2 * Y) * (18 : ℝ) ^ 6 := calc
    _ ≤ ∑ _m ∈ J, ((18 : ℝ) ^ 3) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      have hb : ‖(upperKept ε Y m : ℂ)‖ ≤ (18 : ℝ) ^ 3 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using p04_kept_abs_le hε8 hY hm
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (J.card : ℝ) * (18 : ℝ) ^ 6 := by simp [← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ ≤ 240 * ((q : ℝ) * sieveQ ε x) ^ 2 * ∑ m ∈ J, ‖(upperKept ε Y m : ℂ)‖ ^ 2 :=
      Task308.short_window_characters_le_energy hY0 hq hqQ hz hz'
        (fun m => (upperKept ε Y m : ℂ))
    _ ≤ 240 * ((q : ℝ) * sieveQ ε x) ^ 2 * ((2 * Y) * (18 : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring

/-- Scale comparison for P0069 page 3 display 1.9. An unweighted window
bound at scale P squared times Y cannot supply a positive logarithmic saving
by enlarging the constant in the right side of that display. -/
theorem p04_window_scale_strict_eventually {ε A : ℝ} (hA : 0 < A) (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) <
        ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) := by
  have hlog : Filter.Tendsto (fun x : ℝ => Real.log x ^ A) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hlog.eventually_gt_atTop C]
    with x hx hC q hq hqQ
  have hL := Real.log_pos hx
  have hsave : C * Real.log x ^ (-A) < 1 := by
    rwa [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hL _)]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQ0 : (0 : ℝ) < sieveQ ε x := by
    exact_mod_cast (show 0 < sieveQ ε x by omega)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  calc
    _ = (C * Real.log x ^ (-A)) * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) := by
      ring
    _ < 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) :=
      mul_lt_mul_of_pos_right hsave (by positivity)
    _ = _ := one_mul _

/-- Derivative in the relative window length of the Perron kernel in
Lemma 29 on page 43. This identifies the linear term used in display 5.21
on page 52. -/
theorem p04_perron_kernel_hasDerivAt {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun z : ℝ => (((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s)
      ((y : ℂ) ^ s) 0 := by
  have hr : s - 1 ≠ -1 := by
    intro he
    apply hs
    linear_combination he
  have hp : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s / s) ((y : ℂ) ^ (s - 1)) y := by
    simpa only [sub_add_cancel] using hasDerivAt_ofReal_cpow_const' hy.ne' hr
  have hlin : HasDerivAt (fun z : ℝ => y + y * z) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y).const_add y
  have hcomp := (hp.scomp_of_eq 0 hlin (by simp)).sub_const ((y : ℂ) ^ s / s)
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hmul : (y : ℂ) * (y : ℂ) ^ (s - 1) = (y : ℂ) ^ s := calc
    _ = (y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (s - 1) := by simp
    _ = (y : ℂ) ^ (1 + (s - 1)) := (Complex.cpow_add _ _ hyC).symm
    _ = _ := by congr 1; ring
  simpa only [Function.comp_def, sub_div, Complex.real_smul, hmul] using hcomp

end LeanLab.BHP1997.DecompC165d

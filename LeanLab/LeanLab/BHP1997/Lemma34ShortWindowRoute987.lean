/-
P0069 page 43, display 5.1. The finite pair bound for the weighted
character polynomial in the short-window approach to Lemma 34.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34WindowEnergy987
import LeanLab.BHP1997.Lemma34Diagonal987
import LeanLab.BHP1997.Fable1129EM0Plancherel

namespace LeanLab.BHP1997
open Complex MeasureTheory
open scoped BigOperators

/-- The weighted Dirichlet polynomial integral is bounded by a quadratic
sum over pairs at normalized logarithmic distance less than one. -/
theorem dirichlet_cauchy_integral_le_short_pairs {q : ℕ} (S : Finset ℕ)
    (hS : ∀ m ∈ S, m ≠ 0) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ)
    {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (∫ t in (-Y)..Y, ‖∑ m ∈ S, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      (8 * Real.pi / T) * ∑ m ∈ S,
        ∑ n ∈ S.filter (fun n : ℕ => |T * Real.log m - T * Real.log n| < 1),
          ((c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ) *
            (starRingEnd ℂ) ((c n : ℂ) * χ (n : ZMod q) / (Real.sqrt n : ℂ))).re *
            (1 - |T * Real.log m - T * Real.log n|) ^ 2 := by
  let a (m : ℕ) : ℂ := (c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ)
  let freq (m : ℕ) : ℝ := T * Real.log m
  let F (t : ℝ) := ‖∑ m ∈ S, (c m : ℂ) * χ (m : ZMod q) /
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
  have hF : Integrable F := Fable1129EM0Cut.prefix_integrable S hS q χ c hT
  have hcoeff (m n : ℕ) : (a m * (starRingEnd ℂ) (a n)).re =
      c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
        (Real.sqrt m * Real.sqrt n) := by
    have ha : a m * (starRingEnd ℂ) (a n) =
        ((c m * c n / (Real.sqrt m * Real.sqrt n) : ℝ) : ℂ) *
          (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) := by
      simp only [a, map_div₀, map_mul, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul]
      rw [div_mul_div_comm, div_mul_eq_mul_div]
      congr 1
      ring
    rw [ha, Complex.re_ofReal_mul]
    ring
  let E := ∑ m ∈ S, ∑ n ∈ S.filter (fun n => |freq m - freq n| < 1),
    (a m * (starRingEnd ℂ) (a n)).re * (1 - |freq m - freq n|) ^ 2
  have hwhole : (∫ t : ℝ, F t) = Real.pi / T *
      ∑ m ∈ S, ∑ n ∈ S, (a m * (starRingEnd ℂ) (a n)).re *
        Real.exp (-|freq m - freq n|) := by
    change (∫ t : ℝ, ‖∑ m ∈ S, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) = _
    rw [Fable1129EM0Plancherel.leaf_plancherel_cauchy_closed S hS q χ c hT]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hcoeff, show freq m - freq n = T * (Real.log m - Real.log n) by dsimp [freq]; ring,
      abs_mul, abs_of_pos hT, neg_mul]
  have hkernel := cauchy_frequency_kernel_le_short_window_energy S a freq
  rw [short_frequency_window_energy_eq S a freq] at hkernel
  change (∫ t in (-Y)..Y, F t) ≤ (8 * Real.pi / T) * E
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc
    _ ≤ ∫ t : ℝ, F t := setIntegral_le_integral hF
      (Filter.Eventually.of_forall fun t =>
        div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ (Real.pi / T) * (16 * ((1 / 2 : ℝ) * E)) := by
      rw [hwhole]
      exact mul_le_mul_of_nonneg_left hkernel (div_pos Real.pi_pos hT).le
    _ = _ := by ring

/-- The diagonal of the finite pair bound costs at most the modulus times
the coefficient energy. The off-diagonal terms retain their signs. -/
theorem dirichlet_cauchy_sum_le_diagonal_add_off_diagonal {q : ℕ} [NeZero q]
    (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0) (U : Finset (DirichletCharacter ℂ q))
    (c : ℕ → ℝ) {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    let a (χ : DirichletCharacter ℂ q) (m : ℕ) :=
      (c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ)
    let d (m n : ℕ) := |T * Real.log m - T * Real.log n|
    (∑ χ ∈ U, ∫ t in (-Y)..Y, ‖∑ m ∈ S, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      (8 * Real.pi / T) * ((q : ℝ) * (∑ m ∈ S, (c m) ^ 2 / (m : ℝ)) +
        ∑ χ ∈ U, ∑ m ∈ S, ∑ n ∈ (S.filter (fun n => d m n < 1)).erase m,
          (a χ m * (starRingEnd ℂ) (a χ n)).re * (1 - d m n) ^ 2) := by
  intro a d
  let w (χ : DirichletCharacter ℂ q) (m n : ℕ) :=
    (a χ m * (starRingEnd ℂ) (a χ n)).re * (1 - d m n) ^ 2
  let off (χ : DirichletCharacter ℂ q) :=
    ∑ m ∈ S, ∑ n ∈ (S.filter (fun n => d m n < 1)).erase m, w χ m n
  have hself (χ : DirichletCharacter ℂ q) (m : ℕ) :
      w χ m m ≤ (c m) ^ 2 / (m : ℝ) := by
    change (a χ m * (starRingEnd ℂ) (a χ m)).re * (1 - d m m) ^ 2 ≤ _
    have hd : d m m = 0 := by simp [d]
    rw [hd, sub_zero, one_pow, mul_one, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    change ‖(c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ)‖ ^ 2 ≤ _
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ (c m) ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [one_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (χ.norm_le_one (m : ZMod q)) 2) (sq_nonneg _)
      _ = _ := mul_one _
  have hsplit (χ : DirichletCharacter ℂ q) :
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n => d m n < 1), w χ m n) ≤
        (∑ m ∈ S, (c m) ^ 2 / (m : ℝ)) + off χ := by
    dsimp only [off]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    have hm' : m ∈ S.filter (fun n => d m n < 1) :=
      Finset.mem_filter.mpr ⟨hm, by norm_num [d]⟩
    rw [← Finset.sum_erase_add _ (w χ m) hm']
    exact (add_comm _ _).le.trans (add_le_add (hself χ m) le_rfl)
  have hcard : U.card ≤ q := by
    calc
      U.card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ U
      _ = q.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      _ ≤ q := Nat.totient_le q
  have hcardReal : (U.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
  let D := ∑ m ∈ S, (c m) ^ 2 / (m : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  change _ ≤ (8 * Real.pi / T) * ((q : ℝ) * D + ∑ χ ∈ U, off χ)
  calc
    _ ≤ ∑ χ ∈ U, (8 * Real.pi / T) * (D + off χ) := by
      apply Finset.sum_le_sum
      intro χ _
      exact (dirichlet_cauchy_integral_le_short_pairs S hS χ c hT hY).trans
        (mul_le_mul_of_nonneg_left (hsplit χ) (by positivity))
    _ = (8 * Real.pi / T) * ((U.card : ℝ) * D + ∑ χ ∈ U, off χ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hcardReal hD) le_rfl)
      (by positivity)


open DecompC165b

/-- CONDITIONAL on the signed short off-diagonal estimate for the retained
characters. The threshold and diagonal constant in display 5.1 are uniform
over divisor-bounded coefficients and subsets of characters. -/
theorem lemma34_weighted_moment_of_short_off_diagonal {ε : ℝ} (hε : 0 < ε)
    (B C A : ℝ) :
    ∃ K X : ℝ, 0 ≤ K ∧ ∀ x ≥ X, ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T := Y / ((q : ℝ) * sieveQ ε x)
      let S := rightInterval ε x
      ∀ (U : Finset (DirichletCharacter ℂ q)) (c : ℕ → ℝ) (L : ℝ),
        (∀ m ∈ S, |c m| ≤ C * (m.divisors.card : ℝ) ^ B) →
        (let a (χ : DirichletCharacter ℂ q) (m : ℕ) :=
           (c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ)
         let d (m n : ℕ) := |T * Real.log m - T * Real.log n|
         (∑ χ ∈ U, ∑ m ∈ S, ∑ n ∈ (S.filter (fun n => d m n < 1)).erase m,
           (a χ m * (starRingEnd ℂ) (a χ n)).re * (1 - d m n) ^ 2) ≤
           L * (Y / T * Real.log x ^ (-A))) →
        (∑ χ ∈ U, ∫ t in (-Y)..Y, ‖∑ m ∈ S, (c m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
          8 * Real.pi * (K + L) * (Y / T ^ 2 * Real.log x ^ (-A)) := by
  let G (m : ℕ) : ℝ := |C| * (m.divisors.card : ℝ) ^ B
  have hG (m : ℕ) : 0 ≤ G m := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨K, X, hK, hdiag⟩ := lemma34_divisor_weighted_diagonal_le hε
    (fun _ m => G m) (B := B) (C := |C|) (fun _ m _ => (abs_of_nonneg (hG m)).le) A
  refine ⟨K, max X (Real.exp 1), hK, ?_⟩
  intro x hx q hq hqQ Y T S U c L hc hoff
  have hxp : 0 < x := (Real.exp_pos 1).trans_le ((le_max_right _ _).trans hx)
  have hY : 0 < Y := Real.rpow_pos_of_pos hxp _
  have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQp : (0 : ℝ) < sieveQ ε x := by
    exact_mod_cast (show 0 < sieveQ ε x by omega)
  have hT : 0 < T := div_pos hY (mul_pos hqp hQp)
  let _ : NeZero q := ⟨by omega⟩
  have hS (m : ℕ) (hm : m ∈ S) : m ≠ 0 := by
    have hm' : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp hm).1
    omega
  have hdiag' :
      (q : ℝ) / T * (∑ m ∈ S, (c m) ^ 2 / (m : ℝ)) ≤
        K * (Y / T ^ 2 * Real.log x ^ (-A)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hqp.le hT.le))
      (hdiag x ((le_max_left _ _).trans hx) q hq hqQ)
    apply Finset.sum_le_sum
    intro m hm
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← sq_abs (c m)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hc m hm).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by positivity) _)
  refine (dirichlet_cauchy_sum_le_diagonal_add_off_diagonal S hS U c hT hY.le).trans ?_
  calc
    _ ≤ (8 * Real.pi / T) * ((q : ℝ) * (∑ m ∈ S, (c m) ^ 2 / (m : ℝ)) +
        L * (Y / T * Real.log x ^ (-A))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hoff) (by positivity)
    _ = 8 * Real.pi * ((q : ℝ) / T * (∑ m ∈ S, (c m) ^ 2 / (m : ℝ)) +
        L * (Y / T ^ 2 * Real.log x ^ (-A))) := by ring
    _ ≤ _ := by
      rw [mul_assoc (8 * Real.pi), add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hdiag' le_rfl) (by positivity)


end LeanLab.BHP1997

import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Elementary estimates for the single character leaf of Wu 1993 Lemma 2.5.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Cai2002

open Filter Asymptotics Finset Real
open scoped Topology

/-- The short character sum in Wu 1993 Lemma 2.5, page 113, is bounded
by the number of candidate integers times the logarithm of the upper endpoint. -/
theorem wu25_character_short_trivial_bound {f : ℕ} (χ : DirichletCharacter ℂ f) (z u : ℝ)
    (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 1 ≤ u) :
    ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ u),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
    (u - z + 1) * log u := by
  have hset : (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ u) =
      Ioc ⌊z⌋₊ ⌊u⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨_, hzn, hnu⟩
      exact ⟨(Nat.floor_lt hz).2 hzn, Nat.le_floor hnu⟩
    · rintro ⟨hzn, hnu⟩
      exact ⟨Nat.lt_succ_of_le hnu, (Nat.floor_lt hz).1 hzn,
        (Nat.le_floor_iff (zero_le_one.trans hu)).1 hnu⟩
  rw [hset]
  have hcard : ((Ioc ⌊z⌋₊ ⌊u⌋₊).card : ℝ) ≤ u - z + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor hzu)]
    linarith [Nat.floor_le (zero_le_one.trans hu), Nat.lt_floor_add_one z]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ioc ⌊z⌋₊ ⌊u⌋₊, log u := by
      apply Finset.sum_le_sum
      intro n hn
      have hnu : (n : ℝ) ≤ u :=
        (Nat.le_floor_iff (zero_le_one.trans hu)).1 (mem_Ioc.mp hn).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one χ _)).trans
        (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (hz.trans_lt
          ((Nat.floor_lt hz).1 (mem_Ioc.mp hn).1)) hnu))
    _ = ((Ioc ⌊z⌋₊ ⌊u⌋₊).card : ℝ) * log u := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (u - z + 1) * log u := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hu)

/-- The modulus factor in the single character leaf absorbs the counting bound
when its square dominates the indicated logarithm power. Wu 1993 page 113. -/
theorem wu25_single_char_bound_large_conductor_909 {f : ℕ} (χ : DirichletCharacter ℂ f)
    {X y z u D : ℝ} (hX : 3 ≤ X) (hy : 1 ≤ y) (hyX : y ≤ X)
    (hz₁ : X / 2 < z) (hz₂ : z ≤ 3 / 2 * X) (hw₁ : 0 ≤ u - z)
    (hw₂ : u - z ≤ y / 2) (hf : log X ^ (D + 1) ≤ (f : ℝ) ^ 2) :
    ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ u),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
    4 * (f : ℝ) ^ 2 * y / log X ^ D := by
  have hX₁ : 1 < X := by linarith
  have hlog : 0 < log X := Real.log_pos hX₁
  have hu : 1 ≤ u := by linarith
  have hlog_u : log u ≤ 2 * log X := by
    calc
      log u ≤ log (2 * X) := Real.log_le_log (by linarith) (by linarith)
      _ = log 2 + log X := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * log X := by
        have hlog₂ : log 2 ≤ log X := Real.log_le_log (by norm_num) (by linarith)
        linarith
  refine (wu25_character_short_trivial_bound χ z u (by linarith) (by linarith) hu).trans ?_
  have hlength : u - z + 1 ≤ 2 * y := by linarith
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).2
  calc
    (u - z + 1) * log u * log X ^ D ≤ (2 * y) * (2 * log X) * log X ^ D := by
      gcongr
      exact Real.log_nonneg hu
    _ = 4 * y * log X ^ (D + 1) := by
      rw [Real.rpow_add hlog, Real.rpow_one]
      ring
    _ ≤ 4 * y * (f : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hf (by linarith)
    _ = 4 * (f : ℝ) ^ 2 * y := by ring

/-- The long interval Siegel Walfisz error scale is too large for an interval of
fixed power length below one. This checks endpoint subtraction for Wu 1993
Lemma 2.5, pages 113 to 115. -/
theorem wu25_global_siegel_walfisz_insufficient_909 (a P c : ℝ) (ha : a < 1) (hc : 0 < c) :
    ¬ ((fun x : ℝ => x * exp (-c * sqrt (log x))) =O[atTop]
      (fun x : ℝ => x ^ a / log x ^ P)) := by
  intro h
  obtain ⟨K, hK, hbig⟩ := h.exists_pos
  let d := (1 - a) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (-P) hd).bound (show 0 < (1 : ℝ) by norm_num)
  have hlarge := (tendsto_rpow_atTop hd).eventually_ge_atTop (2 * K)
  have hlogs := Real.tendsto_log_atTop.eventually_ge_atTop ((c / d) ^ 2)
  have he : ∀ᶠ x : ℝ in atTop, False := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hbig.bound, hsmall, hlarge, hlogs]
      with x hx hb hs hKx hlogx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hL : 0 < log x := Real.log_pos hx
    have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
    have hxd : 0 < x ^ d := Real.rpow_pos_of_pos hx0 _
    have hpow : 0 < log x ^ P := Real.rpow_pos_of_pos hL _
    have hsqrt : c / d ≤ sqrt (log x) := (Real.le_sqrt (by positivity) hL.le).2 hlogx
    have hdamp : c * sqrt (log x) ≤ d * log x := by
      calc
        _ ≤ d * sqrt (log x) * sqrt (log x) := by
          exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hd).1 hsqrt]) (sqrt_nonneg _)
        _ = _ := by rw [mul_assoc, ← pow_two, sq_sqrt hL.le]
    have hlower : x ^ (1 - d) ≤ x * exp (-c * sqrt (log x)) := by
      rw [Real.rpow_sub hx0, Real.rpow_one,
        Real.rpow_def_of_pos hx0, div_eq_mul_inv, ← Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le
    simp only [Real.norm_eq_abs, abs_of_pos (mul_pos hx0 (Real.exp_pos _)),
      abs_of_pos (div_pos hxa hpow)] at hb
    have hs' : (log x ^ P)⁻¹ ≤ x ^ d := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), Real.norm_of_nonneg hxd.le,
        one_mul, Real.rpow_neg hL.le] at hs
      exact hs
    have hupper : K * (x ^ a / log x ^ P) ≤ x ^ (1 - d) / 2 := by
      rw [div_eq_mul_inv]
      calc
        K * (x ^ a * (log x ^ P)⁻¹) ≤ K * (x ^ a * x ^ d) := by gcongr
        _ = K * x ^ (a + d) := by rw [Real.rpow_add hx0]
        _ ≤ (x ^ d / 2) * x ^ (a + d) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)
        _ = x ^ (1 - d) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hx0]
          congr 2
          dsimp [d]
          ring
    have := hlower.trans (hb.trans hupper)
    linarith [Real.rpow_pos_of_pos hx0 (1 - d)]
  obtain ⟨x, hx⟩ := eventually_atTop.mp he
  exact hx x le_rfl

/-- Wu 1993 pages 114 to 115, display 2.4 and the bound immediately after it.
The chosen truncation height leaves a positive power of the base. -/
theorem wu25_truncation_balance_909 (X y ε : ℝ) (hX : 0 < X)
    (hy : X ^ (3 / 5 + ε) ≤ y) :
    X ^ (3 * ε / 2) ≤ X * (y⁻¹ * X ^ (1 + 2 * ε / 5)) ^ (-(5 / 2 : ℝ)) := by
  have hypos : 0 < y := (Real.rpow_pos_of_pos hX _).trans_le hy
  have hT : 0 < y⁻¹ * X ^ (1 + 2 * ε / 5) :=
    mul_pos (inv_pos.mpr hypos) (Real.rpow_pos_of_pos hX _)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hX _) hy
  rw [Real.log_rpow hX] at hlog
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hX _)
    (mul_pos hX (Real.rpow_pos_of_pos hT _))).1
  rw [Real.log_rpow hX, Real.log_mul hX.ne' (Real.rpow_pos_of_pos hT _).ne',
    Real.log_rpow hT, Real.log_mul (inv_pos.mpr hypos).ne' (Real.rpow_pos_of_pos hX _).ne',
    Real.log_inv, Real.log_rpow hX]
  nlinarith only [hlog]

/-- Wu 1993 pages 114 to 115. At a positive power truncation height,
a reciprocal logarithmic zero free region alone gives no vanishing power weight. -/
theorem wu25_classical_zero_free_cutoff_limit_909 (q c b : ℝ)
    (hq : 0 < q) (hb : 0 < b) :
    Tendsto (fun X : ℝ => X ^ (-c / log (q * X ^ b))) atTop (𝓝 (exp (-c / b))) := by
  have hL : Tendsto (fun X : ℝ => (log X)⁻¹) atTop (𝓝 0) :=
    tendsto_log_atTop.inv_tendsto_atTop
  have hD : Tendsto (fun X : ℝ => b + log q * (log X)⁻¹) atTop (𝓝 b) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hL.const_mul (log q))
  have h : Tendsto (fun X : ℝ => -c / (b + log q * (log X)⁻¹)) atTop (𝓝 (-c / b)) :=
    tendsto_const_nhds.div hD hb.ne'
  refine (Real.continuous_exp.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hX0 := zero_lt_one.trans hX
  have hlog := log_pos hX
  rw [Function.comp_apply, rpow_def_of_pos hX0, log_mul hq.ne' (rpow_pos_of_pos hX0 _).ne',
    log_rpow hX0]
  congr 1
  rw [show b + log q * (log X)⁻¹ = (log q + log X * b) / log X by
    field_simp
    ring]
  rw [div_div_eq_mul_div]
  ring

/-- Wu 1993 pages 113 to 114, display 2.1 and the next zero sum bound.
Taking an increment between positive endpoints gives the length of the
interval times the sum of the weighted powers at the lower endpoint. -/
theorem wu25_zero_window_weight_bound_909 (S : Finset ℂ) (m : ℂ → ℕ) (z u : ℝ)
    (hz : 0 < z) (hzu : z ≤ u) (hS : ∀ ρ ∈ S, ρ ≠ 0 ∧ ρ.re ≤ 1) :
    ‖∑ ρ ∈ S, (m ρ : ℂ) * (((u : ℂ) ^ ρ - (z : ℂ) ^ ρ) / ρ)‖ ≤
      (u - z) * ∑ ρ ∈ S, (m ρ : ℝ) * z ^ (ρ.re - 1) := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro ρ hρ
  obtain ⟨hρ0, hβ⟩ := hS ρ hρ
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ ρ / ρ
  let dF : ℝ → ℂ := fun t => (t : ℂ) ^ (ρ - 1)
  have hd : ∀ t ∈ Set.Icc z u, HasDerivWithinAt F (dF t) (Set.Icc z u) t := by
    intro t ht
    have ht0 := hz.trans_le ht.1
    have hd := (hasDerivAt_ofReal_cpow_const ht0.ne' hρ0).div_const ρ
    have he : ρ * (t : ℂ) ^ (ρ - 1) / ρ = (t : ℂ) ^ (ρ - 1) := by
      field_simp
    rw [he] at hd
    exact hd.hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico z u, ‖dF t‖ ≤ z ^ (ρ.re - 1) := by
    intro t ht
    change ‖(t : ℂ) ^ (ρ - 1)‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hz.trans_le ht.1), Complex.sub_re, Complex.one_re]
    exact rpow_le_rpow_of_nonpos hz ht.1 (sub_nonpos.mpr hβ)
  have hinc := norm_image_sub_le_of_norm_deriv_le_segment' hd hb u ⟨hzu, le_rfl⟩
  dsimp only [F] at hinc
  rw [← sub_div] at hinc
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m ρ : ℝ) * (z ^ (ρ.re - 1) * (u - z)) :=
      mul_le_mul_of_nonneg_left hinc (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Wu 1993 pages 113 to 114, display 2.1. On the sealed half window,
the loss from using the global scale X is absorbed by the factor one half in the length. -/
theorem wu25_zero_window_weight_on_scale_909 (S : Finset ℂ) (m : ℂ → ℕ) (X y z u : ℝ)
    (hX : 0 < X) (hz : X / 2 ≤ z) (hzu : z ≤ u) (huy : u - z ≤ y / 2)
    (hS : ∀ ρ ∈ S, ρ ≠ 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1) :
    ‖∑ ρ ∈ S, (m ρ : ℂ) * (((u : ℂ) ^ ρ - (z : ℂ) ^ ρ) / ρ)‖ ≤
      y * ∑ ρ ∈ S, (m ρ : ℝ) * X ^ (ρ.re - 1) := by
  have hz0 : 0 < X / 2 := by positivity
  have hterm : ∀ ρ ∈ S, z ^ (ρ.re - 1) ≤ 2 * X ^ (ρ.re - 1) := by
    intro ρ hρ
    obtain ⟨_, hβ0, hβ1⟩ := hS ρ hρ
    calc
      _ ≤ (X / 2) ^ (ρ.re - 1) := rpow_le_rpow_of_nonpos hz0 hz (sub_nonpos.mpr hβ1)
      _ = X ^ (ρ.re - 1) * (2 : ℝ) ^ (1 - ρ.re) := by
        rw [div_rpow hX.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2
        ring
      _ ≤ X ^ (ρ.re - 1) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hX.le _)
        simpa only [rpow_one] using
          (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by linarith : 1 - ρ.re ≤ 1))
      _ = _ := mul_comm _ _
  refine (wu25_zero_window_weight_bound_909 S m z u (hz0.trans_le hz) hzu
    (fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.2⟩)).trans ?_
  have hsum : (∑ ρ ∈ S, (m ρ : ℝ) * z ^ (ρ.re - 1)) ≤
      2 * ∑ ρ ∈ S, (m ρ : ℝ) * X ^ (ρ.re - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun ρ hρ => by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hterm ρ hρ) (Nat.cast_nonneg _))
  calc
    _ ≤ (u - z) * (2 * ∑ ρ ∈ S, (m ρ : ℝ) * X ^ (ρ.re - 1)) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hzu)
    _ ≤ (y / 2) * (2 * ∑ ρ ∈ S, (m ρ : ℝ) * X ^ (ρ.re - 1)) :=
      mul_le_mul_of_nonneg_right huy (by positivity)
    _ = _ := by ring

end LeanLab.Cai2002

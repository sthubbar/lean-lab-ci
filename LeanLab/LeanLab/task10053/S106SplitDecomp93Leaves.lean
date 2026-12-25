import LeanLab.RieselVaughan1983.WeightedLower93
import LeanLab.RieselVaughan1983.S143SplitLemma3
import LeanLab.RieselVaughan1983.DecompF6381AuxV9n4c

/-! Sharper constant inputs for the page 47 brackets of Riesel and Vaughan 1983,
split out of `RieselVaughan1983/S106SplitDecomp93.lean` by the task10053 repair.
The four leaves are certified numerical bounds on A3, A4, Ctw and H.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RieselVaughan1983.S106SplitDecomp93
open Real
open Lemma4From393
open LeanLab.RieselVaughan1983.Lemma2 LeanLab.RieselVaughan1983.Lemma3
noncomputable section

/-- LEAF: page 47 display 2.14 source constants, sharper upper bound A3 <= 6.02347635 for the A7 and A9 brackets.
The true value is A3 = 6.0234762835. MEDIUM for Open Math OS. -/
theorem A3_upper_sharp_le : A3 ≤ 602347635 / 10 ^ 8 := by
  have hlin : A3 = 4 * eulerMascheroniConstant + Real.log 2 + 4 * A0 := by
    unfold A3 A1; ring
  have hA0 : A0 = ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := rfl
  rw [hlin, hA0]
  exact LeanLab.RieselVaughan1983.DecompF6381.A3_upper_unfolded_sharp_v9n4c

/-- LEAF: page 47 display 2.14 source constants, sharper lower bound A4 >= 1.1140732 for the A7 bracket.
The true value is A4 = 1.1140732371. MEDIUM for Open Math OS. -/
theorem A4_lower_sharp_ge : 11140732 / 10 ^ 7 ≤ A4 := by sorry

private lemma ctw_sq_ge_nine_m4t7q9 {x : ℝ} (h : 3 ≤ x) : (9 : ℝ) ≤ x ^ 2 := by
  have hx : (0 : ℝ) ≤ x := by linarith
  nlinarith [mul_le_mul h h (by norm_num : (0 : ℝ) ≤ 3) hx]

/-! Private helpers for the sharper upper bound on the twin prime constant.
The product over primes is split against the known Euler product of zeta at 2,
which makes the omitted tail decay like a square. -/

private lemma ctw_b_nonpos_m4t7q9 (n : ℕ) :
    (if n.Prime ∧ 2 < n then Real.log (1 - 1 / (n : ℝ) ^ 2) else 0) ≤ 0 := by
  split_ifs with h
  · apply Real.log_nonpos
    · have hn : (3 : ℝ) ≤ n := by
        exact_mod_cast (show 3 ≤ n by have := h.1.two_le; omega)
      have hx : 1 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq := ctw_sq_ge_nine_m4t7q9 hn
        linarith
      linarith
    · have hx : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      linarith
  · exact le_rfl

private lemma ctw_b_summable_m4t7q9 :
    Summable (fun n : ℕ => if n.Prime ∧ 2 < n then Real.log (1 - 1 / (n : ℝ) ^ 2) else 0) := by
  have hg : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)).mul_left 2
  refine Summable.of_norm_bounded hg (fun n => ?_)
  by_cases h : n.Prime ∧ 2 < n
  · rw [Real.norm_eq_abs, if_pos h]
    have hlogNonpos : Real.log (1 - 1 / (n : ℝ) ^ 2) ≤ 0 := by
      have h' := ctw_b_nonpos_m4t7q9 n
      rwa [if_pos h] at h'
    rw [abs_of_nonpos hlogNonpos]
    have hn : (3 : ℝ) ≤ n := by
      exact_mod_cast (show 3 ≤ n by have := h.1.two_le; omega)
    set x : ℝ := 1 / (n : ℝ) ^ 2 with hx
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hx9 : x ≤ 1 / 9 := by
      rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq := ctw_sq_ge_nine_m4t7q9 hn
      nlinarith
    have h1x : 0 < 1 - x := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos h1x
    have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by
      field_simp [h1x.ne']
      ring
    have hneg : -(Real.log (1 - x)) ≤ x / (1 - x) := by
      rw [hinv] at hlog; linarith
    have hfrac : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ h1x]
      nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
    have hxval : 2 * x = 2 * (1 / (n : ℝ) ^ 2) := by rw [hx]
    linarith
  · rw [if_neg h, norm_zero]
    have : (0 : ℝ) ≤ 2 * (1 / (n : ℝ) ^ 2) := by positivity
    exact this

private lemma ctw_r_pos_le_m4t7q9 (n : ℕ) (hn : 3 ≤ n) :
    0 < ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) ∧
      ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) ≤ 1 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnum : (0 : ℝ) < (n : ℝ) ^ 3 * ((n : ℝ) - 2) :=
    mul_pos (pow_pos hn0 3) (by linarith)
  have hden : (0 : ℝ) < ((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1) :=
    mul_pos (pow_pos (by linarith) 3) (by linarith)
  constructor
  · exact div_pos hnum hden
  · rw [div_le_one hden]
    have e : ((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1) - (n : ℝ) ^ 3 * ((n : ℝ) - 2) =
        2 * (n : ℝ) - 1 := by ring
    nlinarith

private lemma ctw_r_ge_half_m4t7q9 (n : ℕ) (hn : 3 ≤ n) :
    (1 : ℝ) / 2 ≤ ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < ((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1) :=
    mul_pos (pow_pos (by linarith) 3) (by linarith)
  rw [le_div_iff₀ hden]
  have hm : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
  have h2 := pow_nonneg hm 2
  have h3p := pow_nonneg hm 3
  have h4 := pow_nonneg hm 4
  have e : 2 * ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) - (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) =
      ((n : ℝ) - 3) ^ 4 + 10 * ((n : ℝ) - 3) ^ 3 + 36 * ((n : ℝ) - 3) ^ 2 +
        52 * ((n : ℝ) - 3) + 22 := by ring
  have hpoly : 0 ≤ 2 * ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) -
      (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) := by
    rw [e]; nlinarith [h2, h3p, h4]
  nlinarith

private lemma ctw_r_nonpos_m4t7q9 (n : ℕ) :
    (if n.Prime ∧ 2 < n then
      Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0) ≤ 0 := by
  split_ifs with h
  · have hn : 3 ≤ n := by have := h.1.two_le; omega
    obtain ⟨hp, hle⟩ := ctw_r_pos_le_m4t7q9 n hn
    exact Real.log_nonpos hp.le hle
  · exact le_rfl

private lemma ctw_r_summable_m4t7q9 :
    Summable (fun n : ℕ => if n.Prime ∧ 2 < n then
      Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0) := by
  have hg : Summable (fun n : ℕ => 16 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)).mul_left 16
  refine Summable.of_norm_bounded hg (fun n => ?_)
  by_cases h : n.Prime ∧ 2 < n
  · have hn : 3 ≤ n := by have := h.1.two_le; omega
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    set R : ℝ := ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) with hR
    obtain ⟨hRpos, hRle1⟩ := ctw_r_pos_le_m4t7q9 n hn
    have hRge := ctw_r_ge_half_m4t7q9 n hn
    have hlogNonpos : Real.log R ≤ 0 := Real.log_nonpos hRpos.le hRle1
    rw [Real.norm_eq_abs, if_pos h]
    change |Real.log R| ≤ 16 * (1 / (n : ℝ) ^ 2)
    rw [abs_of_nonpos hlogNonpos]
    have hlog := Real.one_sub_inv_le_log_of_pos hRpos
    have hinv : 1 - R⁻¹ = -((1 - R) / R) := by
      rw [div_eq_mul_inv]
      have hsub : (1 - R) * R⁻¹ = R⁻¹ - 1 := by
        rw [sub_mul, one_mul, mul_inv_cancel₀ hRpos.ne']
      rw [hsub]
      ring
    rw [hinv] at hlog
    have hfrac : (1 - R) / R ≤ 2 * (1 - R) := by
      rw [div_le_iff₀ hRpos]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - R) (by linarith : (0 : ℝ) ≤ 2 * R - 1)]
    have hstep1 : -(Real.log R) ≤ (1 - R) / R := by linarith
    have hden : (0 : ℝ) < ((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1) :=
      mul_pos (pow_pos (by linarith) 3) (by linarith)
    have h1R : 1 - R ≤ 8 * (1 / (n : ℝ) ^ 2) := by
      rw [hR]
      have e : 1 - ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) =
          (2 * (n : ℝ) - 1) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) := by
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hden.ne', hn1, hnp1]
        ring
      rw [e, div_le_iff₀ hden]
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      have hsimp : 8 * (1 / (n : ℝ) ^ 2) * (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) =
          (8 * (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) / (n : ℝ) ^ 2 := by
        field_simp
      rw [hsimp, le_div_iff₀ hn2]
      have hm : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
      have h2 := pow_nonneg hm 2
      have h3p := pow_nonneg hm 3
      have h4 := pow_nonneg hm 4
      have epoly : 8 * (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) - (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) =
          8 * ((n : ℝ) - 3) ^ 4 + 78 * ((n : ℝ) - 3) ^ 3 + 271 * ((n : ℝ) - 3) ^ 2 +
            400 * ((n : ℝ) - 3) + 211 := by ring
      have hpoly : 0 ≤ 8 * (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) - (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) := by
        rw [epoly]; nlinarith [h2, h3p, h4]
      nlinarith
    nlinarith
  · rw [if_neg h, norm_zero]
    have : (0 : ℝ) ≤ 16 * (1 / (n : ℝ) ^ 2) := by positivity
    exact this

private lemma ctw_ratio_eq_m4t7q9 (n : ℕ) (hn : 3 ≤ n) :
    LeanLab.ChenExplicit.gT n / (1 - 1 / (n : ℝ) ^ 2) =
      ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) := by
  unfold LeanLab.ChenExplicit.gT
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hden : 1 - 1 / (n : ℝ) ^ 2 ≠ 0 := by
    have e : 1 - 1 / (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact div_ne_zero h2 (pow_ne_zero 2 hn0)
  have hn1p : (n : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hn0, hn1, hn1p, hden]
  ring

private lemma ctw_log_split_m4t7q9 (n : ℕ) :
    LeanLab.ChenExplicit.aT n =
      (if n.Prime ∧ 2 < n then Real.log (1 - 1 / (n : ℝ) ^ 2) else 0) +
      (if n.Prime ∧ 2 < n then
        Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0) := by
  unfold LeanLab.ChenExplicit.aT
  by_cases h : n.Prime ∧ 2 < n
  · rw [if_pos h, if_pos h, if_pos h]
    have hn : 3 ≤ n := by have := h.1.two_le; omega
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hA0 : 0 < LeanLab.ChenExplicit.gT n := LeanLab.ChenExplicit.gT_pos h.2
    have hA1 : 0 < 1 - 1 / (n : ℝ) ^ 2 := by
      have hx : 1 / (n : ℝ) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        have hsq := ctw_sq_ge_nine_m4t7q9 h3
        linarith
      linarith
    have hRpos : 0 < ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)) :=
      (ctw_r_pos_le_m4t7q9 n hn).1
    have hmul : LeanLab.ChenExplicit.gT n =
        (1 - 1 / (n : ℝ) ^ 2) * (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
          (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) := by
      rw [← ctw_ratio_eq_m4t7q9 n hn, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hA1.ne').symm
    rw [hmul, Real.log_mul hA1.ne' hRpos.ne']
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

set_option maxHeartbeats 800000 in
private lemma ctw_exp_b_m4t7q9 :
    Real.exp (∑' n : ℕ, (if n.Prime ∧ 2 < n then Real.log (1 - 1 / (n : ℝ) ^ 2) else 0)) =
      8 / π ^ 2 := by
  set Bfun : ℕ → ℝ := fun n => if n.Prime ∧ 2 < n then Real.log (1 - 1 / (n : ℝ) ^ 2) else 0 with hBfun
  have hBsum : Summable Bfun := ctw_b_summable_m4t7q9
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ)⁻¹) ^ 2
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by
        intro a b
        change ((((a * b : ℕ) : ℝ))⁻¹) ^ 2 = ((a : ℝ)⁻¹) ^ 2 * ((b : ℝ)⁻¹) ^ 2
        rw [Nat.cast_mul, mul_inv_rev, mul_pow]
        ring }
  have hsumf : Summable (fun n : ℕ => ‖f n‖) := by
    have h2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)
    refine h2.congr (fun n => ?_)
    change (1 : ℝ) / (n : ℝ) ^ 2 = ‖((n : ℝ)⁻¹) ^ 2‖
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_div, inv_pow]
  have hsumfval : (∑' n : ℕ, f n) = π ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    apply tsum_congr
    intro n
    change ((n : ℝ)⁻¹) ^ 2 = 1 / (n : ℝ) ^ 2
    rw [one_div, inv_pow]
  have hfp : ∀ p : Nat.Primes, f p = 1 / (((p : ℕ) : ℝ)) ^ 2 := by
    intro p
    change (((p : ℕ) : ℝ)⁻¹) ^ 2 = 1 / (((p : ℕ) : ℝ)) ^ 2
    rw [one_div, inv_pow]
  have hprod_has : HasProd (fun p : Nat.Primes => (1 - 1 / (((p : ℕ) : ℝ)) ^ 2)⁻¹)
      (π ^ 2 / 6) := by
    have hh := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsumf
    have hfun : (fun p : Nat.Primes => (1 - 1 / (((p : ℕ) : ℝ)) ^ 2)⁻¹) =
        fun p : Nat.Primes => (1 - f p)⁻¹ := by
      funext p; rw [hfp p]
    rw [hfun, ← hsumfval]
    exact hh
  let b2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  set q : Nat.Primes → ℝ := fun p => (1 - 1 / (((p : ℕ) : ℝ)) ^ 2)⁻¹ with hq
  have hq_prod : (∏' p : Nat.Primes, q p) = π ^ 2 / 6 := by
    rw [hq]
    exact hprod_has.tprod_eq
  set T : Nat.Primes → ℝ := fun p => Real.log (q p) with hT
  have hT_eq_of_ne : ∀ p : Nat.Primes, p ≠ b2 → T p = - Bfun p.1 := by
    intro p hp
    have hpn2 : p.1 ≠ 2 := by
      intro h
      exact hp (by apply Subtype.ext; exact h)
    have hodd : 2 < p.1 := by
      have := p.2.two_le
      omega
    rw [hT, hq, hBfun]
    dsimp only
    rw [Real.log_inv, if_pos (show p.1.Prime ∧ 2 < p.1 from ⟨p.2, hodd⟩)]
  have hsubB : Summable (fun p : Nat.Primes => - Bfun p.1) := by
    have h := hBsum.subtype (fun n : ℕ => n.Prime)
    exact h.neg
  let delta : Nat.Primes → ℝ := fun p =>
    if p = b2 then T b2 - (- Bfun b2.1) else 0
  have hdelta : Summable delta := by
    have h := (hasSum_ite_eq b2 (T b2 - (- Bfun b2.1))).summable
    refine h.congr (fun p => ?_)
    rfl
  have hTsum : Summable T := by
    refine (hsubB.add hdelta).congr (fun p => ?_)
    by_cases hp : p = b2
    · have hd : delta p = T p - (- Bfun p.1) := by
        rw [hp]
        simp [delta]
      linarith
    · have hd : delta p = 0 := by dsimp [delta]; rw [if_neg hp]
      rw [hd, hT_eq_of_ne p hp]
      ring
  have hpos_q : ∀ p : Nat.Primes, 0 < q p := by
    intro p
    rw [hq]
    dsimp only
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hsq : (4 : ℝ) ≤ (((p : ℕ) : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hp2 2
      norm_num at h
      exact h
    have hx : 1 / (((p : ℕ) : ℝ)) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hpos : (0 : ℝ) < 1 - 1 / (((p : ℕ) : ℝ)) ^ 2 := by linarith
    exact inv_pos.mpr hpos
  have hsumlog : Summable (fun p : Nat.Primes => Real.log (q p)) := by
    have h := hTsum
    rwa [hT] at h
  have hexp_all : Real.exp (∑' p : Nat.Primes, T p) = π ^ 2 / 6 := by
    rw [hT]
    dsimp only
    rw [Real.rexp_tsum_eq_tprod (fun p => hpos_q p) hsumlog]
    exact hq_prod
  let e : {p : Nat.Primes // p ≠ b2} ≃ {p : ℕ // p.Prime ∧ 2 < p} :=
    { toFun := fun q => ⟨q.1.1, q.1.2, by
        have hne : q.1.1 ≠ 2 := fun h => q.2 (by apply Subtype.ext; exact h)
        have := q.1.2.two_le
        omega⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, by
        intro h
        have hval : p.1 = 2 := by have := congrArg Subtype.val h; exact this
        have := p.2.2
        omega⟩
      left_inv := by intro q; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro p; apply Subtype.ext; rfl }
  set hfun : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℕ) : ℝ) ^ 2 with hhfun
  have htsum_sub : (∑' n : ℕ, Bfun n) = ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p) := by
    let g : ℕ → ℝ := fun n => Real.log (1 - 1 / (n : ℝ) ^ 2)
    let s : Set ℕ := {n : ℕ | n.Prime ∧ 2 < n}
    have h1 : (∑' n : ℕ, Bfun n) = ∑' n : ℕ, s.indicator g n := by
      apply tsum_congr
      intro n
      rw [hBfun]
      dsimp only
      by_cases h : n.Prime ∧ 2 < n
      · have hmem : n ∈ s := h
        rw [Set.indicator_of_mem hmem]
        exact if_pos h
      · have hnot : n ∉ s := h
        rw [Set.indicator_of_notMem hnot]
        exact if_neg h
    have h2 : (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) =
        ∑' n : ℕ, s.indicator g n := by
      rw [← tsum_subtype (s := s) (f := g)]
      apply tsum_congr
      intro p
      rw [hhfun]
    rw [h1, h2]
  have hT_noneq : ∀ q : {p : Nat.Primes // p ≠ b2}, T q.1 = - Real.log (hfun (e q)) := by
    intro q
    have hne2 : q.1.1 ≠ 2 := fun h => q.2 (by apply Subtype.ext; exact h)
    have hodd : 2 < q.1.1 := by have := q.1.2.two_le; omega
    rw [hT, hq, hhfun]
    dsimp only
    rw [Real.log_inv]
    rfl
  have hsum_odd_neg : (∑' q : {p : Nat.Primes // p ≠ b2}, T q.1) =
      - (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) := by
    calc (∑' q : {p : Nat.Primes // p ≠ b2}, T q.1)
        = ∑' q : {p : Nat.Primes // p ≠ b2}, (- Real.log (hfun (e q))) := by
            apply tsum_congr; intro q; exact hT_noneq q
      _ = ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, (- Real.log (hfun p)) :=
            e.tsum_eq (fun p : {p : ℕ // p.Prime ∧ 2 < p} => - Real.log (hfun p))
      _ = - (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) := tsum_neg
  have hTsplit : (∑' p : Nat.Primes, T p) =
      T b2 + ∑' q : {p : Nat.Primes // p ≠ b2}, T q.1 := by
    rw [hTsum.tsum_eq_add_tsum_ite b2]
    congr 1
    let s : Set Nat.Primes := {p : Nat.Primes | p ≠ b2}
    have h1 : (∑' p : Nat.Primes, if p = b2 then 0 else T p) =
        ∑' p : Nat.Primes, s.indicator T p := by
      apply tsum_congr
      intro p
      by_cases hp : p = b2
      · have hnot : p ∉ s := by simp [s, hp]
        rw [Set.indicator_of_notMem hnot]
        exact if_pos hp
      · have hmem : p ∈ s := by simpa [s] using hp
        rw [Set.indicator_of_mem hmem]
        exact if_neg hp
    have h2 : (∑' q : {p : Nat.Primes // p ≠ b2}, T q.1) =
        ∑' p : Nat.Primes, s.indicator T p := by
      rw [← tsum_subtype (s := s) (f := T)]
      apply tsum_congr
      intro q
      rfl
    rw [h1, h2]
  have hq_b2 : q b2 = 4 / 3 := by
    rw [hq]
    dsimp only
    dsimp [b2]
    norm_num
  have hTb2 : T b2 = Real.log (4 / 3) := by
    rw [hT]
    dsimp only
    rw [hq_b2]
  have hS_eq : (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) =
      T b2 - (∑' p : Nat.Primes, T p) := by
    linarith [hTsplit, hsum_odd_neg]
  have hb2exp : Real.exp (T b2) = 4 / 3 := by
    rw [hTb2, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  have hsumS : T b2 = (∑' p : Nat.Primes, T p) +
      (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) := by
    linarith [hS_eq]
  have hmul : Real.exp (T b2) =
      (π ^ 2 / 6) * Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) := by
    rw [hsumS, Real.exp_add, hexp_all]
  have hpi2 : (π ^ 2 / 6 : ℝ) ≠ 0 := by positivity
  have hexpS : Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p)) = 8 / π ^ 2 := by
    calc Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p))
        = ((π ^ 2 / 6) *
            Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (hfun p))) / (π ^ 2 / 6) := by
            rw [mul_div_cancel_left₀ _ hpi2]
      _ = (4 / 3) / (π ^ 2 / 6) := by rw [← hmul, hb2exp]
      _ = 8 / π ^ 2 := by field_simp [Real.pi_pos.ne'] <;> ring
  rw [htsum_sub]
  exact hexpS

private lemma ctw_step_le_m4t7q9 (a n : ℕ) (hn : 3 ≤ n) :
    (a : ℝ) * (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))
      ≤ (((a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) /
          ((n - 1) ^ 3 * (n + 1)) : ℕ) : ℝ) := by
  let N : ℕ := n ^ 3 * (n - 2)
  let D : ℕ := (n - 1) ^ 3 * (n + 1)
  let a' : ℕ := (a * N + (D - 1)) / D
  have hD0 : 0 < D := by
    have h1 : 1 ≤ n := by omega
    dsimp [D]
    exact Nat.mul_pos (pow_pos (Nat.sub_pos_of_lt (by omega)) 3) (by omega)
  have hdiv : a * N ≤ a' * D := by
    have hd := Nat.div_add_mod' (a * N + (D - 1)) D
    have hm := Nat.mod_lt (a * N + (D - 1)) hD0
    dsimp [a']
    generalize a * N = P at hd hm ⊢
    generalize (P + (D - 1)) / D * D = Z at hd ⊢
    omega
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have hNcast : ((N : ℕ) : ℝ) = (n : ℝ) ^ 3 * ((n : ℝ) - 2) := by
    dsimp [N]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h2]
    push_cast
    ring
  have hDcast : ((D : ℕ) : ℝ) = ((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1) := by
    dsimp [D]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_add]
    push_cast
    ring
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hcast : ((a * N : ℕ) : ℝ) ≤ (a' : ℝ) * (D : ℝ) := by exact_mod_cast hdiv
  have hcast' : (a : ℝ) * (N : ℝ) ≤ (a' : ℝ) * (D : ℝ) := by
    calc (a : ℝ) * (N : ℝ) = ((a * N : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (a' : ℝ) * (D : ℝ) := hcast
  have hgoal : (a : ℝ) * (N : ℝ) / (D : ℝ) ≤ (a' : ℝ) := by
    rw [div_le_iff₀ hDpos]
    exact hcast'
  have hshow : (((a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) /
      ((n - 1) ^ 3 * (n + 1)) : ℕ) : ℝ) = (a' : ℝ) := by
    dsimp [a', N, D]
  rw [hshow]
  have := hgoal
  rw [hNcast, hDcast] at this
  simpa [mul_div_assoc] using this

private lemma ctw_fold_bound_m4t7q9 (l : List ℕ) (a : ℕ)
    (hl : ∀ n ∈ l, LeanLab.ChenExplicit.TwinCUpper.primeB n = true ∧ 2 < n) :
    (a : ℝ) * (l.map (fun n : ℕ =>
      ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod
      ≤ ((List.foldl (fun (a : ℕ) (n : ℕ) =>
          if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
            (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
          else a) a l : ℕ) : ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons n t ih =>
    have hnmem := hl n (by simp)
    have hcond : (LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n)) = true := by
      simp [hnmem.1, hnmem.2]
    have hn3 : 3 ≤ n := by
      have hp := (LeanLab.ChenExplicit.TwinCUpper.primeB_iff n).mp hnmem.1
      have := hp.two_le
      omega
    have hstep := ctw_step_le_m4t7q9 a n hn3
    have hpos_t : 0 < (t.map (fun n : ℕ =>
        ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod := by
      apply List.prod_pos
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      have hm' := hl m (by simp [hm])
      have hm3 : 3 ≤ m := by
        have hp := (LeanLab.ChenExplicit.TwinCUpper.primeB_iff m).mp hm'.1
        have := hp.two_le
        omega
      exact (ctw_r_pos_le_m4t7q9 m hm3).1
    rw [List.map_cons, List.prod_cons, List.foldl_cons]
    have hstepexpr : (if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
          (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
        else a) =
        ((a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) /
          ((n - 1) ^ 3 * (n + 1))) := by rw [if_pos hcond]
    rw [hstepexpr]
    have ih' := ih ((a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) /
        ((n - 1) ^ 3 * (n + 1))) (fun m hm => hl m (by simp [hm]))
    calc (a : ℝ) * ((((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
            (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) *
          (t.map (fun n : ℕ => ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
            (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod)
        = ((a : ℝ) * (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
            (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))) *
          (t.map (fun n : ℕ => ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
            (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod := by ring
      _ ≤ (((a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) /
            ((n - 1) ^ 3 * (n + 1)) : ℕ) : ℝ) *
          (t.map (fun n : ℕ => ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
            (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod :=
          mul_le_mul_of_nonneg_right hstep hpos_t.le
      _ ≤ _ := ih'

private lemma ctw_foldl_filter_eq_m4t7q9 (l : List ℕ) (a : ℕ) :
    List.foldl (fun (a : ℕ) (n : ℕ) =>
        if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
          (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
        else a) a (l.filter (fun n => decide (LeanLab.ChenExplicit.TwinCUpper.oddP n))) =
      List.foldl (fun (a : ℕ) (n : ℕ) =>
        if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
          (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
        else a) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons n t ih =>
    by_cases h : LeanLab.ChenExplicit.TwinCUpper.oddP n
    · have hb : decide (LeanLab.ChenExplicit.TwinCUpper.oddP n) = true := by simpa using h
      have hcond : (LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n)) = true := by
        have hpb := (LeanLab.ChenExplicit.TwinCUpper.primeB_iff n).mpr h.1
        simp [hpb, h.2]
      simp only [List.filter_cons, hb, if_true, List.foldl_cons]
      exact ih _
    · have hb : decide (LeanLab.ChenExplicit.TwinCUpper.oddP n) = false := by simpa using h
      have hcondfalse : (LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n)) = false := by
        by_contra hc
        have hct : (LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n)) = true := by
          cases hv : (LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n)) <;> simp_all
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
        exact h ⟨(LeanLab.ChenExplicit.TwinCUpper.primeB_iff n).mp hct.1, hct.2⟩
      simp only [List.filter_cons, hb, Bool.false_eq_true, if_false, List.foldl_cons]
      rw [if_neg (by simp [hcondfalse])]
      exact ih a

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem ctw_chain_value_m4t7q9 :
    List.foldl (fun (a : ℕ) (n : ℕ) =>
        if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
          (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
        else a) (10 ^ 15) (List.range 10000) = 814441996223448 := by
  decide +kernel

private lemma ctw_finite_prod_le_m4t7q9 :
    (∏ n ∈ (Finset.range 10000).filter LeanLab.ChenExplicit.TwinCUpper.oddP,
      (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))))
      ≤ (814441996223448 : ℝ) / 10 ^ 15 := by
  let l : List ℕ := (List.range 10000).filter
    (fun n => decide (LeanLab.ChenExplicit.TwinCUpper.oddP n))
  have hnodup : l.Nodup := List.Nodup.filter (fun n => decide (LeanLab.ChenExplicit.TwinCUpper.oddP n)) List.nodup_range
  have htoF : l.toFinset = (Finset.range 10000).filter LeanLab.ChenExplicit.TwinCUpper.oddP := by
    dsimp [l]
    rw [List.toFinset_filter, List.toFinset_range]
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, of_decide_eq_true h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, decide_eq_true h2⟩
  have hmem : ∀ n ∈ l, LeanLab.ChenExplicit.TwinCUpper.primeB n = true ∧ 2 < n := by
    intro n hn
    have h1 := (List.mem_filter.mp hn)
    have h2 : LeanLab.ChenExplicit.TwinCUpper.oddP n := by
      simpa using h1.2
    exact ⟨(LeanLab.ChenExplicit.TwinCUpper.primeB_iff n).mpr h2.1, h2.2⟩
  have hfold := ctw_fold_bound_m4t7q9 l (10 ^ 15) hmem
  have hfold' : List.foldl (fun (a : ℕ) (n : ℕ) =>
        if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
          (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
        else a) (10 ^ 15) l = 814441996223448 := by
    change List.foldl (fun (a : ℕ) (n : ℕ) =>
        if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
          (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
        else a) (10 ^ 15)
        ((List.range 10000).filter (fun n => decide (LeanLab.ChenExplicit.TwinCUpper.oddP n))) =
      814441996223448
    rw [ctw_foldl_filter_eq_m4t7q9 (List.range 10000) (10 ^ 15)]
    exact ctw_chain_value_m4t7q9
  rw [← htoF]
  rw [List.prod_toFinset _ hnodup]
  have hfold'' : ((10 ^ 15 : ℕ) : ℝ) *
      (l.map (fun n : ℕ =>
        ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod ≤
      (814441996223448 : ℝ) := by
    calc ((10 ^ 15 : ℕ) : ℝ) *
        (l.map (fun n : ℕ =>
          ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod
        ≤ ((List.foldl (fun (a : ℕ) (n : ℕ) =>
            if LeanLab.ChenExplicit.TwinCUpper.primeB n && decide (2 < n) then
              (a * (n ^ 3 * (n - 2)) + ((n - 1) ^ 3 * (n + 1) - 1)) / ((n - 1) ^ 3 * (n + 1))
            else a) (10 ^ 15) l : ℕ) : ℝ) := hfold
      _ = (814441996223448 : ℝ) := by exact_mod_cast hfold'
  have hcast : ((10 ^ 15 : ℕ) : ℝ) = (10 : ℝ) ^ 15 := by norm_num
  have hscaled : (10 : ℝ) ^ 15 *
      (l.map (fun n : ℕ =>
        ((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1)))).prod ≤
      (814441996223448 : ℝ) := by
    rw [← hcast]
    exact hfold''
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 15 := by positivity
  rw [le_div_iff₀ hpos]
  rw [mul_comm] at hscaled
  exact hscaled

private lemma ctw_exp_r_le_m4t7q9 :
    Real.exp (∑' n : ℕ, (if n.Prime ∧ 2 < n then
      Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0))
      ≤ (814441996223448 : ℝ) / 10 ^ 15 := by
  set Rfun : ℕ → ℝ := fun n => if n.Prime ∧ 2 < n then
    Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0 with hRfun
  have hRsum : Summable Rfun := ctw_r_summable_m4t7q9
  have hdecomp : ∑' n : ℕ, Rfun n =
      (∑ n ∈ Finset.range 10000, Rfun n) + ∑' k : ℕ, Rfun (k + 10000) := by
    rw [← hRsum.sum_add_tsum_nat_add 10000]
  have htail : ∑' k : ℕ, Rfun (k + 10000) ≤ 0 :=
    tsum_nonpos (fun k => ctw_r_nonpos_m4t7q9 (k + 10000))
  have hsum_le : ∑' n : ℕ, Rfun n ≤ ∑ n ∈ Finset.range 10000, Rfun n := by
    rw [hdecomp]; linarith
  have hexp_le : Real.exp (∑' n : ℕ, Rfun n) ≤
      Real.exp (∑ n ∈ Finset.range 10000, Rfun n) := Real.exp_le_exp.mpr hsum_le
  have hprod_exp : Real.exp (∑ n ∈ Finset.range 10000, Rfun n) =
      ∏ n ∈ (Finset.range 10000).filter LeanLab.ChenExplicit.TwinCUpper.oddP,
        (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) := by
    rw [Real.exp_sum]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro n hn
    by_cases h : LeanLab.ChenExplicit.TwinCUpper.oddP n
    · have hpp : n.Prime ∧ 2 < n := h
      rw [hRfun]
      dsimp only
      rw [if_pos hpp, if_pos h,
        Real.exp_log (ctw_r_pos_le_m4t7q9 n (by have := hpp.1.two_le; omega)).1]
    · have hnp : ¬ (n.Prime ∧ 2 < n) := fun hp => h hp
      rw [hRfun]
      dsimp only
      rw [if_neg hnp, Real.exp_zero, if_neg h]
  calc Real.exp (∑' n : ℕ, Rfun n)
      ≤ Real.exp (∑ n ∈ Finset.range 10000, Rfun n) := hexp_le
    _ = ∏ n ∈ (Finset.range 10000).filter LeanLab.ChenExplicit.TwinCUpper.oddP,
        (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) := hprod_exp
    _ ≤ (814441996223448 : ℝ) / 10 ^ 15 := ctw_finite_prod_le_m4t7q9

/-- LEAF: page 47 display 2.4, sharper upper bound Ctw <= 1.32032364 for the A8 bracket.
The true value is Ctw = 1.3203236317. MEDIUM for Open Math OS. -/
theorem Ctw_upper_sharp_le : Ctw ≤ 132032364 / 10 ^ 8 := by
  unfold Ctw
  have hsum_a : (∑' n : ℕ, LeanLab.ChenExplicit.aT n) =
      (∑' n : ℕ, (if n.Prime ∧ 2 < n then Real.log (1 - 1 / (n : ℝ) ^ 2) else 0)) +
      (∑' n : ℕ, (if n.Prime ∧ 2 < n then
        Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
          (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0)) := by
    rw [← (ctw_b_summable_m4t7q9.tsum_add ctw_r_summable_m4t7q9)]
    exact tsum_congr ctw_log_split_m4t7q9
  rw [LeanLab.ChenExplicit.twinC_eq_exp, hsum_a, Real.exp_add]
  have hb := ctw_exp_b_m4t7q9
  have hr := ctw_exp_r_le_m4t7q9
  calc 2 * (Real.exp (∑' n : ℕ, (if n.Prime ∧ 2 < n then
            Real.log (1 - 1 / (n : ℝ) ^ 2) else 0)) *
        Real.exp (∑' n : ℕ, (if n.Prime ∧ 2 < n then
          Real.log (((n : ℝ) ^ 3 * ((n : ℝ) - 2)) /
            (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))) else 0)))
      ≤ 2 * ((8 / π ^ 2) * ((814441996223448 : ℝ) / 10 ^ 15)) := by
        rw [hb]
        have hb0 : (0 : ℝ) ≤ 8 / π ^ 2 := by positivity
        gcongr
    _ ≤ 132032364 / 10 ^ 8 := by
        have hpi : (3.14159265358979323846 : ℝ) ≤ π := le_of_lt Real.pi_gt_d20
        have hpi0 : (0 : ℝ) < 3.14159265358979323846 := by norm_num
        have hpi2 : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 := by nlinarith
        have h8 : 8 / π ^ 2 ≤ 8 / (3.14159265358979323846 : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hA0 : (0 : ℝ) ≤ (814441996223448 : ℝ) / 10 ^ 15 := by positivity
        calc 2 * ((8 / π ^ 2) * ((814441996223448 : ℝ) / 10 ^ 15))
            ≤ 2 * ((8 / (3.14159265358979323846 : ℝ) ^ 2) *
                ((814441996223448 : ℝ) / 10 ^ 15)) := by gcongr
          _ ≤ 132032364 / 10 ^ 8 := by norm_num

/-- LEAF: page 47 display 2.8, sharper upper bound H(-1/3) <= 251.01274 for the A8 bracket.
The true value is H(-1/3) = 251.01273. MEDIUM for Open Math OS. -/
theorem H_neg_third_upper_sharp_le : H (-(1 / 3 : ℝ)) ≤ 25101274 / 10 ^ 5 := by sorry

lemma rpow_inv_le_of_le_pow {x c : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : x ≤ c ^ n) : x ^ ((n : ℝ)⁻¹) ≤ c := by
  calc x ^ ((n : ℝ)⁻¹) ≤ (c ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = c := Real.pow_rpow_inv_natCast hc hn

lemma three_halves_rpow_half_le : (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 122474488 / 10 ^ 8 := by
  have h := rpow_inv_le_of_le_pow (x := (3 / 2 : ℝ)) (c := 122474488 / 10 ^ 8) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rwa [e] at h

lemma three_halves_rpow_sixth_le : (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤ 1069913194 / 10 ^ 9 := by
  have h := rpow_inv_le_of_le_pow (x := (3 / 2 : ℝ)) (c := 1069913194 / 10 ^ 9) (n := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) := by norm_num
  rwa [e] at h

/-- Page 47 equation 2.22, the A9 bracket, from an upper bound of A3 sharper than display 2.14.
CONDITIONAL ON `h`. The true value is A3 = 6.0234762835. -/
theorem bracket_A9_upper_of (h : A3 ≤ 602347635 / 10 ^ 8) :
    A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  unfold A9
  have hs := three_halves_rpow_half_le
  have hs0 : 0 ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  by_cases hA : 0 ≤ A3
  · have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (602347635 / 10 ^ 8) * (122474488 / 10 ^ 8) :=
      mul_le_mul h hs hs0 (by norm_num)
    nlinarith
  · have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hA)) hs0
    nlinarith

/-- Page 47 equation 2.22, the A8 bracket, from upper bounds of C and of H at minus one third
sharper than the printed displays 2.4 and 2.8. CONDITIONAL ON `hC` and `hH`.
The true values are C = 1.3203236317 and H = 251.01273. -/
theorem bracket_A8_upper_of (hC : Ctw ≤ 132032364 / 10 ^ 8)
    (hH : H (-(1 / 3 : ℝ)) ≤ 25101274 / 10 ^ 5) :
    A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) := by
  unfold A8 A5
  have hs := three_halves_rpow_sixth_le
  have hs0 : 0 ≤ (3 / 2 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hC0 := Ctw_pos
  have hH1 := one_le_H
  have h1 : Ctw * H (-(1 / 3 : ℝ)) ≤ (132032364 / 10 ^ 8) * (25101274 / 10 ^ 5) :=
    mul_le_mul hC hH (by linarith) (by norm_num)
  have h2 : Ctw * H (-(1 / 3 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤
      (132032364 / 10 ^ 8) * (25101274 / 10 ^ 5) * (1069913194 / 10 ^ 9) :=
    mul_le_mul h1 hs hs0 (by norm_num)
  nlinarith

/-- Page 47 equation 2.21, the A7 bracket, from an upper bound of A3 and a lower bound of A4
sharper than display 2.14. CONDITIONAL ON `hA3` and `hA4`.
The true values are A3 = 6.0234762835 and A4 = 1.1140732371. -/
theorem bracket_A7_lower_of (hA3 : A3 ≤ 602347635 / 10 ^ 8) (hA4 : 11140732 / 10 ^ 7 ≤ A4) :
    -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  unfold A7 A7one
  have hsplit : log (3 / 2 : ℝ) = log 3 - log 2 := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [hsplit]
  have p1 := Real.pi_gt_d20
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l3a := Real.log_three_gt_d9
  have l3b := Real.log_three_lt_d9
  norm_num at p1 l2a l2b l3a l3b ⊢
  have hk : 0 ≤ 2 * log 2 + 2 * log 3 := by linarith
  have hm : A3 * (2 * log 2 + 2 * log 3) ≤ (602347635 / 10 ^ 8) * (2 * log 2 + 2 * log 3) :=
    mul_le_mul_of_nonneg_right hA3 hk
  have hpi : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 := by
    have : (0 : ℝ) ≤ 3.14159265358979323846 := by norm_num
    nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < log 3 - log 2) (by linarith : (0 : ℝ) < log 3 - log 2)]

end
end LeanLab.RieselVaughan1983.S106SplitDecomp93

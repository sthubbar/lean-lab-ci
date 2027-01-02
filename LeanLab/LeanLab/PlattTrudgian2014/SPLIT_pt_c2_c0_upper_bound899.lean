/-
Split unit of theorem pt_c2_c0_upper_bound899.
The target is an upper bound on the product of the actual odd modulus constant
actualC2_125 and the Euler product paperC0. The leaves below separate the upper bound on
paperC0, the explicit finite partial sum upper bound for actualC2_125, the tail estimate
for the remainder of the series and the termwise nonnegativity of the series. The assembly
combines them without using the target theorem.
-/
import LeanLab.PlattTrudgian2014.DecompJ899

namespace LeanLab.PlattTrudgian2014

private lemma summable_inv_sub_one_sq_q8w4 :
    Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun n => ?_
  push_cast; ring_nf

private lemma log_one_sub_ge_neg_two_mul_q8w4 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) :
    -(2 * y) ≤ Real.log (1 - y) := by
  have hpos : 0 < 1 - y := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 - y)⁻¹ ≤ 1 + 2 * y := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

private lemma log_one_sub_nonpos_q8w4 {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1) :
    Real.log (1 - y) ≤ 0 := by
  exact Real.log_nonpos (by linarith) (by linarith)

private lemma gT_u_eq_q8w4 (n : ℕ) (hn : 3 ≤ n) :
    1 - 1 / ((n : ℝ) - 1) ^ 2
    = (1 - 1 / (n : ℝ) ^ 2) * (1 - 1 / (n : ℝ) ^ 3) ^ 2 *
      ((n : ℝ) ^ 9 * ((n : ℝ) - 2) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2)) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) - 1 ≠ 0 := by nlinarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by nlinarith
  have h4 : (n : ℝ) ^ 2 + (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma u_bounds_q8w4 (n : ℕ) (hn : 3 ≤ n) :
    (0 : ℝ) < ((n : ℝ) ^ 9 * ((n : ℝ) - 2) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2))
    ∧ ((n : ℝ) ^ 9 * ((n : ℝ) - 2) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2)) ≤ 1
    ∧ (1 / 54 : ℝ) ≤ ((n : ℝ) ^ 9 * ((n : ℝ) - 2) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2))
    ∧ (1 - ((n : ℝ) ^ 9 * ((n : ℝ) - 2) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2)))
        ≤ 12 / ((n : ℝ) - 1) ^ 2 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hn3 : 0 < (n : ℝ) + 1 := by linarith
  have hn4 : 0 < (n : ℝ) ^ 2 + (n : ℝ) + 1 := by positivity
  have hdenpos : 0 < (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) := by positivity
  have hnumpos : 0 < (n : ℝ) ^ 9 * ((n : ℝ) - 2) := by positivity
  set t : ℝ := (n : ℝ) - 3 with htdef
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hn_eq : (n : ℝ) = t + 3 := by dsimp [t]; ring
  have h54 : (0 : ℝ) ≤ 54 * ((n : ℝ) ^ 9 * ((n : ℝ) - 2)) -
      (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) := by
    rw [hn_eq]; ring_nf; positivity
  have hle1 : (0 : ℝ) ≤ (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) -
      ((n : ℝ) ^ 9 * ((n : ℝ) - 2)) := by
    rw [hn_eq]; ring_nf; positivity
  have htail : (0 : ℝ) ≤ 12 * (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) -
      ((((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) -
        ((n : ℝ) ^ 9 * ((n : ℝ) - 2))) * ((n : ℝ) - 1) ^ 2 := by
    rw [hn_eq]; ring_nf; positivity
  refine ⟨div_pos hnumpos hdenpos, ?_, ?_, ?_⟩
  · rw [div_le_one hdenpos]; linarith
  · rw [le_div_iff₀ hdenpos]; linarith
  · have hpos1 : 0 < ((n : ℝ) - 1) ^ 2 := by exact pow_pos hn1 2
    have hmul : (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2 -
        (n : ℝ) ^ 9 * ((n : ℝ) - 2)) * ((n : ℝ) - 1) ^ 2 ≤
        12 * (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) := by
      linarith
    have hrew : 1 - ((n : ℝ) ^ 9 * ((n : ℝ) - 2) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2))
        = ((((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) -
        (n : ℝ) ^ 9 * ((n : ℝ) - 2)) /
        (((n : ℝ) - 1) ^ 5 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) ^ 2) := by
      rw [sub_div, div_self hdenpos.ne']
    rw [hrew, div_le_div_iff₀ hdenpos hpos1]
    linarith

private lemma summable_log_v2_q8w4 :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / (p : ℝ) ^ 2)) := by
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2) :=
    summable_inv_sub_one_sq_q8w4.comp_injective (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) - 1) ^ 2)
      Subtype.val_injective
  refine Summable.of_norm_bounded (hbase.mul_left 2) fun p => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ (p : ℕ) by have := p.2.2; omega)
  have hy0 : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
  have hy : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hge := log_one_sub_ge_neg_two_mul_q8w4 hy0 (hy.trans (by norm_num))
  have hle := log_one_sub_nonpos_q8w4 hy0 (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonpos hle]
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2 : (2 : ℝ) * (1 / (p : ℝ) ^ 2) ≤ 2 * (1 / ((p : ℝ) - 1) ^ 2) := by
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (pow_pos hp0 2) (pow_pos hp1 2)]
    nlinarith
  linarith

private lemma summable_log_v3_q8w4 :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / (p : ℝ) ^ 3)) := by
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2) :=
    summable_inv_sub_one_sq_q8w4.comp_injective (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) - 1) ^ 2)
      Subtype.val_injective
  refine Summable.of_norm_bounded (hbase.mul_left 2) fun p => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ (p : ℕ) by have := p.2.2; omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hy0 : 0 ≤ 1 / (p : ℝ) ^ 3 := by positivity
  have hy : 1 / (p : ℝ) ^ 3 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (pow_pos hp0 3) (by norm_num)]
    have hcube : (27 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hp3 3
      norm_num at hh
      exact hh
    linarith
  have hge := log_one_sub_ge_neg_two_mul_q8w4 hy0 (hy.trans (by norm_num))
  have hle := log_one_sub_nonpos_q8w4 hy0 (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonpos hle]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2 : (2 : ℝ) * (1 / (p : ℝ) ^ 3) ≤ 2 * (1 / ((p : ℝ) - 1) ^ 2) := by
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (pow_pos hp0 3) (pow_pos hp1 2)]
    nlinarith [pow_pos hp1 2, pow_pos hp0 3]
  linarith

private lemma summable_log_u_q8w4 :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) := by
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2) :=
    summable_inv_sub_one_sq_q8w4.comp_injective (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) - 1) ^ 2)
      Subtype.val_injective
  refine Summable.of_norm_bounded (hbase.mul_left 648) fun p => ?_
  have hp3 : 3 ≤ (p : ℕ) := by have := p.2.2; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hb := u_bounds_q8w4 (p : ℕ) hp3
  obtain ⟨hpos, hle1, hge54, htail⟩ := hb
  set u : ℝ := (p : ℝ) ^ 9 * ((p : ℝ) - 2) /
      (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2) with hu
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hpos.le hle1
  have hu_inv_le : u⁻¹ ≤ 54 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [hge54]
  have hlog_le : - Real.log u ≤ 648 * (1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    have hlogeq : - Real.log u = Real.log u⁻¹ := by rw [Real.log_inv]
    rw [hlogeq]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h2 : u⁻¹ - 1 ≤ 54 * (1 - u) := by
      have hmul : u⁻¹ * u = 1 := inv_mul_cancel₀ hpos.ne'
      nlinarith [hpos, hge54, hu_inv_le, hmul]
    have h3 : 54 * (1 - u) ≤ 54 * (12 / ((p : ℝ) - 1) ^ 2) := by
      have : 1 - u ≤ 12 / ((p : ℝ) - 1) ^ 2 := htail
      linarith
    have h4 : 54 * (12 / ((p : ℝ) - 1) ^ 2) = 648 / ((p : ℝ) - 1) ^ 2 := by ring
    have h5 : 648 / ((p : ℝ) - 1) ^ 2 = 648 * (1 / ((p : ℝ) - 1) ^ 2) := by ring
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
  linarith


private lemma summable_log_g_q8w4 :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2) :=
    summable_inv_sub_one_sq_q8w4.comp_injective (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) - 1) ^ 2)
      Subtype.val_injective
  refine Summable.of_norm_bounded (hbase.mul_left 2) fun p => ?_
  have hp3 : 3 ≤ (p : ℕ) := by have := p.2.2; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hy0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
  have hy : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (pow_pos hp1 2) (by norm_num)]
    nlinarith [pow_pos hp1 2]
  have hge := log_one_sub_ge_neg_two_mul_q8w4 hy0 hy
  have hle := log_one_sub_nonpos_q8w4 hy0 (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonpos hle]
  have h2 : (2 : ℝ) * (1 / ((p : ℝ) - 1) ^ 2) ≤
      2 * (1 / (((p : ℕ) : ℝ) - 1) ^ 2) := le_rfl
  linarith

private lemma log_g_decomp_q8w4 (p : {p : ℕ // p.Prime ∧ 2 < p}) :
    Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2)
    = Real.log (1 - 1 / (p : ℝ) ^ 2)
      + 2 * Real.log (1 - 1 / (p : ℝ) ^ 3)
      + Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) := by
  have hp3 : 3 ≤ (p : ℕ) := by have := p.2.2; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h1 : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hp0 2)]; nlinarith
  have h2 : 0 < 1 - 1 / (p : ℝ) ^ 3 := by
    rw [sub_pos, div_lt_one (pow_pos hp0 3)]; nlinarith [pow_pos hp0 3]
  have hu : 0 < ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) :=
    (u_bounds_q8w4 (p : ℕ) hp3).1
  have hEq := gT_u_eq_q8w4 (p : ℕ) hp3
  rw [hEq, Real.log_mul (mul_pos h1 (pow_pos h2 2)).ne' hu.ne',
      Real.log_mul h1.ne' (pow_pos h2 2).ne', Real.log_pow]
  norm_num

private lemma paperC0_exp_repr_q8w4 :
    paperC0 = Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
  unfold paperC0
  exact (Real.rexp_tsum_eq_tprod
    (fun p => by
      have hp3 : 3 ≤ (p : ℕ) := by have := p.2.2; omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (pow_pos hp1 2) (by norm_num)]
        nlinarith [pow_pos hp1 2]
      linarith [this])
    summable_log_g_q8w4).symm


private lemma exp_sum_log_v2_eq_q8w4 :
    Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      Real.log (1 - 1 / (p : ℝ) ^ 2)) = 8 / Real.pi ^ 2 := by
  have hsumN : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsumPr : Summable (fun p : Nat.Primes =>
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) := by
    have hdom0 : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
      hsumN.comp_injective (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) Subtype.val_injective
    refine Summable.of_norm_bounded (hdom0.mul_left 2) fun p => ?_
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hpos : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_one (pow_pos hp0 2)]; nlinarith
    have hy0 : 0 ≤ 1 / ((p : ℕ) : ℝ) ^ 2 := by positivity
    have hy : 1 / ((p : ℕ) : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (pow_pos hp0 2) (by norm_num)]; nlinarith
    have hge := log_one_sub_ge_neg_two_mul_q8w4 hy0 hy
    have hle := Real.log_nonpos hpos.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hle]
    have hshape : (2 : ℝ) * (1 / ((p : ℕ) : ℝ) ^ 2) = 2 * (1 / ((p : ℕ) : ℝ) ^ 2) := rfl
    linarith
  have hterm (p : Nat.Primes) :
      -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ)))
        = Complex.ofReal (- Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) := by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hposR : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_one (pow_pos hp0 2)]; nlinarith
    have hcast : (1 : ℂ) - (p : ℂ) ^ (-(2 : ℂ))
        = Complex.ofReal (1 - 1 / ((p : ℕ) : ℝ) ^ 2) := by
      rw [Complex.cpow_neg, Complex.cpow_two]
      push_cast
      ring
    rw [hcast, ← Complex.ofReal_log hposR.le]
    simp
  have hcomplex_eq :
      (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ))))
        = Complex.ofReal (-(∑' p : Nat.Primes,
          Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))) := by
    calc (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ))))
        = ∑' p : Nat.Primes, Complex.ofReal (-Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) :=
          tsum_congr hterm
      _ = Complex.ofReal (∑' p : Nat.Primes, -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) :=
          (Complex.ofReal_tsum _).symm
      _ = Complex.ofReal (-(∑' p : Nat.Primes,
          Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))) := by rw [tsum_neg]
  have hE := riemannZeta_eulerProduct_exp_log (s := (2 : ℂ)) (by norm_num)
  rw [hcomplex_eq, ← Complex.ofReal_exp, riemannZeta_two] at hE
  have hEreal : Real.exp (-(∑' p : Nat.Primes,
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))) = Real.pi ^ 2 / 6 := by
    apply Complex.ofReal_inj.mp
    have hcast : Complex.ofReal (Real.pi ^ 2 / 6) = (Complex.ofReal Real.pi) ^ 2 / 6 := by
      push_cast; ring
    rw [hcast]
    exact hE
  have hSall : Real.exp (∑' p : Nat.Primes,
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) = 6 / Real.pi ^ 2 := by
    have hmul : Real.exp (∑' p : Nat.Primes, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) *
        Real.exp (-(∑' p : Nat.Primes, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [hEreal] at hmul
    have hpi2 : Real.pi ^ 2 / 6 ≠ 0 := by positivity
    field_simp at hmul ⊢
    linarith
  let b : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsplit := hsumPr.tsum_eq_add_tsum_ite b
  let g : Nat.Primes → ℝ := fun p => Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)
  let Q : Set Nat.Primes := {q | 2 < (q : ℕ)}
  have hQ : (∑' p : Nat.Primes, (if p = b then 0 else g p)) = ∑' q : Q, g q := by
    rw [tsum_subtype Q g]
    apply tsum_congr
    intro p
    by_cases hp : p = b
    · subst p
      have hnot : b ∉ Q := by
        intro h
        exact (by norm_num : ¬ (2 : ℕ) < 2) h
      rw [Set.indicator_of_notMem hnot, if_pos rfl]
    · have hpne : (2 : ℕ) < (p : ℕ) := by
        have hge := p.2.two_le
        have : (p : ℕ) ≠ 2 := by
          intro h2; apply hp; apply Subtype.ext; exact h2
        omega
      have hmem : p ∈ Q := hpne
      rw [Set.indicator_of_mem hmem, if_neg hp]
  let e : {p : ℕ // p.Prime ∧ 2 < p} ≃ Q :=
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun p => by apply Subtype.ext; rfl
      right_inv := fun q => by apply Subtype.ext; apply Subtype.ext; rfl }
  have hPeq : (∑' q : Q, g q)
      = ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 2) := by
    rw [← Equiv.tsum_eq e (fun q : Q => g q)]
    apply tsum_congr
    intro p
    rfl
  have hS2P : (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 2))
      = (∑' p : Nat.Primes, g p) - Real.log (3 / 4) := by
    have hbval : Real.log (1 - 1 / ((b : ℕ) : ℝ) ^ 2) = Real.log (3 / 4) := by
      congr 1; norm_num [b]
    have h1 : (∑' p : Nat.Primes, g p) = Real.log (3 / 4) + ∑' q : Q, g q := by
      rw [hsplit, hbval]
      congr 1
    rw [← hPeq, h1]
    ring
  rw [hS2P, Real.exp_sub, hSall, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)]
  field_simp
  norm_num


private lemma riemannZeta_three_re_q8w4 :
    (riemannZeta (3 : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
  have hf : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 3)
  have hz : riemannZeta (3 : ℂ) = Complex.ofReal (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3) := by
    have hz3 : riemannZeta (3 : ℂ) = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 := by
      have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
      simpa using h
    rw [hz3, Complex.ofReal_tsum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3)]
    apply tsum_congr
    intro n
    push_cast
    ring
  rw [hz]
  simp

private lemma riemannZeta_three_eq_q8w4 :
    riemannZeta (3 : ℂ) = Complex.ofReal (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_q8w4]
  have hz3 : riemannZeta (3 : ℂ) = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 := by
    have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
    simpa using h
  rw [hz3, Complex.ofReal_tsum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3)]
  apply tsum_congr
  intro n
  push_cast
  ring

private lemma exp_sum_log_v3_eq_q8w4 :
    Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      Real.log (1 - 1 / (p : ℝ) ^ 3)) = 8 / (7 * (riemannZeta (3 : ℂ)).re) := by
  have hsumN : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsumPr : Summable (fun p : Nat.Primes =>
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) := by
    have hdom0 : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
      hsumN.comp_injective (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) Subtype.val_injective
    refine Summable.of_norm_bounded (hdom0.mul_left 2) fun p => ?_
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hcube8 : (8 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
      norm_num at hh; exact hh
    have hpos : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 3 := by
      rw [sub_pos, div_lt_one (pow_pos hp0 3)]; linarith
    have hy0 : 0 ≤ 1 / ((p : ℕ) : ℝ) ^ 3 := by positivity
    have hy : 1 / ((p : ℕ) : ℝ) ^ 3 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (pow_pos hp0 3) (by norm_num)]
      have hcube : (8 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 3 := by
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
        norm_num at hh; exact hh
      linarith
    have hge := log_one_sub_ge_neg_two_mul_q8w4 hy0 hy
    have hle := Real.log_nonpos hpos.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hle]
    have hcube2 : ((p : ℕ) : ℝ) ^ 2 ≤ ((p : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by linarith
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 2
      calc ((p : ℕ) : ℝ) ^ 2 ≤ ((p : ℕ) : ℝ) ^ 2 * ((p : ℕ) : ℝ) := by nlinarith [pow_pos hp0 2]
        _ = ((p : ℕ) : ℝ) ^ 3 := by ring
    have hcmp : 2 * (1 / ((p : ℕ) : ℝ) ^ 3) ≤ 2 * (1 / ((p : ℕ) : ℝ) ^ 2) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ (pow_pos hp0 3) (pow_pos hp0 2)]
      nlinarith [pow_pos hp0 2, hcube2]
    linarith
  have hterm (p : Nat.Primes) :
      -Complex.log (1 - (p : ℂ) ^ (-(3 : ℂ)))
        = Complex.ofReal (- Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) := by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hcube8 : (8 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
      norm_num at hh; exact hh
    have hposR : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 3 := by
      rw [sub_pos, div_lt_one (pow_pos hp0 3)]; linarith
    have hcast : (1 : ℂ) - (p : ℂ) ^ (-(3 : ℂ))
        = Complex.ofReal (1 - 1 / ((p : ℕ) : ℝ) ^ 3) := by
      rw [Complex.cpow_neg, Complex.cpow_ofNat]
      push_cast
      ring
    rw [hcast, ← Complex.ofReal_log hposR.le]
    simp
  have hcomplex_eq :
      (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(3 : ℂ))))
        = Complex.ofReal (-(∑' p : Nat.Primes,
          Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3))) := by
    calc (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(3 : ℂ))))
        = ∑' p : Nat.Primes, Complex.ofReal (-Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) :=
          tsum_congr hterm
      _ = Complex.ofReal (∑' p : Nat.Primes, -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) :=
          (Complex.ofReal_tsum _).symm
      _ = Complex.ofReal (-(∑' p : Nat.Primes,
          Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3))) := by rw [tsum_neg]
  have hE := riemannZeta_eulerProduct_exp_log (s := (3 : ℂ)) (by norm_num)
  rw [hcomplex_eq, ← Complex.ofReal_exp, riemannZeta_three_eq_q8w4] at hE
  have hEreal : Real.exp (-(∑' p : Nat.Primes,
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3))) = (riemannZeta (3 : ℂ)).re := by
    apply Complex.ofReal_inj.mp
    exact hE
  have hZpos : 0 < (riemannZeta (3 : ℂ)).re := by
    rw [← hEreal]; positivity
  have hSall : Real.exp (∑' p : Nat.Primes,
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) = 1 / (riemannZeta (3 : ℂ)).re := by
    have hmul : Real.exp (∑' p : Nat.Primes, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) *
        Real.exp (-(∑' p : Nat.Primes, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3))) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [hEreal] at hmul
    field_simp at hmul ⊢
    linarith
  let b : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsplit := hsumPr.tsum_eq_add_tsum_ite b
  let g : Nat.Primes → ℝ := fun p => Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 3)
  let Q : Set Nat.Primes := {q | 2 < (q : ℕ)}
  have hQ : (∑' p : Nat.Primes, (if p = b then 0 else g p)) = ∑' q : Q, g q := by
    rw [tsum_subtype Q g]
    apply tsum_congr
    intro p
    by_cases hp : p = b
    · subst p
      have hnot : b ∉ Q := by
        intro h
        exact (by norm_num : ¬ (2 : ℕ) < 2) h
      rw [Set.indicator_of_notMem hnot, if_pos rfl]
    · have hpne : (2 : ℕ) < (p : ℕ) := by
        have hge := p.2.two_le
        have : (p : ℕ) ≠ 2 := by
          intro h2; apply hp; apply Subtype.ext; exact h2
        omega
      have hmem : p ∈ Q := hpne
      rw [Set.indicator_of_mem hmem, if_neg hp]
  let e : {p : ℕ // p.Prime ∧ 2 < p} ≃ Q :=
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun p => by apply Subtype.ext; rfl
      right_inv := fun q => by apply Subtype.ext; apply Subtype.ext; rfl }
  have hPeq : (∑' q : Q, g q)
      = ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 3) := by
    rw [← Equiv.tsum_eq e (fun q : Q => g q)]
    apply tsum_congr
    intro p
    rfl
  have hS3P : (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 3))
      = (∑' p : Nat.Primes, g p) - Real.log (7 / 8) := by
    have hbval : Real.log (1 - 1 / ((b : ℕ) : ℝ) ^ 3) = Real.log (7 / 8) := by
      congr 1; norm_num [b]
    have h1 : (∑' p : Nat.Primes, g p) = Real.log (7 / 8) + ∑' q : Q, g q := by
      rw [hsplit, hbval]
      congr 1
    rw [← hPeq, h1]
    ring
  rw [hS3P, Real.exp_sub, hSall, Real.exp_log (by norm_num : (0 : ℝ) < 7 / 8)]
  field_simp [hZpos.ne']


private lemma zeta3_tail_step_q8w4 (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2)
      ≤ 1 / (m : ℝ) ^ 3 := by
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  field_simp [hmp.ne', hpos1.ne']
  nlinarith [pow_pos hmp 2, pow_pos hpos1 2]

private lemma tel_sum_q8w4 (K : ℕ) :
    ∑ n ∈ Finset.range K,
      (1 / 2 : ℝ) * (1 / ((n + 301 : ℕ) : ℝ) ^ 2 - 1 / ((n + 301 + 1 : ℕ) : ℝ) ^ 2)
      = (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2 - 1 / ((301 + K : ℕ) : ℝ) ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((K + 301 + 1 : ℕ) : ℝ) = ((301 + K : ℕ) : ℝ) + 1 := by push_cast; ring
    have h2 : ((301 + (K + 1) : ℕ) : ℝ) = ((301 + K : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, h2]
    have hpos : (0 : ℝ) < ((301 + K : ℕ) : ℝ) := by positivity
    have hpos1 : (0 : ℝ) < ((301 + K : ℕ) : ℝ) + 1 := by linarith
    field_simp [hpos.ne', hpos1.ne']
    ring

private lemma zeta3_tail_lower_q8w4 :
    (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2)
      ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 301 : ℕ) : ℝ) ^ 3 := by
  have hf : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 3)
  have hfshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 301 : ℕ) : ℝ) ^ 3) :=
    (summable_nat_add_iff 301).mpr hf
  have hpartK : ∀ K : ℕ, (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2 - 1 / ((301 + K : ℕ) : ℝ) ^ 2)
      ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 301 : ℕ) : ℝ) ^ 3 := by
    intro K
    rw [← tel_sum_q8w4 K]
    calc ∑ n ∈ Finset.range K,
          (1 / 2 : ℝ) * (1 / ((n + 301 : ℕ) : ℝ) ^ 2 - 1 / ((n + 301 + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.range K, (1 : ℝ) / ((n + 301 : ℕ) : ℝ) ^ 3 := by
          apply Finset.sum_le_sum
          intro n _
          exact zeta3_tail_step_q8w4 (n + 301) (by omega)
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 301 : ℕ) : ℝ) ^ 3 :=
          Summable.sum_le_tsum (Finset.range K) (fun i _ => by positivity) hfshift
  have htend0 : Filter.Tendsto (fun K : ℕ => (1 : ℝ) / (((301 + K : ℕ)) : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have hK : Filter.Tendsto (fun K : ℕ => ((301 + K : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 301)
      convert h using 1
      funext K
      simp [Nat.add_comm]
    have hinv : Filter.Tendsto (fun K : ℕ => (((301 + K : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hK
    have hpow : Filter.Tendsto (fun K : ℕ => ((((301 + K : ℕ) : ℝ))⁻¹) ^ 2) Filter.atTop (nhds 0) := by
      have := hinv.pow 2
      simpa using this
    have heq : (fun K : ℕ => ((((301 + K : ℕ) : ℝ))⁻¹) ^ 2)
        = fun K : ℕ => (1 : ℝ) / (((301 + K : ℕ)) : ℝ) ^ 2 := by
      funext K
      rw [inv_pow, one_div]
    rw [heq] at hpow
    exact hpow
  have htend : Filter.Tendsto (fun K : ℕ => (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2 - 1 / ((301 + K : ℕ) : ℝ) ^ 2))
      Filter.atTop (nhds ((1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2))) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2))).sub
      (htend0.const_mul (1 / 2 : ℝ))
    have heq : (fun K : ℕ => (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2) -
        (1 / 2 : ℝ) * (1 / ((301 + K : ℕ) : ℝ) ^ 2))
        = fun K : ℕ => (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2 - 1 / ((301 + K : ℕ) : ℝ) ^ 2) := by
      funext K; ring
    rw [heq] at h
    simpa using h
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun K _ => hpartK K⟩)

private lemma zeta3_lower_q8w4 :
    (∑ n ∈ Finset.range 301, (1 : ℝ) / (n : ℝ) ^ 3) + (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2)
      ≤ (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_q8w4]
  have hf : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 3)
  have hsum := hf.sum_add_tsum_nat_add 301
  rw [← hsum]
  have htail := zeta3_tail_lower_q8w4
  linarith


private lemma partial300_gt_q8w4 :
    (15025711 / 12500000 : ℝ) <
      (∑ n ∈ Finset.range 301, (1 : ℝ) / (n : ℝ) ^ 3) + (1 / 2 : ℝ) * (1 / (301 : ℝ) ^ 2) := by
  norm_num [Finset.sum_range_succ]

private lemma prime_filter_251_eq_q8w4 :
    (Finset.range 251).filter (fun n : ℕ => n.Prime ∧ 2 < n) =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
        181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  decide +kernel

private lemma finite_u_prod_bound_q8w4 :
    (∏ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
        181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ),
      ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      ≤ (901003181 / 1000000000 : ℝ) := by
  norm_num


private lemma log_u_nonpos_q8w4 (p : {p : ℕ // p.Prime ∧ 2 < p}) :
    Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
      (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) ≤ 0 := by
  have hp3 : 3 ≤ (p : ℕ) := by have := p.2.2; omega
  have hb := u_bounds_q8w4 (p : ℕ) hp3
  exact Real.log_nonpos hb.1.le hb.2.1

private lemma exp_sum_log_u_le_q8w4 :
    Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      ≤ (901003181 / 1000000000 : ℝ) := by
  let F : Finset ℕ := (Finset.range 251).filter (fun n : ℕ => n.Prime ∧ 2 < n)
  let toP : {n // n ∈ F} → {p : ℕ // p.Prime ∧ 2 < p} :=
    fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  let Fp : Finset {p : ℕ // p.Prime ∧ 2 < p} := F.attach.image toP
  let embP : {p : ℕ // p.Prime ∧ 2 < p} ↪ ℕ :=
    Function.Embedding.subtype (fun n : ℕ => n.Prime ∧ 2 < n)
  have hsplit := summable_log_u_q8w4.sum_add_tsum_subtype_compl Fp
  have htail : (∑' p : {p : {p : ℕ // p.Prime ∧ 2 < p} // p ∉ Fp},
      Real.log ((p.1 : ℝ) ^ 9 * ((p.1 : ℝ) - 2) /
        (((p.1 : ℝ) - 1) ^ 5 * ((p.1 : ℝ) + 1) * ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) + 1) ^ 2))) ≤ 0 :=
    tsum_nonpos (fun p => log_u_nonpos_q8w4 p.1)
  have hle : (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      ≤ ∑ p ∈ Fp, Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) := by
    linarith [hsplit, htail]
  have hexp_le : Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      ≤ Real.exp (∑ p ∈ Fp, Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) :=
    Real.exp_le_exp.mpr hle
  have hprod : Real.exp (∑ p ∈ Fp, Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      = ∏ p ∈ Fp, ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 : 3 ≤ (p : ℕ) := by have := p.2.2; omega
    exact Real.exp_log (u_bounds_q8w4 (p : ℕ) hp3).1
  have hmap : Fp.map embP = F := by
    ext n
    constructor
    · intro hn
      rw [Finset.mem_map] at hn
      obtain ⟨p, hp, rfl⟩ := hn
      simp only [Fp, Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact x.2
    · intro hn
      rw [Finset.mem_map]
      refine ⟨toP ⟨n, hn⟩, ?_, rfl⟩
      simp only [Fp, Finset.mem_image]
      exact ⟨⟨n, hn⟩, by simp, rfl⟩
  have hprod_eq : (∏ p ∈ Fp, ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      = ∏ p ∈ Fp.map embP, ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) := by
    rw [Finset.prod_map]
    rfl
  calc Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
        Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
          (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      ≤ Real.exp (∑ p ∈ Fp, Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) := hexp_le
    _ = ∏ p ∈ Fp, ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) := hprod
    _ = ∏ p ∈ Fp.map embP, ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
        (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)) := hprod_eq
    _ ≤ (901003181 / 1000000000 : ℝ) := by
        rw [hmap]
        change (∏ p ∈ (Finset.range 251).filter (fun n : ℕ => n.Prime ∧ 2 < n),
          ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
            (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) ≤ _
        rw [prime_filter_251_eq_q8w4]
        exact finite_u_prod_bound_q8w4


private lemma paperC0_decomp_q8w4 :
    paperC0 =
      Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 2)) *
      (Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 3))) ^ 2 *
      Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
        Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
          (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) := by
  have h2 := summable_log_v2_q8w4
  have h3 := summable_log_v3_q8w4
  have hu := summable_log_u_q8w4
  have h3m : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      2 * Real.log (1 - 1 / (p : ℝ) ^ 3)) := h3.mul_left 2
  have h3u : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      2 * Real.log (1 - 1 / (p : ℝ) ^ 3) +
        Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
          (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) :=
    h3m.add hu
  have hpoint : (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2))
      = fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
        Real.log (1 - 1 / (p : ℝ) ^ 2) +
          (2 * Real.log (1 - 1 / (p : ℝ) ^ 3) +
            Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
              (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) := by
    funext p
    rw [log_g_decomp_q8w4 p]
    ring
  rw [paperC0_exp_repr_q8w4]
  congr 1
  rw [hpoint, h2.tsum_add h3u]
  have hsplit2 : (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
      (2 * Real.log (1 - 1 / (p : ℝ) ^ 3) +
        Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
          (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))))
      = 2 * (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 3)) +
        (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
          Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
            (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))) := by
    rw [h3m.tsum_add hu, tsum_mul_left]
  rw [hsplit2]
  set S2 := ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 2)
  set S3 := ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (1 - 1 / (p : ℝ) ^ 3)
  set SU := ∑' p : {p : ℕ // p.Prime ∧ 2 < p},
    Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
      (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2))
  have hExp2 : Real.exp (2 * S3) = (Real.exp S3) ^ 2 := by
    have := Real.exp_nat_mul S3 2
    simpa using this
  rw [← hExp2, Real.exp_add, Real.exp_add]
  ring

private lemma paperC0_lt_q8w4 : paperC0 < (0.6601619 : ℝ) := by
  rw [paperC0_decomp_q8w4, exp_sum_log_v2_eq_q8w4, exp_sum_log_v3_eq_q8w4]
  set Z := (riemannZeta (3 : ℂ)).re
  have hZle : (15025711 / 12500000 : ℝ) ≤ Z := by
    have := zeta3_lower_q8w4
    have := partial300_gt_q8w4
    linarith
  have hZlt : (15025711 / 12500000 : ℝ) < Z := by
    have := zeta3_lower_q8w4
    have := partial300_gt_q8w4
    linarith
  have hZpos : (0 : ℝ) < Z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 15025711 / 12500000) hZle
  have hpiLpos : (0 : ℝ) < 3.14159265358979323846 := by norm_num
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2lt : ((3.14159265358979323846 : ℝ)) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d20, hpi_pos, hpiLpos]
  have hXlt : 8 / Real.pi ^ 2 < 8 / ((3.14159265358979323846 : ℝ)) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hYlt : 8 / (7 * Z) < 8 / (7 * (15025711 / 12500000 : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hYpos : (0 : ℝ) < 8 / (7 * Z) := by positivity
  have hYsq : (8 / (7 * Z)) ^ 2 < (8 / (7 * (15025711 / 12500000 : ℝ))) ^ 2 := by
    exact pow_lt_pow_left₀ hYlt hYpos.le (by norm_num)
  have hAU := exp_sum_log_u_le_q8w4
  have hXle := hXlt.le
  have hYsqle := hYsq.le
  have hprod_le : (8 / Real.pi ^ 2) * (8 / (7 * Z)) ^ 2 *
      Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
        Real.log ((p : ℝ) ^ 9 * ((p : ℝ) - 2) /
          (((p : ℝ) - 1) ^ 5 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ^ 2)))
      ≤ (8 / Real.pi ^ 2) * (8 / (7 * Z)) ^ 2 * (901003181 / 1000000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hAU (by positivity)
  have hprod_le2 : (8 / Real.pi ^ 2) * (8 / (7 * Z)) ^ 2 * (901003181 / 1000000000 : ℝ)
      ≤ (8 / ((3.14159265358979323846 : ℝ)) ^ 2) *
        (8 / (7 * (15025711 / 12500000 : ℝ))) ^ 2 * (901003181 / 1000000000 : ℝ) := by
    have h12 : (8 / Real.pi ^ 2) * (8 / (7 * Z)) ^ 2
        ≤ (8 / ((3.14159265358979323846 : ℝ)) ^ 2) *
          (8 / (7 * (15025711 / 12500000 : ℝ))) ^ 2 :=
      mul_le_mul hXle hYsqle (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h12 (by norm_num)
  have hfinal : (8 / ((3.14159265358979323846 : ℝ)) ^ 2) *
      (8 / (7 * (15025711 / 12500000 : ℝ))) ^ 2 * (901003181 / 1000000000 : ℝ)
      < (0.6601619 : ℝ) := by
    norm_num
  linarith [hprod_le, hprod_le2, hfinal]

/-- LEAF. The Euler product upper bound step: the real number paperC0 is less than
0.6601619. This is the upper half of the product input for the twin prime style Euler
product and is strictly weaker than the target product bound. -/
theorem paper_c0_upper899_k7q3 : paperC0 < (0.6601619 : ℝ) := paperC0_lt_q8w4

/-- LEAF. The finite partial sum upper bound step: the sum of actualC2term125 over the
first 600000 indices, namely indices zero through 599999, is at most 1.93645. This is an
explicit finite numerical estimate on the actual odd modulus series. -/
theorem actual_c2_partial_upper899_k7q3 :
    (∑ j ∈ Finset.range 600000, actualC2term125 j) ≤ (1.93645 : ℝ) := by sorry

/-- LEAF. The tail upper bound step: the tail of the actual odd modulus series from index
600000 onward is at most 0.0001. This is a decay estimate for the remainder of the
series after the finite partial sum. -/
theorem actual_c2_tail_upper899_k7q3 :
    (∑' j : ℕ, actualC2term125 (j + 600000)) ≤ (0.0001 : ℝ) := by sorry

/-- LEAF. The termwise nonnegativity step: every term actualC2term125 j is at least zero,
because paperWeight is nonnegative and the order of two in the finite ring is a positive
natural number. This holds for every index j, including zero and one. -/
theorem actual_c2_term_nonneg899_k7q3 : ∀ j : ℕ, 0 ≤ actualC2term125 j := by
  intro j
  unfold actualC2term125
  exact div_nonneg (paperWeight_nonneg _) (Nat.cast_nonneg _)

/-- Assembly of pt_c2_c0_upper_bound899 from the four leaves above. The series splits into
its finite partial sum and its tail, the tail bound completes the upper bound on
actualC2_125, and the product bound follows by multiplication with the upper bound on
paperC0, with the sign of paperC0 handled separately. -/
theorem pt_c2_c0_upper_bound899_split : actualC2_125 * paperC0 < 1.2784421041 := by
  have hC0 : paperC0 < (0.6601619 : ℝ) := paper_c0_upper899_k7q3
  have hpart : (∑ j ∈ Finset.range 600000, actualC2term125 j) ≤ (1.93645 : ℝ) :=
    actual_c2_partial_upper899_k7q3
  have htail : (∑' j : ℕ, actualC2term125 (j + 600000)) ≤ (0.0001 : ℝ) :=
    actual_c2_tail_upper899_k7q3
  have hnonneg : ∀ j : ℕ, 0 ≤ actualC2term125 j := actual_c2_term_nonneg899_k7q3
  have hsplit : (∑ j ∈ Finset.range 600000, actualC2term125 j)
      + (∑' j : ℕ, actualC2term125 (j + 600000)) = actualC2_125 := by
    unfold actualC2_125
    exact actualC2_summable125.sum_add_tsum_nat_add 600000
  have hC2 : actualC2_125 ≤ (1.93655 : ℝ) := by linarith [hpart, htail, hsplit]
  have hC2nonneg : 0 ≤ actualC2_125 := by
    unfold actualC2_125
    exact tsum_nonneg hnonneg
  by_cases hC0sign : 0 ≤ paperC0
  · have hmul1 : actualC2_125 * paperC0 ≤ (1.93655 : ℝ) * paperC0 :=
      mul_le_mul_of_nonneg_right hC2 hC0sign
    have hmul2 : (1.93655 : ℝ) * paperC0 ≤ (1.93655 : ℝ) * 0.6601619 :=
      mul_le_mul_of_nonneg_left hC0.le (by norm_num)
    have hnum : (1.93655 : ℝ) * 0.6601619 < 1.2784421041 := by norm_num
    linarith [hmul1, hmul2, hnum]
  · have hneg : actualC2_125 * paperC0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC2nonneg (le_of_not_ge hC0sign)
    linarith [hneg]

end LeanLab.PlattTrudgian2014

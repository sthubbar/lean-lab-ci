/-
Split of `leaf_index_log_product` in this folder: for every natural n at least 1000, the
index m = floor(n / log n) + 2 satisfies m (log m + log log m) <= n. The argument bounds the
floor by the real value plus two, compares the logarithms at m with those at the real index,
and closes with an explicit real estimate on the logarithmic headroom. Each step is one LEAF
below and `leaf_index_log_product_split` assembles them without the parent.
-/
import LeanLab.ChebyshevExplicit.SPLIT_rs_pi_gt_div_log

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- LEAF: the size of the real index, showing the logarithm of n is at most a quarter of n,
which keeps n / log n above 4 for every n at least 1000. -/
theorem leaf_index_log_le_quarter (n : ℕ) (hn : 1000 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.log_le_rpow_div hnpos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]
    calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := h
      _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hs8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 8) hnpos.le]
    norm_num
    linarith
  have hs_nonneg : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hnpos.le
  have hprod : 0 ≤ (Real.sqrt (n : ℝ) - 8) * Real.sqrt (n : ℝ) :=
    mul_nonneg (by linarith) hs_nonneg
  have hfin : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 4 := by
    nlinarith [hsq, hprod, hs8, hs_nonneg]
  exact le_trans hlog hfin

/-- LEAF: comparison of the logarithmic sum at the integer index with the same sum at the
real index plus two. For n at least 1000, with y = n / log n and m = floor y + 2, the sum
log m + log log m is at most log y + log log y + (2 / y + (2 / y) / log y). -/
theorem leaf_index_logsum_le (n : ℕ) (hn : 1000 ≤ n) :
    let y : ℝ := (n : ℝ) / Real.log (n : ℝ)
    let m : ℕ := Nat.floor y + 2
    Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
      Real.log y + Real.log (Real.log y) + (2 / y + (2 / y) / Real.log y) := by
  dsimp only
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.log_pos (by linarith)
  have hquarter := leaf_index_log_le_quarter n hn
  rw [← hL] at hquarter
  set y : ℝ := (n : ℝ) / L with hy
  set m : ℕ := Nat.floor y + 2 with hm
  have hypos : 0 < y := by rw [hy]; positivity
  have hy_ge4 : (4 : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hLpos]
    linarith
  have hlogypos : 0 < Real.log y := Real.log_pos (by linarith)
  have hfloor_le : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hypos.le
  have hfloor_lt : y < (Nat.floor y : ℝ) + 1 := by
    simpa [Nat.cast_succ] using Nat.lt_succ_floor y
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [hm]; push_cast; linarith
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    rw [hm]; push_cast; linarith
  have hlogmpos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hm_le : (m : ℝ) ≤ y + 2 := by
    rw [hm]; push_cast; linarith
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log y + 2 / y := by
    have hquot_le : (m : ℝ) / y ≤ 1 + 2 / y := by
      rw [div_le_iff₀ hypos]
      have hmy : (1 + 2 / y) * y = y + 2 := by
        field_simp [hypos.ne']
      rw [hmy]
      exact hm_le
    have hlogquot_le : Real.log ((m : ℝ) / y) ≤ (m : ℝ) / y - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hypos)
    have hlogdiv : Real.log ((m : ℝ) / y) = Real.log (m : ℝ) - Real.log y :=
      Real.log_div hm_pos.ne' hypos.ne'
    linarith
  have hloglog_le : Real.log (Real.log (m : ℝ)) ≤
      Real.log (Real.log y) + (2 / y) / Real.log y := by
    have hquot_le : Real.log (m : ℝ) / Real.log y ≤
        1 + (2 / y) / Real.log y := by
      rw [div_le_iff₀ hlogypos]
      have hmy : (1 + (2 / y) / Real.log y) * Real.log y =
          Real.log y + 2 / y := by
        field_simp [hlogypos.ne']
      rw [hmy]
      exact hlogm_le
    have hquotpos : 0 < Real.log (m : ℝ) / Real.log y :=
      div_pos hlogmpos hlogypos
    have hlogquot_le : Real.log (Real.log (m : ℝ) / Real.log y) ≤
        Real.log (m : ℝ) / Real.log y - 1 :=
      Real.log_le_sub_one_of_pos hquotpos
    have hlogdiv : Real.log (Real.log (m : ℝ) / Real.log y) =
        Real.log (Real.log (m : ℝ)) - Real.log (Real.log y) :=
      Real.log_div hlogmpos.ne' hlogypos.ne'
    linarith
  linarith

/-- LEAF: the analytic key estimate. For n at least 1000, the quantity
(2 * (log n) ^ 2 + 4 * log n) / n is at most log (log n) / log n. -/
private theorem log_1000_bounds_q3z8v :
    (6 : ℝ) ≤ Real.log 1000 ∧ Real.log 1000 < 7 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 1000)]
    have h1 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      simp
    rw [h1]
    have hlt : Real.exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
    have hpow : (Real.exp 1) ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hlt 6
    have hnum : (2.7182818286 : ℝ) ^ 6 ≤ 1000 := by norm_num
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1000)]
    have h1 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      simp
    rw [h1]
    have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 2.7) (by norm_num : 7 ≠ 0)
    have hnum : (1000 : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
    linarith

theorem leaf_index_key (n : ℕ) (hn : 1000 ≤ n) :
    (2 * (Real.log (n : ℝ)) ^ 2 + 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hL
  set t0 : ℝ := Real.log 1000 with ht0
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.log_pos (by linarith)
  have hbounds := log_1000_bounds_q3z8v
  have ht0_ge6 : (6 : ℝ) ≤ t0 := hbounds.1
  have ht0_lt7 : t0 < 7 := hbounds.2
  have ht0_nonneg : 0 ≤ t0 := by linarith
  have ht0_le_L : t0 ≤ L := by
    rw [ht0, hL]
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 1000) hn1000
  have hL_ge6 : (6 : ℝ) ≤ L := le_trans ht0_ge6 ht0_le_L
  have hlogL_ge1 : (1 : ℝ) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    linarith [Real.exp_one_lt_three, hL_ge6]
  have hs_nonneg : 0 ≤ L - t0 := by linarith
  set s : ℝ := L - t0 with hs
  have hL_eq : L = t0 + s := by rw [hs]; ring
  have hexp_t0 : Real.exp t0 = 1000 := by
    rw [ht0]
    exact Real.exp_log (by norm_num)
  have hn_eq : (n : ℝ) = 1000 * Real.exp s := by
    have hn_e : (n : ℝ) = Real.exp L := by
      rw [hL]
      exact (Real.exp_log hnpos).symm
    rw [hn_e, hL_eq, Real.exp_add, hexp_t0]
  have hexp3 : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ Real.exp s := by
    have h := Real.sum_le_exp_of_nonneg hs_nonneg 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    norm_num at h
    exact h
  have ht0_sq_lt : t0 ^ 2 < 49 := by
    have hposprod : 0 < (7 - t0) * (7 + t0) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hposprod]
  have ht0_cu_lt : t0 ^ 3 < 343 := by
    calc t0 ^ 3 = t0 ^ 2 * t0 := by ring
      _ ≤ t0 ^ 2 * 7 := mul_le_mul_of_nonneg_left (le_of_lt ht0_lt7) (sq_nonneg t0)
      _ < 49 * 7 := mul_lt_mul_of_pos_right ht0_sq_lt (by norm_num)
      _ = 343 := by norm_num
  have hC0 : 2 * t0 ^ 3 + 4 * t0 ^ 2 ≤ 1000 := by
    have hP0 : 2 * t0 ^ 3 + 4 * t0 ^ 2 ≤ 882 := by
      nlinarith [ht0_sq_lt, ht0_cu_lt]
    linarith
  have hC1 : 6 * t0 ^ 2 + 8 * t0 ≤ 1000 := by
    have h1 : 6 * t0 ^ 2 ≤ 294 := by nlinarith [ht0_sq_lt]
    have h2 : 8 * t0 ≤ 56 := by linarith
    linarith
  have hC2 : 6 * t0 + 4 ≤ 500 := by linarith
  have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hs3_nonneg : 0 ≤ s ^ 3 := pow_nonneg hs_nonneg 3
  have hpoly_le : 2 * L ^ 3 + 4 * L ^ 2 ≤
      1000 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) := by
    rw [hL_eq]
    have heq : 2 * (t0 + s) ^ 3 + 4 * (t0 + s) ^ 2 =
        (2 * t0 ^ 3 + 4 * t0 ^ 2) +
        (6 * t0 ^ 2 + 8 * t0) * s +
        (6 * t0 + 4) * s ^ 2 + 2 * s ^ 3 := by ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_right hC1 hs_nonneg
    have h2 := mul_le_mul_of_nonneg_right hC2 hs2_nonneg
    have h3 : 2 * s ^ 3 ≤ (1000 / 6) * s ^ 3 := by
      have hcoef : (2 : ℝ) ≤ 1000 / 6 := by norm_num
      exact mul_le_mul_of_nonneg_right hcoef hs3_nonneg
    have hr : 1000 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) =
        1000 + 1000 * s + 500 * s ^ 2 + (1000 / 6) * s ^ 3 := by ring
    rw [hr]
    linarith [hC0, h1, h2, h3]
  have hpoly_le2 : 2 * L ^ 3 + 4 * L ^ 2 ≤ 1000 * Real.exp s := by
    calc 2 * L ^ 3 + 4 * L ^ 2
        ≤ 1000 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) := hpoly_le
      _ ≤ 1000 * Real.exp s :=
        mul_le_mul_of_nonneg_left hexp3 (by norm_num)
  have hbig : 2 * L ^ 3 + 4 * L ^ 2 ≤ (n : ℝ) * Real.log L := by
    calc 2 * L ^ 3 + 4 * L ^ 2
        ≤ 1000 * Real.exp s := hpoly_le2
      _ = (n : ℝ) := hn_eq.symm
      _ ≤ (n : ℝ) * Real.log L := by
        have h := mul_le_mul_of_nonneg_left hlogL_ge1 hnpos.le
        simpa using h
  rw [div_le_div_iff₀ hnpos hLpos]
  have hbig' : (2 * L ^ 2 + 4 * L) * L ≤ Real.log L * (n : ℝ) := by
    have hmul : (2 * L ^ 2 + 4 * L) * L = 2 * L ^ 3 + 4 * L ^ 2 := by ring
    rw [hmul, mul_comm (Real.log L) (n : ℝ)]
    exact hbig
  exact hbig' 

/-- LEAF: the logarithmic margin. For n at least 1000, log (log n) / log n is at most
log (log n) minus log (log (n / log n)), the gain from replacing the real index by its
logarithm. -/
theorem leaf_index_margin (n : ℕ) (hn : 1000 ≤ n) :
    Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) -
        Real.log (Real.log ((n : ℝ) / Real.log (n : ℝ))) := by
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.log_pos (by linarith)
  have hL_ge6 : (6 : ℝ) ≤ L := by
    rw [hL]
    have hb := log_1000_bounds_q3z8v
    have ht0_le : Real.log 1000 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 1000) hn1000
    linarith [hb.1]
  have hlogLpos : 0 < Real.log L := by
    apply Real.log_pos
    linarith
  set t : ℝ := Real.log L / L with ht
  have ht_nonneg : 0 ≤ t := by
    rw [ht]
    exact div_nonneg hlogLpos.le hLpos.le
  have ht_lt_one : t < 1 := by
    rw [ht, div_lt_iff₀ hLpos]
    have hle := Real.log_le_sub_one_of_pos hLpos
    linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hlog_le := Real.log_le_sub_one_of_pos h1t_pos
  have hneg : t ≤ - Real.log (1 - t) := by linarith
  set y : ℝ := (n : ℝ) / L with hy
  have hypos : 0 < y := by rw [hy]; positivity
  have hlogy_eq : Real.log y = L - Real.log L := by
    rw [hy, Real.log_div hnpos.ne' hLpos.ne', ← hL]
  have hlogypos : 0 < Real.log y := by
    rw [hlogy_eq]
    have hle := Real.log_le_sub_one_of_pos hLpos
    linarith
  have h_one_minus : 1 - t = Real.log y / L := by
    rw [hlogy_eq, ht]
    field_simp [hLpos.ne']
  have h_inv_eq : (1 - t)⁻¹ = L / Real.log y := by
    rw [h_one_minus]
    field_simp [hLpos.ne', hlogypos.ne']
  have h_eq : Real.log ((1 - t)⁻¹) =
      Real.log L - Real.log (Real.log y) := by
    rw [h_inv_eq, Real.log_div hLpos.ne' hlogypos.ne']
  have h_inv_log : - Real.log (1 - t) = Real.log ((1 - t)⁻¹) := by
    rw [Real.log_inv]
  calc Real.log L / L = t := by rw [ht]
    _ ≤ - Real.log (1 - t) := hneg
    _ = Real.log ((1 - t)⁻¹) := h_inv_log
    _ = Real.log L - Real.log (Real.log y) := h_eq

/-- LEAF: the small additive term. For n at least 1000, with y = n / log n, the term
2 / y + (2 / y) / log y is at most 4 * log n / n. -/
theorem leaf_index_small_le (n : ℕ) (hn : 1000 ≤ n) :
    let y : ℝ := (n : ℝ) / Real.log (n : ℝ)
    2 / y + (2 / y) / Real.log y ≤
      4 * Real.log (n : ℝ) / (n : ℝ) := by
  dsimp only
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.log_pos (by linarith)
  have hquarter := leaf_index_log_le_quarter n hn
  rw [← hL] at hquarter
  set y : ℝ := (n : ℝ) / L with hy
  have hypos : 0 < y := by rw [hy]; positivity
  have hy_ge4 : (4 : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hLpos]
    linarith
  have hlogy_ge1 : (1 : ℝ) ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hypos]
    linarith [Real.exp_one_lt_three, hy_ge4]
  have hlogypos : 0 < Real.log y := by linarith
  have hinv_le : 1 / Real.log y ≤ 1 := by
    rw [div_le_one hlogypos]
    exact hlogy_ge1
  have hfact : 2 / y + (2 / y) / Real.log y =
      (2 / y) * (1 + 1 / Real.log y) := by
    field_simp [hypos.ne', hlogypos.ne']
  have hle : (2 / y) * (1 + 1 / Real.log y) ≤ (2 / y) * 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc 2 / y + (2 / y) / Real.log y
      = (2 / y) * (1 + 1 / Real.log y) := hfact
    _ ≤ (2 / y) * 2 := hle
    _ = 4 / y := by ring
    _ = 4 * L / (n : ℝ) := by
        rw [hy]
        field_simp [hLpos.ne', hnpos.ne']

/-- Assembly of the split: the target statement of `leaf_index_log_product` from the five
LEAF estimates above, without the parent. -/
theorem leaf_index_log_product_split (n : ℕ) (hn : 1000 ≤ n) :
    let m : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 2
    (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤ (n : ℝ) := by
  dsimp only
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.log (n : ℝ) with hL
  set y : ℝ := (n : ℝ) / L with hy
  set m : ℕ := Nat.floor y + 2 with hm
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.log_pos hn1
  have hypos : 0 < y := by
    rw [hy]
    positivity
  have hquarter : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := leaf_index_log_le_quarter n hn
  rw [← hL] at hquarter
  have hkey := leaf_index_key n hn
  rw [← hL] at hkey
  have hmargin := leaf_index_margin n hn
  rw [← hL] at hmargin
  rw [← hy] at hmargin
  have hsmall := leaf_index_small_le n hn
  dsimp only at hsmall
  rw [← hL] at hsmall
  rw [← hy] at hsmall
  have hlogsum := leaf_index_logsum_le n hn
  dsimp only at hlogsum
  rw [← hL] at hlogsum
  rw [← hy] at hlogsum
  rw [← hm] at hlogsum
  have hkey_split : (2 * L ^ 2 + 4 * L) / (n : ℝ) =
      2 * L ^ 2 / (n : ℝ) + 4 * L / (n : ℝ) := by
    field_simp [hnpos.ne']
  have hcomb : 2 * L ^ 2 / (n : ℝ) +
      (2 / y + (2 / y) / Real.log y) ≤ Real.log L - Real.log (Real.log y) := by
    calc 2 * L ^ 2 / (n : ℝ) + (2 / y + (2 / y) / Real.log y)
        ≤ 2 * L ^ 2 / (n : ℝ) + 4 * L / (n : ℝ) := add_le_add le_rfl hsmall
      _ = (2 * L ^ 2 + 4 * L) / (n : ℝ) := hkey_split.symm
      _ ≤ Real.log L / L := hkey
      _ ≤ Real.log L - Real.log (Real.log y) := hmargin
  have hB_eq : Real.log y = L - Real.log L := by
    rw [hy, Real.log_div hnpos.ne' hLpos.ne', ← hL]
  have hsum_rhs : Real.log y + Real.log (Real.log y) +
      (2 / y + (2 / y) / Real.log y) ≤ L - 2 * L ^ 2 / (n : ℝ) := by
    linarith [hcomb, hB_eq]
  have hsum_le : Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
      L - 2 * L ^ 2 / (n : ℝ) := le_trans hlogsum hsum_rhs
  have hquarter4 : (4 : ℝ) * L ≤ (n : ℝ) := by linarith
  have hy_ge4 : (4 : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hLpos]
    linarith
  have hfloor_ge4 : 4 ≤ Nat.floor y := Nat.le_floor hy_ge4
  have hm_ge6 : 6 ≤ m := by
    rw [hm]
    omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hmpos]
    have he1 := Real.exp_one_lt_d9
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    linarith
  have hsum_nonneg : 0 ≤ Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
    have hnn : 0 ≤ Real.log (Real.log (m : ℝ)) := Real.log_nonneg hlogm_ge1
    linarith
  have hm_le : (m : ℝ) ≤ y + 2 := by
    rw [hm]
    push_cast
    have hfloor : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hypos.le
    linarith
  have hmul1 : (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤
      (y + 2) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) :=
    mul_le_mul_of_nonneg_right hm_le hsum_nonneg
  have hy2_nonneg : 0 ≤ y + 2 := by linarith
  have hmul2 : (y + 2) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤
      (y + 2) * (L - 2 * L ^ 2 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le hy2_nonneg
  have hprod_eq : (y + 2) * (L - 2 * L ^ 2 / (n : ℝ)) =
      (n : ℝ) - 4 * L ^ 2 / (n : ℝ) := by
    rw [hy]
    field_simp [hnpos.ne', hLpos.ne']
    ring
  have hfinal : (n : ℝ) - 4 * L ^ 2 / (n : ℝ) ≤ (n : ℝ) := by
    have hnn : 0 ≤ 4 * L ^ 2 / (n : ℝ) := by positivity
    linarith
  exact le_trans hmul1 (le_trans hmul2 (le_trans (le_of_eq hprod_eq) hfinal))

end LeanLab.ChebyshevExplicit.Novelty1615

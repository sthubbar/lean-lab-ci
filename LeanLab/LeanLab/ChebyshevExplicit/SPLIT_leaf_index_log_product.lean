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
  sorry

/-- LEAF: comparison of the logarithmic sum at the integer index with the same sum at the
real index plus two. For n at least 1000, with y = n / log n and m = floor y + 2, the sum
log m + log log m is at most log y + log log y + (2 / y + (2 / y) / log y). -/
theorem leaf_index_logsum_le (n : ℕ) (hn : 1000 ≤ n) :
    let y : ℝ := (n : ℝ) / Real.log (n : ℝ)
    let m : ℕ := Nat.floor y + 2
    Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
      Real.log y + Real.log (Real.log y) + (2 / y + (2 / y) / Real.log y) := by
  sorry

/-- LEAF: the analytic key estimate. For n at least 1000, the quantity
(2 * (log n) ^ 2 + 4 * log n) / n is at most log (log n) / log n. -/
theorem leaf_index_key (n : ℕ) (hn : 1000 ≤ n) :
    (2 * (Real.log (n : ℝ)) ^ 2 + 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
  sorry

/-- LEAF: the logarithmic margin. For n at least 1000, log (log n) / log n is at most
log (log n) minus log (log (n / log n)), the gain from replacing the real index by its
logarithm. -/
theorem leaf_index_margin (n : ℕ) (hn : 1000 ≤ n) :
    Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) -
        Real.log (Real.log ((n : ℝ) / Real.log (n : ℝ))) := by
  sorry

/-- LEAF: the small additive term. For n at least 1000, with y = n / log n, the term
2 / y + (2 / y) / log y is at most 4 * log n / n. -/
theorem leaf_index_small_le (n : ℕ) (hn : 1000 ≤ n) :
    let y : ℝ := (n : ℝ) / Real.log (n : ℝ)
    2 / y + (2 / y) / Real.log y ≤
      4 * Real.log (n : ℝ) / (n : ℝ) := by
  sorry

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

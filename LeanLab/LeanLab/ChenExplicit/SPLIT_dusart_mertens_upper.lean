/-
Split of the Mertens product upper bound `dusart_mertens_upper`.
The argument separates the short range up to 10372 from the large range beyond it.
On the large range it combines the logarithm of the finite product, an explicit
lower bound for the reciprocal prime sum, a tail comparison for the second order
logarithmic factors, and one real-variable comparison.
-/
import LeanLab.ChenExplicit.Reductions
import LeanLab.ChenExplicit.DecompDusartMertensFinite
import LeanLab.ChenExplicit.SPLIT_prime_reciprocal_eq7

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.Mertens260

/-- The reciprocal square tail is bounded by a telescoping reciprocal tail. -/
theorem reciprocal_square_tail (k : ℕ) (hk : 2 < k) :
    (∑' n : ℕ, 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) ≤ 1 / ((k : ℝ) - 2) := by
  have hkR : (2 : ℝ) < k := by exact_mod_cast hk
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro B
  have hb : (∑ n ∈ range B, 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) ≤
      1 / ((k : ℝ) - 2) - 1 / ((B : ℝ) + k - 2) := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [sum_range_succ]
      push_cast at *
      have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have he : 1 / ((B : ℝ) + k - 1) ^ 2 ≤
          1 / ((B : ℝ) + k - 2) - 1 / ((B : ℝ) + 1 + k - 2) := by
        rw [div_sub_div _ _ (by linarith) (by linarith)]
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      linarith
  have hnon : 0 ≤ 1 / ((B : ℝ) + k - 2) := by
    apply div_nonneg zero_le_one
    have := Nat.cast_nonneg (α := ℝ) B
    linarith
  linarith

/-- The short range of Dusart 2010 page 11 Theorem 6.12.
The finite certificate covers from two through 10372. -/
theorem leaf_small_range (x : ℝ) (hx : 1 < x) (hxle : x ≤ 10372) :
    (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
  have hlogpos : 0 < log x := Real.log_pos hx
  by_cases hx2 : x ≤ 2
  · have hlog2lo : (2 / 3 : ℝ) ≤ log 2 := by
      have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      norm_num at h ⊢
      exact h
    have hlog2hi : log (2 : ℝ) ≤ 7 / 10 := by
      have h := Real.log_div_le_sum_range_add
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) 3
      norm_num [Finset.sum_range_succ] at h
      linarith only [h]
    have hgamma : eulerMascheroniConstant ≤ log 2 :=
      Real.eulerMascheroniConstant_lt_two_thirds.le.trans hlog2lo
    have hexp : exp eulerMascheroniConstant ≤ 2 := by
      calc
        exp eulerMascheroniConstant ≤ exp (log 2) := Real.exp_le_exp.mpr hgamma
        _ = 2 := Real.exp_log (by norm_num)
    have hhalf : (1 / 2 : ℝ) ≤ exp (-eulerMascheroniConstant) := by
      rw [Real.exp_neg]
      simpa only [one_div] using
        one_div_le_one_div_of_le (Real.exp_pos eulerMascheroniConstant) hexp
    have ht : log x ≤ 7 / 10 :=
      (Real.log_le_log (by linarith : 0 < x) hx2).trans hlog2hi
    have hinv : (10 / 7 : ℝ) ≤ 1 / log x := by
      have h := one_div_le_one_div_of_le hlogpos ht
      norm_num at h
      simpa only [one_div] using h
    have hcorr : (20 / 49 : ℝ) ≤ 1 / (5 * log x ^ 2) := by
      have ht2 := pow_le_pow_left₀ hlogpos.le ht 2
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [ht2]
    have hbase := mul_le_mul hhalf hinv (by norm_num) (by positivity)
    have hfull := mul_le_mul hbase (add_le_add_left hcorr 1)
      (by norm_num) (by positivity)
    have hright : (1 : ℝ) ≤
        exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
      calc
        1 ≤ (1 / 2 : ℝ) * (10 / 7) * (1 + 20 / 49) := by norm_num
        _ ≤ exp (-eulerMascheroniConstant) * (1 / log x) *
            (1 + 1 / (5 * log x ^ 2)) := by simpa only [add_comm] using hfull
        _ = _ := by ring
    apply le_trans _ hright
    calc
      (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
          ∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
          have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
          linarith
        · intro p hp
          have h : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith
      _ = 1 := by simp
  · exact DusartMertensFinite.small_mertens_product (le_of_not_ge hx2) hxle

/-- LEAF: the logarithm step, rewriting the logarithm of the finite product at
most `x` as the sum of the logarithms of its factors. -/
theorem leaf_log_prod_eq (x : ℝ) (hx : 1 < x) :
    log (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, log (1 - 1 / (p : ℝ)) := by
  apply Real.log_prod
  intro p hp
  have hp' : p.Prime := (mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
  have hle : 1 / (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hp2
  linarith

/-- LEAF: the reciprocal prime sum step, giving the explicit lower estimate
with the Euler constant and the convergent prime correction series for `x ≥ 10372`.
CONDITIONAL on D1552.prime_reciprocal_abs_lower. -/
theorem leaf_reciprocal_sum_lower (x : ℝ) (hx : 10372 ≤ x) :
    log (log x) +
        (eulerMascheroniConstant +
          ∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) -
      1 / (10 * log x ^ 2) - 4 / (15 * log x ^ 3) ≤
    ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p := by
  refine (D1552.prime_reciprocal_abs_lower x (by linarith)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hceil, hprime, _⟩ := mem_filter.mp hp
    have hpx : (p : ℝ) < x := Nat.lt_ceil.mp (mem_range.mp hceil)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpx.le)), hprime⟩
  · intro p _ _
    positivity

/-- LEAF: the tail step, bounding the finite sum of the second order logarithmic
factors by its full series plus the explicit tail term `2 / x` for `x ≥ 10372`. -/
theorem leaf_log_factor_tail (x : ℝ) (hx : 10372 ≤ x) :
    (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
        (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) ≤
      (∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) +
        2 / x := by
  let f : ℕ → ℝ := fun n =>
    if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
    intro n
    by_cases hp : n.Prime
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have hn1 : 0 < (n : ℝ) - 1 := by linarith
      have hpos : 0 < 1 - 1 / (n : ℝ) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn
        linarith
      have hu := Real.log_le_sub_one_of_pos hpos
      have hl := Real.one_sub_inv_le_log_of_pos hpos
      have hid : 1 - (1 - 1 / (n : ℝ))⁻¹ + 1 / (n : ℝ) =
          -(1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
        field_simp
        <;> ring
      have hlow : -(1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤
          log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) := by
        rw [← hid]
        linarith
      have hmajor : 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤
          1 / ((n : ℝ) - 1) ^ 2 := by
        apply one_div_le_one_div_of_le (sq_pos_of_pos hn1)
        nlinarith
      simp only [f, if_pos hp, Real.norm_eq_abs]
      rw [abs_of_nonpos (by linarith : log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) ≤ 0)]
      linarith
    · simp only [f, if_neg hp, norm_zero]
      positivity
  have hs : Summable f := summable_inv_sub_one_sq.of_norm_bounded hnorm
  let k : ℕ := ⌊x⌋₊ + 1
  have hfloor : (10372 : ℕ) ≤ ⌊x⌋₊ := by
    exact Nat.le_floor hx
  have hk : 2 < k := by dsimp [k]; omega
  have hks : Summable (fun n : ℕ => f (n + k)) := (summable_nat_add_iff k).mpr hs
  have hvs : Summable (fun n : ℕ => 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) :=
    (summable_nat_add_iff k).mpr summable_inv_sub_one_sq
  have ht := hks.neg.tsum_le_tsum
    (fun n => (neg_le_abs (f (n + k))).trans (by simpa only [Real.norm_eq_abs] using hnorm (n + k)))
    hvs
  rw [tsum_neg] at ht
  have hb := reciprocal_square_tail k hk
  have hx0 : 0 < x := by linarith
  have hxlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfR : (10372 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfloor
  have hden : x / 2 ≤ (k : ℝ) - 2 := by
    dsimp [k]
    push_cast
    linarith
  have hfinal : 1 / ((k : ℝ) - 2) ≤ 2 / x := by
    calc
      1 / ((k : ℝ) - 2) ≤ 1 / (x / 2) :=
        one_div_le_one_div_of_le (by positivity) hden
      _ = 2 / x := by ring
  have heq := hs.sum_add_tsum_nat_add k
  have hsum : (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
      (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) = ∑ n ∈ range k, f n := by
    simp [f, k, Finset.sum_filter]
  change _ ≤ (∑' n : ℕ, f n) + 2 / x
  rw [hsum]
  linarith

/-- LEAF: the real-variable step, comparing the accumulated error terms with
the logarithmic factor in the bound for `x ≥ 10372`. -/
theorem leaf_error_comparison (x : ℝ) (hx : 10372 ≤ x) :
    1 / (10 * log x ^ 2) + 4 / (15 * log x ^ 3) + 2 / x ≤
      log (1 + 1 / (5 * log x ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hexp9 : exp (9 : ℝ) ≤ 10372 := by
    have he : exp (1 : ℝ) ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
    have hp := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he 9
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    linarith
  have ht : (9 : ℝ) ≤ log x := (Real.le_log_iff_exp_le hx0).mpr (hexp9.trans hx)
  have ht0 : 0 < log x := by linarith
  have he9 : (5000 : ℝ) ≤ exp 9 := by
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 11
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith
  have hequad := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ log x - 9)
  have hmul := mul_le_mul he9 hequad (by positivity) (le_of_lt (Real.exp_pos 9))
  rw [← Real.exp_add, show (9 : ℝ) + (log x - 9) = log x by ring, Real.exp_log hx0] at hmul
  have hexp : 40 * log x ^ 2 ≤ x := by nlinarith [sq_nonneg (log x - 9)]
  have hxerr : 2 / x ≤ 1 / (20 * log x ^ 2) := by
    rw [div_le_div_iff₀ hx0 (by positivity)]
    nlinarith
  have hcubic : 4 / (15 * log x ^ 3) ≤ 1 / (30 * log x ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (log x)) (by linarith : 0 ≤ log x - 8)]
  have hrational : 1 / (10 * log x ^ 2) + 1 / (30 * log x ^ 2) +
      1 / (20 * log x ^ 2) ≤
        2 * (1 / (5 * log x ^ 2)) / (1 / (5 * log x ^ 2) + 2) := by
    field_simp
    nlinarith [sq_nonneg (log x - 9)]
  have hlog := Real.le_log_one_add_of_nonneg
    (by positivity : 0 ≤ 1 / (5 * log x ^ 2))
  linarith

/-- Assembly of the split bound from the five leaves above, without any `sorry`.
CONDITIONAL on leaf_reciprocal_sum_lower. -/
theorem dusart_mertens_upper_split (x : ℝ) (hx : 1 < x) :
    (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
  by_cases hxle : x ≤ 10372
  · exact leaf_small_range x hx hxle
  · have hx0 : (10372 : ℝ) ≤ x := by linarith [not_le.mp hxle]
    have hlogpos : 0 < log x := Real.log_pos (by linarith)
    let S := (range (⌊x⌋₊ + 1)).filter Nat.Prime
    have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      apply prod_pos
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
      have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hlogeq := leaf_log_prod_eq x hx
    have hsumlow := leaf_reciprocal_sum_lower x hx0
    have htail := leaf_log_factor_tail x hx0
    have herr := leaf_error_comparison x hx0
    have hsplit : (∑ p ∈ S, log (1 - 1 / (p : ℝ))) =
        -(∑ p ∈ S, (1 : ℝ) / p) +
          ∑ p ∈ S, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
      rw [sum_add_distrib]
      ring
    have hlogupper : (∑ p ∈ S, log (1 - 1 / (p : ℝ))) ≤
        -eulerMascheroniConstant + -log (log x) +
          log (1 + 1 / (5 * log x ^ 2)) := by
      calc
        (∑ p ∈ S, log (1 - 1 / (p : ℝ)))
            = -(∑ p ∈ S, (1 : ℝ) / p) +
                ∑ p ∈ S, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := hsplit
        _ ≤ -(log (log x) +
                (eulerMascheroniConstant +
                  ∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) -
              1 / (10 * log x ^ 2) - 4 / (15 * log x ^ 3)) +
              ((∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) +
                2 / x) := by
            exact add_le_add (neg_le_neg hsumlow) htail
        _ = -eulerMascheroniConstant + -log (log x) +
              1 / (10 * log x ^ 2) + 4 / (15 * log x ^ 3) + 2 / x := by ring
        _ ≤ -eulerMascheroniConstant + -log (log x) +
              log (1 + 1 / (5 * log x ^ 2)) := by linarith [herr]
    have hprodlog : log (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤
        -eulerMascheroniConstant + -log (log x) +
          log (1 + 1 / (5 * log x ^ 2)) := by
      rw [hlogeq]
      exact hlogupper
    change (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2))
    calc
      (∏ p ∈ S, (1 - 1 / (p : ℝ)))
          = exp (log (∏ p ∈ S, (1 - 1 / (p : ℝ)))) := (Real.exp_log hprodpos).symm
      _ ≤ exp (-eulerMascheroniConstant + -log (log x) +
            log (1 + 1 / (5 * log x ^ 2))) := Real.exp_le_exp.mpr hprodlog
      _ = exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
            have hFpos : 0 < 1 + 1 / (5 * log x ^ 2) := by positivity
            have hlin : (0 : ℝ) < 1 / log x := by positivity
            rw [show -eulerMascheroniConstant + -log (log x) +
                  log (1 + 1 / (5 * log x ^ 2)) =
                -eulerMascheroniConstant +
                  log ((1 / log x) * (1 + 1 / (5 * log x ^ 2))) by
              rw [Real.log_mul hlin.ne' hFpos.ne', Real.log_div one_ne_zero hlogpos.ne']
              norm_num
              ring]
            rw [Real.exp_add, Real.exp_log (mul_pos hlin hFpos)]
            field_simp [hlogpos.ne']

#print axioms leaf_log_prod_eq
#print axioms leaf_log_factor_tail
#print axioms leaf_error_comparison

end LeanLab.ChenExplicit.Mertens260

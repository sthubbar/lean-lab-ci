/-
AI wrote the Lean code. Claude, session S88, burst-20261122, OMOS FEED.
Yamada 2015, Explicit Chen's theorem, arXiv 1511.03409v2, Section 5, proof of Theorem 5.1,
eqs 56 to 83, printed pages 13 to 18.
Split of `Yamada.thm51_leaf1` of DecompJ201 into two LEAFs:
* `eq69_lower`: the sieve lower bound eq 69 after Lemmas 5.2 and 5.3, with eqs 65, 68,
  70 to 77 and 80 to 83 inserted;
* `eq79_bound`: eq 79, the second line of eq 69 against V(z), from Lemma 2.2 eq 78 and eqs 63, 64.
Here V(z) is written out as the product of eq 43 at j = 0, and Yamada's lower sieve function
is f₁(s) = s - 2e^γ log(s - 1) on 2 ≤ s ≤ 4, from eq 41 with f₁(2) = 2.
`thm51_leaf1_of_leaves` has exactly the statement of `thm51_leaf1` and no sorry of its own;
it is CONDITIONAL ON the two LEAFs. Chen's theorem is known; binary Goldbach is OPEN.
-/
import LeanLab.ChenExplicit.DecompJ201
import LeanLab.BS2022GRH.PortedMertens
-- Import note: `LeanLab.BS2022GRH.PortedMertens` is Mathlib-only and `sorry`-free; it supplies
-- the explicit first-order form of Mertens' estimate that the proof of `eq79_bound` uses.
open Finset Real
open scoped Classical

namespace LeanLab.ChenExplicit.SplitJ201T51
open LeanLab.ChenExplicit LeanLab.ChenExplicit.Yamada
open LeanLab.BS2022GRH.PortedMertens.Mertens (E₂p M E₁)

/-! ### Mertens' third product estimate, with an explicit error

`PortedMertens` (Mathlib-only, sorry-free) proves `∑ p ≤ x, 1/p = log log x + M + O(1/log x)`
with the explicit error `(log 4 + 6 + E₁)/log x`, `E₁ ≤ (5 log 2 + 3)/4`, and identifies
`M = γ + ∑'_p (log (1 - 1/p) + 1/p)`.  We turn those into the product bound
`∏ p ≤ x, (1 - 1/p) ≥ e^{-γ}/log x * (1 - 9.05/log x)`. -/

private lemma mertens_g_nonneg (n : ℕ) :
    0 ≤ (if n.Prime then -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) else 0) := by
  split_ifs with hn
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
    have hp : 0 < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h := log_le_sub_one_of_pos hp
    linarith
  · exact le_rfl

private lemma mertens_g_le (n : ℕ) :
    (if n.Prime then -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) else 0) ≤ 2 / (n : ℝ) ^ 2 := by
  split_ifs with hn
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have h1n : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn0]; linarith
    have hkey : -log (1 - 1 / (n : ℝ)) ≤ 1 / ((n : ℝ) - 1) := by
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < (1 - 1 / (n : ℝ))⁻¹ by positivity)
      rw [log_inv] at h
      have hn1 : ((n : ℝ) - 1) ≠ 0 := by linarith
      have hnn : (n : ℝ) ≠ 0 := by linarith
      have h2' : 1 - 1 / (n : ℝ) ≠ 0 := by
        rw [show (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) by field_simp]
        exact div_ne_zero hn1 hnn
      have he : (1 - 1 / (n : ℝ))⁻¹ - 1 = 1 / ((n : ℝ) - 1) := by
        field_simp
        ring
      linarith
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by linarith
    have h2 : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp
      ring
    have h3 : 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hn0 (by linarith)) (pow_pos hn0 2)]
      nlinarith
    linarith
  · positivity

private lemma mertens_g_summable :
    Summable (fun n : ℕ => if n.Prime then -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => mertens_g_nonneg n) (fun n => mertens_g_le n) ?_
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have := h.mul_left (2 : ℝ)
  convert this using 1
  ext n
  ring

private lemma mertens_g_tsum :
    (∑' n : ℕ, (if n.Prime then -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) else 0))
      = eulerMascheroniConstant - M := by
  have hpt : ∀ n : ℕ, (if n.Prime then -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) else 0)
      = -(if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0) := by
    intro n; split_ifs <;> ring
  rw [show (fun n : ℕ => (if n.Prime then -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) else 0))
      = (fun n : ℕ => -(if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) from
    funext hpt]
  have hMQ : (∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0))
      + LeanLab.BS2022GRH.PortedMertens.Mertens.γ = M := by
    rw [add_comm]; exact M.eq.symm
  rw [LeanLab.BS2022GRH.PortedMertens.Mertens.γ.eq_eulerMascheroni] at hMQ
  have hsum : (∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0))
      = M - eulerMascheroniConstant := by linarith
  rw [tsum_neg, hsum]
  ring

private lemma mertens_recip_le (x : ℝ) (hx : 2 ≤ x) :
    (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / (p : ℝ)) ≤ log (log x) + M + 905 / (100 * log x) := by
  have hlogx : 0 < log x := log_pos (by linarith)
  have h := E₂p.abs_le hx
  have hlog2 : log 2 < 694 / 1000 := by
    have := Real.log_two_lt_d9
    linarith
  have hc : log 4 + 6 + E₁ ≤ 905 / 100 := by
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    have := E₁.le
    rw [h4]
    nlinarith
  have hE2 : E₂p x ≤ 905 / (100 * log x) := by
    calc E₂p x ≤ |E₂p x| := le_abs_self _
      _ ≤ (log 4 + 6 + E₁) / log x := h
      _ ≤ 905 / (100 * log x) := by
        rw [div_le_div_iff₀ hlogx (by positivity)]
        nlinarith
  have hun : E₂p x = (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / (p : ℝ)) - log (log x) - M := rfl
  rw [hun] at hE2
  linarith

private lemma mertens_prod_lower (x : ℝ) (hx : 2 ≤ x) :
    exp (-eulerMascheroniConstant) / log x * (1 - 905 / (100 * log x)) ≤
      ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ)) := by
  have hlogx : 0 < log x := log_pos (by linarith)
  set S := (Ioc 0 ⌊x⌋₊).filter Nat.Prime with hS
  have hfac : ∀ p ∈ S, (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    intro p hp
    rw [hS, mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hterm : ∀ p ∈ S, log (1 - 1 / (p : ℝ)) =
      -(if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) - 1 / (p : ℝ) := by
    intro p hp
    rw [hS, mem_filter] at hp
    simp only [hp.2, if_true]
    ring
  have hlogprod : log (∏ p ∈ S, (1 - 1 / (p : ℝ))) =
      -(∑ p ∈ S, (if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0))
        - ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    rw [log_prod (fun p hp => (hfac p hp).ne')]
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_neg_distrib]
  have hgsum : ∑ p ∈ S, (if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0)
      ≤ eulerMascheroniConstant - M := by
    have h := mertens_g_summable.sum_le_tsum S (fun i _ => mertens_g_nonneg i)
    rwa [mertens_g_tsum] at h
  have hrec : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ log (log x) + M + 905 / (100 * log x) := by
    have h := mertens_recip_le x hx
    rwa [hS]
  have hlow : -eulerMascheroniConstant - log (log x) - 905 / (100 * log x) ≤
      log (∏ p ∈ S, (1 - 1 / (p : ℝ))) := by
    rw [hlogprod]
    linarith
  have hpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_pos hfac
  have hexp := exp_le_exp.mpr hlow
  rw [exp_log hpos] at hexp
  have hloglog : rexp (-(log (log x))) = (log x)⁻¹ := by
    rw [exp_neg, exp_log (log_pos (by linarith : (1 : ℝ) < x))]
  have hsplit : exp (-eulerMascheroniConstant - log (log x) - 905 / (100 * log x)) =
      exp (-eulerMascheroniConstant) / log x * exp (-(905 / (100 * log x))) := by
    rw [show -eulerMascheroniConstant - log (log x) - 905 / (100 * log x) =
      -eulerMascheroniConstant + -(log (log x)) + -(905 / (100 * log x)) by ring,
      exp_add, exp_add, hloglog, div_eq_inv_mul]
    ring
  rw [hsplit] at hexp
  have he : 1 - 905 / (100 * log x) ≤ exp (-(905 / (100 * log x))) := one_sub_le_exp_neg _
  have h1 : exp (-eulerMascheroniConstant) / log x * (1 - 905 / (100 * log x)) ≤
      exp (-eulerMascheroniConstant) / log x * exp (-(905 / (100 * log x))) := by
    apply mul_le_mul_of_nonneg_left he
    apply div_nonneg (exp_pos _).le hlogx.le
  rw [hS] at hexp ⊢
  linarith

/-! ### The finite twin product dominates `twinC` -/

private lemma twin_y_pos (n : ℕ) (hn : 3 ≤ n) : (0 : ℝ) < 1 / ((n : ℝ) - 1) ^ 2 := by
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact one_div_pos.mpr (pow_pos h1 2)

private lemma twin_y_le (n : ℕ) (hn : 3 ≤ n) : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ (pow_pos h1 2) (by norm_num)]
  have hp : (2:ℝ) * 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) :=
    mul_le_mul h2 h2 (by norm_num) (by linarith)
  nlinarith

private lemma twin_summand_nonpos (n : ℕ) :
    (if n.Prime ∧ 2 < n then log (1 - 1 / ((n : ℝ) - 1) ^ 2) else 0) ≤ 0 := by
  split_ifs with h
  · have hn : 3 ≤ n := by omega
    have hx : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 := twin_y_le n hn
    have hx0 := twin_y_pos n hn
    have hpos : 0 < 1 - 1 / ((n : ℝ) - 1) ^ 2 := by linarith
    exact log_nonpos (le_of_lt hpos) (by linarith)
  · exact le_rfl

private lemma twin_neg_log_le (n : ℕ) :
    -(if n.Prime ∧ 2 < n then log (1 - 1 / ((n : ℝ) - 1) ^ 2) else 0)
      ≤ 2 * (1 / ((n : ℝ) - 1) ^ 2) := by
  split_ifs with h
  · have hn : 3 ≤ n := by omega
    have hy := twin_y_pos n hn
    have hy4 := twin_y_le n hn
    have hpos : 0 < 1 - 1 / ((n : ℝ) - 1) ^ 2 := by linarith
    have hstep : (1 - 1 / ((n : ℝ) - 1) ^ 2)⁻¹ ≤ 1 + 2 * (1 / ((n : ℝ) - 1) ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [hy4, hy]
    have h := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at h
    linarith
  · have : (0:ℝ) ≤ 1 / ((n : ℝ) - 1) ^ 2 :=
      div_nonneg zero_le_one (by positivity)
    linarith

private lemma twin_log_summable :
    Summable (fun n : ℕ => if n.Prime ∧ 2 < n then log (1 - 1 / ((n : ℝ) - 1) ^ 2) else 0) := by
  have hbase : Summable (fun n : ℕ => 2 * (1 / ((n : ℝ) - 1) ^ 2)) :=
    summable_inv_sub_one_sq.mul_left 2
  have hneg : Summable (fun n : ℕ =>
      -(if n.Prime ∧ 2 < n then log (1 - 1 / ((n : ℝ) - 1) ^ 2) else 0)) :=
    Summable.of_nonneg_of_le (fun n => by have := twin_summand_nonpos n; linarith)
      (fun n => twin_neg_log_le n) hbase
  simpa using hneg.neg

private lemma twin_product_ge (Z : ℕ) :
    twinC ≤ ∏ p ∈ (range Z).filter (fun p => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  set F : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) - 1) ^ 2 with hF
  set T : Finset ℕ := (range Z).filter (fun p => p.Prime ∧ 2 < p) with hT'
  set f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf
  have hfF : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, f p = F (p : ℕ) := fun p => rfl
  have hge : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, (2 : ℝ) ≤ (p : ℝ) - 1 := by
    intro p
    have : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ (p:ℕ))
    linarith
  have hx4 : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    intro p
    have h2 := hge p
    have h1 : (0:ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (pow_pos h1 2) (by norm_num)]
    have hp : (4:ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 1) := by
      nlinarith [sq_nonneg ((p : ℝ) - 1 - 2), h2]
    nlinarith
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 0 < f p := by
    intro p; have := hx4 p; simp only [hf]; linarith
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 / ((p : ℝ) - 1) ^ 2) :=
    summable_inv_sub_one_sq.subtype _
  have hlog : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => Real.log (f p)) := by
    have := Real.summable_log_one_add_of_summable hs.neg
    refine this.congr fun p => ?_
    simp only [hf]; ring_nf
  have hT : twinC = exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (f p)) := by
    rw [Real.rexp_tsum_eq_tprod (fun p => hpos p) hlog]; rfl
  have htsum : (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (f p))
      = ∑' n : ℕ, (if n.Prime ∧ 2 < n then Real.log (F n) else 0) := by
    have hkey : (∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (f p))
        = ∑' p : {p : ℕ // p.Prime ∧ 2 < p}, Real.log (F (p : ℕ)) :=
      tsum_congr fun p => by rw [hfF]
    have h := _root_.tsum_subtype {p : ℕ | p.Prime ∧ 2 < p} (fun n => Real.log (F n))
    have h2 : (∑' n : ℕ, {p : ℕ | p.Prime ∧ 2 < p}.indicator (fun n => Real.log (F n)) n)
        = ∑' n : ℕ, (if n.Prime ∧ 2 < n then Real.log (F n) else 0) := by
      refine tsum_congr fun n => ?_
      by_cases hh : n.Prime ∧ 2 < n
      · simp [Set.indicator, hh]
      · simp [Set.indicator, hh]
    exact hkey.trans (h.trans h2)
  have hFpos : ∀ p ∈ T, 0 < F p := by
    intro p hp
    rw [hT', mem_filter] at hp
    have hx := twin_y_le p (by omega : 3 ≤ p)
    have hx0 := twin_y_pos p (by omega : 3 ≤ p)
    simp only [hF]; linarith
  have hprodexp : ∏ p ∈ T, F p = exp (∑ p ∈ T, Real.log (F p)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun p hp => (Real.exp_log (hFpos p hp)).symm
  rw [hT, hprodexp]
  apply exp_le_exp.mpr
  rw [htsum]
  have hneg : Summable (fun n : ℕ => -(if n.Prime ∧ 2 < n then Real.log (F n) else 0)) := by
    have h := twin_log_summable
    refine h.neg.congr fun n => ?_
    simp only [hF]
  have hle := hneg.sum_le_tsum (range Z) (fun i _ => by
    have h := twin_summand_nonpos i
    simp only [hF]
    linarith)
  rw [tsum_neg, sum_neg_distrib] at hle
  have hsum : ∑ n ∈ range Z, (if n.Prime ∧ 2 < n then Real.log (F n) else 0)
      = ∑ p ∈ T, Real.log (F p) := by
    rw [hT', sum_filter]
  rw [hsum] at hle
  linarith

/-! ### `γ > 0.57721`
Ported from `LeanLab.RieselVaughan1983.EulerGammaSharp` (Mathlib only, sorry-free there), with the
auxiliary sequence written out instead of defined. -/

private lemma log_one_add_inv_le_em (n : ℕ) (hn : 0 < n) :
    Real.log (1 + (n : ℝ)⁻¹) ≤
      2 / (2 * n + 1) + 1 / (6 * (2 * n + 1) * n * (n + 1)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.hasSum_log_one_add_inv (a := (n : ℝ)) (by linarith)
  set z : ℝ := 1 / (2 * n + 1) with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hz2 : z ^ 2 < 1 := by nlinarith
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    pow_one, div_one, mul_one] at hs
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z) hz2).mul_left (2 / 3 * z ^ 3)
  have hle := hasSum_le (fun k => ?_) hs hg
  · have hz2' : (1 - z ^ 2) = 4 * n * (n + 1) / (2 * n + 1) ^ 2 := by
      rw [hz]; field_simp; ring
    have hfin : 2 / 3 * z ^ 3 * (1 - z ^ 2)⁻¹ = 1 / (6 * (2 * n + 1) * n * (n + 1)) := by
      rw [hz2', hz]; field_simp; ring
    rw [hfin] at hle
    have : 2 * z = 2 / (2 * n + 1) := by rw [hz]; ring
    linarith
  · show 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) * z ^ (2 * (k + 1) + 1) ≤ 2 / 3 * z ^ 3 * (z ^ 2) ^ k
    have hp : z ^ (2 * (k + 1) + 1) = z ^ 3 * (z ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have hk : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast
      nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    have hzz : 0 ≤ z ^ 3 * (z ^ 2) ^ k := by positivity
    rw [hp]; nlinarith

private lemma em_seq_step (k : ℕ) :
    (harmonic (k + 1) : ℝ) - Real.log ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1)) ≤
      (harmonic (k + 2) : ℝ) - Real.log ((k : ℝ) + 2) - 1 / (2 * ((k : ℝ) + 2)) := by
  have hL := log_one_add_inv_le_em (k + 1) (Nat.succ_pos k)
  set n : ℝ := ((k + 1 : ℕ) : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Nat.succ_pos k
  have hlog : Real.log (n + 1) = Real.log n + Real.log (1 + n⁻¹) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hH : (harmonic (k + 2) : ℝ) = harmonic (k + 1) + 1 / (n + 1) := by
    rw [harmonic_succ]; push_cast; rw [hn]; push_cast; ring
  have e1 : ((k : ℝ) + 1) = n := by rw [hn]; push_cast; ring
  have e2 : ((k : ℝ) + 2) = n + 1 := by rw [hn]; push_cast; ring
  rw [e1, e2, hH, hlog]
  have key : 2 / (2 * n + 1) + 1 / (6 * (2 * n + 1) * n * (n + 1)) ≤
      1 / (n + 1) - 1 / (2 * (n + 1)) + 1 / (2 * n) := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_sub_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by positivity : (0:ℝ) < n) (by positivity : (0:ℝ) < n + 1),
      pow_pos (by positivity : (0:ℝ) < n) 3, pow_pos (by positivity : (0:ℝ) < n) 4,
      pow_pos (by positivity : (0:ℝ) < n) 5, pow_pos (by positivity : (0:ℝ) < n) 6]
  linarith

private lemma em_seq_tendsto :
    Filter.Tendsto (fun k : ℕ => (harmonic (k + 1) : ℝ) - Real.log ((k : ℝ) + 1)
      - 1 / (2 * ((k : ℝ) + 1))) Filter.atTop (nhds eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have h3 := h1.sub h2
  rw [zero_div, sub_zero] at h3
  refine h3.congr (fun k => ?_)
  simp only [Function.comp]
  push_cast
  congr 1
  rw [div_div, mul_comm]

private lemma em_seq_le_gamma (k : ℕ) :
    (harmonic (k + 1) : ℝ) - Real.log ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1))
      ≤ eulerMascheroniConstant := by
  have hmono : ∀ n : ℕ, (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1)
        - 1 / (2 * ((n : ℝ) + 1)) ≤
      (harmonic (n + 1 + 1) : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) + 1)
        - 1 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) := by
    intro n
    have h := em_seq_step n
    have e1 : (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 2) := by push_cast; ring
    rw [e1]
    exact h
  exact (monotone_nat_of_le_succ hmono).ge_of_tendsto em_seq_tendsto k

private lemma log128_em : Real.log 128 = 7 * Real.log 2 := by
  rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num

set_option maxRecDepth 100000 in
private lemma harmonic256_gt : (6124344962 / 1000000000 : ℚ) < harmonic 256 := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

private lemma log256_em : Real.log 256 = 8 * Real.log 2 := by
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num

private lemma gamma_gt_sharp : (5772143 / 10000000 : ℝ) < eulerMascheroniConstant := by
  have h := em_seq_le_gamma 255
  have hl := Real.log_two_lt_d9
  have hv : ((6124344962 / 1000000000 : ℚ) : ℝ) < ((harmonic 256 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr harmonic256_gt
  have e : ((255 : ℕ) : ℝ) + 1 = 256 := by norm_num
  rw [e, log256_em] at h
  push_cast at hv h
  linarith

/-! ### Two numerical constants for the final arithmetic -/

private lemma log_three_gt : (1.09861 : ℝ) < Real.log 3 := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hs := Real.hasSum_log_one_add_inv (a := (2 : ℝ)) (by norm_num)
  have hsum := hs.summable.sum_le_tsum (range 4) (fun i _ => by positivity)
  have hval : (0.4054628197 : ℝ) ≤
      ∑ i ∈ range 4, 2 * (1 / (2 * (i : ℝ) + 1)) * (1 / (2 * 2 + 1)) ^ (2 * i + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hts : Real.log (3 / 2) =
      ∑' i : ℕ, 2 * (1 / (2 * (i : ℝ) + 1)) * (1 / (2 * 2 + 1)) ^ (2 * i + 1) := by
    have he : Real.log (3 / 2) = Real.log (1 + (2:ℝ)⁻¹) := by norm_num
    rw [he, ← hs.tsum_eq]
  have hlog32 : (0.4054628197 : ℝ) ≤ Real.log (3 / 2) := by
    rw [hts]
    exact hval.trans hsum
  have hmul : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma exp_gamma_gt : (1.7810698 : ℝ) < Real.exp eulerMascheroniConstant := by
  have h1 : Real.exp (5772143 / 10000000 : ℝ) ≤ Real.exp eulerMascheroniConstant :=
    Real.exp_le_exp.mpr gamma_gt_sharp.le
  have h2 : (1.7810698 : ℝ) < Real.exp (5772143 / 10000000 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (5772143 / 10000000 : ℝ)) (by norm_num) 10
    have hval : (1.7810698 : ℝ) <
        ∑ i ∈ range 10, (5772143 / 10000000 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    linarith
  linarith

private lemma exp_gamma_log_three_gt :
    (78267 / 10000 : ℝ) < 4 * Real.exp eulerMascheroniConstant * Real.log 3 := by
  have h1 := exp_gamma_gt
  have h2 := log_three_gt
  nlinarith [h1, h2, Real.exp_pos eulerMascheroniConstant]
private lemma one_add_pow_le_three (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + 3 ^ k * x := by
  induction k with
  | zero => simpa using hx0
  | succ n ih =>
    have h3 : (0:ℝ) ≤ 3 ^ n := by positivity
    have hpos : (0:ℝ) < 1 + x := by linarith
    calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ _ _
      _ ≤ (1 + 3 ^ n * x) * (1 + x) := mul_le_mul_of_nonneg_right ih hpos.le
      _ ≤ 1 + 3 ^ (n + 1) * x := by
          have e : (3:ℝ) ^ (n + 1) = 3 ^ n * 3 := by rw [pow_succ]
          rw [e]
          have h1 : (1:ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
          nlinarith [h1, h3, hx0, hx1, mul_nonneg h3 (mul_nonneg hx0 (sub_nonneg.mpr hx1)),
            mul_nonneg (sub_nonneg.mpr hx1) hx0]

/-! ### The lower bound for the sieve product `V`
`V = ∏_{2 < p < z, p ∤ N} (1 - 1/(p-1)) ≥ 8 U_N / log N (1 - 1000/log N)`,
from Mertens' product (via `PortedMertens`), the finite twin product `≥ twinC`, and the
factorisation `U_N = 2 e^{-γ} twinC ∏_{p | N, 2 < p} (p-1)/(p-2)`. -/

private lemma N_ge_6561 (N : ℕ) (hN : exp (exp 36) < (N : ℝ)) : (6561 : ℝ) < (N : ℝ) := by
  have h18 := exp_18_gt
  have h36 : (2.5e15 : ℝ) < exp 36 := by
    rw [show (36 : ℝ) = 18 + 18 by norm_num, Real.exp_add]
    nlinarith [h18, Real.exp_pos (18 : ℝ)]
  have h1 : exp (2.5e15 : ℝ) < exp (exp 36) := Real.exp_lt_exp.mpr h36
  have h2 : (6561 : ℝ) < exp (2.5e15 : ℝ) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 6561)]
    exact Real.exp_lt_exp.mpr (by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6561); nlinarith)
  linarith

private lemma zN_ge_three (N : ℕ) (hN : exp (exp 36) < (N : ℝ)) : (3 : ℝ) < zN N := by
  have hN6 := N_ge_6561 N hN
  simp only [zN]
  have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 6561) hN6 (by norm_num : (0 : ℝ) < 1 / 8)
  have h3 : (6561 : ℝ) ^ ((1 : ℝ) / 8) = 3 := by
    rw [show (6561 : ℝ) = 3 ^ 8 by norm_num, ← Real.rpow_natCast (3 : ℝ) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  linarith

set_option maxHeartbeats 2000000 in
private lemma V_lower (N : ℕ) (hEven : Even N) (hN : exp (exp 36) < (N : ℝ)) :
    (8 : ℝ) * U N / log (N : ℝ) * (1 - 1000 / log (N : ℝ)) ≤
      ∏ p ∈ (range ⌈zN N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (exp_pos _) hN
  have hNe : N ≠ 0 := Nat.cast_ne_zero.mp hNpos.ne'
  set L : ℝ := log (N : ℝ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact log_pos (by
      have h1 : (1:ℝ) < exp (exp 36) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith)
  have hL36 : exp 36 < L := by
    rw [hL]
    have h := log_lt_log (exp_pos (exp 36)) hN
    rwa [Real.log_exp] at h
  have hLbig : (4200 : ℝ) ≤ L := by
    have h18 : (5 * 10 ^ 7 : ℝ) < exp 18 := exp_18_gt
    have h2 : exp 18 ≤ exp 36 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hlog2 : log (2 : ℝ) ≤ L / 100 := by
    have := Real.log_two_lt_d9
    linarith
  have hz3 : (3 : ℝ) < zN N := zN_ge_three N hN
  have hzpos : 0 < zN N := by linarith
  have hlogz : log (zN N) = L / 8 := by
    simp only [zN]
    rw [Real.log_rpow hNpos, hL]; ring
  have hz8 : (zN N) ^ 8 = (N : ℝ) := by
    simp only [zN]
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul hNpos.le]
    norm_num
  set Z : ℕ := ⌈zN N⌉₊ with hZ
  have hZge : zN N ≤ (Z : ℝ) := Nat.le_ceil _
  have hZlt : (Z : ℝ) < zN N + 1 := Nat.ceil_lt_add_one hzpos.le
  have hZ3 : 4 ≤ Z := by
    have h : (3 : ℝ) < (Z : ℝ) := lt_of_lt_of_le hz3 hZge
    have h3Z : 3 < Z := by exact_mod_cast h
    omega
  have hZ3R : (3 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 3 ≤ Z)
  -- `d = log (Z - 1)`
  have hZ1pos : (0 : ℝ) < (Z : ℝ) - 1 := by linarith
  have hZ1le : (Z : ℝ) - 1 ≤ zN N := by linarith
  set d : ℝ := log ((Z : ℝ) - 1) with hd
  have hdpos : 0 < d := by rw [hd]; exact log_pos (by linarith : (1:ℝ) < (Z:ℝ) - 1)
  have hdlt : d < L / 8 := by
    rw [hd, ← hlogz]
    exact log_lt_log hZ1pos (by linarith)
  have hdge : L / 9 ≤ d := by
    rw [hd]
    have h1 : zN N / 2 ≤ ((Z : ℝ) - 1) := by linarith
    have h2 : log (zN N / 2) = L / 8 - log 2 := by
      rw [Real.log_div hzpos.ne' (by norm_num : (2 : ℝ) ≠ 0), hlogz]
    have h3 : log (zN N / 2) ≤ log ((Z : ℝ) - 1) :=
      log_le_log (by positivity) h1
    have h4 : L / 8 - L / 100 ≤ log (zN N / 2) := by rw [h2]; linarith
    linarith
  -- products
  set F : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) with hFdef
  set G : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ) with hGdef
  set Hh : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2) with hHdef
  set T : Finset ℕ := (range Z).filter (fun p => p.Prime ∧ 2 < p) with hT
  set S : Finset ℕ := (range Z).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N) with hS
  set P : Finset ℕ := N.primeFactors.filter (fun p => 2 < p) with hP
  have hmemT : ∀ p, p ∈ T ↔ p < Z ∧ p.Prime ∧ 2 < p := by
    intro p; simp only [hT, mem_filter, mem_range]
  have hmemS : ∀ p, p ∈ S ↔ p < Z ∧ p.Prime ∧ 2 < p ∧ ¬ p ∣ N := by
    intro p; simp only [hS, mem_filter, mem_range, and_assoc]
  have hmemP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∣ N ∧ 2 < p := by
    intro p; simp only [hP, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, hNe⟩, h.2.2⟩⟩
  have hST : S = T.filter (fun p => ¬ p ∣ N) := by
    ext p; rw [hmemS, mem_filter, hmemT]; tauto
  have hFposT : ∀ p ∈ T, 0 < F p := by
    intro p hp
    rw [hmemT] at hp
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    simp only [hFdef]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hMert : exp (-eulerMascheroniConstant) / d * (1 - 905 / (100 * d)) ≤
      ∏ p ∈ (Ioc 0 (Z - 1)).filter Nat.Prime, G p := by
    have hx : (2 : ℝ) ≤ (Z : ℝ) - 1 := by linarith
    have h := mertens_prod_lower ((Z : ℝ) - 1) hx
    have hfl : ⌊((Z : ℝ) - 1)⌋₊ = Z - 1 := by
      rw [Nat.floor_sub_one, Nat.floor_natCast]
    rw [hfl, ← hd] at h
    simpa only [hGdef] using h
  have hIT : (Ioc 0 (Z - 1)).filter Nat.Prime = insert 2 T := by
    ext p
    simp only [hmemT, mem_filter, mem_Ioc, mem_insert, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases lt_or_eq_of_le (Nat.Prime.two_le hp) with h | h
      · exact Or.inr ⟨by omega, hp, h⟩
      · exact Or.inl h.symm
    · rintro (rfl | ⟨h2, hp, h⟩)
      · exact ⟨⟨by norm_num, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, by omega⟩, hp⟩
  have hG2 : G 2 = 1 / 2 := by simp only [hGdef]; norm_num
  have hGT : 2 * (exp (-eulerMascheroniConstant) / d * (1 - 905 / (100 * d))) ≤
      ∏ p ∈ T, G p := by
    have hins : ∏ p ∈ (Ioc 0 (Z - 1)).filter Nat.Prime, G p = G 2 * ∏ p ∈ T, G p := by
      rw [hIT, Finset.prod_insert (by
        simp only [hmemT, mem_range, mem_filter]
        omega)]
    rw [hins, hG2] at hMert
    linarith
  have h905 : 905 / (100 * d) ≤ 200 / L := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith [hdge, hLpos]
  have hGT' : 2 * exp (-eulerMascheroniConstant) / d * (1 - 200 / L) ≤ ∏ p ∈ T, G p := by
    have h1 : (1 : ℝ) - 200 / L ≤ 1 - 905 / (100 * d) := by linarith
    have h2 : 0 ≤ 2 * exp (-eulerMascheroniConstant) / d := by positivity
    have h3 : 2 * exp (-eulerMascheroniConstant) / d * (1 - 200 / L) ≤
        2 * exp (-eulerMascheroniConstant) / d * (1 - 905 / (100 * d)) :=
      mul_le_mul_of_nonneg_left h1 h2
    have h4 : 2 * exp (-eulerMascheroniConstant) / d * (1 - 905 / (100 * d))
        = 2 * (exp (-eulerMascheroniConstant) / d * (1 - 905 / (100 * d))) := by ring
    linarith [hGT]
  have htwinfac : ∀ p ∈ T, F p = G p * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    rw [hmemT] at hp
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    simp only [hFdef, hGdef]
    field_simp
    ring
  have hTF : ∏ p ∈ T, F p =
      (∏ p ∈ T, G p) * (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl (fun p hp => (htwinfac p hp).symm)).symm
  have htwin : twinC ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := twin_product_ge Z
  have hA : 2 * exp (-eulerMascheroniConstant) * twinC / d * (1 - 200 / L) ≤
      ∏ p ∈ T, F p := by
    rw [hTF]
    have hG0 : 0 ≤ ∏ p ∈ T, G p :=
      prod_nonneg (fun p hp => by
        rw [hmemT] at hp
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        simp only [hGdef]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
    have h1 : 0 ≤ 1 - 200 / L := by
      rw [sub_nonneg, div_le_one hLpos]; linarith
    have hmul := mul_le_mul hGT' htwin twinC_pos.le hG0
    have he : 2 * exp (-eulerMascheroniConstant) / d * (1 - 200 / L) * twinC
        = 2 * exp (-eulerMascheroniConstant) * twinC / d * (1 - 200 / L) := by ring
    linarith [hmul, he]
  -- the `U` side
  have hUdef : U N = 2 * exp (-eulerMascheroniConstant) * twinC * ∏ p ∈ P, Hh p := by
    simp only [U, hP, hHdef]
  have hKne : (2 * exp (-eulerMascheroniConstant) * twinC) ≠ 0 := by
    have h1 := exp_pos (-eulerMascheroniConstant)
    have h2 := twinC_pos
    positivity
  have hD : ∏ p ∈ P, Hh p = U N / (2 * exp (-eulerMascheroniConstant) * twinC) := by
    rw [hUdef, mul_div_cancel_left₀ _ hKne]
  have hTP : T.filter (fun p => p ∣ N) = P.filter (fun p => p < Z) := by
    ext p
    simp only [hmemT, hmemP, mem_filter]
    constructor
    · rintro ⟨⟨hpZ, hpp, hp2⟩, hpdvd⟩
      exact ⟨⟨hpp, hpdvd, hp2⟩, hpZ⟩
    · rintro ⟨⟨hpp, hpdvd, hp2⟩, hpZ⟩
      exact ⟨⟨hpZ, hpp, hp2⟩, hpdvd⟩
  -- the count of large prime divisors
  have hPle : ∏ p ∈ P.filter (fun p => Z ≤ p), p ≤ N := by
    have hsub1 : P.filter (fun p => Z ≤ p) ⊆ P := filter_subset _ _
    have h1 : ∏ p ∈ P.filter (fun p => Z ≤ p), p ≤ ∏ p ∈ P, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub1
        (fun p hp _ => by rw [hmemP] at hp; exact hp.1.one_le)
    have h2 : ∏ p ∈ P, p ≤ ∏ p ∈ N.primeFactors, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => p) (filter_subset _ _) ?_
      intro p hp _
      rw [Nat.mem_primeFactors] at hp
      exact hp.1.one_le
    have h3 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd N)
    linarith
  have hcount : (P.filter (fun p => Z ≤ p)).card ≤ 8 := by
    have hZpow : (Z : ℝ) ^ (P.filter (fun p => Z ≤ p)).card ≤
        (∏ p ∈ P.filter (fun p => Z ≤ p), p : ℕ) := by
      have := Finset.pow_card_le_prod (P.filter (fun p => Z ≤ p)) (fun p : ℕ => p) Z
        (fun p hp => (mem_filter.mp hp).2)
      exact_mod_cast this
    have h1 : (Z : ℝ) ^ (P.filter (fun p => Z ≤ p)).card ≤ (N : ℝ) := by
      have h := hPle
      have h2 : ((∏ p ∈ P.filter (fun p => Z ≤ p), p : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast h
      linarith
    have h3 : (zN N) ^ (P.filter (fun p => Z ≤ p)).card ≤ (N : ℝ) := by
      have h4 : (zN N) ^ (P.filter (fun p => Z ≤ p)).card ≤
          (Z : ℝ) ^ (P.filter (fun p => Z ≤ p)).card :=
        pow_le_pow_left₀ (by linarith) hZge _
      linarith
    rw [← hz8] at h3
    by_contra hcon
    push_neg at hcon
    have h5 : (zN N) ^ 8 < (zN N) ^ (P.filter (fun p => Z ≤ p)).card :=
      pow_lt_pow_right₀ (by linarith) (by omega)
    linarith
  have hHhbound : ∏ p ∈ P.filter (fun p => Z ≤ p), Hh p ≤ 1 + 13122 / zN N := by
    have hZsub : (0:ℝ) < (Z:ℝ) - 2 := by linarith
    have hstep : ∏ p ∈ P.filter (fun p => Z ≤ p), Hh p ≤
        (1 + 1 / ((Z:ℝ) - 2)) ^ (P.filter (fun p => Z ≤ p)).card := by
      -- pointwise bound and nonnegativity on the filtered set, then induction
      have hpt : ∀ p ∈ P.filter (fun p => Z ≤ p), Hh p ≤ 1 + 1 / ((Z:ℝ) - 2) := by
        intro p hp
        have hZp : (Z:ℝ) ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
        have hp3 : (3:ℝ) ≤ (p:ℝ) := by linarith
        have hp2 : (p:ℝ) - 2 ≠ 0 := by linarith
        have h1 : Hh p = 1 + 1 / ((p:ℝ) - 2) := by
          simp only [hHdef]; field_simp; ring
        rw [h1]
        have h2 : (1:ℝ) / ((p:ℝ) - 2) ≤ 1 / ((Z:ℝ) - 2) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
      have hnn : ∀ p ∈ P.filter (fun p => Z ≤ p), (0:ℝ) ≤ Hh p := by
        intro p hp
        have hZp : (Z:ℝ) ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
        simp only [hHdef]
        exact div_nonneg (by linarith) (by linarith)
      have key : ∀ s : Finset ℕ, (∀ p ∈ s, Hh p ≤ 1 + 1 / ((Z:ℝ) - 2)) →
          (∀ p ∈ s, (0:ℝ) ≤ Hh p) →
          ∏ p ∈ s, Hh p ≤ (1 + 1 / ((Z:ℝ) - 2)) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _ _; simp
        | insert a t ha ih =>
            intro h1 h0
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
            have ih' := ih (fun p hp => h1 p (Finset.mem_insert_of_mem hp))
              (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
            have hpt' : (0:ℝ) ≤ ∏ p ∈ t, Hh p :=
              Finset.prod_nonneg (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
            have ha' : Hh a ≤ 1 + 1 / ((Z:ℝ) - 2) := h1 a (Finset.mem_insert_self a t)
            have hc : (0:ℝ) ≤ 1 + 1 / ((Z:ℝ) - 2) := by
              have h : (0:ℝ) ≤ 1 / ((Z:ℝ) - 2) := by positivity
              linarith
            calc Hh a * ∏ p ∈ t, Hh p
                ≤ (1 + 1 / ((Z:ℝ) - 2)) * (1 + 1 / ((Z:ℝ) - 2)) ^ t.card :=
                  mul_le_mul ha' ih' hpt' hc
              _ = (1 + 1 / ((Z:ℝ) - 2)) ^ t.card * (1 + 1 / ((Z:ℝ) - 2)) := by ring
              _ = (1 + 1 / ((Z:ℝ) - 2)) ^ (t.card + 1) := by rw [pow_succ]
      exact key _ hpt hnn
    have h3 : (1 + 1 / ((Z:ℝ) - 2)) ^ (P.filter (fun p => Z ≤ p)).card ≤
        1 + 3 ^ (P.filter (fun p => Z ≤ p)).card * (1 / ((Z:ℝ) - 2)) :=
      one_add_pow_le_three _ (by positivity) (by
        rw [div_le_one hZsub]; linarith) _
    have h4 : (3:ℝ) ^ (P.filter (fun p => Z ≤ p)).card ≤ 3 ^ 8 :=
      pow_le_pow_right₀ (by norm_num) hcount
    have h5 : 1 + 3 ^ (P.filter (fun p => Z ≤ p)).card * (1 / ((Z:ℝ) - 2)) ≤
        1 + 3 ^ 8 * (1 / ((Z:ℝ) - 2)) := by
      have hx : (0:ℝ) ≤ 1 / ((Z:ℝ) - 2) := by positivity
      have hh := mul_le_mul_of_nonneg_right h4 hx
      linarith
    have h6 : 1 + 3 ^ 8 * (1 / ((Z:ℝ) - 2)) ≤ 1 + 13122 / zN N := by
      have h2z : (2:ℝ) * ((Z:ℝ) - 2) ≥ zN N := by
        have hZ4 : (4:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ3
        linarith
      have h7 : (1:ℝ) / ((Z:ℝ) - 2) ≤ 2 / zN N := by
        rw [div_le_div_iff₀ hZsub hzpos]
        nlinarith
      have : (3:ℝ)^8 = 6561 := by norm_num
      rw [this]
      have h8 : (0:ℝ) < zN N := hzpos
      calc 1 + 6561 * (1 / ((Z:ℝ) - 2)) ≤ 1 + 6561 * (2 / zN N) := by
            have : (0:ℝ) ≤ 6561 := by norm_num
            linarith
        _ = 1 + 13122 / zN N := by
            rw [← mul_div_assoc]
            norm_num
    linarith
  have hEps : 13122 / zN N ≤ 400 / L := by
    have hz : zN N = Real.exp (L / 8) := by
      rw [← hlogz, Real.exp_log hzpos]
    have hL4200 : (4200 : ℝ) ≤ L := hLbig
    rw [hz, div_le_div_iff₀ (Real.exp_pos _) hLpos]
    have h1 : Real.exp (L / 8) ≥ 1 + (L / 8) + (L / 8) ^ 2 / 2 := by
      have hs := Real.sum_le_exp_of_nonneg (x := L / 8) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      norm_num at hs
      linarith
    nlinarith [h1, hLpos, hL4200, mul_le_mul_of_nonneg_left hL4200 hLpos.le]
  -- split the `U` product at `Z`
  have hHhpos : ∀ p ∈ P, 0 < Hh p := by
    intro p hp
    rw [hmemP] at hp
    have h3 : (3:ℝ) ≤ (p:ℝ) := by
      have : 3 ≤ p := by omega
      exact_mod_cast this
    simp only [hHdef]
    apply div_pos (by linarith) (by linarith)
  have hPC : ∏ p ∈ P, Hh p = (∏ p ∈ P.filter (fun p => p < Z), Hh p)
      * (∏ p ∈ P.filter (fun p => Z ≤ p), Hh p) := by
    have hfe : P.filter (fun p => Z ≤ p) = P.filter (fun p => ¬ p < Z) := by
      ext p; simp only [mem_filter, not_lt]
    rw [hfe, ← Finset.prod_filter_mul_prod_filter_not P (fun p => p < Z) Hh]
  have hBpos : 0 < ∏ p ∈ P.filter (fun p => p < Z), Hh p :=
    prod_pos (fun p hp => hHhpos p (filter_subset _ _ hp))
  have hCpos : 0 < ∏ p ∈ P.filter (fun p => Z ≤ p), Hh p :=
    prod_pos (fun p hp => hHhpos p (filter_subset _ _ hp))
  -- the product over `T` splits at the prime divisors of `N`
  have hFsplit : ∏ p ∈ T, F p = (∏ p ∈ S, F p) * (∏ p ∈ T.filter (fun p => p ∣ N), F p) := by
    conv_lhs => rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ N) F]
    rw [show T.filter (fun p => ¬ p ∣ N) = S from hST.symm]
    ring
  have hinv : ∏ p ∈ T.filter (fun p => p ∣ N), F p =
      (∏ p ∈ P.filter (fun p => p < Z), Hh p)⁻¹ := by
    rw [← hTP, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpT : p ∈ T := (filter_subset _ _ hp)
    rw [hmemT] at hpT
    have h3 : (3:ℝ) ≤ (p:ℝ) := by
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p:ℝ) - 2 ≠ 0 := by linarith
    simp only [hFdef, hHdef]
    rw [inv_div]
    field_simp
    ring
  have hKey : ∏ p ∈ S, F p = (∏ p ∈ T, F p) * (∏ p ∈ P.filter (fun p => p < Z), Hh p) := by
    rw [hFsplit, hinv]
    field_simp
  have hVeq : (∏ p ∈ S, F p) * (∏ p ∈ P.filter (fun p => Z ≤ p), Hh p)
      * (2 * exp (-eulerMascheroniConstant) * twinC) = (∏ p ∈ T, F p) * U N := by
    have hK : (2 * exp (-eulerMascheroniConstant) * twinC) ≠ 0 := by positivity
    calc (∏ p ∈ S, F p) * (∏ p ∈ P.filter (fun p => Z ≤ p), Hh p)
          * (2 * exp (-eulerMascheroniConstant) * twinC)
        = (∏ p ∈ T, F p) * (∏ p ∈ P.filter (fun p => p < Z), Hh p)
            * (∏ p ∈ P.filter (fun p => Z ≤ p), Hh p)
            * (2 * exp (-eulerMascheroniConstant) * twinC) := by rw [hKey]
      _ = (∏ p ∈ T, F p) * ((∏ p ∈ P.filter (fun p => p < Z), Hh p)
            * (∏ p ∈ P.filter (fun p => Z ≤ p), Hh p))
            * (2 * exp (-eulerMascheroniConstant) * twinC) := by ring
      _ = (∏ p ∈ T, F p) * (∏ p ∈ P, Hh p) * (2 * exp (-eulerMascheroniConstant) * twinC) := by
            rw [← hPC]
      _ = (∏ p ∈ T, F p) * U N := by
            rw [hD, mul_assoc, div_mul_cancel₀ _ hKne]
  have hstep : (2 * exp (-eulerMascheroniConstant) * twinC / d * (1 - 200 / L)) * (U N)
      ≤ (∏ p ∈ S, F p) * ((∏ p ∈ P.filter (fun p => Z ≤ p), Hh p)
        * (2 * exp (-eulerMascheroniConstant) * twinC)) := by
    have hv : (∏ p ∈ S, F p) * ((∏ p ∈ P.filter (fun p => Z ≤ p), Hh p)
        * (2 * exp (-eulerMascheroniConstant) * twinC)) = (∏ p ∈ T, F p) * U N := by
      rw [← mul_assoc]
      exact hVeq
    rw [hv]
    exact mul_le_mul_of_nonneg_right hA (le_trans (by norm_num) (U_ge N))
  have hVge : (2 * exp (-eulerMascheroniConstant) * twinC / d * (1 - 200 / L)) * (U N)
      / ((∏ p ∈ P.filter (fun p => Z ≤ p), Hh p) * (2 * exp (-eulerMascheroniConstant) * twinC))
      ≤ ∏ p ∈ S, F p := by
    have hBpos : (0:ℝ) < (∏ p ∈ P.filter (fun p => Z ≤ p), Hh p)
        * (2 * exp (-eulerMascheroniConstant) * twinC) := by
      have h1 := hCpos
      have h2 : (0:ℝ) < 2 * exp (-eulerMascheroniConstant) * twinC := by
        have ha := exp_pos (-eulerMascheroniConstant)
        have hb := twinC_pos
        positivity
      exact mul_pos h1 h2
    exact (div_le_iff₀ hBpos).mpr hstep
  have hU0 : (0:ℝ) ≤ U N := le_trans (by norm_num) (U_ge N)
  have h1m : (0:ℝ) < 1 - 1000 / L := by
    rw [sub_pos, div_lt_one hLpos]; linarith
  have h1m2 : (0:ℝ) < 1 - 200 / L := by
    rw [sub_pos, div_lt_one hLpos]; linarith
  set C : ℝ := ∏ p ∈ P.filter (fun p => Z ≤ p), Hh p with hCdef
  have hCposC : (0:ℝ) < C := hCpos
  have hfinal : (8:ℝ) / L * (1 - 1000 / L) ≤ (1 - 200 / L) / (d * C) := by
    have hxC : (1 + 13122 / zN N) * (1 - 1000 / L) ≤ 1 - 200 / L := by
      have ha0 : (0:ℝ) ≤ 13122 / zN N := by positivity
      have hb1 : (1:ℝ) / L ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
      have h400 : (400:ℝ) / L ≤ 800 / L := by
        rw [div_le_div_iff₀ hLpos hLpos]; linarith
      have h800 : (13122:ℝ) / zN N ≤ 800 / L := le_trans hEps h400
      have hpos : (0:ℝ) ≤ 1 - 1000 / L := by
        have h : (0:ℝ) ≤ 1000 / L := by positivity
        linarith
      have hle1 : 1 - 1000 / L ≤ 1 := by
        have h : (0:ℝ) ≤ 1000 / L := by positivity
        linarith
      have h800' : (0:ℝ) ≤ 800 / L := by positivity
      have hkey : (13122 / zN N) * (1 - 1000 / L) ≤ 800 / L := by
        calc (13122 / zN N) * (1 - 1000 / L) ≤ (800 / L) * 1 :=
              mul_le_mul h800 hle1 hpos h800'
          _ = 800 / L := by ring
      have hexp : (1 + 13122 / zN N) * (1 - 1000 / L)
          = (1 - 1000 / L) + (13122 / zN N) * (1 - 1000 / L) := by ring
      rw [hexp]
      have hid : (1 - 1000 / L) + 800 / L = 1 - 200 / L := by ring
      linarith [hkey, hid]
    have hC := hHhbound
    have hd : d ≤ L / 8 := le_of_lt hdlt
    have h8 : (0:ℝ) ≤ 1 - 1000 / L := le_of_lt h1m
    have hdC : (0:ℝ) < d * C := mul_pos hdpos hCposC
    rw [le_div_iff₀ hdC]
    have hA1 : 8 * d * C ≤ L * C := by nlinarith [hd, hCposC.le, hLpos]
    have step1 : (8 / L) * (d * C) ≤ C := by
      have hid : (8 / L) * (d * C) = (8 * d * C) / L := by field_simp
      rw [hid, div_le_iff₀ hLpos]
      nlinarith [hA1]
    have step2 : (8 / L * (1 - 1000 / L)) * (d * C) ≤ C * (1 - 1000 / L) := by
      have h := mul_le_mul_of_nonneg_right step1 h8
      calc (8 / L * (1 - 1000 / L)) * (d * C) = ((8 / L) * (d * C)) * (1 - 1000 / L) := by ring
        _ ≤ C * (1 - 1000 / L) := h
    have step3 : C * (1 - 1000 / L) ≤ 1 - 200 / L := by
      have h := mul_le_mul_of_nonneg_right hC h8
      linarith [h, hxC]
    linarith [step2, step3]
  have hVfin : (8:ℝ) * U N / L * (1 - 1000 / L) ≤ ∏ p ∈ S, F p := by
    have heq : (2 * exp (-eulerMascheroniConstant) * twinC / d * (1 - 200 / L)) * (U N)
        / (C * (2 * exp (-eulerMascheroniConstant) * twinC))
        = U N * ((1 - 200 / L) / (d * C)) := by
      have htw : twinC ≠ 0 := twinC_pos.ne'
      have h2et : (2 * exp (-eulerMascheroniConstant) * twinC) ≠ 0 := hKne
      field_simp
    rw [heq] at hVge
    have hU0' : (0:ℝ) ≤ U N := le_trans (by norm_num) (U_ge N)
    have h1 : (8:ℝ) * U N / L * (1 - 1000 / L) = U N * (8 / L * (1 - 1000 / L)) := by ring
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left hfinal hU0') hVge
  simpa only [hS, hFdef, hL] using hVfin
/-! ### Numerical constants for the final step -/

private lemma exp_gamma_lt : Real.exp eulerMascheroniConstant < (1.81 : ℝ) := by
  have hγ : eulerMascheroniConstant < (0.58112 : ℝ) := by
    have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
    have hH : ((harmonic 128 : ℚ) : ℝ) < ((5433148 / 1000000 : ℚ) : ℝ) := by
      apply Rat.cast_lt.mpr
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have he : eulerMascheroniSeq' 128 = (harmonic 128 : ℝ) - Real.log 128 := by
      simp [eulerMascheroniSeq']
    rw [he, log128_em] at h
    push_cast at hH
    nlinarith
  have hmono : Real.exp eulerMascheroniConstant < Real.exp (0.58112 : ℝ) :=
    Real.exp_lt_exp.mpr hγ
  have h2 : Real.exp (0.58112 : ℝ) ≤ 1.81 := by
    have ht : (0.58112 : ℝ) ≤ (20 : ℕ) := by push_cast; norm_num
    have h := one_sub_div_pow_le_exp_neg (n := 20) (t := 0.58112) ht
    have hpos : (0:ℝ) < 1 - 0.58112 / 20 := by norm_num
    have h1 : Real.exp (0.58112 : ℝ) = (Real.exp (-(0.58112)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [h1, inv_eq_one_div]
    have hstep : (1:ℝ) / Real.exp (-(0.58112)) ≤ 1 / ((1 - 0.58112 / 20) ^ 20) := by
      apply one_div_le_one_div_of_le (by positivity) h
    have h3 : (1:ℝ) / ((1 - 0.58112 / 20) ^ 20) = ((1 - 0.58112 / 20)⁻¹) ^ 20 := by
      rw [one_div, inv_pow]
    have h4 : ((1 - (0.58112 : ℝ) / 20)⁻¹) ^ 20 ≤ 1.81 := by norm_num
    linarith [hstep, h3, h4]
  linarith [hmono, h2]

private lemma sqrt_two_le : Real.sqrt 2 ≤ (1.4142136 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

private lemma log_le_eighth (L : ℝ) (hL : 0 < L) (h300 : (300 : ℝ) ≤ L) :
    Real.log L ≤ 8 * L ^ (1 / 8 : ℝ) := by
  have h := Real.log_le_rpow_div hL.le (show (0 : ℝ) < 1 / 8 by norm_num)
  calc Real.log L ≤ L ^ (1 / 8 : ℝ) / (1 / 8) := h
    _ = 8 * L ^ (1 / 8 : ℝ) := by ring

private lemma exp_ge_sq (M : ℝ) (hM : 36 ≤ M) : (10 ^ 9 : ℝ) * M ^ 2 ≤ Real.exp M := by
  by_cases h : M ≤ 231
  · have h1 : (10 ^ 9 : ℝ) * M ^ 2 ≤ 10 ^ 9 * 231 ^ 2 := by
      have : M ^ 2 ≤ 231 ^ 2 := by nlinarith
      nlinarith
    have h2 : (10 ^ 9 : ℝ) * 231 ^ 2 ≤ Real.exp 36 := by
      have he : (5 * 10 ^ 7 : ℝ) < Real.exp 18 := exp_18_gt
      have h3 : Real.exp 36 = Real.exp 18 * Real.exp 18 := by
        rw [show (36:ℝ) = 18 + 18 by norm_num, Real.exp_add]
      rw [h3]; nlinarith
    have h4 : Real.exp 36 ≤ Real.exp M := Real.exp_le_exp.mpr hM
    linarith
  · push_neg at h
    have h1 : Real.exp (M / 2) ≥ (M / 2) ^ 4 / 24 := by
      have hs := Real.sum_le_exp_of_nonneg (x := M / 2) (by linarith) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      nlinarith [hs, sq_nonneg (M/2), pow_pos (by linarith : (0:ℝ) < M/2) 3,
        pow_pos (by linarith : (0:ℝ) < M/2) 4]
    have h2 : Real.exp M = Real.exp (M / 2) * Real.exp (M / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : ((M / 2) ^ 4 / 24) * ((M / 2) ^ 4 / 24) ≤
        Real.exp (M / 2) * Real.exp (M / 2) :=
      mul_le_mul h1 h1 (by positivity) (le_trans (by positivity) h1)
    have h5 : (10 ^ 9 : ℝ) * M ^ 2 ≤ ((M / 2) ^ 4 / 24) * ((M / 2) ^ 4 / 24) := by
      have hM231 : (231:ℝ) ≤ M := le_of_lt h
      have hpow : (231:ℝ) ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ (by norm_num) hM231 6
      have hnum : (147456 * 10 ^ 9 : ℝ) ≤ (231:ℝ) ^ 6 := by norm_num
      have e : ((M / 2) ^ 4 / 24) * ((M / 2) ^ 4 / 24) = M ^ 8 / 147456 := by ring
      rw [e, le_div_iff₀ (by norm_num : (0:ℝ) < 147456)]
      nlinarith [hpow, hnum, pow_pos (by linarith : (0:ℝ) < M) 2]
    calc (10 ^ 9 : ℝ) * M ^ 2 ≤ ((M / 2) ^ 4 / 24) * ((M / 2) ^ 4 / 24) := h5
      _ ≤ Real.exp (M / 2) * Real.exp (M / 2) := h3
      _ = Real.exp M := h2.symm

/-! ### `eq79_bound`: a sharp Mertens product and the eq 79 comparison -/

private lemma logL_le_twelfth (L : ℝ) (hL : exp 36 < L) : Real.log L ≤ L / 10 ^ 12 := by
  have hLpos : 0 < L := lt_trans (exp_pos 36) hL
  set w : ℝ := L ^ ((1 : ℝ) / 8) with hw
  have hwpos : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos hLpos _
  have hw8 : w ^ 8 = L := by
    rw [hw, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul hLpos.le]
    norm_num
  have hw80 : (80 : ℝ) ≤ w := by
    have h1 : Real.exp (36 / 8) ≤ L ^ ((1 : ℝ) / 8) := by
      have h := Real.rpow_le_rpow (le_of_lt (exp_pos 36)) (le_of_lt hL) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have h2 : (exp 36) ^ ((1 : ℝ) / 8) = Real.exp (36 / 8) := by
        rw [Real.rpow_def_of_pos (exp_pos 36), Real.log_exp]; ring_nf
      linarith [h, h2]
    have h2 : (80 : ℝ) ≤ Real.exp (36 / 8) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (36 / 8 : ℝ)) (by norm_num) 8
      norm_num at hs ⊢
      linarith
    rw [hw]; linarith
  have hw7 : (10 : ℝ) ^ 13 ≤ w ^ 7 := by
    have h : (80 : ℝ) ^ 7 ≤ w ^ 7 := pow_le_pow_left₀ (by norm_num) hw80 7
    have h2 : (10 : ℝ) ^ 13 ≤ (80 : ℝ) ^ 7 := by norm_num
    linarith
  have hLw : w * 10 ^ 13 ≤ L := by
    have hmul : w * w ^ 7 = L := by rw [← pow_succ', hw8]
    nlinarith [hwpos, hw7, hmul]
  have hlog : Real.log L ≤ 8 * w := by
    have h := Real.log_le_rpow_div (le_of_lt hLpos) (show (0 : ℝ) < 1 / 8 by norm_num)
    rw [hw]
    calc Real.log L ≤ L ^ ((1 : ℝ) / 8) / (1 / 8) := h
      _ = 8 * L ^ ((1 : ℝ) / 8) := by ring
  nlinarith [hlog, hLw, hwpos]

/-- Fourth-root bound for `log`. -/
private lemma logL_le_quarter (L : ℝ) (hL : 0 < L) : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
  have h := Real.log_le_rpow_div (le_of_lt hL) (show (0 : ℝ) < 1 / 4 by norm_num)
  calc Real.log L ≤ L ^ ((1 : ℝ) / 4) / (1 / 4) := h
    _ = 4 * L ^ ((1 : ℝ) / 4) := by ring

/-- `f₁(s)/s` at `s = 4 - ε`: the excess over `f₁(4)/4` is at most `0.46 ε`. -/
private lemma f1_excess (s : ℝ) (hs39 : (3.99 : ℝ) ≤ s) (hs4 : s ≤ 4) (hε : (4 : ℝ) - s ≤ 1 / 10 ^ 5) :
    8 * (s - 2 * exp eulerMascheroniConstant * Real.log (s - 1)) / s ≤
      2 * (4 - 2 * exp eulerMascheroniConstant * Real.log 3) + 46 / 100 * (4 - s) := by
  set e := 4 - s with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 / 10 ^ 5 := hε
  have hspos : (0 : ℝ) < s := by linarith
  have hs1 : s - 1 = 3 - e := by rw [he]; ring
  have hlogsplit : Real.log (3 - e) = Real.log 3 + Real.log (1 - e / 3) := by
    have h1 : (3 : ℝ) - e = 3 * (1 - e / 3) := by ring
    rw [h1, Real.log_mul (by norm_num) (by linarith : (1 : ℝ) - e / 3 ≠ 0)]
  have hlog3 := Real.log_three_gt_d9
  have hγ0 : 0 < Real.exp eulerMascheroniConstant := exp_pos _
  have hγ1 : Real.exp eulerMascheroniConstant ≤ 1.81 := le_of_lt exp_gamma_lt
  have ht0 : (0 : ℝ) < 1 - e / 3 := by linarith
  have hupper : (-Real.log (1 - e / 3)) * (1 - e / 3) ≤ e / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 - e / 3)⁻¹ by positivity)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_right h ht0.le
    have e1 : (1 - e / 3) * ((1 - e / 3)⁻¹ - 1) = e / 3 := by
      have h0 : (1 - e / 3) ≠ 0 := ne_of_gt ht0
      rw [mul_sub, mul_one, mul_inv_cancel₀ h0]
      ring
    linarith [hm, e1]
  have hlower : e / 3 ≤ -Real.log (1 - e / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (1 - e / 3)⁻¹ by positivity)
    rw [Real.log_inv] at h
    have e1 : 1 - ((1 - e / 3)⁻¹)⁻¹ = e / 3 := by
      rw [inv_inv]
      ring
    linarith [h, e1]
  have hmain : s * Real.log 3 - 4 * Real.log (s - 1) ≤ e * (1 / 4 : ℝ) := by
    rw [hs1, hlogsplit]
    have hid : s * Real.log 3 - 4 * (Real.log 3 + Real.log (1 - e / 3))
        = -e * Real.log 3 - 4 * Real.log (1 - e / 3) := by rw [he]; ring
    rw [hid]
    nlinarith [hupper, hlog3, he0, he1, ht0]
  have hkey : 8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / s
      - 2 * (4 - 2 * Real.exp eulerMascheroniConstant * Real.log 3)
      = (4 * Real.exp eulerMascheroniConstant / s) * (s * Real.log 3 - 4 * Real.log (s - 1)) := by
    field_simp
    ring
  have hcoef : 4 * Real.exp eulerMascheroniConstant / s ≤ 4 * 1.81 / 3.99 := by
    rw [div_le_div_iff₀ hspos (by norm_num)]
    nlinarith [hγ1, hγ0, hs39]
  have hpos2 : 0 ≤ s * Real.log 3 - 4 * Real.log (s - 1) := by
    rw [hs1, hlogsplit]
    have hid : s * Real.log 3 - 4 * (Real.log 3 + Real.log (1 - e / 3))
        = -e * Real.log 3 - 4 * Real.log (1 - e / 3) := by rw [he]; ring
    rw [hid]
    have hlog3u : Real.log 3 < 4 / 3 := by
      have := Real.log_three_lt_d9
      linarith
    nlinarith [hlower, hlog3u, he0]
  have hstep : (4 * Real.exp eulerMascheroniConstant / s) * (s * Real.log 3 - 4 * Real.log (s - 1))
      ≤ (4 * 1.81 / 3.99) * (e * (1 / 4 : ℝ)) := by
    apply mul_le_mul hcoef hmain hpos2 (by norm_num)
  have hfin : (4 * 1.81 / 3.99) * (e * (1 / 4 : ℝ)) ≤ 46 / 100 * e := by nlinarith [he0]
  linarith [hkey, hstep, hfin]

/-- The eq 79 comparison, reduced to the strict payment for `ζ` and to the bound
`Y = 8 - 4e^γlog3 + ζ + 731/√log N ≤ 0.1733` on the leading coefficient. -/
private lemma eq79_final (L sqL e0 zeta : ℝ) (hsq : sqL * sqL = L)
    (hsq1 : (10 : ℝ) ^ 7 ≤ sqL) (he0 : 0 ≤ e0)
    (hpay : zeta + 8000 / L < 533192 / 100000 / sqL)
    (hY : 8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta + 731 / sqL ≤ 1733 / 10000) :
    (1 + e0) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) + 731 / sqL) <
      8 - 8000 / L - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + 1733 / 10000 * e0
        + 73633192 / 100000 / sqL := by
  have hsqpos : (0 : ℝ) < sqL := by linarith
  have hsq0 : sqL ≠ 0 := ne_of_gt hsqpos
  have hLpos : (0 : ℝ) < L := by rw [← hsq]; positivity
  have hL0 : L ≠ 0 := ne_of_gt hLpos
  have key : (1 + e0) * (8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta + 731 / sqL)
      - (8 - 8000 / L - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
        + 1733 / 10000 * e0 + 73633192 / 100000 / sqL)
      = -((e0 * (1733 / 10000 - (8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
            + zeta + 731 / sqL)))
          + (533192 / 100000 / sqL - zeta - 8000 / L)) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < (e0 * (1733 / 10000 - (8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
          + zeta + 731 / sqL)))
        + (533192 / 100000 / sqL - zeta - 8000 / L) := by
    have h2 : (0 : ℝ) ≤ 1733 / 10000 - (8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
        + zeta + 731 / sqL) := by linarith [hY]
    have h3 : (0 : ℝ) < 533192 / 100000 / sqL - zeta - 8000 / L := by linarith [hpay]
    nlinarith [mul_nonneg he0 h2, h3]
  linarith [key, hpos]

set_option maxHeartbeats 4000000 in
/-- LEAF: Yamada 2015, eq 79 on pages 17 and 18, from Lemma 2.2 in the form eq 78 and the ranges
eqs 63 and 64: for every `D, s` with `log D = s log z` and `s` in the range of eq 64, and every
`u` between `U_N` and `U_N (1 + ε₀(N))`, `u (f₁(s)/log D + 255.84406/log^{3/2} D) < V(z) +
U_N (-(4e^γ log 3 - 0.1733 ε₀(N))/log N + 736.33192/log^{3/2} N)`. The main terms cancel since
`2 f₁(4) = 8 - 4e^γ log 3`; the bound holds by the margin `736.33192 - 255.84406 · 2^{3/2} (1 + 1/57)`,
about `0.0009`, against second order terms of size `log^{-2} N`. Class HARD. -/
theorem eq79_bound (N : ℕ) (hEven : Even N) (hN : exp (exp 36) < (N : ℝ)) (D s u : ℝ)
    (hs : 4 - 8 * (32 * log (log (N : ℝ)) + 50) / log (N : ℝ) < s) (hs4 : s ≤ 4)
    (hD : log D = s * log (zN N)) (hu : U N ≤ u) (hu1 : u ≤ U N * (1 + eps0 N)) :
    u * ((s - 2 * exp eulerMascheroniConstant * log (s - 1)) / log D +
        25584406 / 100000 / (log D * √(log D))) <
      (∏ p ∈ (range ⌈zN N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1))) +
        U N * (-(4 * exp eulerMascheroniConstant * log 3 - 1733 / 10000 * eps0 N) /
          log (N : ℝ) + 73633192 / 100000 / (log (N : ℝ) * √(log (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (exp_pos _) hN
  set L : ℝ := log (N : ℝ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact log_pos (by
      have h1 : (1 : ℝ) < exp (exp 36) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith)
  have hL36 : exp 36 < L := by
    rw [hL]
    have h := log_lt_log (exp_pos (exp 36)) hN
    rwa [Real.log_exp] at h
  have hL14 : (10 : ℝ) ^ 14 ≤ L := by
    have h18 : (5 * 10 ^ 7 : ℝ) < exp 18 := exp_18_gt
    have hsq : exp 36 = exp 18 * exp 18 := by
      rw [show (36 : ℝ) = 18 + 18 by norm_num, Real.exp_add]
    have hpos : (0 : ℝ) < exp 18 := exp_pos _
    have h3 : (2.5e15 : ℝ) ≤ exp 36 := by rw [hsq]; nlinarith
    linarith
  have hlogz : log (zN N) = L / 8 := by
    simp only [zN]
    rw [Real.log_rpow hNpos, hL]; ring
  set sqL : ℝ := Real.sqrt L with hsqL
  have hsqLpos : 0 < sqL := by rw [hsqL]; exact Real.sqrt_pos.mpr hLpos
  have hsqLsq : sqL * sqL = L := by rw [hsqL]; exact Real.mul_self_sqrt hLpos.le
  have hsqL1 : (10 : ℝ) ^ 7 ≤ sqL := by
    rw [hsqL]
    have h1 : Real.sqrt ((10 : ℝ) ^ 14) ≤ Real.sqrt L := Real.sqrt_le_sqrt hL14
    have h2 : Real.sqrt ((10 : ℝ) ^ 14) = (10 : ℝ) ^ 7 := by
      rw [show ((10 : ℝ) ^ 14) = ((10 : ℝ) ^ 7) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    linarith
  have hsδ : 4 - s ≤ 8 * (32 * Real.log L + 50) / L := by linarith [hs]
  have hδ8 : 8 * (32 * Real.log L + 50) / L ≤ 1 / 10 ^ 9 := by
    have hlogL : Real.log L ≤ L / 10 ^ 12 := logL_le_twelfth L hL36
    rw [div_le_iff₀ hLpos]
    nlinarith [hlogL, hL14, hLpos]
  have hs39 : (3.99 : ℝ) ≤ s := by linarith [hsδ, hδ8]
  have hlogD : log D = s * L / 8 := by rw [hD, hlogz, hL]; ring
  have hlogDpos : 0 < log D := by rw [hlogD]; positivity
  have hlogDge : L / 2.01 ≤ log D := by
    rw [hlogD]
    have hs398 : (8 / 2.01 : ℝ) ≤ s := by nlinarith [hs39]
    have hL8 : (0 : ℝ) < L / 8 := by positivity
    calc L / 2.01 = (8 / 2.01) * (L / 8) := by ring
      _ ≤ s * (L / 8) := mul_le_mul_of_nonneg_right hs398 hL8.le
      _ = s * L / 8 := by ring
  have hU0 : (0 : ℝ) ≤ U N := le_trans (by norm_num) (U_ge N)
  have he00 : (0 : ℝ) ≤ eps0 N := by simp only [eps0]; positivity
  have he01 : eps0 N ≤ 1 / 57 := by
    simp only [eps0]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_max_left _ _)
  set zeta : ℝ := 46 / 100 * (4 - s) with hzeta
  have hz0 : 0 ≤ zeta := by rw [hzeta]; nlinarith [hsδ, hδ8]
  -- (a) the `f₁` term
  have hex := f1_excess s hs39 hs4 (by linarith [hsδ, hδ8])
  have hf1pos : 0 ≤ s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1) := by
    have hl3 : Real.log (s - 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
    have hl3u := Real.log_three_lt_d9
    have hγ := le_of_lt exp_gamma_lt
    have hγ0 : (0 : ℝ) < Real.exp eulerMascheroniConstant := exp_pos _
    nlinarith [hl3, hl3u, hγ, hγ0]
  have hfa : u * ((s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / log D)
      ≤ U N * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
          + zeta) / L) := by
    have hX : (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / log D
        = 8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / (s * L) := by
      rw [hlogD]; field_simp; try ring
    have hXn : 0 ≤ 8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / (s * L) := by
      have h2 : (0 : ℝ) < s * L := by positivity
      exact div_nonneg (by nlinarith [hf1pos]) h2.le
    have hstep : 8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / (s * L)
        ≤ (8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L := by
      have e1 : 8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / (s * L)
          = (8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / s) / L := by
        field_simp
      rw [e1]
      have e2 : (8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L
          = (2 * (4 - 2 * Real.exp eulerMascheroniConstant * Real.log 3) + 46 / 100 * (4 - s)) / L := by
        rw [hzeta]; ring
      rw [e2]
      exact div_le_div_of_nonneg_right hex hLpos.le
    calc u * ((s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / log D)
        = u * (8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / (s * L)) := by
          rw [hX]
      _ ≤ U N * (1 + eps0 N) * (8 * (s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / (s * L)) :=
          mul_le_mul_of_nonneg_right hu1 hXn
      _ ≤ U N * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
  -- (b) the `1/log^{3/2}` term
  have hfb : u * (25584406 / 100000 / (log D * Real.sqrt (log D)))
      ≤ U N * (1 + eps0 N) * (731 / (L * sqL)) := by
    have h2sq : Real.sqrt 2.01 ≤ 1.42 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2pos : (0 : ℝ) < Real.sqrt 2.01 := Real.sqrt_pos.mpr (by norm_num)
    have hsqt : sqL / 1.42 ≤ Real.sqrt (log D) := by
      have h1 : L / 2.0164 ≤ log D := by
        have h2 : (2.01 : ℝ) ≤ 2.0164 := by norm_num
        calc L / 2.0164 ≤ L / 2.01 :=
              div_le_div_of_nonneg_left hLpos.le (by norm_num) h2
          _ ≤ log D := hlogDge
      have hsq : (sqL / 1.42) ^ 2 = L / 2.0164 := by
        rw [div_pow, pow_two sqL, hsqLsq]
        norm_num
      calc sqL / 1.42 = Real.sqrt ((sqL / 1.42) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (log D) := Real.sqrt_le_sqrt (by rw [hsq]; exact h1)
    have hprod : L * sqL / 2.856 ≤ log D * Real.sqrt (log D) := by
      have hb1 : (0 : ℝ) < L / 2.01 := by positivity
      have hb2 : (0 : ℝ) ≤ sqL / 1.42 := by positivity
      have hb3 : (0 : ℝ) ≤ log D := le_of_lt hlogDpos
      have hm := mul_le_mul hlogDge hsqt hb2 hb3
      have he : (L / 2.01) * (sqL / 1.42) = L * sqL / 2.8542 := by ring
      rw [he] at hm
      have hmono : L * sqL / 2.856 ≤ L * sqL / 2.8542 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 2.8542)
          (by norm_num : (2.8542 : ℝ) ≤ 2.856)
      linarith [hm, hmono]
    have hxpos : (0 : ℝ) < log D * Real.sqrt (log D) := by positivity
    have hLspos : (0 : ℝ) < L * sqL := by positivity
    have hnum : (25584406 / 100000 : ℝ) * (L * sqL) ≤ 731 * (log D * Real.sqrt (log D)) := by
      have h1 : 731 * (L * sqL / 2.856) ≤ 731 * (log D * Real.sqrt (log D)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      have hc : (2.856 : ℝ) * (25584406 / 100000) ≤ 731 := by norm_num
      have h2 : (25584406 / 100000 : ℝ) * (L * sqL) ≤ 731 * (L * sqL / 2.856) := by
        rw [mul_div_assoc' ]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2.856)]
        nlinarith [hc, hLspos.le]
      linarith [h1, h2]
    have hcore : 25584406 / 100000 / (log D * Real.sqrt (log D)) ≤ 731 / (L * sqL) := by
      rw [div_le_div_iff₀ hxpos hLspos]
      nlinarith [hnum]
    calc u * (25584406 / 100000 / (log D * Real.sqrt (log D)))
        ≤ U N * (1 + eps0 N) * (25584406 / 100000 / (log D * Real.sqrt (log D))) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ ≤ U N * (1 + eps0 N) * (731 / (L * sqL)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
  -- the payment for the `f₁` excess
  have hw1000 : (1000 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    have hL12 : (10 : ℝ) ^ 12 ≤ L := by
      have h1 : (10 : ℝ) ^ 12 ≤ 10 ^ 14 := by norm_num
      linarith
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 12) hL12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((10 : ℝ) ^ 12) ^ ((1 : ℝ) / 4) = 1000 := by
      rw [← Real.rpow_natCast (10 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num [Real.rpow_natCast]
    linarith [h, h2]
  have hw4 : L ^ ((1 : ℝ) / 4) ≤ sqL / 1000 := by
    have hsq : (L ^ ((1 : ℝ) / 4)) * (L ^ ((1 : ℝ) / 4)) = sqL := by
      rw [← Real.rpow_add hLpos]
      have h1 : ((1 : ℝ) / 4 + 1 / 4) = 1 / 2 := by norm_num
      rw [h1, hsqL, Real.sqrt_eq_rpow]
    have hpos : (0 : ℝ) < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
    nlinarith [hw1000, hsq, hpos]
  have hlt : (zeta + 8000 / L) * sqL < 533192 / 100000 := by
    have he : (zeta + 8000 / L) * sqL = zeta * sqL + 8000 / sqL := by
      rw [← hsqLsq]; field_simp
    rw [he]
    have h1 : zeta ≤ 46 / 100 * (8 * (32 * Real.log L + 50) / L) := by
      rw [hzeta]; nlinarith [hsδ]
    have h2 : zeta * sqL ≤ 46 / 100 * (8 * (32 * Real.log L + 50) / L) * sqL :=
      mul_le_mul_of_nonneg_right h1 hsqLpos.le
    have hlog : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := logL_le_quarter L hLpos
    have hle : 32 * Real.log L + 50 ≤ (129 : ℝ) / 1000 * sqL := by nlinarith [hlog, hw4, hsqL1]
    have h3 : 46 / 100 * (8 * (32 * Real.log L + 50) / L) * sqL ≤ 1 := by
      have hx : 46 / 100 * (8 * (32 * Real.log L + 50) / L) * sqL
          = 368 / 100 * (32 * Real.log L + 50) / sqL := by
        rw [← hsqLsq]; field_simp; ring
      rw [hx, div_le_one hsqLpos]
      nlinarith [hle]
    have h8000 : (8000 : ℝ) / sqL ≤ 1 := by
      rw [div_le_one hsqLpos]; linarith [hsqL1]
    linarith [h2, h3, h8000]
  have hpay : zeta + 8000 / L < 533192 / 100000 / sqL := by
    rw [lt_div_iff₀ hsqLpos]
    linarith [hlt]
  -- the leading coefficient is at most `0.1732`, comfortably below `0.1733`
  have hA : 8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) ≤ 1732 / 10000 := by
    have hX1 := exp_gamma_gt
    have hX2 := Real.log_three_gt_d9
    have hX0 : (0 : ℝ) < Real.exp eulerMascheroniConstant := exp_pos _
    have hX3 : (0 : ℝ) < Real.log 3 := by linarith
    have hX : (19567 / 10000 : ℝ) ≤ Real.exp eulerMascheroniConstant * Real.log 3 := by
      have h1 : (1.7810698 : ℝ) * 1.0986122885 ≤
          Real.exp eulerMascheroniConstant * Real.log 3 :=
        mul_le_mul hX1.le hX2.le (by norm_num) hX0.le
      have h2 : (19567 / 10000 : ℝ) ≤ (1.7810698 : ℝ) * 1.0986122885 := by norm_num
      linarith [h1, h2]
    nlinarith [hX]
  have hY : 8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta + 731 / sqL ≤ 1733 / 10000 := by
    have hb1 : 731 / sqL ≤ 731 / 10 ^ 7 :=
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 731)
        (by norm_num : (0 : ℝ) < 10 ^ 7) hsqL1
    have hzup : zeta ≤ 533192 / 100000 / 10 ^ 7 := by
      have h2 : 533192 / 100000 / sqL ≤ 533192 / 100000 / 10 ^ 7 :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 533192 / 100000)
          (by norm_num : (0 : ℝ) < 10 ^ 7) hsqL1
      have h3 : (0 : ℝ) < 8000 / L := by positivity
      linarith [hpay, h2]
    linarith [hA, hb1, hzup]
  have hcore := eq79_final L sqL (eps0 N) zeta hsqLsq hsqL1 he00 hpay hY
  have hV := V_lower N hEven hN
  have hAB : u * ((s - 2 * Real.exp eulerMascheroniConstant * Real.log (s - 1)) / log D +
      25584406 / 100000 / (log D * Real.sqrt (log D)))
      ≤ U N * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L
        + 731 / (L * sqL)) := by
    have h1 := hfa
    have h2 := hfb
    have h3 : U N * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L)
        + U N * (1 + eps0 N) * (731 / (L * sqL))
        = U N * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L
          + 731 / (L * sqL)) := by ring
    linarith [h1, h2, h3]
  have hUU : U N * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta) / L
        + 731 / (L * sqL))
      = (U N / L) * (1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta)
        + 731 / sqL) := by
    field_simp
    try ring
  have hUpos : (0 : ℝ) < U N / L := by
    have h := U_ge N
    positivity
  have hstep2 : (U N / L) * ((1 + eps0 N) * ((8 - 4 * (Real.exp eulerMascheroniConstant * Real.log 3) + zeta)
        + 731 / sqL))
      < (U N / L) * (8 - 8000 / L - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
        + 1733 / 10000 * eps0 N + 73633192 / 100000 / sqL) :=
    mul_lt_mul_of_pos_left hcore hUpos
  have hVR : (U N / L) * (8 - 8000 / L - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
        + 1733 / 10000 * eps0 N + 73633192 / 100000 / sqL)
      ≤ (∏ p ∈ (range ⌈zN N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)))
        + U N * (-(4 * Real.exp eulerMascheroniConstant * log 3 - 1733 / 10000 * eps0 N) / L
          + 73633192 / 100000 / (L * sqL)) := by
    have e1 : (U N / L) * (8 - 8000 / L - 4 * (Real.exp eulerMascheroniConstant * Real.log 3)
        + 1733 / 10000 * eps0 N + 73633192 / 100000 / sqL)
        = 8 * U N / L - 8000 * U N / L ^ 2
          + U N * (-(4 * Real.exp eulerMascheroniConstant * log 3 - 1733 / 10000 * eps0 N) / L
            + 73633192 / 100000 / (L * sqL)) := by
      field_simp
      ring
    rw [e1]
    have hV' : 8 * U N / L * (1 - 1000 / L) = 8 * U N / L - 8000 * U N / L ^ 2 := by
      field_simp
      ring
    have hV'' : 8 * U N / L - 8000 * U N / L ^ 2 ≤
        ∏ p ∈ (range ⌈zN N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) := by
      rw [← hV']
      exact hV
    linarith [hV'']
  rw [← hL, ← hsqL] at *
  linarith [hAB, hUU, hstep2, hVR]

/-- The error mass in eq 80 implies eq 83, with room in both printed constants. -/
theorem eq83_error_bound (L d a u e B : ℝ) (hL : 0 < L)
    (hd : L / 2.0001 ≤ d) (ha : 0 ≤ a) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hsmall : 1 / L ≤ e / 10000)
    (hB : B ≤ u * a * (2 * e + exp (-9) / L)) :
    B * (866 / 10000 / d + 29887013 / 100000 / (d * √d)) ≤
      u * a * e * (3465 / 10000 / L + 17906648 / 10000 / (L * √L)) := by
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hsL : 0 < √L := sqrt_pos.mpr hL
  have hsd : 0 < √d := sqrt_pos.mpr hdpos
  have hcoef0 : 0 ≤ 866 / 10000 / d + 29887013 / 100000 / (d * √d) := by
    positivity
  have hexp : exp (-9 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hmass : B ≤ (20001 / 10000) * (u * a * e) := by
    have hrem : exp (-9 : ℝ) / L ≤ e / 10000 :=
      (div_le_div_of_nonneg_right hexp hL.le).trans hsmall
    calc
      B ≤ u * a * (2 * e + exp (-9) / L) := hB
      _ ≤ u * a * (2 * e + e / 10000) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hu ha)
      _ = (20001 / 10000) * (u * a * e) := by ring
  have hfirst : 866 / 10000 / d ≤ 17321 / 100000 / L := by
    rw [div_le_div_iff₀ hdpos hL]
    have hLd : L ≤ 2.0001 * d := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2.0001)).mp hd
      linarith
    nlinarith
  have hsqrt : √L / 1.42 ≤ √d := by
    have h1 : L / 2.0164 ≤ d :=
      (div_le_div_of_nonneg_left hL.le (by norm_num)
        (by norm_num : (2.0001 : ℝ) ≤ 2.0164)).trans hd
    have heq : (√L / 1.42) ^ 2 = L / 2.0164 := by
      rw [div_pow, sq_sqrt hL.le]
      norm_num
    calc
      √L / 1.42 = √((√L / 1.42) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ √d := sqrt_le_sqrt (by rwa [heq])
  have hprod : L * √L / 2.85 ≤ d * √d := by
    have hm := mul_le_mul hd hsqrt (by positivity : 0 ≤ √L / 1.42) hdpos.le
    have heq : (L / 2.0001) * (√L / 1.42) = L * √L / 2.840142 := by ring
    rw [heq] at hm
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by norm_num : (2.840142 : ℝ) ≤ 2.85)).trans hm
  have hsecond : 29887013 / 100000 / (d * √d) ≤ 852 / (L * √L) := by
    rw [div_le_div_iff₀ (mul_pos hdpos hsd) (mul_pos hL hsL)]
    have hnum : (29887013 / 100000 : ℝ) * (L * √L) ≤
        852 * (L * √L / 2.85) := by
      calc
        _ ≤ (852 / 2.85 : ℝ) * (L * √L) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    exact hnum.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))
  have hcoef := add_le_add hfirst hsecond
  have hscaled :
      (20001 / 10000 : ℝ) * (17321 / 100000 / L + 852 / (L * √L)) ≤
        3465 / 10000 / L + 17906648 / 10000 / (L * √L) := by
    calc
      _ = ((20001 / 10000) * (17321 / 100000)) / L +
          ((20001 / 10000) * 852) / (L * √L) := by ring
      _ ≤ _ := add_le_add
        (div_le_div_of_nonneg_right (by norm_num) hL.le)
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  calc
    _ ≤ ((20001 / 10000) * (u * a * e)) *
        (866 / 10000 / d + 29887013 / 100000 / (d * √d)) :=
      mul_le_mul_of_nonneg_right hmass hcoef0
    _ ≤ ((20001 / 10000) * (u * a * e)) *
        (17321 / 100000 / L + 852 / (L * √L)) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = (u * a * e) * ((20001 / 10000) *
        (17321 / 100000 / L + 852 / (L * √L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by positivity)

/-- The errors in eqs 68 and 70 fit the final error in `eq69_lower`.
The prime count and product estimates are explicit hypotheses. -/
theorem eq69_error_absorption (L n a u v : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (hu : 1 / 1000 ≤ u) (hn : n / L ≤ a) (hv : v ≤ 100 * u / L) :
    a * v * (exp (-27) / √L) + exp (-23) * n / (L ^ 2 * √L) ≤
      u * a / (10 ^ 6 * (L * √L)) := by
  have hu0 : 0 ≤ u := by linarith
  have hs : 0 < √L := sqrt_pos.mpr hL
  have h27 : exp (-27 : ℝ) ≤ 1 / 10 ^ 11 := by
    have hpow : (10 ^ 11 : ℝ) ≤ exp 1 ^ 27 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
        (show (2.7 : ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 27
      have : (10 ^ 11 : ℝ) ≤ (2.7 : ℝ) ^ 27 := by norm_num
      linarith
    have heq : exp (27 : ℝ) = exp 1 ^ 27 := by rw [exp_one_pow]; norm_num
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by rwa [heq])
  have h23 : exp (-23 : ℝ) ≤ 1 / (2 * 10 ^ 9) := by
    have hpow : (2 * 10 ^ 9 : ℝ) ≤ exp 1 ^ 23 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
        (show (2.7 : ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 23
      have : (2 * 10 ^ 9 : ℝ) ≤ (2.7 : ℝ) ^ 23 := by norm_num
      linarith
    have heq : exp (23 : ℝ) = exp 1 ^ 23 := by rw [exp_one_pow]; norm_num
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by rwa [heq])
  have hpay : 100 * u * exp (-27) + exp (-23) ≤ u / 10 ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left h27 (show 0 ≤ 100 * u by positivity)
    nlinarith
  have hmain : a * v * (exp (-27) / √L) ≤
      a * (100 * u / L) * (exp (-27) / √L) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv ha) (by positivity)
  have hrem : exp (-23) * n / (L ^ 2 * √L) ≤ exp (-23) * a / (L * √L) := by
    calc
      _ = exp (-23) * (n / L) / (L * √L) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (exp_pos _).le) (by positivity)
  calc
    _ ≤ a * (100 * u / L) * (exp (-27) / √L) +
        exp (-23) * a / (L * √L) := add_le_add hmain hrem
    _ = a * (100 * u * exp (-27) + exp (-23)) / (L * √L) := by ring
    _ ≤ a * (u / 10 ^ 6) / (L * √L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpay ha) (by positivity)
    _ = _ := by ring

/-- LEAF: Yamada 2015, eq 69 on page 16, from Lemma 5.2 eq 57, Lemma 5.3 eqs 59 to 62, eq 65 and
eq 68, with the first line of eq 69 evaluated by eqs 70 to 77 on pages 16 and 17 and the third
and fourth lines by eqs 80 to 83 on page 18. With `D, s₁` of eqs 63 and 64 and `u = U_N^(1)`,
eq 44 at `j = 1`, which lies between `U_N` and `U_N (1 + ε₀(N))` by eq 46:
`S(A, P(z)) > |A| V(z) - |A| u (f₁(s₁)/log D + 255.84406/log^{3/2} D)
 - U_N |A| ε₀ (0.3465/log N + 1790.6648/log^{3/2} N) - 10⁻⁶ U_N |A| / log^{3/2} N`.
The last term absorbs the `e^{-27}` term of eq 77 and the `e^{-23}` term of eq 68,
through `|A| > N/log N`, eq 48, and eq 43. Class HARD. -/
theorem eq69_lower (N : ℕ) (hEven : Even N) (hN : exp (exp 36) < (N : ℝ)) :
    ∃ D s u : ℝ,
      4 - 8 * (32 * log (log (N : ℝ)) + 50) / log (N : ℝ) < s ∧ s ≤ 4 ∧
      log D = s * log (zN N) ∧ U N ≤ u ∧ u ≤ U N * (1 + eps0 N) ∧
      (Acard N : ℝ) * (∏ p ∈ (range ⌈zN N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1))) -
        (Acard N : ℝ) * u * ((s - 2 * exp eulerMascheroniConstant * log (s - 1)) / log D +
          25584406 / 100000 / (log D * √(log D))) -
        U N * Acard N * eps0 N * (3465 / 10000 / log (N : ℝ) +
          17906648 / 10000 / (log (N : ℝ) * √(log (N : ℝ)))) -
        U N * Acard N / (10 ^ 6 * (log (N : ℝ) * √(log (N : ℝ)))) < (SA N (zN N) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (exp_pos _) hN
  have hL36 : exp 36 < log (N : ℝ) := by
    simpa only [Real.log_exp] using log_lt_log (exp_pos _) hN
  have hLpos : 0 < log (N : ℝ) := lt_trans (exp_pos _) hL36
  have heps : 0 ≤ eps0 N := by unfold eps0; positivity
  have hU : 0 ≤ U N := (U_pos N).le
  set L := log (N : ℝ)
  set a : ℝ := (Acard N : ℝ)
  set V : ℝ := ∏ p ∈ (range ⌈zN N⌉₊).filter
    (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  have hL14 : (10 : ℝ) ^ 14 ≤ L := by
    have h18 := exp_18_gt
    have heq : exp (36 : ℝ) = exp 18 * exp 18 := by
      rw [show (36 : ℝ) = 18 + 18 by norm_num, exp_add]
    have h18pos := exp_pos (18 : ℝ)
    nlinarith
  have hlogL : log L ≤ L / 10 ^ 12 := logL_le_twelfth L hL36
  have hsmall : 1 / L ≤ eps0 N / 10000 := by
    have hmax : max 57 (log L) ≤ L / 10000 := by
      apply max_le
      · nlinarith
      · linarith
    unfold eps0
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hlogz : log (zN N) = L / 8 := by
    rw [zN, log_rpow hNpos]
    ring
  suffices hraw : ∃ D s u T B : ℝ,
      4 - 8 * (32 * log L + 50) / L < s ∧ s ≤ 4 ∧
      log D = s * log (zN N) ∧ U N ≤ u ∧ u ≤ U N * (1 + eps0 N) ∧
      (N : ℝ) / L ≤ a ∧ V ≤ 100 * U N / L ∧
      a * V * (1 - exp (-27) / √L) ≤ T ∧
      B ≤ U N * a * (2 * eps0 N + exp (-9) / L) ∧
      T - a * u * ((s - 2 * exp eulerMascheroniConstant * log (s - 1)) / log D +
          25584406 / 100000 / (log D * √(log D))) -
        B * (866 / 10000 / log D + 29887013 / 100000 / (log D * √(log D))) -
        exp (-23) * N / (L ^ 2 * √L) < (SA N (zN N) : ℝ) by
    obtain ⟨D, s, u, T, B, hs, hs4, hD, hu, hu1, hcount, hV, hT, hB, hS⟩ := hraw
    have hδ : 8 * (32 * log L + 50) / L ≤ 1 / 10 ^ 9 := by
      rw [div_le_iff₀ hLpos]
      nlinarith
    have hsmin : (8 / 2.0001 : ℝ) ≤ s := by linarith
    have hd : L / 2.0001 ≤ log D := by
      rw [hD, hlogz]
      calc
        _ = (8 / 2.0001) * (L / 8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmin (by positivity)
    have h83 := eq83_error_bound L (log D) a (U N) (eps0 N) B hLpos hd
      (Nat.cast_nonneg _) hU heps hsmall hB
    have herr := eq69_error_absorption L N a (U N) V hLpos
      (Nat.cast_nonneg _) (U_ge N) hcount hV
    refine ⟨D, s, u, hs, hs4, hD, hu, hu1, ?_⟩
    nlinarith only [hT, h83, herr, hS]
  sorry

/-- Exact statement of `Yamada.thm51_leaf1`, Theorem 5.1 eq 56 in the lab's form.
CONDITIONAL ON `eq69_lower` and `eq79_bound`. -/
theorem thm51_leaf1_of_leaves (N : ℕ) (hEven : Even N) (hN : exp (exp 36) < (N : ℝ)) :
    U N * Acard N / log (N : ℝ) * (4 * exp eulerMascheroniConstant * log 3) < (SA N (zN N) : ℝ) +
    U N * Acard N / log (N : ℝ) * (5198 / 10000 * eps0 N + 7677471 / 10000 / √(log (N : ℝ))) := by
  obtain ⟨D, s, u, hs, hs4, hD, hu, hu1, hA⟩ := eq69_lower N hEven hN
  have hB := eq79_bound N hEven hN D s u hs hs4 hD hu hu1
  set V := ∏ p ∈ (range ⌈zN N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1)) with hV
  set L := log (N : ℝ) with hL
  set c := 4 * exp eulerMascheroniConstant * log 3 with hc
  set X := (s - 2 * exp eulerMascheroniConstant * log (s - 1)) / log D +
    25584406 / 100000 / (log D * √(log D)) with hX
  set a : ℝ := (Acard N : ℝ) with ha
  set e := eps0 N with he
  have hLpos : 0 < L := by
    have h1 : exp 36 < L := by
      rw [hL]; simpa using log_lt_log (exp_pos _) hN
    linarith [exp_pos (36 : ℝ)]
  have hsq : 0 < √L := sqrt_pos.mpr hLpos
  have hLL : 0 < L * √L := mul_pos hLpos hsq
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hU : 0 ≤ U N := le_trans (by norm_num) (U_ge N)
  have he0 : 0 ≤ e := by
    rw [he]; unfold eps0; positivity
  have he1 : e ≤ 1 / 57 := by
    rw [he]; unfold eps0
    exact one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)
  have hUa : 0 ≤ U N * a := mul_nonneg hU ha0
  -- from eq 79, times |A|
  have hB' : a * u * X ≤ a * (V + U N * (-(c - 1733 / 10000 * e) / L +
      73633192 / 100000 / (L * √L))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB.le ha0
  -- the remaining error terms fit 767.7471
  have hk : U N * a * (73633192 / 100000 + 17906648 / 10000 * e + 1 / 10 ^ 6) ≤
      U N * a * (7677471 / 10000) := by
    apply mul_le_mul_of_nonneg_left _ hUa
    nlinarith
  have key : U N * a / L * c - U N * a / L * (5198 / 10000 * e + 7677471 / 10000 / √L) ≤
      a * V - a * (V + U N * (-(c - 1733 / 10000 * e) / L + 73633192 / 100000 / (L * √L))) -
        U N * a * e * (3465 / 10000 / L + 17906648 / 10000 / (L * √L)) -
        U N * a / (10 ^ 6 * (L * √L)) := by
    have hdiff : (a * V - a * (V + U N * (-(c - 1733 / 10000 * e) / L +
          73633192 / 100000 / (L * √L))) -
        U N * a * e * (3465 / 10000 / L + 17906648 / 10000 / (L * √L)) -
        U N * a / (10 ^ 6 * (L * √L))) -
        (U N * a / L * c - U N * a / L * (5198 / 10000 * e + 7677471 / 10000 / √L)) =
        (U N * a * (7677471 / 10000) -
          U N * a * (73633192 / 100000 + 17906648 / 10000 * e + 1 / 10 ^ 6)) / (L * √L) := by
      field_simp
      ring
    have hnn : 0 ≤ (U N * a * (7677471 / 10000) -
          U N * a * (73633192 / 100000 + 17906648 / 10000 * e + 1 / 10 ^ 6)) / (L * √L) :=
      div_nonneg (by linarith) hLL.le
    linarith
  linarith
end LeanLab.ChenExplicit.SplitJ201T51

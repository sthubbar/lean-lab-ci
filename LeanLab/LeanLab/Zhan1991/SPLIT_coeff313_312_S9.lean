/-
P0068 Zhan 1991, page 266 display (3.13) as used on page 268, read for (3.12) by page 269: the
LEAF `coeff313_312_leaf_S9` of SPLIT_FJdirpoly_312_S9.lean split into the pointwise bound
`|b(n)| ≤ r(n) (1 + log n)`, PROVED, and the divisor moment bound for `r`, a new LEAF.
Here `r(n)` counts the tuples `n_j ∈ I_j`, `j ∈ J`, with `Π n_j = n`, so `r(n) ≤ d_{|J|}(n)`.
Burst 20261124, session S9, unit C-extra-5. Source: papers/P0068.pdf, journal page 266, pdf
page 8, display (3.13) checked on the page image at 110 dpi. AI-written Lean code, Claude.
Checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.SPLIT_FJdirpoly_312_S9

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

/-- `r(m)`, the number of tuples `(n_j)_{j ∈ J}`, `n_j ∈ I_j`, with `Π n_j = m`; it is at most
`d_{|J|}(m)`, the divisor function of (3.13), page 266. -/
def rFJ312 (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (m : ℕ) : ℕ :=
  ((J.pi (fun j => dyad (Nv j))).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card

/-- LEAF: page 266 display (3.13), `Σ_{n≤x} d_k²(n) ≪ x (log x)^{c_k}` and
`Σ_{n≤x} d_k²(n)/n ≪ (log x)^{c_k}`, applied with `r(n) ≤ d_{|J|}(n)`, `|J| ≤ 20`,
`x = Π ⌊2N_j⌋ ≤ 2^{20} Π N_j ≤ 2^{20} N`, and `1 + log n ≪ L`:
`Σ_{n ≤ x} (qT + n) (r(n)(1 + log n))² n⁻¹ ≪ (qT + Π_{j ∈ J} N_j) L^{c₀}` for `T ≥ 1`.
Class MEDIUM. -/
theorem divisor313_312_leaf_S9 : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)), N₀ ≤ N → Cond35 N Nv →
      ∀ (q : ℕ) (T : ℝ), 1 ≤ T →
        ∑ n ∈ Finset.Icc 1 (∏ j ∈ J, ⌊2 * Nv j⌋₊),
            ((q : ℝ) * T + n) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 *
            (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
          ≤ K * ((q : ℝ) * T + ∏ j ∈ J, Nv j) * Real.log N ^ c7 := by
  obtain ⟨hNv1, hPlo, hPhi, hNv10⟩ := hC
  have hNv0 : ∀ j, 0 ≤ Nv j := fun j => le_trans (by norm_num) (hNv1 j)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT0 : (0 : ℝ) < T := by linarith
  have hqT0 : (0 : ℝ) ≤ (q : ℝ) * T := mul_nonneg (Nat.cast_nonneg q) (le_of_lt hT0)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (x := 1) (y := (N : ℝ)) hNpos]
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set X : ℕ := ∏ j ∈ J, ⌊2 * Nv j⌋₊ with hXdef
  set P : ℝ := ∏ j ∈ J, Nv j with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]; exact Finset.prod_nonneg (fun j _ => hNv0 j)
  have hX1 : 1 ≤ X := by
    rw [hXdef]
    exact Finset.one_le_prod (fun j _ => Nat.le_floor (by push_cast; linarith [hNv1 j]))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hXP : (X : ℝ) ≤ (2 : ℝ) ^ 20 * P := by
    rw [hXdef, hPdef]
    push_cast
    calc ∏ j ∈ J, ((⌊2 * Nv j⌋₊ : ℕ) : ℝ) ≤ ∏ j ∈ J, (2 * Nv j) := by
          gcongr with j hj
          exact Nat.floor_le (by linarith [hNv0 j])
      _ = (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (2 : ℝ) ^ 20 * ∏ j ∈ J, Nv j := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun j _ => hNv0 j))
          exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  have hPle : P ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
    rw [hPdef]
    have hsplit : (∏ j ∈ J, Nv j) * (∏ j ∈ Jᶜ, Nv j) = ∏ j : Fin 20, Nv j :=
      Finset.prod_mul_prod_compl J (fun j => Nv j)
    have hc1 : (1 : ℝ) ≤ ∏ j ∈ Jᶜ, (2 * Nv j) := by
      have hone : ∏ j ∈ Jᶜ, (1 : ℝ) = 1 := by simp
      rw [← hone]
      gcongr with j hj
      linarith [hNv1 j]
    have hc2 : (∏ j ∈ Jᶜ, (2 * Nv j)) = (2 : ℝ) ^ (Jᶜ).card * ∏ j ∈ Jᶜ, Nv j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Jᶜ).card ≤ 20 := by
      have h := Finset.card_compl J
      have h2 : Fintype.card (Fin 20) = 20 := by simp
      omega
    have hc3 : (2 : ℝ) ^ (Jᶜ).card ≤ (2 : ℝ) ^ 20 := pow_le_pow_right₀ (by norm_num) hcard
    have hc4 : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * ∏ j ∈ Jᶜ, Nv j := by
      refine hc1.trans ?_
      rw [hc2]
      exact mul_le_mul_of_nonneg_right hc3 (Finset.prod_nonneg (fun j _ => hNv0 j))
    calc (∏ j ∈ J, Nv j) = (∏ j ∈ J, Nv j) * 1 := by ring
      _ ≤ (∏ j ∈ J, Nv j) * ((2 : ℝ) ^ 20 * ∏ j ∈ Jᶜ, Nv j) :=
          mul_le_mul_of_nonneg_left hc4 (Finset.prod_nonneg (fun j _ => hNv0 j))
      _ = (2 : ℝ) ^ 20 * ((∏ j ∈ J, Nv j) * (∏ j ∈ Jᶜ, Nv j)) := by ring
      _ = (2 : ℝ) ^ 20 * (∏ j : Fin 20, Nv j) := by rw [hsplit]
      _ ≤ (2 : ℝ) ^ 20 * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hPhi (by positivity)
  have hXN : (X : ℝ) ≤ (2 : ℝ) ^ 40 * (N : ℝ) := by
    calc (X : ℝ) ≤ (2 : ℝ) ^ 20 * P := hXP
      _ ≤ (2 : ℝ) ^ 20 * ((2 : ℝ) ^ 20 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hPle (by positivity)
      _ = (2 : ℝ) ^ 40 * (N : ℝ) := by ring
  have hlogXle : Real.log X ≤ (41 : ℝ) * Real.log N := by
    have hmono : Real.log (X : ℝ) ≤ Real.log ((2 : ℝ) ^ 40 * (N : ℝ)) :=
      Real.log_le_log hXpos hXN
    have hval : Real.log ((2 : ℝ) ^ 40 * (N : ℝ)) = 40 * Real.log 2 + Real.log N := by
      rw [Real.log_mul (by positivity) (by exact_mod_cast (by omega : N ≠ 0)), Real.log_pow]
      push_cast
      ring
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [hval] at hmono
    linarith
  have hR0 : (0 : ℝ) ≤ 1 + Real.log X := by linarith
  have hRle : (1 : ℝ) + Real.log X ≤ 42 * Real.log N := by linarith
  have hbase : ∀ n ∈ Finset.Icc 1 X,
      ((q : ℝ) * T + n) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 * (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
        ≤ ((q : ℝ) * T * (n : ℝ)⁻¹ + 1) *
            (((n.divisors.card : ℝ) ^ 40) * (1 + Real.log X) ^ 2) := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnp : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_n0 : 0 ≤ Real.log n := Real.log_nonneg hn1'
    have hcard := card_pi_filter_le_313_S9 Nv J (m := n) (by omega)
    have hcast : (rFJ312 Nv J n : ℝ) ≤ (n.divisors.card : ℝ) ^ 20 := by
      unfold rFJ312
      exact_mod_cast hcard
    have hstep1 : (rFJ312 Nv J n : ℝ) * (1 + Real.log n)
        ≤ (n.divisors.card : ℝ) ^ 20 * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_right hcast (by linarith)
    have hd0 : (0 : ℝ) ≤ (n.divisors.card : ℝ) ^ 20 :=
      pow_nonneg (Nat.cast_nonneg n.divisors.card) 20
    have hlogX' : Real.log n ≤ Real.log X :=
      Real.log_le_log hnp (by exact_mod_cast hnX)
    have hone : (1 + Real.log n) ≤ (1 + Real.log X) := by linarith
    have hsq : ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 ≤ ((n.divisors.card : ℝ) ^ 20 * (1 + Real.log n)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hstep1 2
    have hsq2 : ((n.divisors.card : ℝ) ^ 20 * (1 + Real.log n)) ^ 2
        ≤ ((n.divisors.card : ℝ) ^ 20 * (1 + Real.log X)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact mul_le_mul_of_nonneg_left hone hd0
    have hnorm2 : ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2
        ≤ ((n.divisors.card : ℝ) ^ 40) * (1 + Real.log X) ^ 2 := by
      refine hsq.trans (hsq2.trans (le_of_eq ?_))
      ring
    have hrew : (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
      rw [show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    have hsplitn : ((q : ℝ) * T + n) * (n : ℝ)⁻¹ = (q : ℝ) * T * (n : ℝ)⁻¹ + 1 := by
      rw [add_mul, mul_inv_cancel₀ (ne_of_gt hnp)]
    have hfac0 : (0 : ℝ) ≤ (q : ℝ) * T * (n : ℝ)⁻¹ + 1 := by
      have h2 : (0 : ℝ) ≤ (q : ℝ) * T * (n : ℝ)⁻¹ :=
        mul_nonneg hqT0 (le_of_lt (inv_pos.mpr hnp))
      linarith
    rw [hrew]
    calc ((q : ℝ) * T + n) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 * (n : ℝ)⁻¹
        = (((q : ℝ) * T + n) * (n : ℝ)⁻¹) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 := by ring
      _ = ((q : ℝ) * T * (n : ℝ)⁻¹ + 1) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 := by rw [hsplitn]
      _ ≤ ((q : ℝ) * T * (n : ℝ)⁻¹ + 1) *
            (((n.divisors.card : ℝ) ^ 40) * (1 + Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm2 hfac0
  have hmoment1 := sum_card_divisors_pow40_div_le_313_S9 E hEw X
  have hmoment2 := sum_card_divisors_pow40_le_313_S9 E hEu X
  have hgroup : ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * T * (n : ℝ)⁻¹ + 1) *
        (((n.divisors.card : ℝ) ^ 40) * (1 + Real.log X) ^ 2)
      = (q : ℝ) * T * (1 + Real.log X) ^ 2 *
          (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 40) / (n : ℝ))
        + (1 + Real.log X) ^ 2 *
          (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 40)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1, -⟩ := Finset.mem_Icc.mp hn
    have hnne : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [div_eq_mul_inv]
    ring
  have hsum1 : ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * T * (n : ℝ)⁻¹ + 1) *
        (((n.divisors.card : ℝ) ^ 40) * (1 + Real.log X) ^ 2)
      ≤ ((q : ℝ) * T + X) * (1 + Real.log X) ^ (E + 2) := by
    rw [hgroup]
    have hRpow : (0 : ℝ) ≤ (1 + Real.log X) ^ 2 := by positivity
    have hstep : (q : ℝ) * T * (1 + Real.log X) ^ 2 *
          (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 40) / (n : ℝ))
        + (1 + Real.log X) ^ 2 * (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 40))
        ≤ (q : ℝ) * T * (1 + Real.log X) ^ 2 * (1 + Real.log X) ^ (E)
          + (1 + Real.log X) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ (E)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hmoment1 (by positivity)
      · exact mul_le_mul_of_nonneg_left hmoment2 hRpow
    refine hstep.trans (le_of_eq ?_)
    rw [pow_add]
    ring
  have hsum : ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * T + n) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 *
        (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
      ≤ ((q : ℝ) * T + X) * (1 + Real.log X) ^ (E + 2) :=
    (Finset.sum_le_sum hbase).trans hsum1
  have hfin : ((q : ℝ) * T + X) ≤ (2 : ℝ) ^ 20 * ((q : ℝ) * T + P) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have hq1 : (q : ℝ) * T ≤ (2 : ℝ) ^ 20 * ((q : ℝ) * T) := by
      calc (q : ℝ) * T = 1 * ((q : ℝ) * T) := by ring
        _ ≤ (2 : ℝ) ^ 20 * ((q : ℝ) * T) := mul_le_mul_of_nonneg_right h2 hqT0
    linarith [hq1, hXP]
  calc ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * T + n) * ((rFJ312 Nv J n : ℝ) * (1 + Real.log n)) ^ 2 *
        (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
      ≤ ((q : ℝ) * T + X) * (1 + Real.log X) ^ (E + 2) := hsum
    _ ≤ ((q : ℝ) * T + X) * (42 * Real.log N) ^ (E + 2) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRle _) ?_
        linarith
    _ = ((q : ℝ) * T + X) *
          ((42 : ℝ) ^ (E + 2) * (Real.log N) ^ (E + 2)) := by
        rw [mul_pow]
    _ ≤ (2 : ℝ) ^ 20 * ((q : ℝ) * T + P) *
          ((42 : ℝ) ^ (E + 2) * (Real.log N) ^ (E + 2)) := by
        refine mul_le_mul_of_nonneg_right hfin ?_
        exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    _ = (2 : ℝ) ^ 20 * (42 : ℝ) ^ (E + 2) * ((q : ℝ) * T + P) *
          (Real.log N) ^ (E + 2) := by ring
    _ = (2 : ℝ) ^ 20 * (42 : ℝ) ^ (E + 2) * ((q : ℝ) * T + P) *
          Real.log N ^ (((E + 2 : ℕ)) : ℝ) := by
        rw [Real.rpow_natCast]


/-- PROVED: `|a_j(n)| ≤ log n` for `j = 1` and `≤ 1` otherwise, (3.6) of page 264. -/
theorem aj_norm_le_S9 (j n : ℕ) (hn : 1 ≤ n) :
    ‖aj j n‖ ≤ if j = 1 then Real.log n else 1 := by
  unfold aj
  split_ifs with h1 h2
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  · simp
  · rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- PROVED: for a tuple `n_j ∈ I_j` with `Π n_j = m`, `|Π a_j(n_j)| ≤ 1 + log m`, since only
`a_1` is not bounded by `1` and `n_1 ≤ m`. -/
theorem prod_aj_norm_le_S9 (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (p : (j : Fin 20) → j ∈ J → ℕ) (hp : p ∈ J.pi (fun j => dyad (Nv j))) (m : ℕ)
    (hm : ∏ x ∈ J.attach, p x x.2 = m) :
    ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ ≤ 1 + Real.log m := by
  rw [Finset.mem_pi] at hp
  have hpos : ∀ x ∈ J.attach, 1 ≤ p x x.2 := fun x _ => by
    have h := hp x x.2
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
    exact h.1.1
  have hle : ∀ x ∈ J.attach, p x x.2 ≤ m := fun x hx => by
    rw [← hm]; exact Finset.single_le_prod' (fun y hy => hpos y hy) hx
  have hm1 : 1 ≤ m := by rw [← hm]; exact Finset.one_le_prod' hpos
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  rw [norm_prod]
  have hf : ∀ x ∈ J.attach, ‖aj (x.val.val + 1) (p x x.2)‖ ≤
      if x.val.val = 0 then 1 + Real.log m else 1 := by
    intro x hx
    have h := aj_norm_le_S9 (x.val.val + 1) (p x x.2) (hpos x hx)
    by_cases h0 : x.val.val = 0
    · rw [if_pos (by omega)] at h
      rw [if_pos h0]
      have : Real.log (p x x.2) ≤ Real.log m :=
        Real.log_le_log (by exact_mod_cast hpos x hx) (by exact_mod_cast hle x hx)
      linarith
    · rw [if_neg (by omega)] at h
      rw [if_neg h0]; exact h
  calc ∏ x ∈ J.attach, ‖aj (x.val.val + 1) (p x x.2)‖
      ≤ ∏ x ∈ J.attach, (if x.val.val = 0 then 1 + Real.log m else 1) := by
        gcongr with x hx
        exact hf x hx
    _ ≤ 1 + Real.log m := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hc : (J.attach.filter (fun x => x.val.val = 0)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          simp only [Finset.mem_filter] at ha hb
          exact Subtype.ext (Fin.ext (by omega))
        calc (1 + Real.log m) ^ (J.attach.filter (fun x => x.val.val = 0)).card
            ≤ (1 + Real.log m) ^ 1 := pow_le_pow_right₀ (by linarith) hc
          _ = 1 + Real.log m := pow_one _

/-- PROVED: `|b(m)| ≤ r(m) (1 + log m)`, page 268 second line. -/
theorem bFJ312_norm_le_S9 (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (m : ℕ) :
    ‖bFJ312 Nv J m‖ ≤ (rFJ312 Nv J m : ℝ) * (1 + Real.log m) := by
  unfold bFJ312 rFJ312
  refine le_trans (norm_sum_le _ _) ?_
  calc _ ≤ ∑ p ∈ (J.pi (fun j => dyad (Nv j))).filter
          (fun p => ∏ x ∈ J.attach, p x x.2 = m), (1 + Real.log m) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        exact prod_aj_norm_le_S9 Nv J p hp.1 m hp.2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- PROVED from `divisor313_312_leaf_S9`: the statement of the LEAF `coeff313_312_leaf_S9`.
Same statement, same constants. -/
theorem coeff313_312_of_divisor_S9 : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)), N₀ ≤ N → Cond35 N Nv →
      ∀ (q : ℕ) (T : ℝ), 1 ≤ T →
        ∑ n ∈ Finset.Icc 1 (∏ j ∈ J, ⌊2 * Nv j⌋₊), ((q : ℝ) * T + n) * ‖bFJ312 Nv J n‖ ^ 2 *
            (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
          ≤ K * ((q : ℝ) * T + ∏ j ∈ J, Nv j) * Real.log N ^ c7 := by
  obtain ⟨c7, hc7, K, N0, hD⟩ := divisor313_312_leaf_S9
  refine ⟨c7, hc7, K, N0, fun N Nv J hN hC q T hT => le_trans ?_ (hD N Nv J hN hC q T hT)⟩
  apply Finset.sum_le_sum
  intro n hn
  have hT0 : (0 : ℝ) ≤ q * T := by positivity
  gcongr
  exact bFJ312_norm_le_S9 Nv J n

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.aj_norm_le_S9
#print axioms LeanLab.Zhan1991.prod_aj_norm_le_S9
#print axioms LeanLab.Zhan1991.bFJ312_norm_le_S9
#print axioms LeanLab.Zhan1991.coeff313_312_of_divisor_S9

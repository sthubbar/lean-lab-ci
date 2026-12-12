import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Knapowski 1962, sections 7 and 8, pages 176 and 177.
https://doi.org/10.5486/PMD.1962.9.1-2.18

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

/-- LEAF: Knapowski 1962 pages 176 and 177, from the last display on page 176
to display 7.3. Class EASY. Subtract the two prefix estimates. The constant
term cancels and the two endpoint errors add.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_difference_task814 (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v)
    {ℓ B x y e₀ e₁ : ℝ} (hxy : x ≤ y)
    (h₀ : |∑ n ∈ Finset.Icc 1 u, f n - (ℓ * x + B)| ≤ e₀)
    (h₁ : |∑ n ∈ Finset.Icc 1 v, f n - (ℓ * y + B)| ≤ e₁) :
    ∑ n ∈ Finset.Ioc u v, f n ≤ max ℓ 0 * (y - x) + e₀ + e₁ := by
  have hsplit : (∑ n ∈ Finset.Icc 1 u, f n) + ∑ n ∈ Finset.Ioc u v, f n =
      ∑ n ∈ Finset.Icc 1 v, f n := by
    have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N :=
      Finset.Icc_add_one_left_eq_Ioc 0 N
    rw [hIcc, hIcc]
    exact Finset.sum_Ioc_consecutive f (Nat.zero_le u) huv
  have h₀' := (abs_le.mp h₀).1
  have h₁' := (abs_le.mp h₁).2
  have hmain : ℓ * (y - x) ≤ max ℓ 0 * (y - x) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hxy)
  linarith only [hsplit, h₀', h₁', hmain]

/-- LEAF: Knapowski 1962 page 176, the remainder in the last display as used
in display 7.3. Class EASY. When the endpoint is at least the fifth power of
the scale and the modulus is at most the scale, the endpoint error is at
most ten times its constant divided by the scale.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_endpoint_error_task814 {C m X x : ℝ}
    (hC : 0 ≤ C) (hmX : m ≤ X) (hX : 1 ≤ X) (hx : X ^ 5 ≤ x) :
    C * m * Real.log x / Real.sqrt x ≤ 10 * C / X := by
  have hX0 : 0 < X := by positivity
  have hx1 : 1 ≤ x := (one_le_pow₀ hX).trans hx
  have hx0 : 0 < x := by positivity
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos_of_pos hx0
  have hlog : Real.log x ≤ 10 * x ^ (1 / 10 : ℝ) := by
    calc
      Real.log x ≤ x ^ (1 / 10 : ℝ) / (1 / 10 : ℝ) := Real.log_le_rpow_div hx0.le (by norm_num)
      _ = _ := by ring
  have hpow : X ^ 2 ≤ x ^ (2 / 5 : ℝ) := by
    calc
      X ^ 2 = (X ^ (5 : ℕ)) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast X 5, ← Real.rpow_mul hX0.le]
        norm_num [Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hproduct : x ^ (1 / 10 : ℝ) * x ^ (2 / 5 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hratio : Real.log x / Real.sqrt x ≤ 10 / X ^ 2 := by
    rw [div_le_div_iff₀ hsqrt (by positivity)]
    calc
      Real.log x * X ^ 2 ≤ (10 * x ^ (1 / 10 : ℝ)) * x ^ (2 / 5 : ℝ) :=
        mul_le_mul hlog hpow (by positivity) (by positivity)
      _ = 10 * Real.sqrt x := by rw [mul_assoc, hproduct]
  calc
    C * m * Real.log x / Real.sqrt x = (C * m) * (Real.log x / Real.sqrt x) := by ring
    _ ≤ (C * X) * (10 / X ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmX hC) hratio
        (div_nonneg (Real.log_nonneg hx1) hsqrt.le) (by positivity)
    _ = 10 * C / X := by field_simp

/-- LEAF: Knapowski 1962 page 177, the finite sum immediately after display
8.2. Class EASY. If the zero gap times the log of the scale is at most one,
the weighted head is at most `exp 2` times the reciprocal sum.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display82_head_task814 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {β X : ℝ} (hX : 1 ≤ X) (hβ : β ≤ 1) (hsmall : (1 - β) * Real.log X ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, a n / n) * Real.exp 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn, hnX⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have han := ha n
  have hnX' : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hnX
  have hnlog : Real.log (n : ℝ) ≤ 2 * Real.log X := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnX'
  have hnδ : (n : ℝ) ^ (1 - β) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hnlog (sub_nonneg.mpr hβ)
    nlinarith only [h, hsmall]
  have hnβ : (n : ℝ) ^ (-β) = (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β) := by
    rw [show -β = -1 + (1 - β) by ring, Real.rpow_add hn0, Real.rpow_neg_one]
  have hdamp : Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    _ ≤ a n * (n : ℝ) ^ (-β) := mul_le_of_le_one_right (mul_nonneg han (by positivity)) hdamp
    _ = a n / n * (n : ℝ) ^ (1 - β) := by rw [hnβ, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnδ (div_nonneg han hn0.le)

/-- LEAF: Knapowski 1962 page 177, the last two inequalities, and page 169,
Page's display 1.4 prime. Class EASY. Substitute the residue bound into
display 7.3 and absorb the reciprocal scale using the zero gap.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display21_absorb_task814 {S ℓ D c₅ δ X E : ℝ}
    (hS : 1 ≤ S) (hc₅ : 0 < c₅) (hδ : 0 ≤ δ) (hX : 0 < X) (hlog : 0 < Real.log X)
    (hpage : c₅ / X ≤ δ) (h73 : S / Real.log X * E < ℓ + 1 / X)
    (hL : ℓ ≤ D * δ * S) : E < (D + 1 / c₅) * (δ * Real.log X) := by
  have hS0 : 0 < S := by linarith
  have hδX : 1 / X ≤ δ / c₅ := by
    rw [div_le_div_iff₀ hX hc₅]
    simpa [mul_comm] using (div_le_iff₀ hX).1 hpage
  have hδS : δ ≤ δ * S := le_mul_of_one_le_right hδ hS
  have hErr : 1 / X ≤ (1 / c₅) * (δ * S) := calc
    _ ≤ δ / c₅ := hδX
    _ = (1 / c₅) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδS (by positivity)
  have hmain : S / Real.log X * E < (D + 1 / c₅) * (δ * S) := calc
    _ < ℓ + 1 / X := h73
    _ ≤ D * δ * S + (1 / c₅) * (δ * S) := add_le_add hL hErr
    _ = _ := by ring
  rw [show S / Real.log X * E = S * E / Real.log X by ring, div_lt_iff₀ hlog] at hmain
  apply lt_of_mul_lt_mul_left _ hS0.le
  calc
    S * E < (D + 1 / c₅) * (δ * S) * Real.log X := hmain
    _ = _ := by ring

open Filter in
open scoped Topology in
/-- LEAF: Knapowski 1962 page 169 display 1.4 prime and page 177, the
last step of section 8. Class EASY. At a fixed positive target, the
Page bound alone allows positive gaps whose log product lies below it.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display21_page_alone_insufficient_task814 {c E : ℝ} (hc : 0 < c) (hE : 0 < E) :
    ∃ X δ : ℝ, 3 ≤ X ∧ 0 < δ ∧ c / X ≤ δ ∧ δ * Real.log X < E := by
  have hlim₀ : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlim : Tendsto (fun x : ℝ => c * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using hlim₀.const_mul c
  obtain ⟨X, hX, h⟩ := ((eventually_ge_atTop (3 : ℝ)).and ((tendsto_order.mp hlim).2 _ hE)).exists
  refine ⟨X, c / X, hX, div_pos hc (by linarith), le_rfl, ?_⟩
  calc
    c / X * Real.log X = c * (Real.log X / X) := by ring
    _ < E := h

/-- LEAF: Knapowski 1962 page 176, endpoints of the divisor interval
before display 7.3. Class EASY. The integer immediately below the
lower bound is at least the fifth power of the scale.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_cutoffs_task814 {a b X : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) (hX : 3 ≤ X) :
    let u := ⌈X ^ a⌉₊ - 1
    ⌈X ^ a⌉₊ = u + 1 ∧ X ^ (5 : ℕ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ (b + 2) := by
  let u := ⌈X ^ a⌉₊ - 1
  change ⌈X ^ a⌉₊ = u + 1 ∧ X ^ (5 : ℕ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ (b + 2)
  have hX1 : 1 ≤ X := by linarith
  have hceil : ⌈X ^ a⌉₊ = u + 1 := by
    have hpos : 0 < ⌈X ^ a⌉₊ := Nat.lt_ceil.mpr (by norm_num; positivity)
    dsimp [u]
    omega
  have hu_lt : (u : ℝ) < X ^ a := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ X ^ a by positivity)
    rw [hceil] at h
    push_cast at h
    linarith
  have h5 : 1 ≤ X ^ (5 : ℕ) := one_le_pow₀ hX1
  have h56 : X ^ (5 : ℕ) + 1 ≤ X ^ (6 : ℕ) := calc
    X ^ (5 : ℕ) + 1 ≤ 2 * X ^ (5 : ℕ) := by linarith
    _ ≤ X * X ^ (5 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have h6a : X ^ (6 : ℕ) ≤ X ^ a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by simpa using ha)
  have hu5 : X ^ (5 : ℕ) ≤ (u : ℝ) := by
    have h := Nat.le_ceil (X ^ a)
    rw [hceil] at h
    push_cast at h
    linarith
  exact ⟨hceil, hu5, hu_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))⟩

/-- LEAF: Knapowski 1962 page 176, the character sums underlying the
interval estimate used in display 7.3. Class MEDIUM. With uniformly
bounded coefficient prefixes, each interval with nonnegative decreasing
weights is bounded by twice the prefix bound times the initial weight.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_weighted_prefix_interval_task814 (c w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ k, |∑ i ∈ Finset.range k, c i| ≤ B) (hw : ∀ i, 0 ≤ w i)
    (hmono : Antitone w) (u v : ℕ) :
    |∑ i ∈ Finset.Ioc u v, w i * c i| ≤ 2 * B * w (u + 1) := by
  by_cases huv : u < v
  · let F (k : ℕ) := ∑ i ∈ Finset.range k, c i
    have htel : ∑ i ∈ Finset.Ioc u (v - 1), (w i - w (i + 1)) = w (u + 1) - w v := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ v)]
      calc
        _ = -(∑ i ∈ Finset.Ico (u + 1) v, (w (i + 1) - w i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub _ (by omega), neg_sub]
    have hs : |∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F (i + 1)| ≤
        B * (w (u + 1) - w v) := calc
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), |(w (i + 1) - w i) * F (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), B * (w i - w (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hmono (Nat.le_succ i)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hi), neg_sub, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hc (i + 1)) (sub_nonneg.mpr hi)
      _ = _ := by rw [← Finset.mul_sum, htel]
    have hb (i k : ℕ) : |w i * F k| ≤ B * w i := by
      rw [abs_mul, abs_of_nonneg (hw i), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hc k) (hw i)
    have hparts := Finset.sum_Ioc_by_parts w c huv
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    change |w v * F (v + 1) - w (u + 1) * F (u + 1) -
      ∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F (i + 1)| ≤ _
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hb v (v + 1))
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hb (u + 1) (u + 1))
    obtain ⟨h₄, h₅⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith only [h₀, h₃, h₅], by linarith only [h₁, h₂, h₄]⟩
  · have he : Finset.Ioc u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hn
      exact huv (h₀.trans_le h₁)
    rw [he, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw _)

/-- LEAF: Knapowski 1962 page 176, the divisor coefficient formula before
display 7.3. Class EASY. Prefixes of a nonprincipal character are bounded
by its modulus because a complete residue system sums to zero.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_character_prefix_bound_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (k : ℕ) :
    |∑ n ∈ Finset.range k, (χ (n : ZMod m)).re| ≤ (m : ℝ) := by
  let f (n : ℕ) := (χ (n : ZMod m)).re
  have hperiod (q n : ℕ) : f (m * q + n) = f n := by
    simp [f, Nat.cast_add, Nat.cast_mul]
  have hresidue : (∑ n ∈ Finset.range m, f n) = ∑ z : ZMod m, (χ z).re := by
    apply Finset.sum_bij (fun (n : ℕ) _ => (n : ZMod m))
    · simp
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val hab
    · intro z _
      exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    · intro n _
      rfl
  have hfirst : (∑ n ∈ Finset.range m, f n) = 0 := by
    rw [hresidue, ← Complex.re_sum, MulChar.sum_eq_zero_of_ne_one hχ, Complex.zero_re]
  have hblocks (q : ℕ) : (∑ n ∈ Finset.range (m * q), f n) = 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]; simpa only [hperiod] using hfirst
  have hsplit : k = m * (k / m) + k % m := by simpa [add_comm] using (Nat.mod_add_div k m).symm
  change |∑ n ∈ Finset.range k, f n| ≤ (m : ℝ)
  conv_lhs => rw [hsplit, Finset.sum_range_add, hblocks, zero_add]
  simp only [hperiod]
  calc
    _ ≤ ∑ n ∈ Finset.range (k % m), |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (k % m), (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
    _ = (k % m : ℕ) := by simp
    _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne m))).le

open Filter in
open scoped Topology in
/-- LEAF: Knapowski 1962 page 176, the value at one in the divisor sum
formula used for display 7.3. Class MEDIUM. Estimate the character tail
uniformly to the right of one and pass to the boundary by continuity.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_character_L_one_approx_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (u : ℕ) :
    |(χ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 u, (χ (n : ZMod m)).re / (n : ℝ)| ≤
      2 * (m : ℝ) / (u + 1) := by
  let c (n : ℕ) : ℝ := (χ (n : ZMod m)).re
  let F (s : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 u, (n : ℝ) ^ (-s) * c n
  have hright (s : ℝ) (hs : 1 < s) :
      |(χ.LFunction (s : ℂ)).re - F s| ≤ 2 * (m : ℝ) / (u + 1) := by
    let w (n : ℕ) : ℝ := if n = 0 then 1 else (n : ℝ) ^ (-s)
    have hw (n : ℕ) : 0 ≤ w n := by
      dsimp only [w]
      split <;> positivity
    have hmono : Antitone w := by
      intro i j hij
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · simp [w, hj]
        · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
          simpa [w, hj] using Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith : -s ≤ 0)
      · have hj : j ≠ 0 := by omega
        have hi0 : 0 < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        simp only [w, hi, hj, ite_false]
        exact Real.rpow_le_rpow_of_nonpos hi0 (by exact_mod_cast hij) (by linarith)
    have hvariant : 2 * (m : ℝ) * w (u + 1) ≤ 2 * (m : ℝ) / (u + 1) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu1 : 1 ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos u
      simp only [w, Nat.add_one_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have hfinite (v : ℕ) (huv : u ≤ v) :
        |(∑ n ∈ Finset.Icc 1 v, w n * c n) - (∑ n ∈ Finset.Icc 1 u, w n * c n)| ≤
          2 * (m : ℝ) / (u + 1) := by
      have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
      have he := Finset.sum_Ioc_consecutive (fun i => w i * c i) (Nat.zero_le u) huv
      rw [hIcc, hIcc, ← he, add_sub_cancel_left]
      exact (leaf_weighted_prefix_interval_task814 c w (Nat.cast_nonneg m)
        (leaf_character_prefix_bound_task814 χ hχ) hw hmono u v).trans hvariant
    have hsC : 1 < (s : ℂ).re := by simpa using hs
    have hterm (n : ℕ) (hn : 0 < n) :
        (LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) n).re = w n * c n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [LSeries.term_def, ite_eq_right hn.ne', div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0,
        Complex.re_mul_ofReal]
      simp only [w, hn.ne', ite_false, c]
      ring
    have hterm₀ : LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) 0 = 0 := by simp
    have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod m)) (s : ℂ) :=
      ZMod.LSeriesSummable_of_one_lt_re χ hsC
    have hconverges : Tendsto (fun v : ℕ => ∑ n ∈ Finset.Icc 1 v, w n * c n)
        atTop (𝓝 (χ.LFunction (s : ℂ)).re) := by
      have hT := (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
      have hRe := Complex.continuous_re.continuousAt.tendsto.comp hT
      rw [χ.LFunction_eq_LSeries hsC]
      refine hRe.congr fun v => ?_
      change (∑ n ∈ Finset.range (v + 1), LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) n).re = _
      rw [Complex.re_sum, Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le v),
        Finset.sum_insert (by simp), hterm₀, Complex.zero_re, zero_add]
      exact Finset.sum_congr rfl fun n hn => hterm n (Finset.mem_Icc.mp hn).1
    have hFu : F s = ∑ n ∈ Finset.Icc 1 u, w n * c n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have h := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [w, h]
    apply le_of_tendsto ((hconverges.sub_const (F s)).abs)
    filter_upwards [eventually_ge_atTop u] with v hv
    rw [hFu]
    exact hfinite v hv
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact ((Real.continuous_const_rpow (ne_of_gt hn0)).comp continuous_neg).mul continuous_const
  have hcont : ContinuousAt (fun s : ℝ => (χ.LFunction (s : ℂ)).re) 1 := by
    have hL : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
    have hReal : ContinuousAt Complex.ofReal (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hL.comp hReal)
  have hlim := ((hcont.sub hF.continuousAt).abs.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ioi 1] 1, |(χ.LFunction (s : ℂ)).re - F s| ≤ 2 * (m : ℝ) / (u + 1) := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs
    exact hright s hs
  have h := le_of_tendsto hlim hev
  simpa [F, c, Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using h

/-- LEAF: Knapowski 1962 page 176, the divisor weights used for display
7.3. Class MEDIUM. The tail of the finite divisor convolution can be
summed in the complementary factor first.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_divisor_floor_tail_task814 (c : ℕ → ℝ) (U N : ℕ) :
    ∑ d ∈ Finset.Ioc U N, c d * ((N / d : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ioc 0 (N / (U + 1)), ∑ d ∈ Finset.Ioc U (N / k), c d := by
  let V := N / (U + 1)
  calc
    _ = ∑ d ∈ Finset.Ioc U N, ∑ k ∈ Finset.Ioc 0 V, if k * d ≤ N then c d else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : U + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hd0 : 0 < d := by omega
      have hsub : N / d ≤ V := Nat.div_le_div_left hdU (Nat.succ_pos U)
      have hset : (Finset.Ioc 0 V).filter (fun k => k * d ≤ N) = Finset.Ioc 0 (N / d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_div_iff_mul_le hd0]
        omega
      rw [← Finset.sum_filter, hset]
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ k ∈ Finset.Ioc 0 V, ∑ d ∈ Finset.Ioc U N, if k * d ≤ N then c d else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1
      have hsub : N / k ≤ N := Nat.div_le_self _ _
      have hset : (Finset.Ioc U N).filter (fun d => k * d ≤ N) = Finset.Ioc U (N / k) := by
        ext d
        rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, mul_comm k d, ← Nat.le_div_iff_mul_le hk0]
        omega
      rw [← Finset.sum_filter, hset]

/-- LEAF: Knapowski 1962 page 176, the divisor coefficients used in display
7.3. Class MEDIUM. Control the small divisor floor error by the cutoff, and
sum the other divisors in the complementary factor first.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_divisor_floor_prefix_task814 (c : ℕ → ℝ) {U N : ℕ} (hUN : U ≤ N)
    {m ℓ : ℝ} (hm : 0 ≤ m) (hc : ∀ n, |c n| ≤ 1)
    (hPrefix : ∀ k, |∑ i ∈ Finset.range k, c i| ≤ m)
    (hApprox : |ℓ - ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ)| ≤ 2 * m / (U + 1)) :
    |∑ d ∈ Finset.Ioc 0 N, c d * ((N / d : ℕ) : ℝ) - ℓ * (N : ℝ)| ≤
      U + 4 * m * (N : ℝ) / (U + 1) := by
  let F : ℝ := ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ)
  let f (d : ℕ) := c d * ((N / d : ℕ) : ℝ)
  have hfloor (d : ℕ) : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    have hf := Nat.floor_le (show 0 ≤ (N : ℝ) / d by positivity)
    have ht := Nat.lt_floor_add_one ((N : ℝ) / d)
    rw [abs_of_nonpos (sub_nonpos.mpr hf)]
    linarith
  have hF : (∑ d ∈ Finset.Ioc 0 U, c d * ((N : ℝ) / d)) = F * (N : ℝ) := by
    rw [show F = ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ) by rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hhead : |(∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)| ≤ (U : ℝ) := by
    rw [← hF, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 U, |f d - c d * ((N : ℝ) / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ioc 0 U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [show f d - c d * ((N : ℝ) / d) = c d * (((N / d : ℕ) : ℝ) - (N : ℝ) / d) by
          dsimp [f]; ring, abs_mul]
        simpa using mul_le_mul (hc d) (hfloor d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = _ := by simp
  have hmain : |(F - ℓ) * (N : ℝ)| ≤ 2 * m * (N : ℝ) / (U + 1) := by
    rw [abs_mul, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N), abs_sub_comm F ℓ]
    calc
      _ ≤ (2 * m / (U + 1)) * (N : ℝ) := mul_le_mul_of_nonneg_right hApprox (by positivity)
      _ = _ := by ring
  have htail : |∑ d ∈ Finset.Ioc U N, f d| ≤ 2 * m * (N : ℝ) / (U + 1) := by
    change |∑ d ∈ Finset.Ioc U N, c d * ((N / d : ℕ) : ℝ)| ≤ _
    rw [leaf_divisor_floor_tail_task814]
    calc
      _ ≤ ∑ k ∈ Finset.Ioc 0 (N / (U + 1)), |∑ d ∈ Finset.Ioc U (N / k), c d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ioc 0 (N / (U + 1)), (2 * m) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa using leaf_weighted_prefix_interval_task814 c (fun _ => 1) hm hPrefix
          (fun _ => by norm_num) antitone_const U (N / k)
      _ = ((N / (U + 1) : ℕ) : ℝ) * (2 * m) := by simp [nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (U + 1)) * (2 * m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_div_le (m := N) (n := U + 1) (α := ℝ))
      _ = _ := by ring
  change |(∑ d ∈ Finset.Ioc 0 N, f d) - ℓ * (N : ℝ)| ≤ _
  rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le U) hUN,
    show (∑ d ∈ Finset.Ioc 0 U, f d) + (∑ d ∈ Finset.Ioc U N, f d) - ℓ * (N : ℝ) =
      ((∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)) + ((F - ℓ) * (N : ℝ)) +
        (∑ d ∈ Finset.Ioc U N, f d) by ring]
  calc
    _ ≤ |(∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)| + |(F - ℓ) * (N : ℝ)| +
          |∑ d ∈ Finset.Ioc U N, f d| := by
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (U : ℝ) + (2 * m * (N : ℝ) / (U + 1)) + (2 * m * (N : ℝ) / (U + 1)) :=
      add_le_add (add_le_add hhead hmain) htail
    _ = _ := by ring

/-- LEAF: Knapowski 1962 page 176, weights for a direct proof of the
interval estimate used in display 7.3. Class EASY. The difference of
reciprocals times the smaller square root is bounded by twice the
difference of reciprocal square roots.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_reciprocal_sqrt_step_task814 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (x⁻¹ - y⁻¹) * Real.sqrt x ≤ 2 * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by
  let r := Real.sqrt x
  let s := Real.sqrt y
  have hr : 0 < r := Real.sqrt_pos_of_pos hx
  have hrs : r ≤ s := Real.sqrt_le_sqrt hxy
  have hs : 0 < s := hr.trans_le hrs
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx.le
  have hs2 : s ^ 2 = y := Real.sq_sqrt (hx.le.trans hxy)
  change (x⁻¹ - y⁻¹) * r ≤ 2 * (r⁻¹ - s⁻¹)
  rw [← hr2, ← hs2]
  have hdiff : 0 ≤ r⁻¹ - s⁻¹ := sub_nonneg.mpr (inv_anti₀ hr hrs)
  have hscale : r * s⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    exact hrs
  calc
    _ = (r⁻¹ - s⁻¹) * (1 + r * s⁻¹) := by field_simp; ring
    _ ≤ (r⁻¹ - s⁻¹) * 2 := mul_le_mul_of_nonneg_left (by linarith) hdiff
    _ = _ := by ring

/-- LEAF: Knapowski 1962 page 176, the range in the sum used for display
7.3. Class MEDIUM. Partial summation converts a square root coefficient
error into an inverse square root error for a reciprocal window.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_reciprocal_sqrt_window_task814 (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |∑ i ∈ Finset.range (n + 1), c i| ≤ C * Real.sqrt n)
    {u v : ℕ} (hu : 0 < u) :
    |∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)| ≤ 4 * C / Real.sqrt u := by
  by_cases huv : u < v
  · let F (n : ℕ) := ∑ i ∈ Finset.range (n + 1), c i
    let w (n : ℕ) : ℝ := (n : ℝ)⁻¹
    let z (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
    have hw (n : ℕ) : 0 ≤ w n := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hz (n : ℕ) : 0 ≤ z n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hmono {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : z j ≤ z i :=
      inv_anti₀ (Real.sqrt_pos_of_pos (by exact_mod_cast hi))
        (Real.sqrt_le_sqrt (by exact_mod_cast hij))
    have hwz (n : ℕ) (hn : 0 < n) : w n * Real.sqrt n = z n := by
      let r := Real.sqrt (n : ℝ)
      have hr : 0 < r := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
      change (n : ℝ)⁻¹ * r = r⁻¹
      rw [show (n : ℝ) = r ^ 2 from (Real.sq_sqrt (Nat.cast_nonneg n)).symm]
      field_simp
    have hcut (p q : ℕ) (hqp : q ≤ p) (huq : u ≤ q) : |w p * F q| ≤ C * z u := by
      rw [abs_mul, abs_of_nonneg (hw p)]
      calc
        _ ≤ w p * (C * Real.sqrt q) := mul_le_mul_of_nonneg_left (hc q) (hw p)
        _ ≤ w p * (C * Real.sqrt p) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast hqp)) hC) (hw p)
        _ = C * z p := by rw [← hwz p (hu.trans_le (huq.trans hqp))]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono hu (huq.trans hqp)) hC
    have htel : ∑ i ∈ Finset.Ioc u (v - 1), (z i - z (i + 1)) = z (u + 1) - z v := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ v)]
      calc
        _ = -(∑ i ∈ Finset.Ico (u + 1) v, (z (i + 1) - z i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub _ (by omega), neg_sub]
    have hs : |∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F i| ≤ 2 * C * z u := calc
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), |(w (i + 1) - w i) * F i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), 2 * C * (z i - z (i + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi0 : 0 < (i : ℝ) := by exact_mod_cast hu.trans (Finset.mem_Ioc.mp hi).1
        have hi' : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
        have hw' : w (i + 1) ≤ w i := inv_anti₀ hi0 hi'
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hw'), neg_sub]
        calc
          _ ≤ (w i - w (i + 1)) * (C * Real.sqrt i) :=
            mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hw')
          _ = C * ((w i - w (i + 1)) * Real.sqrt i) := by ring
          _ ≤ C * (2 * (z i - z (i + 1))) :=
            mul_le_mul_of_nonneg_left (leaf_reciprocal_sqrt_step_task814 hi0 hi') hC
          _ = _ := by ring
      _ = 2 * C * (z (u + 1) - z v) := by rw [← Finset.mul_sum, htel]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (hz v)).trans (hmono hu (Nat.le_succ u))) (by positivity)
    have hparts := Finset.sum_Ioc_by_parts w c huv
    simp only [smul_eq_mul] at hparts
    have hsum : (∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)) = ∑ n ∈ Finset.Ioc u v, w n * c n :=
      Finset.sum_congr rfl fun n _ => by dsimp [w]; rw [div_eq_mul_inv, mul_comm]
    rw [hsum, hparts, div_eq_mul_inv]
    change |w v * F v - w (u + 1) * F u -
      ∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F i| ≤ 4 * C * z u
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hcut v v le_rfl huv.le)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hcut (u + 1) u (Nat.le_succ u) le_rfl)
    obtain ⟨h₄, h₅⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith only [h₀, h₃, h₅], by linarith only [h₁, h₂, h₄]⟩
  · have he : Finset.Ioc u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hn
      exact huv (h₀.trans_le h₁)
    rw [he, Finset.sum_empty, abs_zero]
    positivity

/-- LEAF: Knapowski 1962 pages 176 and 177, the logarithmic main term
for the divisor interval in display 7.3. Class EASY. A reciprocal
interval sum is bounded by the integral of the reciprocal.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_reciprocal_window_log_task814 {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    ∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹ ≤ Real.log v - Real.log u := by
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hu.trans_le huv
  have hUV : (u : ℝ) ≤ v := by exact_mod_cast huv
  calc
    _ = ∑ n ∈ Finset.Ico u v, ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_Ico_add' (fun (i : ℕ) => (i : ℝ)⁻¹) u v (c := 1),
        Finset.Ico_add_one_add_one_eq_Ioc]
    _ ≤ ∫ x in (u : ℝ)..(v : ℝ), x⁻¹ := (inv_antitoneOn_Icc_right hu0).sum_le_integral_Ico huv
    _ = _ := by
      rw [integral_inv, Real.log_div hv0.ne' hu0.ne']
      rw [Set.uIcc_of_le hUV]
      simp [not_le.mpr hu0]

/-- LEAF: Knapowski 1962 page 176, the divisor coefficients in the
estimate for display 7.3. Class MEDIUM. The unweighted sum has main term
the value at one times the cutoff, with a square root remainder.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_divisor_prefix_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) :
    |∑ n ∈ Finset.Ioc 0 N, knapA1129 χ n - (χ.LFunction 1).re * N| ≤
      5 * (m : ℝ) * Real.sqrt N := by
  let c (n : ℕ) := (χ (n : ZMod m)).re
  let U := N.sqrt
  let f : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else c n, by simp⟩
  have hf (n : ℕ) : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = knapA1129 χ n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d hd => by
      simp [f, c, (Nat.pos_of_mem_divisors hd).ne']
  have hconv : ∑ n ∈ Finset.Ioc 0 N, knapA1129 χ n =
      ∑ d ∈ Finset.Ioc 0 N, c d * ((N / d : ℕ) : ℝ) := by
    simp_rw [← hf]
    rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
    exact Finset.sum_congr rfl fun d hd => by simp [f, (Finset.mem_Ioc.mp hd).1.ne']
  have happrox := leaf_character_L_one_approx_task814 χ hχ U
  have hIcc : Finset.Icc 1 U = Finset.Ioc 0 U := Finset.Icc_add_one_left_eq_Ioc 0 U
  rw [hIcc] at happrox
  have hcoeff (n : ℕ) : |c n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hfloor := leaf_divisor_floor_prefix_task814 c (Nat.sqrt_le_self N) (Nat.cast_nonneg m)
    hcoeff (leaf_character_prefix_bound_task814 χ hχ) happrox
  have hU₂ : (U : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (show U ^ 2 ≤ N by simpa [U, pow_two] using Nat.sqrt_le N)
  have hU₂' : (N : ℝ) ≤ ((U : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show N ≤ (U + 1) ^ 2 by simpa [U, pow_two] using (Nat.lt_succ_sqrt N).le)
  have hlow : (U : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (Nat.cast_nonneg U) (Nat.cast_nonneg N)).2 hU₂
  have hhigh : Real.sqrt (N : ℝ) ≤ (U : ℝ) + 1 := (Real.sqrt_le_left (by positivity)).2 hU₂'
  have hquot : (N : ℝ) / (U + 1) ≤ Real.sqrt N := by
    rw [div_le_iff₀ (by positivity : 0 < (U : ℝ) + 1)]
    calc
      (N : ℝ) = Real.sqrt N * Real.sqrt N := by rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg N)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg _)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [hconv]
  calc
    _ ≤ (U : ℝ) + 4 * (m : ℝ) * (N : ℝ) / (U + 1) := hfloor
    _ = (U : ℝ) + (4 * (m : ℝ)) * ((N : ℝ) / (U + 1)) := by ring
    _ ≤ Real.sqrt N + 4 * (m : ℝ) * Real.sqrt N :=
      add_le_add hlow (mul_le_mul_of_nonneg_left hquot (by positivity))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg (N : ℝ))]

/-- LEAF: Knapowski 1962 pages 176 and 177, the interval estimate in
display 7.3. Class MEDIUM. A direct proof uses the unweighted divisor
prefix estimate and partial summation on the interval.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_window_direct_task814 :
    ∃ B : ℝ, 0 < B ∧
      ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {a b X : ℝ},
        χ ≠ 1 → χ * χ = 1 → 6 ≤ a → a ≤ b → 3 ≤ X → (m : ℝ) ≤ X →
        ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ n / n ≤
          max (χ.LFunction 1).re 0 * ((b + 2) * Real.log X) + B / X := by
  refine ⟨20, by norm_num, ?_⟩
  intro m hm χ a b X hχ _ ha hab hX hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  let u := ⌈X ^ a⌉₊ - 1
  let v := ⌊X ^ (b + 2)⌋₊
  obtain ⟨hceil, hu5, huvR⟩ := leaf_display73_cutoffs_task814 ha hab hX
  have huv : u ≤ v := Nat.le_floor huvR
  have hu1 : (1 : ℝ) ≤ u := (one_le_pow₀ hX1).trans hu5
  have hu : 0 < u := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hu1)
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hu.trans_le huv
  let ℓ := (χ.LFunction 1).re
  let c (n : ℕ) : ℝ := if n = 0 then 0 else knapA1129 χ n - ℓ
  have hprefix (N : ℕ) : |∑ i ∈ Finset.range (N + 1), c i| ≤ (5 * (m : ℝ)) * Real.sqrt N := by
    have he : ∑ i ∈ Finset.range (N + 1), c i = (∑ i ∈ Finset.Ioc 0 N, knapA1129 χ i) - ℓ * N := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
        Finset.sum_insert (by simp), show c 0 = 0 by simp [c], zero_add, Finset.Icc_add_one_left_eq_Ioc]
      calc
        _ = ∑ i ∈ Finset.Ioc 0 N, (knapA1129 χ i - ℓ) :=
          Finset.sum_congr rfl fun i hi => by simp [c, (Finset.mem_Ioc.mp hi).1.ne']
        _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
    rw [he]
    exact leaf_knapowski_divisor_prefix_task814 χ hχ N
  have hSqrt : X ^ 2 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg u)]
    calc
      (X ^ 2) ^ 2 = X ^ (4 : ℕ) := by ring
      _ ≤ X ^ (5 : ℕ) := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ _ := hu5
  have herr : |∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)| ≤ 20 / X := calc
    _ ≤ 4 * (5 * (m : ℝ)) / Real.sqrt u := leaf_reciprocal_sqrt_window_task814 c (by positivity) hprefix hu
    _ = (20 * (m : ℝ)) / Real.sqrt u := by ring
    _ ≤ (20 * X) / (X ^ 2) := by gcongr
    _ = _ := by field_simp
  have hlogv : Real.log (v : ℝ) ≤ (b + 2) * Real.log X := by
    rw [← Real.log_rpow hX0]
    exact Real.log_le_log hv0 (Nat.floor_le (by positivity))
  have hH : (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) ≤ (b + 2) * Real.log X := by
    have hlogu := Real.log_nonneg hu1
    linarith only [leaf_reciprocal_window_log_task814 hu huv, hlogv, hlogu]
  have hmain : ℓ * (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) ≤ max ℓ 0 * ((b + 2) * Real.log X) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => by positivity)).trans
      (mul_le_mul_of_nonneg_left hH (le_max_right _ _))
  change ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ v, knapA1129 χ n / n ≤ max ℓ 0 * ((b + 2) * Real.log X) + 20 / X
  rw [hceil, Finset.Icc_add_one_left_eq_Ioc]
  have he : ∑ n ∈ Finset.Ioc u v, knapA1129 χ n / n =
      (∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)) + ℓ * (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := (hu.trans (Finset.mem_Ioc.mp hn).1).ne'
    simp [c, hn0, div_eq_mul_inv]
    ring
  linarith only [he, hmain, (abs_le.mp herr).2]

/-- LEAF: Knapowski 1962 pages 176 and 177, the interval estimate used in
display 7.3. Class MEDIUM. Subtract the prefix estimates at the upper bound
and the last integer below the lower bound. CONDITIONAL ON the divisor sum
formula cited to Prachar, Primzahlverteilung, page 362.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_window_task814 (hPrachar : type_of% @leaf_d72_prachar362_1129) :
    type_of% @leaf_display73_window_direct_task814 := by
  obtain ⟨C, c₃₇, hC, hF⟩ := hPrachar
  refine ⟨20 * C, by positivity, ?_⟩
  intro m hm χ a b X hχ hq ha hab hX hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  let u := ⌈X ^ a⌉₊ - 1
  let v : ℝ := X ^ (b + 2)
  obtain ⟨hceil, hu5, huv⟩ := leaf_display73_cutoffs_task814 ha hab hX
  have hv5 : X ^ (5 : ℕ) ≤ v := hu5.trans huv
  have hX5 : 2 ≤ X ^ (5 : ℕ) := by
    calc
      2 ≤ (3 : ℝ) ^ (5 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX 5
  have huV : u ≤ ⌊v⌋₊ := Nat.le_floor huv
  have hu0 : 0 < (u : ℝ) := by linarith
  have hd : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlogv : Real.log v = (b + 2) * Real.log X := Real.log_rpow hX0 _
  let ℓ := (χ.LFunction 1).re
  let D := ℓ * c₃₇ + (deriv χ.LFunction 1).re
  have hcenter (t : ℝ) :
      (χ.LFunction 1 * ((Real.log t + c₃₇ : ℝ) : ℂ) + deriv χ.LFunction 1).re =
        ℓ * Real.log t + D := by
    rw [Complex.add_re, Complex.re_mul_ofReal]
    dsimp only [D, ℓ]
    ring
  have h₀ := hF m hm χ hχ hq (u : ℝ) (hX5.trans hu5)
  have h₁ := hF m hm χ hχ hq v (hX5.trans hv5)
  rw [Nat.floor_natCast, hcenter] at h₀
  rw [hcenter] at h₁
  have hinterval := leaf_display73_difference_task814
    (fun n : ℕ => knapA1129 χ n / n) huV hd h₀ h₁
  have hE₀ := leaf_display73_endpoint_error_task814 hC.le hmX hX1 hu5
  have hE₁ := leaf_display73_endpoint_error_task814 hC.le hmX hX1 hv5
  have hmain : max ℓ 0 * (Real.log v - Real.log u) ≤
      max ℓ 0 * ((b + 2) * Real.log X) := by
    rw [hlogv]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hlogu) (le_max_right _ _)
  change ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊v⌋₊, knapA1129 χ n / n ≤
    max ℓ 0 * ((b + 2) * Real.log X) + 20 * C / X
  rw [hceil, Finset.Icc_add_one_left_eq_Ioc]
  linarith only [hinterval, hmain, hE₀, hE₁,
    show 20 * C / X = 10 * C / X + 10 * C / X by ring]

open scoped ComplexOrder Topology in
/-- LEAF: Knapowski 1962 page 176, the nonnegative divisor coefficients,
and page 177, their Dirichlet series and the main term in display 7.3.
Class MEDIUM. The value at one has nonnegative real part by continuity
from the positive series to the right of one.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_L_nonneg_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (hq : χ * χ = 1) :
    0 ≤ (χ.LFunction 1).re := by
  have habscissa : LSeries.abscissaOfAbsConv (fun n => (knapA1129 χ n : ℂ)) ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
    intro y hy
    exact knapA_summable1129 χ hq (by simpa using hy)
  have hright (x : ℝ) (hx : 1 < x) : 0 ≤ (χ.LFunction (x : ℂ)).re := by
    have hpos : 0 < LSeries (fun n => (knapA1129 χ n : ℂ)) (x : ℂ) := by
      apply LSeries.positive
      · intro n
        exact Complex.zero_le_real.mpr (knapA_nonneg1129 χ hq n)
      · simp [knapA_one1129]
      · exact habscissa.trans_lt (by exact_mod_cast hx)
    rw [knapA_LSeries1129 χ hq (show 1 < (x : ℂ).re by simpa using hx)] at hpos
    have hRe := (Complex.lt_def.mp hpos).1
    rw [Complex.zero_re, Complex.mul_re, riemannZeta_im_eq_zero_of_one_lt hx,
      zero_mul, sub_zero] at hRe
    exact (pos_of_mul_pos_right hRe (riemannZeta_re_pos_of_one_lt hx).le).le
  have hcont : ContinuousAt (fun x : ℝ => (χ.LFunction (x : ℂ)).re) 1 := by
    have hL : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
    have hReal : ContinuousAt Complex.ofReal (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hL.comp hReal)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hev : ∀ᶠ x : ℝ in 𝓝[Set.Ioi 1] 1, 0 ≤ (χ.LFunction (x : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with x hx
    exact hright x hx
  simpa using ge_of_tendsto hlim hev

/-- LEAF: Knapowski 1962 page 176, the counting bound, and page 177, display
7.3. Class MEDIUM. Absorb the coefficients of the interval estimate into
an increase in the exponential decay constant.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display73_of_window_task814 {S P T ℓ B Q b X c₈ c₃₆ lam : ℝ}
    (hS : 0 < S) (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hX : 0 < X) (hlog : 1 ≤ Real.log X) (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam)
    (hcount : S * P ≤ Q * T)
    (hwindow : T ≤ ℓ * ((b + 2) * Real.log X) + B / X)
    (hP : Real.exp (-(c₃₆ * lam)) < P) :
    S / Real.log X * Real.exp (-((c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈) * lam)) <
      ℓ + 1 / X := by
  let L := Real.log X
  let A := max (b + 2) B
  let D := max 1 (Q * A)
  have hL : 0 < L := by dsimp [L]; linarith
  have hA : 0 ≤ A := hB.trans (le_max_right _ _)
  have hD : 1 ≤ D := le_max_left _ _
  have hsum : 0 ≤ L * (ℓ + 1 / X) := by positivity
  have hℓ' : ℓ * ((b + 2) * L) ≤ A * (L * ℓ) := by
    calc
      _ = (b + 2) * (L * ℓ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hB' : B / X ≤ A * (L * (1 / X)) := by
    calc
      B / X = B * (1 / X) := by ring
      _ ≤ A * (1 / X) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hlog) hA
  have hT : T ≤ A * (L * (ℓ + 1 / X)) := by
    calc
      _ ≤ ℓ * ((b + 2) * L) + B / X := hwindow
      _ ≤ A * (L * ℓ) + A * (L * (1 / X)) := add_le_add hℓ' hB'
      _ = _ := by ring
  have hmain : S * Real.exp (-(c₃₆ * lam)) < D * (L * (ℓ + 1 / X)) := calc
    _ < S * P := mul_lt_mul_of_pos_left hP hS
    _ ≤ Q * T := hcount
    _ ≤ Q * (A * (L * (ℓ + 1 / X))) := mul_le_mul_of_nonneg_left hT hQ
    _ = (Q * A) * (L * (ℓ + 1 / X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsum
  let E := Real.exp (-((c₃₆ + Real.log D / c₈) * lam))
  have hshift : E * D ≤ Real.exp (-(c₃₆ * lam)) := exp_shift1129 hc₈ hlam hD
  have hprod : D * (S * E) < D * (L * (ℓ + 1 / X)) := calc
    _ = S * (E * D) := by ring
    _ ≤ S * Real.exp (-(c₃₆ * lam)) := mul_le_mul_of_nonneg_left hshift hS.le
    _ < _ := hmain
  change S / L * E < ℓ + 1 / X
  calc
    _ = (S * E) / L := by ring
    _ < _ := (div_lt_iff₀ hL).2
      (by simpa [mul_comm L] using lt_of_mul_lt_mul_left hprod (by linarith))

/-- LEAF: Knapowski 1962 page 177, the inequality after display 8.2.
Class MEDIUM. Use the estimate for the residue and the two bounds on the
weighted sum and retain the error of order `X ^ (-1 / 2 : ℝ)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_display81_residue_upper_task814 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ha0 : a 0 = 0) {X β ℓ C c₃₉ : ℝ}
    (hX : 1 ≤ X) (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hsmall : (1 - β) * Real.log X ≤ 1)
    (hℓ : 0 ≤ ℓ) (hc₃₉ : 0 ≤ c₃₉)
    (hsum : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-β) *
      Real.exp (-(X ^ (-3 / 2 : ℝ) * n))))
    (htail : ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
      a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤ c₃₉ / X)
    (hresidue : |∑' n : ℕ, a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
      (X ^ (-3 / 2 : ℝ)) ^ (β - 1) * Real.Gamma (1 - β) * ℓ| ≤ C * X ^ (-1 / 2 : ℝ)) :
    ℓ ≤ 4 / 3 * (1 - β) *
      (Real.exp 2 * (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, a n / n) + (c₃₉ + C) * X ^ (-1 / 2 : ℝ)) := by
  have hX0 : 0 < X := by positivity
  have hδ : 0 < 1 - β := sub_pos.mpr hβ1
  let f : ℕ → ℝ := fun n => a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))
  let H := Finset.Icc 1 ⌊X ^ 2⌋₊
  let S := ∑ n ∈ H, a n / n
  have hcut : ∑' n : ↥((↑H : Set ℕ)ᶜ), f n = ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then f n else 0) := by
    rw [_root_.tsum_subtype]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst n
      simp [Set.indicator_apply, f, ha0]
    · have hn1 : 1 ≤ n := by omega
      have htest : n ∈ (↑H : Set ℕ)ᶜ ↔ X ^ 2 < (n : ℝ) := by
        change n ∉ Finset.Icc 1 ⌊X ^ 2⌋₊ ↔ _
        simp only [Finset.mem_Icc, hn1, true_and, not_le, Nat.floor_lt (sq_nonneg X)]
      simp only [Set.indicator_apply, htest]
  have hsplit := (show Summable f from hsum).sum_add_tsum_compl (s := H)
  rw [hcut] at hsplit
  change (∑' n : ℕ, if X ^ 2 < (n : ℝ) then f n else 0) ≤ c₃₉ / X at htail
  have hhead : ∑ n ∈ H, f n ≤ S * Real.exp 2 :=
    leaf_display82_head_task814 a ha hX hβ1.le hsmall
  have hInv : 1 / X ≤ X ^ (-1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    simpa only [Real.rpow_neg_one, one_div] using h
  have htail' : c₃₉ / X ≤ c₃₉ * X ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hInv hc₃₉
  have hM : (X ^ (-3 / 2 : ℝ)) ^ (β - 1) * Real.Gamma (1 - β) * ℓ ≤
      Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ) := by
    have hlow := (abs_le.mp hresidue).1
    change -(C * X ^ (-1 / 2 : ℝ)) ≤ (∑' n, f n) - _ at hlow
    linarith only [hlow, hsplit, htail, htail', hhead,
      show (c₃₉ + C) * X ^ (-1 / 2 : ℝ) = c₃₉ * X ^ (-1 / 2 : ℝ) + C * X ^ (-1 / 2 : ℝ) by ring,
      mul_comm S (Real.exp 2)]
  have hY : 1 ≤ (X ^ (-3 / 2 : ℝ)) ^ (β - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)) (by linarith)
  have hGamma : 3 / (4 * (1 - β)) ≤ Real.Gamma (1 - β) :=
    gamma_lower1129 hδ (by linarith)
  have hG : 3 / (4 * (1 - β)) * ℓ ≤
      Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ) := by
    apply le_trans _ hM
    apply mul_le_mul_of_nonneg_right _ hℓ
    calc
      3 / (4 * (1 - β)) ≤ Real.Gamma (1 - β) := hGamma
      _ ≤ _ := le_mul_of_one_le_left (Real.Gamma_pos_of_pos hδ).le hY
  change ℓ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ))
  calc
    ℓ = (4 / 3 * (1 - β)) * (3 / (4 * (1 - β)) * ℓ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

/-- Knapowski 1962 page 176 display 7.2 and page 169 display 2.1,
as concluded on page 177.
The closed counting and contour proofs reduce the sealed declaration to the
uniform divisor interval bound used in display 7.3.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display72_to_21_of_window_task814
    (hWindow : type_of% @leaf_display73_window_direct_task814) :
    type_of% @leaf_knapowski_display72_to_21_1129 := by
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  obtain ⟨B, hB, hWindow⟩ := hWindow
  obtain ⟨K₁, hCount⟩ := leaf_d72_count_1129 a b ha hab
  obtain ⟨C, K₂, hC, hMellin⟩ := display81_of_leaves1129 leaf_d72_mellin_1129
    leaf_d72_contour_shift_1129 leaf_d72_shifted_bound_1129
  obtain ⟨c₃₉, K₃, hc₃₉, hTail⟩ := leaf_d72_tail82_1129
  obtain ⟨c₅, hc₅, hPage⟩ := page_real_zero_lower1129
  let Q := 2 * ((b + 2) / a)
  let c₃₈ := c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈
  let D := 4 / 3 * (Real.exp 2 + c₃₉ + C)
  let K : ℝ := max 3 (max K₁ (max K₂ K₃))
  have hQ : 0 ≤ Q := by
    have ha₀ : 0 < a := by linarith
    have hb₀ : 0 < b + 2 := by linarith
    dsimp [Q]
    positivity
  have hc₃₈ : 0 < c₃₈ := add_pos_of_pos_of_nonneg hc₃₆
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) hc₈.le)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₅ : 0 < D + 1 / c₅ := by positivity
  refine ⟨min (1 / 4) (1 / (D + 1 / c₅)), c₃₈, K,
    lt_min (by norm_num) (by positivity), hc₃₈, ?_⟩
  intro m hm0 χ β hKm hβ1 hχ hq hzero X lam hmX hlam hP
  let _ : NeZero m := hm0
  have hKX := hKm.trans hmX
  have hm3 : (3 : ℝ) ≤ m := (le_max_left _ _).trans hKm
  have hX3 := hm3.trans hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith only [Real.exp_one_lt_d9, hX3]
  let E := Real.exp (-(c₃₈ * lam))
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := by
    dsimp only [E]
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hc₃₈ (hc₈.trans_le hlam))
  have hsmallE : min (1 / 4 : ℝ) (1 / (D + 1 / c₅)) * E < 1 / 4 := calc
    _ ≤ (1 / 4 : ℝ) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
    _ < (1 / 4 : ℝ) * 1 := mul_lt_mul_of_pos_left hE1 (by norm_num)
    _ = _ := by ring
  change min (1 / 4 : ℝ) (1 / (D + 1 / c₅)) * E < (1 - β) * Real.log X
  by_cases hβ : β < 3 / 4
  · have hg : 1 / 4 < 1 - β := by linarith
    exact hsmallE.trans (hg.trans_le (le_mul_of_one_le_right (sub_nonneg.mpr hβ1.le) hlog))
  by_cases hs : (1 - β) * Real.log X ≤ 1
  · have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hKX
    have hK₂ : K₂ ≤ (m : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hKm
    have hK₃ : K₃ ≤ X :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hKX
    let S := ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ n / n
    let ℓ := (χ.LFunction 1).re
    have hS : 1 ≤ S := by
      have h1 : 1 ∈ Finset.Icc 1 ⌊X ^ 2⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
        exact_mod_cast one_le_pow₀ (n := 2) hX1
      have hSum := Finset.single_le_sum (f := fun n : ℕ => knapA1129 χ n / n)
        (fun n _ => div_nonneg (knapA_nonneg1129 χ hq n) (Nat.cast_nonneg n)) h1
      simpa [S, knapA_one1129] using hSum
    have hℓ : 0 ≤ ℓ := leaf_display73_L_nonneg_task814 χ hχ hq
    have hwindow := hWindow χ hχ hq ha hab hX3 hmX
    rw [max_eq_left hℓ] at hwindow
    have h73 : S / Real.log X * E < ℓ + 1 / X :=
      leaf_display73_of_window_task814 (by linarith) hℓ hB.le hQ hX0 hlog hc₈ hlam
        (hCount m hm0 χ hq X hK₁) hwindow hP
    obtain ⟨hsum, htail⟩ := hTail m hm0 χ β hq (by linarith) X hK₃
    have hresidue := hMellin m hm0 χ β hK₂ hχ hq (le_of_not_gt hβ) hβ1 hzero X hmX
    have hL₁ := leaf_display81_residue_upper_task814 (knapA1129 χ) (knapA_nonneg1129 χ hq)
      (knapA_zero1129 χ) hX1 (le_of_not_gt hβ) hβ1 hs hℓ hc₃₉.le hsum htail hresidue
    have herror : X ^ (-1 / 2 : ℝ) ≤ S :=
      (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)).trans hS
    have hL : ℓ ≤ D * (1 - β) * S := calc
      _ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ)) := hL₁
      _ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * S) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left herror (add_nonneg hc₃₉.le hC.le)))
          (by positivity)
      _ = _ := by dsimp only [D]; ring
    have hPageX : c₅ / X ≤ 1 - β :=
      (div_le_div_of_nonneg_left hc₅.le (by linarith) hmX).trans (hPage m hm0 χ β hχ hβ1 hzero)
    have hmain := leaf_display21_absorb_task814 hS hc₅ (sub_nonneg.mpr hβ1.le) hX0
      (by linarith) hPageX h73 hL
    calc
      _ ≤ (1 / (D + 1 / c₅)) * E := mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le
      _ < (1 / (D + 1 / c₅)) * ((D + 1 / c₅) * ((1 - β) * Real.log X)) :=
        mul_lt_mul_of_pos_left hmain (by positivity)
      _ = _ := by field_simp
  · linarith only [hsmallE, lt_of_not_ge hs]

/-- Knapowski 1962 pages 176 and 177. The exact type of the sealed parent
follows from the route leaves. CONDITIONAL ON the divisor sum formula cited
to Prachar, Primzahlverteilung, page 362.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display72_to_21_of_prachar_task814 (hPrachar : type_of% @leaf_d72_prachar362_1129) :
    type_of% @leaf_knapowski_display72_to_21_1129 :=
  display72_to_21_of_window_task814 (leaf_display73_window_task814 hPrachar)

/-- Knapowski 1962 page 176 display 7.2 and page 169 display 2.1,
as concluded on page 177.
The direct interval proof and the checked Mellin estimate give the exact
proposition of the sealed parent.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_display72_to_21_proved_task814 :
    type_of% @leaf_knapowski_display72_to_21_1129 :=
  display72_to_21_of_window_task814 leaf_display73_window_direct_task814

/-- Knapowski 1962 pages 176 and 177, sections 7 and 8. Combine the two
proved section 7 bounds with the direct proof from display 7.2 to display
2.1. The conclusion has the exact type of the sealed sections leaf.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_sections7to8_proved_task814 :
    type_of% @leaf_knapowski_sections7to8_1129 :=
  knapowski_sections7to8_of_pieces1129 leaf_knapowski_c35_1129 leaf_knapowski_ramified_1129
    leaf_knapowski_display72_to_21_proved_task814

/-- LEAF: Knapowski 1962 page 176, the product formula immediately after
display 7.2. Class EASY. Each prime contributes the character values from
exponent zero through its exponent in the integer.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_divisor_product_task814 {m : ℕ} (χ : DirichletCharacter ℂ m)
    (hq : χ * χ = 1) {n : ℕ} (hn : 0 < n) :
    (knapA1129 χ n : ℂ) = ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
      χ ((p ^ j : ℕ) : ZMod m) := by
  have hA : (knapA1129 χ n : ℂ) = χ.zetaMul n := by
    rw [knapA_cast1129 χ hq, DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl fun d hd => by
      simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
  rw [hA, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    (DirichletCharacter.isMultiplicative_zetaMul χ) hn.ne']
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  change χ.zetaMul (p ^ n.factorization p) = _
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hprime]
  exact Finset.sum_congr rfl fun j _ => by
    simp [toArithmeticFunction, hprime.ne_zero]

/-- LEAF: Knapowski 1962 page 177 display 7.3. Class MEDIUM.
The divisor interval estimate and the counting bound give the strict
estimate for the real L value at one.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_display73_task814 {a b c₈ c₃₆ : ℝ}
    (ha : 6 ≤ a) (hab : a ≤ b) (hc₈ : 0 < c₈) (hc₃₆ : 0 < c₃₆) :
    ∃ c₃₈ K : ℝ, 0 < c₃₈ ∧
      ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {X lam : ℝ},
        χ ≠ 1 → χ * χ = 1 → K ≤ X → (m : ℝ) ≤ X → c₈ ≤ lam →
        Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ a b X →
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ n / n) / Real.log X *
          Real.exp (-(c₃₈ * lam)) < (χ.LFunction 1).re + 1 / X := by
  obtain ⟨B, hB, hWindow⟩ := leaf_display73_window_direct_task814
  obtain ⟨K, hCount⟩ := leaf_d72_count_1129 a b ha hab
  let Q := 2 * ((b + 2) / a)
  let c₃₈ := c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈
  have hc₃₈ : 0 < c₃₈ := add_pos_of_pos_of_nonneg hc₃₆
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) hc₈.le)
  refine ⟨c₃₈, max K 3, hc₃₈, ?_⟩
  intro m hm χ X lam hχ hq hKX hmX hlam hP
  have hX3 := (le_max_right K 3).trans hKX
  have hX0 : 0 < X := by linarith
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith only [Real.exp_one_lt_d9, hX3]
  have hQ : 0 ≤ Q := by
    have ha₀ : 0 < a := by linarith
    have hb₀ : 0 < b + 2 := by linarith
    dsimp [Q]
    positivity
  have h1 : 1 ∈ Finset.Icc 1 ⌊X ^ 2⌋₊ := by
    refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
    exact_mod_cast (one_le_pow₀ (n := 2) (show 1 ≤ X by linarith))
  have hS := Finset.single_le_sum (f := fun n : ℕ => knapA1129 χ n / n)
    (fun n _ => div_nonneg (knapA_nonneg1129 χ hq n) (Nat.cast_nonneg n)) h1
  rw [knapA_one1129] at hS
  norm_num at hS
  have hℓ := leaf_display73_L_nonneg_task814 χ hχ hq
  have hwindow := hWindow χ hχ hq ha hab hX3 hmX
  rw [max_eq_left hℓ] at hwindow
  exact leaf_display73_of_window_task814 (by linarith) hℓ hB.le hQ hX0 hlog hc₈ hlam
    (hCount m hm χ hq X ((le_max_left K 3).trans hKX)) hwindow hP

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

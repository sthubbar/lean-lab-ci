/-
AI wrote this Lean code, Claude, ROUTE BURST S70, burst-20261122, unit ep2022_split.
Split of the LEAF `ProgressionS63.ep2022_theorem1`, Ernvall-Hytonen and Palojarvi,
arXiv 2003.01925v4, Theorem 1 p. 2, along the paper's own proof in Section 4, pp. 40 to 46:
* `thm3`, LEAF HARD: Theorem 3 p. 3, the GRH bound for psi of x, q, a; the analytic core.
* `lemma31`, LEAF MEDIUM: Lemma 31 pp. 40 to 41, the integral estimate of S from the
  Theorem 3 bound, a real analysis step.
* `display_50_53`, LEAF MEDIUM: the partial summation identities (50) and (53) p. 44.
* `display_51`, `display_52`, LEAF MEDIUM: the bounds (51) and (52) p. 44 from
  Rosser-Schoenfeld 1962 Theorem 13, psi minus theta below 1.42620 sqrt x.
* `final_combination`, LEAF MEDIUM: the simplification on pp. 45 to 46 with Lemmas 11
  and 32, a pure inequality between explicit functions of x and q.
* `ep2022_theorem1_of_leaves`, PROVED: the triangle inequality assembling them into the
  exact statement of `ProgressionS63.ep2022_theorem1`.
The constants were read on the rendered pages 3, 40, 41 and 44 of the arXiv PDF. Note the
term `x^(1/4) log log √x` of Lemma 31, which the text extraction drops to `log log x`.
A Python check of `final_combination` over q from 3 to 10^40 and x/q from 1 to 10^80 found
slack at least 154.
Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.ChenThresholdGRH
import LeanLab.Common.PsiTheta.Discharge1315

namespace LeanLab.BS2022GRH.ProgressionEPS70
open Real Finset Classical ChenThresholdGRH
noncomputable section

/-- psi of x, q, a of EP2022 p. 44: the sum of the von Mangoldt function over
`n ≤ x` with `n ≡ a mod q`. -/
def psiAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.vonMangoldt n : ℝ)

/-- theta of x, q, a of EP2022 p. 44: the sum of `log p` over primes `p ≤ x`,
`p ≡ a mod q`. -/
def thetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q), log p

/-- `R₁(q)` of EP2022 Theorem 3 p. 3, three cases of q. -/
def R1 (q : ℕ) : ℝ :=
  if (q : ℝ) < 4 * 10 ^ 5 then
    0.014 * √(q : ℝ) * log q + 0.034 * √(q : ℝ) + 3.679 * log q + 263.886
  else if (q : ℝ) < 10 ^ 29 then 1.858 * log q ^ 2 + 3.679 * log q + 104.626
  else (0.297 * log (log q) + 0.603) * log q ^ 2 + 3.679 * log q + 104.626

/-- The right side of EP2022 Theorem 3 p. 3. -/
def thm3RHS (q : ℕ) (x : ℝ) : ℝ :=
  (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x ^ 2
  + (0.184 * log q + 8.250) * √x * log x
  + (5.314 * log q + 124.318) * √x
  + (5.048 * log q ^ 2 + 109.573 * log q + 725.316) * √x / log x
  + (2.015 * log q + 0.5) * log x + R1 q

/-- The right side of EP2022 Lemma 31 pp. 40 to 41. -/
def lemma31RHS (q : ℕ) (x : ℝ) : ℝ :=
  (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x
  + (0.184 * log q + 8.396) * √x
  + (6.05 * log q + 157.318) * √x / log x
  + (5.048 * log q ^ 2 + 152.085 * log q + 1719.86) * √x / log x ^ 2
  + (0.184 * log q + 8.250) * x ^ ((1 : ℝ) / 4) * log (log √x)
  + (5.254 * log q ^ 2 + 121.765 * log q + 937.202) * x ^ ((1 : ℝ) / 4)
  - (11.364 * log q + 281.636) * x ^ ((1 : ℝ) / 4) / log x
  - (10.096 * log q ^ 2 + 261.658 * log q + 2445.176) * x ^ ((1 : ℝ) / 4) / log x ^ 2
  + (80.768 * log q ^ 2 + 1753.168 * log q + 11605.056) * x ^ ((1 : ℝ) / 4) / log x ^ 3
      * (x ^ ((1 : ℝ) / 4) - 1)
  + (2.015 * log q + 0.5) * log (log x) + 2.754 * log q + 0.534 + R1 q / log 2

/-- The right side of EP2022 display (52) p. 44. -/
def display52RHS (x : ℝ) : ℝ :=
  11.4096 * √x / log x ^ 2 + 1.4262 * x ^ ((1 : ℝ) / 4) / log 2
  - 2.8524 * x ^ ((1 : ℝ) / 4) / log x - 11.4096 * x ^ ((1 : ℝ) / 4) / log x ^ 2

namespace Thm3Aux

/-- PROVED: `psiAP` is nonnegative. -/
theorem psiAP_nonneg (q a : ℕ) (x : ℝ) : 0 ≤ psiAP q a x :=
  sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- PROVED: `psiAP q a x ≤ ψ x`, dropping the congruence condition. -/
theorem psiAP_le_psi (q a : ℕ) (x : ℝ) : psiAP q a x ≤ Chebyshev.psi x := by
  unfold psiAP
  rw [Chebyshev.psi]
  calc _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by
        congr 1

/-- PROVED: `R₁(q) > 0` for `q ≥ 3`. -/
theorem R1_pos (q : ℕ) (hq : 3 ≤ q) : 0 < R1 q := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 1 < log (q : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hllq : 0 < log (log (q : ℝ)) := Real.log_pos hlq
  have hs : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  unfold R1
  split_ifs
  · nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ log q)]
  · nlinarith
  · nlinarith [mul_pos hllq (by nlinarith : (0 : ℝ) < log q ^ 2)]

/-- PROVED: `124.318 √x < thm3RHS q x` for `q ≥ 3`, `x ≥ 2`; every term is nonnegative. -/
theorem rhs_gt (q : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x) : 124.318 * √x < thm3RHS q x := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ log (q : ℝ) := Real.log_nonneg (by linarith)
  have hlx : 0 < log x := Real.log_pos (by linarith)
  have hsx : 0 ≤ √x := Real.sqrt_nonneg _
  have hR := R1_pos q hq
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have t1 : 0 ≤ (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x ^ 2 := by
    have := Real.pi_pos
    positivity
  have t2 : 0 ≤ (0.184 * log q + 8.250) * √x * log x :=
    mul_nonneg (mul_nonneg (by linarith) hsx) hlx.le
  have t3 : 124.318 * √x ≤ (5.314 * log q + 124.318) * √x :=
    mul_le_mul_of_nonneg_right (by linarith) hsx
  have t4 : 0 ≤ (5.048 * log q ^ 2 + 109.573 * log q + 725.316) * √x / log x :=
    div_nonneg (mul_nonneg (by positivity) hsx) hlx.le
  have t5 : 0 ≤ (2.015 * log q + 0.5) * log x := mul_nonneg (by linarith) hlx.le
  unfold thm3RHS
  linarith

/-- PROVED: Theorem 3 on the range `2 ≤ x < 10001`, unconditionally, from
`ψ(t) ≤ t log 3` there. -/
theorem thm3_small (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x) (hx' : x < 10001) :
    |psiAP q a x - x / (q.totient : ℝ)| < thm3RHS q x := by
  have hR := rhs_gt q x hq hx
  have hψ := LeanLab.Common.PsiTheta.psi_le_log3_mul (by linarith : (0 : ℝ) ≤ x) hx'
  have hl3 := LeanLab.Common.PsiTheta.log_three_lt
  have hA := psiAP_le_psi q a x
  have hA0 := psiAP_nonneg q a x
  have hphi : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hB : x / (q.totient : ℝ) ≤ x := div_le_self (by linarith) hphi
  have hB0 : 0 ≤ x / (q.totient : ℝ) := div_nonneg (by linarith) (by linarith)
  have hsx : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg _
  have hs1 : √x < 100.01 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hx1 : x ≤ 100.01 * √x := by nlinarith
  have hψ' : Chebyshev.psi x ≤ 1.11 * x := by nlinarith
  rw [abs_sub_lt_iff]
  constructor <;> nlinarith

end Thm3Aux

/-- The defining sum on EP2022 p. 12 has at most one term when `x < q`. -/
theorem psiAP_le_log_of_lt_modulus_t13181 (q a : ℕ) (x : ℝ)
    (hx : 2 ≤ x) (hqx : x < (q : ℝ)) : psiAP q a x ≤ log x := by
  let s := (Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)
  have hmem : ∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ x ∧ n < q := by
    intro n hn
    obtain ⟨hn, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hnx : (n : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hn2) (Nat.floor_le (by linarith))
    exact ⟨hn1, hnx, by exact_mod_cast (lt_of_le_of_lt hnx hqx)⟩
  have hcard : s.card ≤ 1 := Finset.card_le_one.mpr (by
    intro n hn m hm
    have hna := (Finset.mem_filter.mp hn).2
    have hma := (Finset.mem_filter.mp hm).2
    rw [Nat.mod_eq_of_lt (hmem n hn).2.2] at hna
    rw [Nat.mod_eq_of_lt (hmem m hm).2.2] at hma
    exact hna.trans hma.symm)
  calc
    psiAP q a x = ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℝ) := rfl
    _ ≤ ∑ _n ∈ s, log x := Finset.sum_le_sum (by
      intro n hn
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hmem n hn).1
          linarith) (hmem n hn).2.1))
    _ = (s.card : ℝ) * log x := by simp
    _ ≤ log x := by
      have hc : (s.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      nlinarith [Real.log_nonneg (by linarith : 1 ≤ x)]

/-- EP2022 Theorem 3 p. 3 holds unconditionally when `x < q` and `sqrt x ≤ phi q`. -/
theorem thm3_large_modulus_t13181 (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x)
    (hqx : x < (q : ℝ)) (hphi : √x ≤ (q.totient : ℝ)) :
    |psiAP q a x - x / (q.totient : ℝ)| < thm3RHS q x := by
  have hA := psiAP_le_log_of_lt_modulus_t13181 q a x hx hqx
  have hA0 := Thm3Aux.psiAP_nonneg q a x
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by linarith : 0 ≤ x)] at hlog
  have hφ : (0 : ℝ) < (q.totient : ℝ) := lt_of_lt_of_le hs hphi
  have hB : x / (q.totient : ℝ) ≤ √x := by
    apply (div_le_iff₀ hφ).mpr
    calc
      x = √x * √x := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ √x * (q.totient : ℝ) := mul_le_mul_of_nonneg_left hphi hs.le
  have hB0 : 0 ≤ x / (q.totient : ℝ) := div_nonneg (by linarith) hφ.le
  have hR := Thm3Aux.rhs_gt q x hq hx
  rw [abs_sub_lt_iff]
  constructor <;> linarith

#print axioms psiAP_le_log_of_lt_modulus_t13181
#print axioms thm3_large_modulus_t13181

/-- LEAF: EP2022 Theorem 3 p. 3, GRH bound for psi of x, q, a. HARD, the analytic core of
the paper, Section 3, from the explicit formula for psi of x and chi. -/
theorem thm3 (hG : GRH) (q a : ℕ) (x : ℝ) (ha : Nat.Coprime a q) (hq : 3 ≤ q) (hx : 2 ≤ x) :
    |psiAP q a x - x / (q.totient : ℝ)| < thm3RHS q x := by
  by_cases hx' : x < 10001
  · exact Thm3Aux.thm3_small q a x hq hx hx'
  · -- x ≥ 10001: needs the explicit formula for ψ(x, χ) under GRH, EP2022 Section 3.
    have hxlarge : 10001 ≤ x := le_of_not_gt hx'
    by_cases hlarge : x < (q : ℝ) ∧ √x ≤ (q.totient : ℝ)
    · exact thm3_large_modulus_t13181 q a x hq hx hlarge.1 hlarge.2
    · sorry

namespace Lemma31Aux

open MeasureTheory

/-- PROVED: a function continuous at every point of `[2, x]` is interval integrable. -/
theorem ii {f : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x) (hf : ∀ z, 2 ≤ z → ContinuousAt f z) :
    IntervalIntegrable f volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  intro z hz
  rw [Set.uIcc_of_le hx] at hz
  exact (hf z hz.1).continuousWithinAt

/-- PROVED: a continuity helper for the pieces of the integrand on `[2, x]`. -/
theorem pieces_ok (z : ℝ) (hz : 2 ≤ z) :
    z ≠ 0 ∧ log z ≠ 0 ∧ log z ^ 2 ≠ 0 ∧ z * log z ^ 2 ≠ 0 := by
  have h1 : z ≠ 0 := by positivity
  have h2 : 0 < log z := Real.log_pos (by linarith)
  exact ⟨h1, h2.ne', by positivity, by positivity⟩

/-- PROVED: EP2022 display (41) p. 41, `∫₂ˣ dt / (t log² t) = 1/log 2 - 1/log x`. -/
theorem disp41 (x : ℝ) (hx : 3 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (t * log t ^ 2) = 1 / log 2 - 1 / log x := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(log t)⁻¹)]
  · ring
  · intro t ht
    rw [Set.uIcc_of_le hx2] at ht
    have h1 : t ≠ 0 := by linarith [ht.1]
    have h2 : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    convert ((Real.hasDerivAt_log h1).inv h2).neg using 1
    field_simp
  · exact ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)

/-- PROVED: EP2022 display (42) p. 41, the first term, `∫₂ˣ dt / √t = 2 (√x - √2)`. -/
theorem disp42 (x : ℝ) (hx : 3 ≤ x) :
    ∫ t in (2 : ℝ)..x, √t * log t ^ 2 / (t * log t ^ 2) ≤ 2 * (√x - √2) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2 * √t)]
  · linarith
  · intro t ht
    rw [Set.uIcc_of_le hx2] at ht
    have h1 : t ≠ 0 := by linarith [ht.1]
    have h2 : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h3 : 0 < √t := Real.sqrt_pos.mpr (by linarith [ht.1])
    convert (Real.hasDerivAt_sqrt h1).const_mul 2 using 1
    have h5 : √t * √t = t := Real.mul_self_sqrt (by linarith [ht.1])
    have h6 : √t * log t ^ 2 / (t * log t ^ 2) = √t / t := by field_simp
    rw [h6]
    field_simp
    nlinarith [h5]
  · exact ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)

/-- PROVED: interval integrability on `[a, b]` with `a, b > 1` of a function continuous at
every point above 1. -/
theorem ii1 {g : ℝ → ℝ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hg : ∀ z, 1 < z → ContinuousAt g z) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro z hz
  have : 1 < z := by
    rcases Set.mem_uIcc.mp hz with h | h <;> linarith [h.1]
  exact (hg z this).continuousWithinAt

/-- PROVED: `∫ₐᵇ √t / t dt = 2 √b - 2 √a` for `a, b > 1`. -/
theorem int_sqrt_div (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, √t / t = 2 * √b - 2 * √a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2 * √t)]
  · intro t ht
    have h1 : 1 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
    have h0 : t ≠ 0 := by linarith
    have h3 : 0 < √t := Real.sqrt_pos.mpr (by linarith)
    convert (Real.hasDerivAt_sqrt h0).const_mul 2 using 1
    have h5 : √t * √t = t := Real.mul_self_sqrt (by linarith)
    field_simp
    nlinarith [h5]
  · exact ii1 ha hb fun z hz => by
      have : z ≠ 0 := by linarith
      fun_prop (disch := assumption)

/-- PROVED: the splitting at `√x` used in displays (43) to (45) p. 42: for a nonnegative
`f`, the part over `[2, √x]` is at most `x^(1/4) ∫₂^√x f`, in both cases `√x ≥ 2` and
`√x < 2` as the paper remarks on p. 41, and on `[√x, x]` a pointwise bound
`√t f(t) ≤ c √t / t` integrates to `c (2√x - 2x^(1/4))`. -/
theorem split_bound (x : ℝ) (hx : 3 ≤ x) (f : ℝ → ℝ) (hf : ∀ z, 1 < z → ContinuousAt f z)
    (hf0 : ∀ t, 1 < t → 0 ≤ f t) (c : ℝ)
    (hc : ∀ t, √x ≤ t → t ≤ x → √t * f t ≤ c * (√t / t)) :
    ∫ t in (2 : ℝ)..x, √t * f t
      ≤ x ^ ((1 : ℝ) / 4) * (∫ t in (2 : ℝ)..√x, f t)
        + c * (2 * √x - 2 * x ^ ((1 : ℝ) / 4)) := by
  have hy1 : 1 < √x := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hyx : √x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hx1 : 1 < x := by linarith
  have h14 : x ^ ((1 : ℝ) / 4) = √(√x) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
  have hcf : ∀ z, 1 < z → ContinuousAt (fun t => √t * f t) z := fun z hz => by
    have := hf z hz; fun_prop
  have hcg : ∀ z, 1 < z → ContinuousAt (fun t => √t / t) z := fun z hz => by
    have : z ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have hadd : (∫ t in (2 : ℝ)..√x, √t * f t) + (∫ t in √x..x, √t * f t)
      = ∫ t in (2 : ℝ)..x, √t * f t :=
    intervalIntegral.integral_add_adjacent_intervals (ii1 (by norm_num) hy1 hcf) (ii1 hy1 hx1 hcf)
  have p2 : ∫ t in √x..x, √t * f t ≤ c * (2 * √x - 2 * x ^ ((1 : ℝ) / 4)) := by
    calc ∫ t in √x..x, √t * f t ≤ ∫ t in √x..x, c * (√t / t) :=
          intervalIntegral.integral_mono_on hyx (ii1 hy1 hx1 hcf)
            ((ii1 hy1 hx1 hcg).const_mul c) fun t ht => hc t ht.1 ht.2
      _ = c * (2 * √x - 2 * x ^ ((1 : ℝ) / 4)) := by
          rw [intervalIntegral.integral_const_mul, int_sqrt_div _ _ hy1 hx1, h14]
  have hcy : ∀ z, 1 < z → ContinuousAt (fun t => √(√x) * f t) z := fun z hz => by
    have := hf z hz; fun_prop
  have p1 : ∫ t in (2 : ℝ)..√x, √t * f t ≤ x ^ ((1 : ℝ) / 4) * ∫ t in (2 : ℝ)..√x, f t := by
    rw [h14, ← intervalIntegral.integral_const_mul]
    rcases le_or_gt 2 (√x) with h | h
    · apply intervalIntegral.integral_mono_on h (ii1 (by norm_num) hy1 hcf)
        (ii1 (by norm_num) hy1 hcy)
      intro t ht
      apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (hf0 t (by linarith [ht.1]))
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (√x)]
      apply neg_le_neg
      apply intervalIntegral.integral_mono_on h.le (ii1 hy1 (by norm_num) hcy)
        (ii1 hy1 (by norm_num) hcf)
      intro t ht
      apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.1) (hf0 t (by linarith [ht.1]))
  rw [← hadd]
  exact add_le_add p1 p2

/-- PROVED: `∫₂ᵇ dt / (t log t) = log log b - log log 2` for `b > 1`. -/
theorem ftc_loglog (b : ℝ) (hb : 1 < b) :
    ∫ t in (2 : ℝ)..b, log t / (t * log t ^ 2) = log (log b) - log (log 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (log t))]
  · intro t ht
    have h1' : 1 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
    have h1 : t ≠ 0 := by linarith
    have h2 : log t ≠ 0 := (Real.log_pos h1').ne'
    convert (Real.hasDerivAt_log h1).log h2 using 1
    field_simp
  · exact ii1 (by norm_num) hb fun z hz => by
      have h1 : z ≠ 0 := by linarith
      have h2 : log z ≠ 0 := (Real.log_pos hz).ne'
      have h4 : z * log z ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)

/-- PROVED: `∫₂ᵇ dt / (t log² t) = 1/log 2 - 1/log b` for `b > 1`. -/
theorem ftc_inv_log (b : ℝ) (hb : 1 < b) :
    ∫ t in (2 : ℝ)..b, 1 / (t * log t ^ 2) = 1 / log 2 - 1 / log b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(log t)⁻¹)]
  · ring
  · intro t ht
    have h1' : 1 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
    have h1 : t ≠ 0 := by linarith
    have h2 : log t ≠ 0 := (Real.log_pos h1').ne'
    convert ((Real.hasDerivAt_log h1).inv h2).neg using 1
    field_simp
  · exact ii1 (by norm_num) hb fun z hz => by
      have h1 : z ≠ 0 := by linarith
      have h4 : z * log z ^ 2 ≠ 0 := by have := Real.log_pos hz; positivity
      fun_prop (disch := assumption)

/-- PROVED: `∫₂ᵇ dt / (t log³ t) = 1/(2 log² 2) - 1/(2 log² b)` for `b > 1`. -/
theorem ftc_inv_log2 (b : ℝ) (hb : 1 < b) :
    ∫ t in (2 : ℝ)..b, 1 / log t / (t * log t ^ 2)
      = 1 / (2 * log 2 ^ 2) - 1 / (2 * log b ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(2 * log t ^ 2)⁻¹)]
  · ring
  · intro t ht
    have h1' : 1 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
    have h1 : t ≠ 0 := by linarith
    have h2 : log t ≠ 0 := (Real.log_pos h1').ne'
    have h3 : 2 * log t ^ 2 ≠ 0 := by positivity
    convert ((((Real.hasDerivAt_log h1).pow 2).const_mul 2).inv h3).neg using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · exact ii1 (by norm_num) hb fun z hz => by
      have h1 : z ≠ 0 := by linarith
      have h2 : log z ≠ 0 := (Real.log_pos hz).ne'
      have h4 : z * log z ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)

/-- PROVED: EP2022 display (43) p. 42, the second term, split at `√x`. -/
theorem disp43 (x : ℝ) (hx : 3 ≤ x) :
    ∫ t in (2 : ℝ)..x, √t * log t / (t * log t ^ 2)
      ≤ x ^ ((1 : ℝ) / 4) * (log (log √x) - log (log 2))
        + 2 / log x * (2 * √x - 2 * x ^ ((1 : ℝ) / 4)) := by
  set F : ℝ → ℝ := fun t => log t / (t * log t ^ 2) with hFdef
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hy1 : 1 < √x := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hcont : ∀ z : ℝ, 1 < z → ContinuousAt (fun t => F t) z := fun z hz => by
    have h1 : z ≠ 0 := by linarith
    have h2 : log z ≠ 0 := (Real.log_pos hz).ne'
    have h4 : z * log z ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hnn : ∀ t : ℝ, 1 < t → 0 ≤ F t := fun t ht => by
    have := Real.log_pos ht
    have : 0 < t := by linarith
    positivity
  have hlt : ∀ t : ℝ, √x ≤ t → log x ≤ 2 * log t ∧ 0 < log t := fun t ht => by
    have h0 : 0 < √x := by linarith
    have := Real.log_le_log h0 ht
    rw [Real.log_sqrt hx0] at this
    exact ⟨by linarith, Real.log_pos (by linarith)⟩
  have heq : (∫ t in (2 : ℝ)..x, √t * log t / (t * log t ^ 2))
      = ∫ t in (2 : ℝ)..x, √t * F t := by
    congr 1; funext t; simp only [hFdef]; ring
  rw [heq]
  refine (split_bound x hx F hcont hnn (2 / log x) fun t ht1 ht2 => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := hlt t ht1
    have ht0 : 0 < t := by linarith [hy1]
    have hst : 0 ≤ √t / t := by positivity
    have e : √t * F t = √t / t * (1 / log t) := by simp only [hFdef]; field_simp
    rw [e, mul_comm (2 / log x)]
    apply mul_le_mul_of_nonneg_left _ hst
    rw [div_le_div_iff₀ h2 hL]; linarith
  · rw [hFdef, ftc_loglog _ hy1]

/-- PROVED: EP2022 display (44) p. 42, the third term, split at `√x`. -/
theorem disp44 (x : ℝ) (hx : 3 ≤ x) :
    ∫ t in (2 : ℝ)..x, √t / (t * log t ^ 2)
      ≤ 8 * √x / log x ^ 2 + x ^ ((1 : ℝ) / 4) / log 2 - 2 * x ^ ((1 : ℝ) / 4) / log x
        - 8 * x ^ ((1 : ℝ) / 4) / log x ^ 2 := by
  set F : ℝ → ℝ := fun t => 1 / (t * log t ^ 2) with hFdef
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hy1 : 1 < √x := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hcont : ∀ z : ℝ, 1 < z → ContinuousAt (fun t => F t) z := fun z hz => by
    have h1 : z ≠ 0 := by linarith
    have h2 : log z ≠ 0 := (Real.log_pos hz).ne'
    have h4 : z * log z ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hnn : ∀ t : ℝ, 1 < t → 0 ≤ F t := fun t ht => by
    have := Real.log_pos ht
    have : 0 < t := by linarith
    positivity
  have hlt : ∀ t : ℝ, √x ≤ t → log x ≤ 2 * log t ∧ 0 < log t := fun t ht => by
    have h0 : 0 < √x := by linarith
    have := Real.log_le_log h0 ht
    rw [Real.log_sqrt hx0] at this
    exact ⟨by linarith, Real.log_pos (by linarith)⟩
  have heq : (∫ t in (2 : ℝ)..x, √t / (t * log t ^ 2))
      = ∫ t in (2 : ℝ)..x, √t * F t := by
    congr 1; funext t; simp only [hFdef]; ring
  rw [heq]
  refine (split_bound x hx F hcont hnn (4 / log x ^ 2) fun t ht1 ht2 => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := hlt t ht1
    have ht0 : 0 < t := by linarith [hy1]
    have hst : 0 ≤ √t / t := by positivity
    have e : √t * F t = √t / t * (1 / log t ^ 2) := by simp only [hFdef]; field_simp
    rw [e, mul_comm (4 / log x ^ 2)]
    apply mul_le_mul_of_nonneg_left _ hst
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [hFdef, ftc_inv_log _ hy1, Real.log_sqrt hx0]
    apply le_of_eq
    field_simp
    ring

/-- PROVED: EP2022 display (45) p. 42, the fourth term, split at `√x`. -/
theorem disp45 (x : ℝ) (hx : 3 ≤ x) :
    ∫ t in (2 : ℝ)..x, √t / log t / (t * log t ^ 2)
      ≤ 16 * √x / log x ^ 3 + x ^ ((1 : ℝ) / 4) / (2 * log 2 ^ 2)
        - 2 * x ^ ((1 : ℝ) / 4) / log x ^ 2 - 16 * x ^ ((1 : ℝ) / 4) / log x ^ 3 := by
  set F : ℝ → ℝ := fun t => 1 / log t / (t * log t ^ 2) with hFdef
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hy1 : 1 < √x := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hcont : ∀ z : ℝ, 1 < z → ContinuousAt (fun t => F t) z := fun z hz => by
    have h1 : z ≠ 0 := by linarith
    have h2 : log z ≠ 0 := (Real.log_pos hz).ne'
    have h4 : z * log z ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hnn : ∀ t : ℝ, 1 < t → 0 ≤ F t := fun t ht => by
    have := Real.log_pos ht
    have : 0 < t := by linarith
    positivity
  have hlt : ∀ t : ℝ, √x ≤ t → log x ≤ 2 * log t ∧ 0 < log t := fun t ht => by
    have h0 : 0 < √x := by linarith
    have := Real.log_le_log h0 ht
    rw [Real.log_sqrt hx0] at this
    exact ⟨by linarith, Real.log_pos (by linarith)⟩
  have heq : (∫ t in (2 : ℝ)..x, √t / log t / (t * log t ^ 2))
      = ∫ t in (2 : ℝ)..x, √t * F t := by
    congr 1; funext t; simp only [hFdef]; ring
  rw [heq]
  refine (split_bound x hx F hcont hnn (8 / log x ^ 3) fun t ht1 ht2 => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := hlt t ht1
    have ht0 : 0 < t := by linarith [hy1]
    have hst : 0 ≤ √t / t := by positivity
    have e : √t * F t = √t / t * (1 / log t ^ 3) := by simp only [hFdef]; field_simp
    rw [e, mul_comm (8 / log x ^ 3)]
    apply mul_le_mul_of_nonneg_left _ hst
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : log x ^ 3 ≤ (2 * log t) ^ 3 := pow_le_pow_left₀ hL.le h1 3
    nlinarith
  · rw [hFdef, ftc_inv_log2 _ hy1, Real.log_sqrt hx0]
    apply le_of_eq
    field_simp
    ring

/-- PROVED: EP2022 display (46) p. 42, the fifth term,
`∫₂ˣ dt / (t log t) = log log x - log log 2`. -/
theorem disp46 (x : ℝ) (hx : 3 ≤ x) :
    ∫ t in (2 : ℝ)..x, log t / (t * log t ^ 2) ≤ log (log x) - log (log 2) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (log t))]
  · intro t ht
    rw [Set.uIcc_of_le hx2] at ht
    have h1 : t ≠ 0 := by linarith [ht.1]
    have h2 : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    convert (Real.hasDerivAt_log h1).log h2 using 1
    field_simp
  · exact ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)

/-- PROVED: `log (log 2) > -0.36652`, from six terms of the exponential series. -/
theorem loglog2_gt : (-0.36652 : ℝ) < log (log 2) := by
  have h2 := Real.log_two_gt_d9
  have hs := Real.sum_le_exp_of_nonneg (x := (0.36652 : ℝ)) (by norm_num) 6
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at hs
  norm_num at hs
  have hpos : (0 : ℝ) < log 2 := by linarith
  rw [Real.lt_log_iff_exp_lt hpos]
  have he : exp (-0.36652) * exp 0.36652 = 1 := by rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-0.36652 : ℝ)
  nlinarith

/-- PROVED: `1 / log 2 ≤ 1.4426950415`. -/
theorem inv_log2_le : 1 / log 2 ≤ (1.4426950415 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- PROVED: the bounds on `A = 1/(8πφ) + 1/(6π)` used at the end of the proof, for `φ ≥ 2`. -/
theorem A_bounds (φ : ℝ) (hφ : 2 ≤ φ) :
    2 * (1 / (8 * π * φ) + 1 / (6 * π)) ≤ 0.146 ∧
    (0.15002 : ℝ) ≤ 2 * (1 / (8 * π * φ) + 1 / (6 * π)) * √2 ∧
    0 ≤ 1 / (8 * π * φ) + 1 / (6 * π) := by
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hsq2 : (1.414 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h0 : 0 ≤ 1 / (8 * π * φ) := by
    have : 0 < φ := by linarith
    positivity
  have h1 : 1 / (8 * π * φ) ≤ 1 / (16 * π) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have h2 : 1 / (16 * π) ≤ 0.01990 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : 1 / (6 * π) ≤ 0.05306 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h4 : 0.05305 ≤ 1 / (6 * π) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨by linarith, ?_, by positivity⟩
  have hA : (0.1061 : ℝ) ≤ 2 * (1 / (8 * π * φ) + 1 / (6 * π)) := by linarith
  have := mul_le_mul hA hsq2 (by norm_num) (by positivity)
  linarith

/-- PROVED: the coefficient of `x^(1/4)` in the final combination is nonnegative. -/
theorem num_c2 (lq u v : ℝ) (hlq : 0 ≤ lq) (hu0 : 0 ≤ u) (hu1 : u ≤ 1.4426950415)
    (hv : -0.36652 < v) :
    0 ≤ (5.254 * lq ^ 2 + 121.765 * lq + 937.202) - (5.314 * lq + 124.318) * u
      - (5.048 * lq ^ 2 + 109.573 * lq + 725.316) * (u ^ 2 / 2) + (0.184 * lq + 8.250) * v := by
  have hu2 : u ^ 2 ≤ 1.4426950415 ^ 2 := by nlinarith
  have k1 : 0 ≤ lq ^ 2 * (5.254 - 5.048 * (u ^ 2 / 2)) := by
    apply mul_nonneg (by positivity); nlinarith
  have k2 : 0 ≤ lq * (121.765 - 5.314 * u - 109.573 * (u ^ 2 / 2) + 0.184 * v) := by
    apply mul_nonneg hlq; nlinarith
  have k3 : 0 ≤ 937.202 - 124.318 * u - 725.316 * (u ^ 2 / 2) + 8.250 * v := by
    nlinarith
  nlinarith

/-- PROVED: the constant term in the final combination is nonnegative. -/
theorem num_c3 (lq v w : ℝ) (hlq : 0 ≤ lq) (hv : -0.36652 < v) (hw : 0.15002 ≤ w) :
    0 ≤ (2.754 * lq + 0.534) - (2.015 * lq + 0.5) + (2.015 * lq + 0.5) * v + w := by
  have k2 : 0 ≤ lq * (0.739 + 2.015 * v) := by
    apply mul_nonneg hlq; nlinarith
  nlinarith

/-- PROVED: linearity, the right side of (40) divided by `t log² t`, integrated piece by
piece. -/
theorem integral_split (q : ℕ) (x : ℝ) (hx2 : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, thm3RHS q t / (t * log t ^ 2) =
      (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π))
        * (∫ t in (2 : ℝ)..x, √t * log t ^ 2 / (t * log t ^ 2))
      + (0.184 * log q + 8.250) * (∫ t in (2 : ℝ)..x, √t * log t / (t * log t ^ 2))
      + (5.314 * log q + 124.318) * (∫ t in (2 : ℝ)..x, √t / (t * log t ^ 2))
      + (5.048 * log q ^ 2 + 109.573 * log q + 725.316)
        * (∫ t in (2 : ℝ)..x, √t / log t / (t * log t ^ 2))
      + (2.015 * log q + 0.5) * (∫ t in (2 : ℝ)..x, log t / (t * log t ^ 2))
      + R1 q * (∫ t in (2 : ℝ)..x, 1 / (t * log t ^ 2)) := by
  have iA : IntervalIntegrable (fun t => √t * log t ^ 2 / (t * log t ^ 2)) volume 2 x :=
    ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)
  have iB : IntervalIntegrable (fun t => √t * log t / (t * log t ^ 2)) volume 2 x :=
    ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)
  have iC : IntervalIntegrable (fun t => √t / (t * log t ^ 2)) volume 2 x :=
    ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)
  have iD : IntervalIntegrable (fun t => √t / log t / (t * log t ^ 2)) volume 2 x :=
    ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)
  have iE : IntervalIntegrable (fun t => log t / (t * log t ^ 2)) volume 2 x :=
    ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)
  have iR : IntervalIntegrable (fun t => 1 / (t * log t ^ 2)) volume 2 x :=
    ii hx2 fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
      fun_prop (disch := assumption)
  have hg : (fun t => thm3RHS q t / (t * log t ^ 2)) =
      fun t => (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π))
          * (√t * log t ^ 2 / (t * log t ^ 2))
        + (0.184 * log q + 8.250) * (√t * log t / (t * log t ^ 2))
        + (5.314 * log q + 124.318) * (√t / (t * log t ^ 2))
        + (5.048 * log q ^ 2 + 109.573 * log q + 725.316) * (√t / log t / (t * log t ^ 2))
        + (2.015 * log q + 0.5) * (log t / (t * log t ^ 2)) + R1 q * (1 / (t * log t ^ 2)) := by
    funext t; simp only [thm3RHS]; ring
  rw [hg]
  rw [intervalIntegral.integral_add (((((iA.const_mul _).add (iB.const_mul _)).add
      (iC.const_mul _)).add (iD.const_mul _)).add (iE.const_mul _)) (iR.const_mul _),
    intervalIntegral.integral_add ((((iA.const_mul _).add (iB.const_mul _)).add
      (iC.const_mul _)).add (iD.const_mul _)) (iE.const_mul _),
    intervalIntegral.integral_add (((iA.const_mul _).add (iB.const_mul _)).add
      (iC.const_mul _)) (iD.const_mul _),
    intervalIntegral.integral_add ((iA.const_mul _).add (iB.const_mul _)) (iC.const_mul _),
    intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

/-- PROVED: the right side of (40) is interval integrable against `1/(t log² t)`. -/
theorem integrable_rhs (q : ℕ) (x : ℝ) (hx2 : 2 ≤ x) :
    IntervalIntegrable (fun t => thm3RHS q t / (t * log t ^ 2)) volume 2 x :=
  ii hx2 fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := pieces_ok z hz
    simp only [thm3RHS]
    fun_prop (disch := assumption)

/-- PROVED: `thm3RHS q x / log x` expanded. -/
theorem first_term (q : ℕ) (x : ℝ) (hL : 0 < log x) :
    thm3RHS q x / log x = (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x
      + (0.184 * log q + 8.250) * √x + (5.314 * log q + 124.318) * √x / log x
      + (5.048 * log q ^ 2 + 109.573 * log q + 725.316) * √x / log x ^ 2
      + (2.015 * log q + 0.5) + R1 q / log x := by
  simp only [thm3RHS]
  field_simp

/-- PROVED: the final combination, from the lemmas for displays (41) to (46), `φ(q) ≥ 2` and the
numerical constants: the right side of (40) over `log x` plus its integral against
`1/(t log² t)` is at most the right side of Lemma 31. -/
theorem final_combination (q : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx3 : 3 ≤ x) :
    thm3RHS q x / log x + ∫ t in (2 : ℝ)..x, thm3RHS q t / (t * log t ^ 2)
      ≤ lemma31RHS q x := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ log (q : ℝ) := Real.log_nonneg (by linarith)
  have hphi : (2 : ℝ) ≤ (q.totient : ℝ) := by
    have he := Nat.totient_even (n := q) (by omega)
    have hp : 0 < q.totient := Nat.totient_pos.mpr (by omega)
    obtain ⟨k, hk⟩ := he
    exact_mod_cast (by omega : 2 ≤ q.totient)
  obtain ⟨hA1, hA2, hA0⟩ := A_bounds _ hphi
  rw [integral_split q x hx2, first_term q x hL]
  unfold lemma31RHS
  rw [div_eq_mul_one_div (R1 q) (log 2)]
  have b42 := mul_le_mul_of_nonneg_left (disp42 x hx3) hA0
  have b43 := mul_le_mul_of_nonneg_left (disp43 x hx3)
    (by positivity : (0 : ℝ) ≤ 0.184 * log q + 8.250)
  have b44 := mul_le_mul_of_nonneg_left (disp44 x hx3)
    (by positivity : (0 : ℝ) ≤ 5.314 * log q + 124.318)
  have b45 := mul_le_mul_of_nonneg_left (disp45 x hx3)
    (by positivity : (0 : ℝ) ≤ 5.048 * log q ^ 2 + 109.573 * log q + 725.316)
  have b46 := mul_le_mul_of_nonneg_left (disp46 x hx3)
    (by positivity : (0 : ℝ) ≤ 2.015 * log q + 0.5)
  rw [disp41 x hx3]
  generalize ∫ t in (2 : ℝ)..x, √t * log t ^ 2 / (t * log t ^ 2) = I1 at *
  generalize ∫ t in (2 : ℝ)..x, √t * log t / (t * log t ^ 2) = I2 at *
  generalize ∫ t in (2 : ℝ)..x, √t / (t * log t ^ 2) = I3 at *
  generalize ∫ t in (2 : ℝ)..x, √t / log t / (t * log t ^ 2) = I4 at *
  generalize ∫ t in (2 : ℝ)..x, log t / (t * log t ^ 2) = I5 at *
  have hu0 : (0 : ℝ) ≤ 1 / log 2 := by
    have := Real.log_two_gt_d9; positivity
  have hc2 := num_c2 (log q) (1 / log 2) (log (log 2)) hlq hu0 inv_log2_le loglog2_gt
  have hc3 := num_c3 (log q) (log (log 2)) _ hlq loglog2_gt hA2
  have h4 : (0 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by positivity
  have hc2' := mul_nonneg hc2 h4
  have hc1 : 0 ≤ (0.146 - 2 * (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π))) * √x :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg x)
  have h44 : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = √x := by
    rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
  linear_combination b42 + b43 + b44 + b45 + b46 + hc1 + hc2' + hc3
    - (5.048 * log q ^ 2 + 109.573 * log q + 725.316) * 16 / log x ^ 3 * h44

/-- PROVED from the lemmas for displays (41) to (46): EP2022 Lemma 31 pp. 40 to 42, the exact statement
of `ProgressionEPS70.lemma31`. The triangle inequality, the pointwise bound (40) from `hS`
inside the integral, and `final_combination`. -/
theorem lemma31_S76 (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : (q : ℝ) ≤ x)
    (hS : ∀ t : ℝ, 2 ≤ t → t ≤ x → |psiAP q a t - t / (q.totient : ℝ)| < thm3RHS q t) :
    |(psiAP q a x - x / (q.totient : ℝ)) / log x
      + ∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2)|
      < lemma31RHS q x := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hx3 : 3 ≤ x := le_trans hq3 hx
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hI : |∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2)|
      ≤ ∫ t in (2 : ℝ)..x, thm3RHS q t / (t * log t ^ 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun t => (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2)) hx2
      (Filter.Eventually.of_forall fun t ht => by
        have h4 : 0 < t * log t ^ 2 := by
          have : 0 < log t := Real.log_pos (by linarith [ht.1])
          have : 0 < t := by linarith [ht.1]
          positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos h4]
        exact div_le_div_of_nonneg_right (hS t ht.1.le ht.2).le h4.le)
      (integrable_rhs q x hx2)
    simpa [Real.norm_eq_abs] using this
  have hSx : |psiAP q a x - x / (q.totient : ℝ)| / log x < thm3RHS q x / log x :=
    div_lt_div_of_pos_right (hS x hx2 le_rfl) hL
  have htri := abs_add_le ((psiAP q a x - x / (q.totient : ℝ)) / log x)
    (∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2))
  rw [abs_div, abs_of_pos hL] at htri
  have hfin := final_combination q x hq hx3
  linarith


end Lemma31Aux

/-- LEAF: EP2022 Lemma 31 pp. 40 to 41. MEDIUM, real analysis: integrate the Theorem 3
bound for `S(t) = psi(t; q, a) - t / phi(q)`, displays (40) to (49). The paper states the
one sided form; its proof bounds `|S|` from (40), which gives the absolute form here. -/
theorem lemma31 (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : (q : ℝ) ≤ x)
    (hS : ∀ t : ℝ, 2 ≤ t → t ≤ x → |psiAP q a t - t / (q.totient : ℝ)| < thm3RHS q t) :
    |(psiAP q a x - x / (q.totient : ℝ)) / log x
      + ∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2)|
      < lemma31RHS q x := by
  exact Lemma31Aux.lemma31_S76 q a x hq hx hS

/-- PROVED: `θ(x; q, a)` as an indicator sum over `[0, ⌊x⌋]`. -/
theorem thetaAP_eq_Icc (q a : ℕ) (x : ℝ) : thetaAP q a x =
    ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime ∧ n % q = a % q then log n else 0 := by
  unfold thetaAP; rw [Nat.range_succ_eq_Icc_zero, sum_filter]

/-- EP2022 p. 44, first display of the proof of Theorem 1, partial summation:
`π(x; q, a) = θ(x; q, a) / log x + ∫₂ˣ θ(t; q, a) / (t log² t) dt` for `x ≥ 2`.
Was a LEAF; PROVED by S70 by Abel summation, adapting Mathlib's proof of
`Chebyshev.primeCounting_eq_theta_div_log_add_integral` to a residue class. -/
theorem display_50_partial (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x) :
    ((((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℕ) : ℝ)
      = thetaAP q a x / log x + ∫ t in (2 : ℝ)..x, thetaAP q a t / (t * log t ^ 2) := by
  rw [card_eq_sum_ones, Nat.range_succ_eq_Icc_zero, sum_filter]
  push_cast
  let A : ℕ → ℝ := Set.indicator {n | n.Prime ∧ n % q = a % q} (fun n ↦ log n)
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * A n
  · refine sum_congr rfl fun n hn ↦ ?_
    split_ifs with h
    · have : log n ≠ 0 := log_ne_zero_of_pos_of_ne_one (mod_cast h.1.pos) (mod_cast h.1.ne_one)
      simp [A, h, field]
    · simp [A, h]
  rw [sum_mul_eq_sub_integral_mul₁ A (f := fun n ↦ (log n)⁻¹) (by simp [A, Nat.not_prime_zero])
    (by simp [A, Nat.not_prime_one]), ← intervalIntegral.integral_of_le hx]
  · have int_deriv (f : ℝ → ℝ) :
        ∫ u in 2..x, deriv (fun x ↦ (log x)⁻¹) u * f u =
        ∫ u in 2..x, f u * -(u * log u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ ↦ by simp [field]
    rw [int_deriv]
    simp [A, Set.indicator_apply, thetaAP_eq_Icc]
    grind
  · intro z ⟨_, _⟩
    have : z ≠ 0 := by linarith
    have : log z ≠ 0 := by apply log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z ⟨_, _⟩ ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have : z ≠ 0 := by linarith
    have : log z ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 <| log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
    exact ContinuousAt.continuousWithinAt <| by fun_prop

/-- PROVED: `ψ(x; q, a)` is monotone in `x`. -/
theorem psiAP_mono (q a : ℕ) : Monotone (psiAP q a) := by
  intro x y hxy
  unfold psiAP
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.floor_le_floor hxy)⟩, hn.2⟩
  · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg

/-- PROVED: `θ(x; q, a)` is monotone in `x`. -/
theorem thetaAP_mono (q a : ℕ) : Monotone (thetaAP q a) := by
  intro x y hxy
  unfold thetaAP
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact ⟨by have h : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy; omega, hn.2⟩
  · intro n hn _
    exact log_nonneg (by exact_mod_cast (mem_filter.1 hn).2.1.one_lt.le)

theorem cont_weight (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => 1 / (t * log t ^ 2)) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · refine ContinuousOn.mul continuousOn_id ((continuousOn_log.mono ?_).pow 2)
    intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]
  · intro t ht
    have h1 : 0 < t := by linarith [ht.1]
    have h2 : 0 < log t := log_pos (by linarith [ht.1])
    positivity

theorem ii_of_mono (f : ℝ → ℝ) (hf : Monotone f) (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => f t / (t * log t ^ 2)) MeasureTheory.volume 2 x := by
  have h := (hf.intervalIntegrable (μ := MeasureTheory.volume) (a := 2) (b := x)).mul_continuousOn (cont_weight x hx)
  refine h.congr ?_
  intro t _
  show f t * (1 / (t * log t ^ 2)) = f t / (t * log t ^ 2)
  rw [mul_one_div]

/-- PROVED, Rosser-Schoenfeld 1962 (7.6) at `ξ = 2`, used in EP2022 p. 44:
`∫₂ˣ dt / log² t = li x - x / log x - li 2 + 2 / log 2`. -/
theorem integral_inv_log_sq (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / log t ^ 2 = liPV x - x / log x - liPV 2 + 2 / log 2 := by
  have hsub : ∀ t ∈ Set.uIcc 2 x, 1 < t := by
    intro t ht; rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
  have key : ∀ t ∈ Set.uIcc 2 x,
      HasDerivAt (fun t => t / log t) (1 / log t - 1 / log t ^ 2) t := by
    intro t ht
    have h1 := hsub t ht
    have ht0 : t ≠ 0 := by linarith
    have hl : log t ≠ 0 := (log_pos h1).ne'
    have h := (hasDerivAt_id' t).div (hasDerivAt_log ht0) hl
    convert h using 1
    field_simp
  have hc1 : ContinuousOn (fun t : ℝ => 1 / log t) (Set.uIcc 2 x) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_log.mono ?_) ?_
    · intro t ht; have := hsub t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht; exact (log_pos (hsub t ht)).ne'
  have hc2 : ContinuousOn (fun t : ℝ => 1 / log t ^ 2) (Set.uIcc 2 x) := by
    refine ContinuousOn.div continuousOn_const ((continuousOn_log.mono ?_).pow 2) ?_
    · intro t ht; have := hsub t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht; exact pow_ne_zero 2 (log_pos (hsub t ht)).ne'
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt key ((hc1.sub hc2).intervalIntegrable)
  rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable] at hI
  have hli := liPV_eq_add hx
  linarith

/-- EP2022 displays (50) and (53) p. 44. Was a LEAF; PROVED by S70 from the partial
summation LEAF `display_50_partial`, the li identity `integral_inv_log_sq` and the
monotonicity of `ψ(x; q, a)` and `θ(x; q, a)` for integrability. -/
theorem display_50_53 (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x) :
    ((((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℕ) : ℝ)
        - liPV x / (q.totient : ℝ)
      = ((psiAP q a x - x / (q.totient : ℝ)) / log x
          + ∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2))
        + (thetaAP q a x - psiAP q a x) / log x
        + (∫ t in (2 : ℝ)..x, (thetaAP q a t - psiAP q a t) / (t * log t ^ 2))
        + (-liPV 2 + 2 / log 2) / (q.totient : ℝ) := by
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  have hl : 0 < log x := log_pos (by linarith)
  have iP := ii_of_mono _ (psiAP_mono q a) x hx
  have iT := ii_of_mono _ (thetaAP_mono q a) x hx
  have iL : IntervalIntegrable (fun t : ℝ => t / (q.totient : ℝ) / (t * log t ^ 2))
      MeasureTheory.volume 2 x :=
    ii_of_mono (fun t => t / (q.totient : ℝ))
      (fun s t h => div_le_div_of_nonneg_right h hphi.le) x hx
  have e1 : (∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2))
      = (∫ t in (2 : ℝ)..x, psiAP q a t / (t * log t ^ 2))
        - ∫ t in (2 : ℝ)..x, t / (q.totient : ℝ) / (t * log t ^ 2) := by
    rw [← intervalIntegral.integral_sub iP iL]
    congr 1; ext t; ring
  have e2 : (∫ t in (2 : ℝ)..x, (thetaAP q a t - psiAP q a t) / (t * log t ^ 2))
      = (∫ t in (2 : ℝ)..x, thetaAP q a t / (t * log t ^ 2))
        - ∫ t in (2 : ℝ)..x, psiAP q a t / (t * log t ^ 2) := by
    rw [← intervalIntegral.integral_sub iT iP]
    congr 1; ext t; ring
  have e3 : (∫ t in (2 : ℝ)..x, t / (q.totient : ℝ) / (t * log t ^ 2))
      = (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..x, 1 / log t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx] at ht
    have h1 : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [display_50_partial q a x hq hx, e1, e2, e3, integral_inv_log_sq x hx]
  field_simp
  ring

/-! #### Private helpers for `rs62_thm13`

Rosser-Schoenfeld 1962 Theorem 13: `ψ x - θ x < 1.4262 √x`.  The difference `ψ - θ` is the sum
of `log p` over the prime powers `p ^ k` with `k ≥ 2`, so it is a step function whose ratio to
`√x` is largest just after the jump at `x = 361`, where it is `1.4261933`.  Three ranges:
`x < 10^4` is the finite check of the 51 prime powers below `10^4`; `10^4 ≤ x < 10^8` uses
Costa-Pereira and `ψ t ≤ t log 3` for `t < 10^4`; `10^8 ≤ x` uses `ψ x - θ x < 1.25 √x`. -/

namespace RS62Aux

open Real

/-- `log p ≤ u` from a Taylor lower bound for `exp u`. -/
private theorem log_le_of_taylor {p : ℕ} {u : ℝ} {k : ℕ} (hu : 0 ≤ u) (hp : 0 < p)
    (h : (p : ℝ) ≤ ∑ i ∈ Finset.range k, u ^ i / (i.factorial : ℝ)) : Real.log p ≤ u := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hp)]
  exact le_trans h (Real.sum_le_exp_of_nonneg hu k)

private theorem log_2_le : Real.log ((2:ℕ) : ℝ) ≤ 0.6931471808 := Real.log_two_lt_d9.le
private theorem log_3_le : Real.log ((3:ℕ) : ℝ) ≤ 1.0986122888 := Real.log_three_lt_d9.le
private theorem log_5_le : Real.log ((5:ℕ) : ℝ) ≤ 1.6094379126 := Real.log_five_lt_d9.le

private theorem log_7_le : Real.log 7 ≤ 1.945911 := by
  refine log_le_of_taylor (p := 7) (u := 1.945911) (k := 16) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_11_le : Real.log 11 ≤ 2.397896 := by
  refine log_le_of_taylor (p := 11) (u := 2.397896) (k := 17) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_13_le : Real.log 13 ≤ 2.564950 := by
  refine log_le_of_taylor (p := 13) (u := 2.564950) (k := 17) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_17_le : Real.log 17 ≤ 2.833214 := by
  refine log_le_of_taylor (p := 17) (u := 2.833214) (k := 18) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_19_le : Real.log 19 ≤ 2.944439 := by
  refine log_le_of_taylor (p := 19) (u := 2.944439) (k := 20) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_23_le : Real.log 23 ≤ 3.1355 := by
  refine log_le_of_taylor (p := 23) (u := 3.1355) (k := 17) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_29_le : Real.log 29 ≤ 3.3673 := by
  refine log_le_of_taylor (p := 29) (u := 3.3673) (k := 18) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_31_le : Real.log 31 ≤ 3.4340 := by
  refine log_le_of_taylor (p := 31) (u := 3.4340) (k := 18) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_37_le : Real.log 37 ≤ 3.6110 := by
  refine log_le_of_taylor (p := 37) (u := 3.6110) (k := 17) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_41_le : Real.log 41 ≤ 3.7136 := by
  refine log_le_of_taylor (p := 41) (u := 3.7136) (k := 18) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_43_le : Real.log 43 ≤ 3.7613 := by
  refine log_le_of_taylor (p := 43) (u := 3.7613) (k := 17) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_47_le : Real.log 47 ≤ 3.8502 := by
  refine log_le_of_taylor (p := 47) (u := 3.8502) (k := 17) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_53_le : Real.log 53 ≤ 3.9703 := by
  refine log_le_of_taylor (p := 53) (u := 3.9703) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_59_le : Real.log 59 ≤ 4.0776 := by
  refine log_le_of_taylor (p := 59) (u := 4.0776) (k := 18) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_61_le : Real.log 61 ≤ 4.1109 := by
  refine log_le_of_taylor (p := 61) (u := 4.1109) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_67_le : Real.log 67 ≤ 4.2047 := by
  refine log_le_of_taylor (p := 67) (u := 4.2047) (k := 20) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_71_le : Real.log 71 ≤ 4.2627 := by
  refine log_le_of_taylor (p := 71) (u := 4.2627) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_73_le : Real.log 73 ≤ 4.2905 := by
  refine log_le_of_taylor (p := 73) (u := 4.2905) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_79_le : Real.log 79 ≤ 4.3695 := by
  refine log_le_of_taylor (p := 79) (u := 4.3695) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_83_le : Real.log 83 ≤ 4.4189 := by
  refine log_le_of_taylor (p := 83) (u := 4.4189) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_89_le : Real.log 89 ≤ 4.4887 := by
  refine log_le_of_taylor (p := 89) (u := 4.4887) (k := 19) (by norm_num) (by norm_num) ?_
  norm_num

private theorem log_97_le : Real.log 97 ≤ 4.5748 := by
  refine log_le_of_taylor (p := 97) (u := 4.5748) (k := 18) (by norm_num) (by norm_num) ?_
  norm_num

/-- `Λ (p ^ k) = log p`. -/
private theorem Lambda_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    (ArithmeticFunction.vonMangoldt (p ^ k) : ℝ) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- `ψ n - θ n` as a sum over `(0, n]`. -/
private theorem S_eq_sum (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
      = ∑ k ∈ Finset.Ioc 0 n, (if k.Prime then 0 else (ArithmeticFunction.vonMangoldt k : ℝ)) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all

/-- Removing `n` from the sum. -/
private theorem S_succ {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
      = Chebyshev.psi ((n - 1 : ℕ) : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)
        + (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (m + 1 - 1 : ℕ) = m from by omega]
  rw [S_eq_sum (m + 1), S_eq_sum m,
    Finset.sum_Ioc_succ_top (show (0:ℕ) ≤ m by omega)]

/-- The step, with the predecessor spelled out. -/
private theorem S_prev {n m : ℕ} (hn : 1 ≤ n) (hm : n - 1 = m) (hnp : ¬ n.Prime) :
    Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
      = Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)
        + (ArithmeticFunction.vonMangoldt n : ℝ) := by
  rw [S_succ hn, if_neg hnp, hm]

/-- `S 1 = 0`. -/
private theorem S_one : Chebyshev.psi ((1:ℕ) : ℝ) - Chebyshev.theta ((1:ℕ) : ℝ) = 0 := by
  have h : Chebyshev.psi ((1:ℕ) : ℝ) - Chebyshev.theta ((1:ℕ) : ℝ) = 0 := by
    rw [S_eq_sum 1, show Finset.Ioc 0 1 = ({1} : Finset ℕ) from by decide, Finset.sum_singleton,
      if_neg Nat.not_prime_one, ArithmeticFunction.vonMangoldt_apply_one]
  simpa using h

/-- A prime power `p ^ k ≤ 10000` with `k ≥ 2` has `p ≤ 100` and `k ≤ 14`. -/
private theorem pp_bounds {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (h : p ^ k ≤ 10000) :
    p ∈ Finset.Icc 2 100 ∧ k ∈ Finset.Icc 2 14 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hle : p ≤ 100 := by
    have h2 : p * p ≤ p ^ k := by
      have hh := Nat.pow_le_pow_right (show 0 < p by omega) hk
      simpa [pow_two] using hh
    have h3 : p * p ≤ 10000 := le_trans h2 h
    have h4 : p ≤ Nat.sqrt 10000 := (Nat.le_sqrt).mpr h3
    rw [show Nat.sqrt 10000 = 100 from by norm_num] at h4
    exact h4
  have hkle : k ≤ 14 := by
    have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    have h2 : 2 ^ k ≤ 10000 := le_trans h1 h
    by_contra hc
    have hc' : 14 < k := by omega
    have h3 : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2:ℕ) ^ 14 = 16384 := by norm_num
    omega
  exact ⟨by simp [Finset.mem_Icc, hp2, hle], by simp [Finset.mem_Icc, hk, hkle]⟩

set_option maxRecDepth 8000 in
/-- Every prime power `p ^ k ≤ 10000` with `k ≥ 2` is one of the 51 values below. -/
private theorem pp_mem {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) (h : p ^ k ≤ 10000) :
    p ^ k ∈ ({4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409} : Finset ℕ) := by
  obtain ⟨h1, h2⟩ := pp_bounds hp hk h
  exact (by decide : ∀ p ∈ Finset.Icc 2 100, Nat.Prime p → ∀ k ∈ Finset.Icc 2 14,
    p ^ k ≤ 10000 → p ^ k ∈ ({4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409} : Finset ℕ)) p h1 hp k h2 h

/-- `ψ b - θ b = ψ a - θ a` when `(a, b]` contains no prime power with exponent `≥ 2`. -/
private theorem S_eq_of_noPP {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 10000)
    (h : ∀ n ∈ ({4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409} : Finset ℕ), ¬ (a < n ∧ n ≤ b)) :
    Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ)
      = Chebyshev.psi (a : ℝ) - Chebyshev.theta (a : ℝ) := by
  have hdisj : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact absurd (Finset.mem_Ioc.mp hx').1 (not_lt.mpr (Finset.mem_Ioc.mp hx).2)
  rw [S_eq_sum b, S_eq_sum a,
    ← Finset.Ioc_union_Ioc_eq_Ioc (show (0:ℕ) ≤ a from Nat.zero_le a) hab,
    Finset.sum_union hdisj]
  have hzero : ∀ k ∈ Finset.Ioc a b,
      (if k.Prime then 0 else (ArithmeticFunction.vonMangoldt k : ℝ)) = 0 := by
    intro k hk
    have hk1 : a < k := (Finset.mem_Ioc.mp hk).1
    have hk2 : k ≤ b := (Finset.mem_Ioc.mp hk).2
    by_cases hpk : k.Prime
    · rw [if_pos hpk]
    · rw [if_neg hpk, ArithmeticFunction.vonMangoldt_eq_zero_iff]
      rintro ⟨p, kk, hpp, hk0, rfl⟩
      have hk2' : 2 ≤ kk := by
        rcases Nat.lt_or_ge kk 2 with h1 | h1
        · interval_cases kk
          exact absurd (show Nat.Prime (p ^ 1) from by simpa using Nat.prime_iff.mpr hpp) hpk
        · exact h1
      have hmem := pp_mem (Nat.prime_iff.mpr hpp) hk2' (le_trans hk2 hb)
      exact h _ hmem ⟨hk1, hk2⟩
  rw [Finset.sum_eq_zero hzero, add_zero]

private theorem S_4_le :
    Chebyshev.psi (4 : ℝ) - Chebyshev.theta (4 : ℝ) ≤ 0.6931471808 := by
  have hs := S_prev (n := 4) (m := 3) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 4 : ℝ) = Real.log 2 :=
    Lambda_pow 2 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 4 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 1) (b := 3) (by norm_num) (by norm_num) (by decide)
  have hS1 : Chebyshev.psi (1 : ℝ) - Chebyshev.theta (1 : ℝ) = 0 := by
    have h := S_one
    push_cast at h
    exact h
  push_cast at hs hsp hb ⊢
  linarith [hS1, hs, hsp, hb]
private theorem S_8_le :
    Chebyshev.psi (8 : ℝ) - Chebyshev.theta (8 : ℝ) ≤ 1.3862943616 := by
  have hs := S_prev (n := 8) (m := 7) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 8 : ℝ) = Real.log 2 :=
    Lambda_pow 2 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 8 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 4) (b := 7) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_4_le, hs, hsp, hb]
private theorem S_9_le :
    Chebyshev.psi (9 : ℝ) - Chebyshev.theta (9 : ℝ) ≤ 2.4849066504 := by
  have hs := S_prev (n := 9) (m := 8) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 9 : ℝ) = Real.log 3 :=
    Lambda_pow 3 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 9 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 8) (b := 8) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_8_le, hs, hsp, hb]
private theorem S_16_le :
    Chebyshev.psi (16 : ℝ) - Chebyshev.theta (16 : ℝ) ≤ 3.1780538312 := by
  have hs := S_prev (n := 16) (m := 15) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 16 : ℝ) = Real.log 2 :=
    Lambda_pow 2 4 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 16 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 9) (b := 15) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_9_le, hs, hsp, hb]
private theorem S_25_le :
    Chebyshev.psi (25 : ℝ) - Chebyshev.theta (25 : ℝ) ≤ 4.7874917438 := by
  have hs := S_prev (n := 25) (m := 24) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 25 : ℝ) = Real.log 5 :=
    Lambda_pow 5 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 25 : ℝ) ≤ 1.6094379126 := by
    rw [hl]; exact log_5_le
  have hsp := S_eq_of_noPP (a := 16) (b := 24) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_16_le, hs, hsp, hb]
private theorem S_27_le :
    Chebyshev.psi (27 : ℝ) - Chebyshev.theta (27 : ℝ) ≤ 5.8861040326 := by
  have hs := S_prev (n := 27) (m := 26) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 27 : ℝ) = Real.log 3 :=
    Lambda_pow 3 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 27 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 25) (b := 26) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_25_le, hs, hsp, hb]
private theorem S_32_le :
    Chebyshev.psi (32 : ℝ) - Chebyshev.theta (32 : ℝ) ≤ 6.5792512134 := by
  have hs := S_prev (n := 32) (m := 31) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 32 : ℝ) = Real.log 2 :=
    Lambda_pow 2 5 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 32 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 27) (b := 31) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_27_le, hs, hsp, hb]
private theorem S_49_le :
    Chebyshev.psi (49 : ℝ) - Chebyshev.theta (49 : ℝ) ≤ 8.5251622134 := by
  have hs := S_prev (n := 49) (m := 48) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 49 : ℝ) = Real.log 7 :=
    Lambda_pow 7 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 49 : ℝ) ≤ 1.945911 := by
    rw [hl]; exact log_7_le
  have hsp := S_eq_of_noPP (a := 32) (b := 48) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_32_le, hs, hsp, hb]
private theorem S_64_le :
    Chebyshev.psi (64 : ℝ) - Chebyshev.theta (64 : ℝ) ≤ 9.2183093942 := by
  have hs := S_prev (n := 64) (m := 63) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 64 : ℝ) = Real.log 2 :=
    Lambda_pow 2 6 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 64 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 49) (b := 63) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_49_le, hs, hsp, hb]
private theorem S_81_le :
    Chebyshev.psi (81 : ℝ) - Chebyshev.theta (81 : ℝ) ≤ 10.316921683 := by
  have hs := S_prev (n := 81) (m := 80) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 81 : ℝ) = Real.log 3 :=
    Lambda_pow 3 4 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 81 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 64) (b := 80) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_64_le, hs, hsp, hb]
private theorem S_121_le :
    Chebyshev.psi (121 : ℝ) - Chebyshev.theta (121 : ℝ) ≤ 12.714817683 := by
  have hs := S_prev (n := 121) (m := 120) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 121 : ℝ) = Real.log 11 :=
    Lambda_pow 11 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 121 : ℝ) ≤ 2.397896 := by
    rw [hl]; exact log_11_le
  have hsp := S_eq_of_noPP (a := 81) (b := 120) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_81_le, hs, hsp, hb]
private theorem S_125_le :
    Chebyshev.psi (125 : ℝ) - Chebyshev.theta (125 : ℝ) ≤ 14.3242555956 := by
  have hs := S_prev (n := 125) (m := 124) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 125 : ℝ) = Real.log 5 :=
    Lambda_pow 5 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 125 : ℝ) ≤ 1.6094379126 := by
    rw [hl]; exact log_5_le
  have hsp := S_eq_of_noPP (a := 121) (b := 124) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_121_le, hs, hsp, hb]
private theorem S_128_le :
    Chebyshev.psi (128 : ℝ) - Chebyshev.theta (128 : ℝ) ≤ 15.0174027764 := by
  have hs := S_prev (n := 128) (m := 127) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 128 : ℝ) = Real.log 2 :=
    Lambda_pow 2 7 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 128 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 125) (b := 127) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_125_le, hs, hsp, hb]
private theorem S_169_le :
    Chebyshev.psi (169 : ℝ) - Chebyshev.theta (169 : ℝ) ≤ 17.5823527764 := by
  have hs := S_prev (n := 169) (m := 168) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 169 : ℝ) = Real.log 13 :=
    Lambda_pow 13 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 169 : ℝ) ≤ 2.564950 := by
    rw [hl]; exact log_13_le
  have hsp := S_eq_of_noPP (a := 128) (b := 168) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_128_le, hs, hsp, hb]
private theorem S_243_le :
    Chebyshev.psi (243 : ℝ) - Chebyshev.theta (243 : ℝ) ≤ 18.6809650652 := by
  have hs := S_prev (n := 243) (m := 242) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 243 : ℝ) = Real.log 3 :=
    Lambda_pow 3 5 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 243 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 169) (b := 242) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_169_le, hs, hsp, hb]
private theorem S_256_le :
    Chebyshev.psi (256 : ℝ) - Chebyshev.theta (256 : ℝ) ≤ 19.374112246 := by
  have hs := S_prev (n := 256) (m := 255) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 256 : ℝ) = Real.log 2 :=
    Lambda_pow 2 8 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 256 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 243) (b := 255) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_243_le, hs, hsp, hb]
private theorem S_289_le :
    Chebyshev.psi (289 : ℝ) - Chebyshev.theta (289 : ℝ) ≤ 22.207326246 := by
  have hs := S_prev (n := 289) (m := 288) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 289 : ℝ) = Real.log 17 :=
    Lambda_pow 17 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 289 : ℝ) ≤ 2.833214 := by
    rw [hl]; exact log_17_le
  have hsp := S_eq_of_noPP (a := 256) (b := 288) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_256_le, hs, hsp, hb]
private theorem S_343_le :
    Chebyshev.psi (343 : ℝ) - Chebyshev.theta (343 : ℝ) ≤ 24.153237246 := by
  have hs := S_prev (n := 343) (m := 342) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 343 : ℝ) = Real.log 7 :=
    Lambda_pow 7 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 343 : ℝ) ≤ 1.945911 := by
    rw [hl]; exact log_7_le
  have hsp := S_eq_of_noPP (a := 289) (b := 342) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_289_le, hs, hsp, hb]
private theorem S_361_le :
    Chebyshev.psi (361 : ℝ) - Chebyshev.theta (361 : ℝ) ≤ 27.097676246 := by
  have hs := S_prev (n := 361) (m := 360) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 361 : ℝ) = Real.log 19 :=
    Lambda_pow 19 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 361 : ℝ) ≤ 2.944439 := by
    rw [hl]; exact log_19_le
  have hsp := S_eq_of_noPP (a := 343) (b := 360) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_343_le, hs, hsp, hb]
private theorem S_512_le :
    Chebyshev.psi (512 : ℝ) - Chebyshev.theta (512 : ℝ) ≤ 27.7908234268 := by
  have hs := S_prev (n := 512) (m := 511) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 512 : ℝ) = Real.log 2 :=
    Lambda_pow 2 9 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 512 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 361) (b := 511) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_361_le, hs, hsp, hb]
private theorem S_529_le :
    Chebyshev.psi (529 : ℝ) - Chebyshev.theta (529 : ℝ) ≤ 30.9263234268 := by
  have hs := S_prev (n := 529) (m := 528) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 529 : ℝ) = Real.log 23 :=
    Lambda_pow 23 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 529 : ℝ) ≤ 3.1355 := by
    rw [hl]; exact log_23_le
  have hsp := S_eq_of_noPP (a := 512) (b := 528) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_512_le, hs, hsp, hb]
private theorem S_625_le :
    Chebyshev.psi (625 : ℝ) - Chebyshev.theta (625 : ℝ) ≤ 32.5357613394 := by
  have hs := S_prev (n := 625) (m := 624) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 625 : ℝ) = Real.log 5 :=
    Lambda_pow 5 4 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 625 : ℝ) ≤ 1.6094379126 := by
    rw [hl]; exact log_5_le
  have hsp := S_eq_of_noPP (a := 529) (b := 624) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_529_le, hs, hsp, hb]
private theorem S_729_le :
    Chebyshev.psi (729 : ℝ) - Chebyshev.theta (729 : ℝ) ≤ 33.6343736282 := by
  have hs := S_prev (n := 729) (m := 728) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 729 : ℝ) = Real.log 3 :=
    Lambda_pow 3 6 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 729 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 625) (b := 728) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_625_le, hs, hsp, hb]
private theorem S_841_le :
    Chebyshev.psi (841 : ℝ) - Chebyshev.theta (841 : ℝ) ≤ 37.0016736282 := by
  have hs := S_prev (n := 841) (m := 840) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 841 : ℝ) = Real.log 29 :=
    Lambda_pow 29 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 841 : ℝ) ≤ 3.3673 := by
    rw [hl]; exact log_29_le
  have hsp := S_eq_of_noPP (a := 729) (b := 840) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_729_le, hs, hsp, hb]
private theorem S_961_le :
    Chebyshev.psi (961 : ℝ) - Chebyshev.theta (961 : ℝ) ≤ 40.4356736282 := by
  have hs := S_prev (n := 961) (m := 960) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 961 : ℝ) = Real.log 31 :=
    Lambda_pow 31 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 961 : ℝ) ≤ 3.4340 := by
    rw [hl]; exact log_31_le
  have hsp := S_eq_of_noPP (a := 841) (b := 960) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_841_le, hs, hsp, hb]
private theorem S_1024_le :
    Chebyshev.psi (1024 : ℝ) - Chebyshev.theta (1024 : ℝ) ≤ 41.128820809 := by
  have hs := S_prev (n := 1024) (m := 1023) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 1024 : ℝ) = Real.log 2 :=
    Lambda_pow 2 10 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 1024 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 961) (b := 1023) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_961_le, hs, hsp, hb]
private theorem S_1331_le :
    Chebyshev.psi (1331 : ℝ) - Chebyshev.theta (1331 : ℝ) ≤ 43.526716809 := by
  have hs := S_prev (n := 1331) (m := 1330) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 1331 : ℝ) = Real.log 11 :=
    Lambda_pow 11 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 1331 : ℝ) ≤ 2.397896 := by
    rw [hl]; exact log_11_le
  have hsp := S_eq_of_noPP (a := 1024) (b := 1330) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_1024_le, hs, hsp, hb]
private theorem S_1369_le :
    Chebyshev.psi (1369 : ℝ) - Chebyshev.theta (1369 : ℝ) ≤ 47.137716809 := by
  have hs := S_prev (n := 1369) (m := 1368) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 1369 : ℝ) = Real.log 37 :=
    Lambda_pow 37 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 1369 : ℝ) ≤ 3.6110 := by
    rw [hl]; exact log_37_le
  have hsp := S_eq_of_noPP (a := 1331) (b := 1368) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_1331_le, hs, hsp, hb]
private theorem S_1681_le :
    Chebyshev.psi (1681 : ℝ) - Chebyshev.theta (1681 : ℝ) ≤ 50.851316809 := by
  have hs := S_prev (n := 1681) (m := 1680) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 1681 : ℝ) = Real.log 41 :=
    Lambda_pow 41 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 1681 : ℝ) ≤ 3.7136 := by
    rw [hl]; exact log_41_le
  have hsp := S_eq_of_noPP (a := 1369) (b := 1680) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_1369_le, hs, hsp, hb]
private theorem S_1849_le :
    Chebyshev.psi (1849 : ℝ) - Chebyshev.theta (1849 : ℝ) ≤ 54.612616809 := by
  have hs := S_prev (n := 1849) (m := 1848) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 1849 : ℝ) = Real.log 43 :=
    Lambda_pow 43 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 1849 : ℝ) ≤ 3.7613 := by
    rw [hl]; exact log_43_le
  have hsp := S_eq_of_noPP (a := 1681) (b := 1848) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_1681_le, hs, hsp, hb]
private theorem S_2048_le :
    Chebyshev.psi (2048 : ℝ) - Chebyshev.theta (2048 : ℝ) ≤ 55.3057639898 := by
  have hs := S_prev (n := 2048) (m := 2047) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 2048 : ℝ) = Real.log 2 :=
    Lambda_pow 2 11 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 2048 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 1849) (b := 2047) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_1849_le, hs, hsp, hb]
private theorem S_2187_le :
    Chebyshev.psi (2187 : ℝ) - Chebyshev.theta (2187 : ℝ) ≤ 56.4043762786 := by
  have hs := S_prev (n := 2187) (m := 2186) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 2187 : ℝ) = Real.log 3 :=
    Lambda_pow 3 7 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 2187 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 2048) (b := 2186) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_2048_le, hs, hsp, hb]
private theorem S_2197_le :
    Chebyshev.psi (2197 : ℝ) - Chebyshev.theta (2197 : ℝ) ≤ 58.9693262786 := by
  have hs := S_prev (n := 2197) (m := 2196) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 2197 : ℝ) = Real.log 13 :=
    Lambda_pow 13 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 2197 : ℝ) ≤ 2.564950 := by
    rw [hl]; exact log_13_le
  have hsp := S_eq_of_noPP (a := 2187) (b := 2196) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_2187_le, hs, hsp, hb]
private theorem S_2209_le :
    Chebyshev.psi (2209 : ℝ) - Chebyshev.theta (2209 : ℝ) ≤ 62.8195262786 := by
  have hs := S_prev (n := 2209) (m := 2208) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 2209 : ℝ) = Real.log 47 :=
    Lambda_pow 47 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 2209 : ℝ) ≤ 3.8502 := by
    rw [hl]; exact log_47_le
  have hsp := S_eq_of_noPP (a := 2197) (b := 2208) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_2197_le, hs, hsp, hb]
private theorem S_2401_le :
    Chebyshev.psi (2401 : ℝ) - Chebyshev.theta (2401 : ℝ) ≤ 64.7654372786 := by
  have hs := S_prev (n := 2401) (m := 2400) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 2401 : ℝ) = Real.log 7 :=
    Lambda_pow 7 4 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 2401 : ℝ) ≤ 1.945911 := by
    rw [hl]; exact log_7_le
  have hsp := S_eq_of_noPP (a := 2209) (b := 2400) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_2209_le, hs, hsp, hb]
private theorem S_2809_le :
    Chebyshev.psi (2809 : ℝ) - Chebyshev.theta (2809 : ℝ) ≤ 68.7357372786 := by
  have hs := S_prev (n := 2809) (m := 2808) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 2809 : ℝ) = Real.log 53 :=
    Lambda_pow 53 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 2809 : ℝ) ≤ 3.9703 := by
    rw [hl]; exact log_53_le
  have hsp := S_eq_of_noPP (a := 2401) (b := 2808) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_2401_le, hs, hsp, hb]
private theorem S_3125_le :
    Chebyshev.psi (3125 : ℝ) - Chebyshev.theta (3125 : ℝ) ≤ 70.3451751912 := by
  have hs := S_prev (n := 3125) (m := 3124) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 3125 : ℝ) = Real.log 5 :=
    Lambda_pow 5 5 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 3125 : ℝ) ≤ 1.6094379126 := by
    rw [hl]; exact log_5_le
  have hsp := S_eq_of_noPP (a := 2809) (b := 3124) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_2809_le, hs, hsp, hb]
private theorem S_3481_le :
    Chebyshev.psi (3481 : ℝ) - Chebyshev.theta (3481 : ℝ) ≤ 74.4227751912 := by
  have hs := S_prev (n := 3481) (m := 3480) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 3481 : ℝ) = Real.log 59 :=
    Lambda_pow 59 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 3481 : ℝ) ≤ 4.0776 := by
    rw [hl]; exact log_59_le
  have hsp := S_eq_of_noPP (a := 3125) (b := 3480) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_3125_le, hs, hsp, hb]
private theorem S_3721_le :
    Chebyshev.psi (3721 : ℝ) - Chebyshev.theta (3721 : ℝ) ≤ 78.5336751912 := by
  have hs := S_prev (n := 3721) (m := 3720) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 3721 : ℝ) = Real.log 61 :=
    Lambda_pow 61 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 3721 : ℝ) ≤ 4.1109 := by
    rw [hl]; exact log_61_le
  have hsp := S_eq_of_noPP (a := 3481) (b := 3720) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_3481_le, hs, hsp, hb]
private theorem S_4096_le :
    Chebyshev.psi (4096 : ℝ) - Chebyshev.theta (4096 : ℝ) ≤ 79.226822372 := by
  have hs := S_prev (n := 4096) (m := 4095) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 4096 : ℝ) = Real.log 2 :=
    Lambda_pow 2 12 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 4096 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 3721) (b := 4095) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_3721_le, hs, hsp, hb]
private theorem S_4489_le :
    Chebyshev.psi (4489 : ℝ) - Chebyshev.theta (4489 : ℝ) ≤ 83.431522372 := by
  have hs := S_prev (n := 4489) (m := 4488) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 4489 : ℝ) = Real.log 67 :=
    Lambda_pow 67 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 4489 : ℝ) ≤ 4.2047 := by
    rw [hl]; exact log_67_le
  have hsp := S_eq_of_noPP (a := 4096) (b := 4488) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_4096_le, hs, hsp, hb]
private theorem S_4913_le :
    Chebyshev.psi (4913 : ℝ) - Chebyshev.theta (4913 : ℝ) ≤ 86.264736372 := by
  have hs := S_prev (n := 4913) (m := 4912) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 4913 : ℝ) = Real.log 17 :=
    Lambda_pow 17 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 4913 : ℝ) ≤ 2.833214 := by
    rw [hl]; exact log_17_le
  have hsp := S_eq_of_noPP (a := 4489) (b := 4912) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_4489_le, hs, hsp, hb]
private theorem S_5041_le :
    Chebyshev.psi (5041 : ℝ) - Chebyshev.theta (5041 : ℝ) ≤ 90.527436372 := by
  have hs := S_prev (n := 5041) (m := 5040) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 5041 : ℝ) = Real.log 71 :=
    Lambda_pow 71 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 5041 : ℝ) ≤ 4.2627 := by
    rw [hl]; exact log_71_le
  have hsp := S_eq_of_noPP (a := 4913) (b := 5040) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_4913_le, hs, hsp, hb]
private theorem S_5329_le :
    Chebyshev.psi (5329 : ℝ) - Chebyshev.theta (5329 : ℝ) ≤ 94.817936372 := by
  have hs := S_prev (n := 5329) (m := 5328) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 5329 : ℝ) = Real.log 73 :=
    Lambda_pow 73 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 5329 : ℝ) ≤ 4.2905 := by
    rw [hl]; exact log_73_le
  have hsp := S_eq_of_noPP (a := 5041) (b := 5328) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_5041_le, hs, hsp, hb]
private theorem S_6241_le :
    Chebyshev.psi (6241 : ℝ) - Chebyshev.theta (6241 : ℝ) ≤ 99.187436372 := by
  have hs := S_prev (n := 6241) (m := 6240) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 6241 : ℝ) = Real.log 79 :=
    Lambda_pow 79 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 6241 : ℝ) ≤ 4.3695 := by
    rw [hl]; exact log_79_le
  have hsp := S_eq_of_noPP (a := 5329) (b := 6240) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_5329_le, hs, hsp, hb]
private theorem S_6561_le :
    Chebyshev.psi (6561 : ℝ) - Chebyshev.theta (6561 : ℝ) ≤ 100.2860486608 := by
  have hs := S_prev (n := 6561) (m := 6560) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 6561 : ℝ) = Real.log 3 :=
    Lambda_pow 3 8 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 6561 : ℝ) ≤ 1.0986122888 := by
    rw [hl]; exact log_3_le
  have hsp := S_eq_of_noPP (a := 6241) (b := 6560) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_6241_le, hs, hsp, hb]
private theorem S_6859_le :
    Chebyshev.psi (6859 : ℝ) - Chebyshev.theta (6859 : ℝ) ≤ 103.2304876608 := by
  have hs := S_prev (n := 6859) (m := 6858) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 6859 : ℝ) = Real.log 19 :=
    Lambda_pow 19 3 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 6859 : ℝ) ≤ 2.944439 := by
    rw [hl]; exact log_19_le
  have hsp := S_eq_of_noPP (a := 6561) (b := 6858) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_6561_le, hs, hsp, hb]
private theorem S_6889_le :
    Chebyshev.psi (6889 : ℝ) - Chebyshev.theta (6889 : ℝ) ≤ 107.6493876608 := by
  have hs := S_prev (n := 6889) (m := 6888) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 6889 : ℝ) = Real.log 83 :=
    Lambda_pow 83 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 6889 : ℝ) ≤ 4.4189 := by
    rw [hl]; exact log_83_le
  have hsp := S_eq_of_noPP (a := 6859) (b := 6888) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_6859_le, hs, hsp, hb]
private theorem S_7921_le :
    Chebyshev.psi (7921 : ℝ) - Chebyshev.theta (7921 : ℝ) ≤ 112.1380876608 := by
  have hs := S_prev (n := 7921) (m := 7920) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 7921 : ℝ) = Real.log 89 :=
    Lambda_pow 89 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 7921 : ℝ) ≤ 4.4887 := by
    rw [hl]; exact log_89_le
  have hsp := S_eq_of_noPP (a := 6889) (b := 7920) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_6889_le, hs, hsp, hb]
private theorem S_8192_le :
    Chebyshev.psi (8192 : ℝ) - Chebyshev.theta (8192 : ℝ) ≤ 112.8312348416 := by
  have hs := S_prev (n := 8192) (m := 8191) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 8192 : ℝ) = Real.log 2 :=
    Lambda_pow 2 13 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 8192 : ℝ) ≤ 0.6931471808 := by
    rw [hl]; exact log_2_le
  have hsp := S_eq_of_noPP (a := 7921) (b := 8191) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_7921_le, hs, hsp, hb]
private theorem S_9409_le :
    Chebyshev.psi (9409 : ℝ) - Chebyshev.theta (9409 : ℝ) ≤ 117.4060348416 := by
  have hs := S_prev (n := 9409) (m := 9408) (by norm_num) (by norm_num) (by norm_num)
  have hl : (ArithmeticFunction.vonMangoldt 9409 : ℝ) = Real.log 97 :=
    Lambda_pow 97 2 (by norm_num) (by norm_num)
  have hb : (ArithmeticFunction.vonMangoldt 9409 : ℝ) ≤ 4.5748 := by
    rw [hl]; exact log_97_le
  have hsp := S_eq_of_noPP (a := 8192) (b := 9408) (by norm_num) (by norm_num) (by decide)
  push_cast at hs hsp hb ⊢
  linarith [S_8192_le, hs, hsp, hb]
private theorem S_lt_sqrt : ∀ n : ℕ, 1 ≤ n → n ≤ 10000 →
    Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) < 1.4262 * √(n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 hn
    by_cases hL : n ∈ ({4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine lt_of_le_of_lt S_4_le ?_
        have hq : (2 : ℝ) ≤ √(4 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_8_le ?_
        have hq : (2.828427 : ℝ) ≤ √(8 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_9_le ?_
        have hq : (3 : ℝ) ≤ √(9 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_16_le ?_
        have hq : (4 : ℝ) ≤ √(16 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_25_le ?_
        have hq : (5 : ℝ) ≤ √(25 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_27_le ?_
        have hq : (5.196152 : ℝ) ≤ √(27 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_32_le ?_
        have hq : (5.656854 : ℝ) ≤ √(32 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_49_le ?_
        have hq : (7 : ℝ) ≤ √(49 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_64_le ?_
        have hq : (8 : ℝ) ≤ √(64 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_81_le ?_
        have hq : (9 : ℝ) ≤ √(81 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_121_le ?_
        have hq : (11 : ℝ) ≤ √(121 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_125_le ?_
        have hq : (11.180339 : ℝ) ≤ √(125 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_128_le ?_
        have hq : (11.313708 : ℝ) ≤ √(128 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_169_le ?_
        have hq : (13 : ℝ) ≤ √(169 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_243_le ?_
        have hq : (15.588457 : ℝ) ≤ √(243 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_256_le ?_
        have hq : (16 : ℝ) ≤ √(256 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_289_le ?_
        have hq : (17 : ℝ) ≤ √(289 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_343_le ?_
        have hq : (18.520259 : ℝ) ≤ √(343 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_361_le ?_
        have hq : (19 : ℝ) ≤ √(361 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_512_le ?_
        have hq : (22.627416 : ℝ) ≤ √(512 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_529_le ?_
        have hq : (23 : ℝ) ≤ √(529 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_625_le ?_
        have hq : (25 : ℝ) ≤ √(625 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_729_le ?_
        have hq : (27 : ℝ) ≤ √(729 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_841_le ?_
        have hq : (29 : ℝ) ≤ √(841 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_961_le ?_
        have hq : (31 : ℝ) ≤ √(961 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_1024_le ?_
        have hq : (32 : ℝ) ≤ √(1024 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_1331_le ?_
        have hq : (36.482872 : ℝ) ≤ √(1331 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_1369_le ?_
        have hq : (37 : ℝ) ≤ √(1369 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_1681_le ?_
        have hq : (41 : ℝ) ≤ √(1681 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_1849_le ?_
        have hq : (43 : ℝ) ≤ √(1849 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_2048_le ?_
        have hq : (45.254833 : ℝ) ≤ √(2048 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_2187_le ?_
        have hq : (46.765371 : ℝ) ≤ √(2187 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_2197_le ?_
        have hq : (46.872166 : ℝ) ≤ √(2197 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_2209_le ?_
        have hq : (47 : ℝ) ≤ √(2209 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_2401_le ?_
        have hq : (49 : ℝ) ≤ √(2401 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_2809_le ?_
        have hq : (53 : ℝ) ≤ √(2809 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_3125_le ?_
        have hq : (55.901699 : ℝ) ≤ √(3125 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_3481_le ?_
        have hq : (59 : ℝ) ≤ √(3481 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_3721_le ?_
        have hq : (61 : ℝ) ≤ √(3721 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_4096_le ?_
        have hq : (64 : ℝ) ≤ √(4096 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_4489_le ?_
        have hq : (67 : ℝ) ≤ √(4489 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_4913_le ?_
        have hq : (70.092795 : ℝ) ≤ √(4913 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_5041_le ?_
        have hq : (71 : ℝ) ≤ √(5041 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_5329_le ?_
        have hq : (73 : ℝ) ≤ √(5329 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_6241_le ?_
        have hq : (79 : ℝ) ≤ √(6241 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_6561_le ?_
        have hq : (81 : ℝ) ≤ √(6561 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_6859_le ?_
        have hq : (82.819079 : ℝ) ≤ √(6859 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_6889_le ?_
        have hq : (83 : ℝ) ≤ √(6889 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_7921_le ?_
        have hq : (89 : ℝ) ≤ √(7921 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_8192_le ?_
        have hq : (90.509667 : ℝ) ≤ √(8192 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
      · refine lt_of_le_of_lt S_9409_le ?_
        have hq : (97 : ℝ) ≤ √(9409 : ℝ) :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        linarith
    · rcases Nat.lt_or_ge n 2 with hlt | hge
      · have hn1 : n = 1 := by omega
        subst hn1
        have hS1 : Chebyshev.psi ((1:ℕ):ℝ) - Chebyshev.theta ((1:ℕ):ℝ) = 0 := S_one
        have hq : (0:ℝ) < √((1:ℕ):ℝ) := by push_cast; rw [Real.sqrt_one]; norm_num
        push_cast at hS1 hq ⊢
        linarith [hS1, hq]
      · have hstep : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
            = Chebyshev.psi ((n - 1 : ℕ) : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) := by
          rw [S_succ (n := n) (by omega)]
          by_cases hpk : n.Prime
          · rw [if_pos hpk, add_zero]
          · have hlam : (ArithmeticFunction.vonMangoldt n : ℝ) = 0 := by
              rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
              rintro ⟨p, kk, hpp, hk0, heq⟩
              have hk2 : 2 ≤ kk := by
                rcases Nat.lt_or_ge kk 2 with h2 | h2
                · interval_cases kk
                  exact absurd (show Nat.Prime n from by rw [← heq]; simpa using Nat.prime_iff.mpr hpp) hpk
                · exact h2
              have hmem := pp_mem (Nat.prime_iff.mpr hpp) hk2 (by rw [heq]; exact hn)
              exact hL (by rw [← heq]; exact hmem)
            rw [if_neg hpk, hlam, add_zero]
        rw [hstep]
        have hprev := ih (n - 1) (by omega) (by omega) (by omega)
        refine lt_of_lt_of_le hprev ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1.4262)
        apply Real.sqrt_le_sqrt
        push_cast
        exact_mod_cast Nat.sub_le n 1

/-- The scalar inequality of the middle range. -/
private theorem stage2 {y : ℝ} (hy : 10000 ≤ y) :
    1.0986122888 * (√y + y ^ ((1:ℝ)/3) + y ^ ((1:ℝ)/5)) < 1.4262 * √y := by
  have hy0 : 0 < y := by linarith
  have hy1 : (0:ℝ) < √y := Real.sqrt_pos.mpr hy0
  have hpow6 : ((4.6415 : ℝ) ^ (6:ℕ)) ^ ((1:ℝ)/6) = 4.6415 := by
    rw [← Real.rpow_natCast (4.6415) 6, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4.6415)]
    norm_num
  have hpow10 : ((15.8488 : ℝ) ^ (10:ℕ)) ^ ((1:ℝ)/10) = 15.8488 := by
    rw [← Real.rpow_natCast (15.8488) 10, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 15.8488)]
    norm_num
  have hpowy : ((y ^ (3:ℕ)) ^ ((1:ℝ)/10)) = y ^ ((3:ℝ)/10) := by
    rw [← Real.rpow_natCast y 3, ← Real.rpow_mul (le_of_lt hy0)]
    norm_num
  have h6 : (4.6415 : ℝ) ≤ y ^ ((1:ℝ)/6) := by
    have hbase : (4.6415 : ℝ) ^ (6:ℕ) ≤ y := by
      have h2 : (4.6415 : ℝ) ^ (6:ℕ) ≤ ((10000:ℕ):ℝ) := by norm_num
      have h3 : ((10000:ℕ):ℝ) ≤ y := by exact_mod_cast hy
      exact le_trans h2 h3
    have h4 := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (4.6415:ℝ)^(6:ℕ)) hbase
      (by norm_num : (0:ℝ) ≤ (1:ℝ)/6)
    rw [hpow6] at h4
    exact h4
  have h10 : (15.8488 : ℝ) ≤ y ^ ((3:ℝ)/10) := by
    have hbase : (15.8488 : ℝ) ^ (10:ℕ) ≤ y ^ (3:ℕ) := by
      have h2 : (15.8488 : ℝ) ^ (10:ℕ) ≤ ((10000:ℕ):ℝ) ^ (3:ℕ) := by norm_num
      have h3 : ((10000:ℕ):ℝ) ^ (3:ℕ) ≤ y ^ (3:ℕ) := by
        apply pow_le_pow_left₀ (by norm_num)
        exact_mod_cast hy
      exact le_trans h2 h3
    have h4 := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (15.8488:ℝ)^(10:ℕ)) hbase
      (by norm_num : (0:ℝ) ≤ (1:ℝ)/10)
    rw [hpow10, hpowy] at h4
    exact h4
  have e3 : y ^ ((1:ℝ)/3) = √y / y ^ ((1:ℝ)/6) := by
    rw [Real.sqrt_eq_rpow, eq_div_iff (by positivity), ← Real.rpow_add hy0]
    norm_num
  have e5 : y ^ ((1:ℝ)/5) = √y / y ^ ((3:ℝ)/10) := by
    rw [Real.sqrt_eq_rpow, eq_div_iff (by positivity), ← Real.rpow_add hy0]
    norm_num
  have hb3 : √y / y ^ ((1:ℝ)/6) ≤ √y / 4.6415 :=
    div_le_div_of_nonneg_left (le_of_lt hy1) (by norm_num) h6
  have hb5 : √y / y ^ ((3:ℝ)/10) ≤ √y / 15.8488 :=
    div_le_div_of_nonneg_left (le_of_lt hy1) (by norm_num) h10
  have step : 1.0986122888 * (√y + y ^ ((1:ℝ)/3) + y ^ ((1:ℝ)/5))
      ≤ 1.0986122888 * (√y + √y / 4.6415 + √y / 15.8488) := by
    rw [e3, e5]
    nlinarith [hb3, hb5, hy1]
  have hfac : (1.0986122888 : ℝ) * (1 + 10000/46415 + 10000/158488) < 1.4262 := by norm_num
  have hkey := mul_lt_mul_of_pos_right hfac hy1
  have ecomp : (1.0986122888 : ℝ) * (√y + √y / 4.6415 + √y / 15.8488)
      = 1.0986122888 * (1 + 10000/46415 + 10000/158488) * √y := by
    field_simp
    ring
  linarith [step, hkey, ecomp]

end RS62Aux
/-- LEAF: Rosser-Schoenfeld 1962 Theorem 13, display (3.36) p. 71, cited by EP2022 p. 44 as
[11] Theorem 13: `ψ(x) - θ(x) < 1.42620 x^{1/2}` for `0 < x`. A classical cited input,
checked on the rendered page. EASY to state, its proof in the source is a tabulation for
`x < 50653` and an analytic argument above. -/
theorem rs62_thm13 (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x - Chebyshev.theta x < 1.4262 * √x := by
  rcases lt_or_ge x 2 with h2 | h2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2, Chebyshev.theta_eq_zero_of_lt_two h2]
    have hq : 0 < √x := Real.sqrt_pos.mpr hx
    linarith
  rcases lt_or_ge x 10000 with h4 | h4
  · rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.theta_eq_theta_coe_floor]
    have hx0 : 0 ≤ x := le_of_lt hx
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1:ℝ) ≤ x))
    have h2' : ⌊x⌋₊ ≤ 10000 := by
      have hlt : (⌊x⌋₊ : ℝ) < 10000 := lt_of_le_of_lt hfl h4
      exact_mod_cast hlt.le
    exact lt_of_lt_of_le (RS62Aux.S_lt_sqrt ⌊x⌋₊ h1 h2')
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfl) (by norm_num))
  rcases lt_or_ge x (10 ^ 8) with h8 | h8
  · have hx0 : 0 ≤ x := le_of_lt hx
    have hCP := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have e2 : x ^ ((2:ℝ)⁻¹) = √x := by rw [Real.sqrt_eq_rpow]; norm_num
    have e3 : x ^ ((3:ℝ)⁻¹) = x ^ ((1:ℝ)/3) := by norm_num
    have e5 : x ^ ((5:ℝ)⁻¹) = x ^ ((1:ℝ)/5) := by norm_num
    rw [e2, e3, e5] at hCP
    have hsq : √x < 10001 := by
      have hlt : √x < 10000 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      linarith
    have hs1 : Chebyshev.psi (√x) ≤ Real.log 3 * √x :=
      LeanLab.Common.PsiTheta.psi_le_log3_mul (by positivity) (by linarith)
    have hc3 : x ^ ((1:ℝ)/3) < 10001 := by
      have hcube : (x ^ ((1:ℝ)/3)) ^ 3 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
      have hpos : (0:ℝ) ≤ x ^ ((1:ℝ)/3) := Real.rpow_nonneg hx0 _
      have h465 : x ^ ((1:ℝ)/3) < 465 := by
        by_contra hge
        have hge' : (465:ℝ) ≤ x ^ ((1:ℝ)/3) := by linarith
        have h1 : (465:ℝ) ^ 3 ≤ (x ^ ((1:ℝ)/3)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge' 3
        rw [hcube] at h1
        norm_num at h1
        linarith
      linarith
    have hc5 : x ^ ((1:ℝ)/5) < 10001 := by
      have hpow : (x ^ ((1:ℝ)/5)) ^ 5 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
      have hpos : (0:ℝ) ≤ x ^ ((1:ℝ)/5) := Real.rpow_nonneg hx0 _
      have h41 : x ^ ((1:ℝ)/5) < 41 := by
        by_contra hge
        have hge' : (41:ℝ) ≤ x ^ ((1:ℝ)/5) := by linarith
        have h1 : (41:ℝ) ^ 5 ≤ (x ^ ((1:ℝ)/5)) ^ 5 := pow_le_pow_left₀ (by norm_num) hge' 5
        rw [hpow] at h1
        norm_num at h1
        linarith
      linarith
    have hs3 : Chebyshev.psi (x ^ ((1:ℝ)/3)) ≤ Real.log 3 * x ^ ((1:ℝ)/3) :=
      LeanLab.Common.PsiTheta.psi_le_log3_mul (Real.rpow_nonneg hx0 _) (by linarith)
    have hs5 : Chebyshev.psi (x ^ ((1:ℝ)/5)) ≤ Real.log 3 * x ^ ((1:ℝ)/5) :=
      LeanLab.Common.PsiTheta.psi_le_log3_mul (Real.rpow_nonneg hx0 _) (by linarith)
    have hkey := RS62Aux.stage2 (y := x) (by linarith)
    have hlog3 := Real.log_three_lt_d9
    have hspos : 0 < √x := Real.sqrt_pos.mpr hx
    have hp3 : 0 < x ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by linarith) _
    have hp5 : 0 < x ^ ((1:ℝ)/5) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith [hCP, hs1, hs3, hs5, hkey, hlog3, hspos, hp3, hp5]
  · have h125 := LeanLab.Common.PsiTheta.psi_sub_theta_lt_125 h8
    have hq : 0 < √x := Real.sqrt_pos.mpr hx
    linarith


/-- PROVED: `θ(x; q, a)` is the prime part of the sum defining `ψ(x; q, a)`. -/
theorem thetaAP_eq (q a : ℕ) (x : ℝ) : thetaAP q a x =
    ∑ n ∈ ((Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)).filter (fun n => n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℝ) := by
  unfold thetaAP
  have hs : (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q)
      = ((Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)).filter (fun n => n.Prime) := by
    ext n
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h2.one_lt.le, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨by omega, h4, h3⟩
  rw [hs]
  refine sum_congr rfl fun n hn => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hn).2]

/-- PROVED: EP2022 p. 44 before (51), `0 ≤ ψ(x; q, a) - θ(x; q, a) ≤ ψ(x) - θ(x)`. -/
theorem psiAP_sub_thetaAP_bounds (q a : ℕ) (x : ℝ) :
    0 ≤ psiAP q a x - thetaAP q a x ∧
      psiAP q a x - thetaAP q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hsplit := sum_filter_add_sum_filter_not ((Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q))
    (fun n => n.Prime) (fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
  have hd : psiAP q a x - thetaAP q a x =
      ∑ n ∈ ((Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [thetaAP_eq]; unfold psiAP; linarith
  rw [hd, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  constructor
  · exact sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  · apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_filter, mem_Icc, mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
    · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg

/-- EP2022 display (51) p. 44. Was a LEAF; PROVED by S70 from `rs62_thm13` and
`psiAP_sub_thetaAP_bounds`, so it is CONDITIONAL ON the cited Rosser-Schoenfeld 1962
Theorem 13 only. -/
theorem display_51 (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x) :
    |(thetaAP q a x - psiAP q a x) / log x| < 1.4262 * √x / log x := by
  have hl : 0 < log x := log_pos (by linarith)
  obtain ⟨h0, h1⟩ := psiAP_sub_thetaAP_bounds q a x
  have h2 := rs62_thm13 x (by linarith)
  rw [abs_div, abs_of_pos hl, abs_sub_comm, abs_of_nonneg h0]
  exact div_lt_div_of_pos_right (by linarith) hl

open intervalIntegral in
/-- PROVED: `∫ₐᵇ dt / (t log² t) = 1 / log a - 1 / log b` on `(1, ∞)`. -/
theorem int_inv_tlog2 {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, 1 / (t * log t ^ 2) = -1 / log b - -1 / log a := by
  have hsub : ∀ t ∈ Set.uIcc a b, 1 < t := by
    intro t ht; rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2, min_le_left a b]
  have key : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => -1 / log t) (1 / (t * log t ^ 2)) t := by
    intro t ht
    have h1 := hsub t ht
    have ht0 : t ≠ 0 := by linarith
    have hl : log t ≠ 0 := (log_pos h1).ne'
    have h := ((hasDerivAt_log ht0).inv hl).neg
    convert h using 1
    · ext s; simp [neg_div]
    · field_simp
  have hc : ContinuousOn (fun t : ℝ => 1 / (t * log t ^ 2)) (Set.uIcc a b) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine ContinuousOn.mul continuousOn_id ((continuousOn_log.mono ?_).pow 2)
      intro t ht; have := hsub t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht; have := hsub t ht; have := log_pos this; positivity
  exact integral_eq_sub_of_hasDerivAt key hc.intervalIntegrable

open intervalIntegral in
/-- PROVED: `∫ₐᵇ dt / √t = 2√b - 2√a` on `(0, ∞)`. -/
theorem int_inv_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, 1 / √t = 2 * √b - 2 * √a := by
  have hsub : ∀ t ∈ Set.uIcc a b, 0 < t := by
    intro t ht; rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]
  have key : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => 2 * √t) (1 / √t) t := by
    intro t ht
    have h1 := hsub t ht
    have h := (hasDerivAt_sqrt h1.ne').const_mul 2
    convert h using 1
    have : 0 < √t := sqrt_pos.2 h1
    field_simp
  have hc : ContinuousOn (fun t : ℝ => 1 / √t) (Set.uIcc a b) := by
    refine ContinuousOn.div continuousOn_const continuous_sqrt.continuousOn ?_
    intro t ht; exact (sqrt_pos.2 (hsub t ht)).ne'
  exact integral_eq_sub_of_hasDerivAt key hc.intervalIntegrable

/-- PROVED: `x^{1/4} = √√x`. -/
theorem rpow_quarter (x : ℝ) (hx : 0 ≤ x) : x ^ ((1 : ℝ) / 4) = √(√x) := by
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hx]; norm_num

open intervalIntegral in
/-- EP2022 display (52) p. 44, the calculus half: the integral of the (51) bound,
`1.4262 ∫₂ˣ √t / (t log² t) dt`, is at most the printed right side, by splitting at `√x`,
`√t ≤ x^{1/4}` below and `log t ≥ log √x` above. Was a LEAF; PROVED by S70 along the
paper's own computation, both orientations of the split point handled. -/
theorem display_52_calc (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1.4262 * √t / (t * log t ^ 2) ≤ display52RHS x := by
  set s := √x with hs_def
  set r := √s with hr_def
  have hx0 : 0 ≤ x := by linarith
  have hs2 : √2 ≤ s := sqrt_le_sqrt hx
  have h2 : (1.4 : ℝ) < √2 := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1 : 1 < s := by linarith
  have hsx : s ≤ x := by
    rw [hs_def, sqrt_le_left (by linarith)]; nlinarith
  have hr0 : 0 < r := sqrt_pos.2 (by linarith)
  have hlogs : log s = log x / 2 := by rw [hs_def, log_sqrt hx0]
  have hlx : 0 < log x := log_pos (by linarith)
  -- continuity of F on any interval inside (1, ∞)
  have hF : ∀ a b : ℝ, 1 < a → 1 < b →
      ContinuousOn (fun t : ℝ => √t / (t * log t ^ 2)) (Set.uIcc a b) := by
    intro a b ha hb
    have hsub : ∀ t ∈ Set.uIcc a b, 1 < t := by
      intro t ht; rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]
    refine ContinuousOn.div continuous_sqrt.continuousOn ?_ ?_
    · refine ContinuousOn.mul continuousOn_id ((continuousOn_log.mono ?_).pow 2)
      intro t ht; have := hsub t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht; have := hsub t ht; have := log_pos this; positivity
  have hg : ∀ a b : ℝ, 1 < a → 1 < b →
      ContinuousOn (fun t : ℝ => 1 / (t * log t ^ 2)) (Set.uIcc a b) := by
    intro a b ha hb
    have hsub : ∀ t ∈ Set.uIcc a b, 1 < t := by
      intro t ht; rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine ContinuousOn.mul continuousOn_id ((continuousOn_log.mono ?_).pow 2)
      intro t ht; have := hsub t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht; have := hsub t ht; have := log_pos this; positivity
  have hcs : ContinuousOn (fun t : ℝ => 1 / √t) (Set.uIcc s x) := by
    refine ContinuousOn.div continuousOn_const continuous_sqrt.continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hsx] at ht; exact (sqrt_pos.2 (by linarith [ht.1])).ne'
  -- pull out the constant
  have hconst : (∫ t in (2 : ℝ)..x, 1.4262 * √t / (t * log t ^ 2))
      = 1.4262 * ∫ t in (2 : ℝ)..x, √t / (t * log t ^ 2) := by
    rw [← integral_const_mul]; congr 1; ext t; ring
  have hsplit : (∫ t in (2 : ℝ)..x, √t / (t * log t ^ 2))
      = (∫ t in (2 : ℝ)..s, √t / (t * log t ^ 2)) + ∫ t in s..x, √t / (t * log t ^ 2) :=
    (integral_add_adjacent_intervals ((hF 2 s (by norm_num) hs1).intervalIntegrable)
      ((hF s x hs1 (by linarith)).intervalIntegrable)).symm
  -- part A
  have hA : (∫ t in (2 : ℝ)..s, √t / (t * log t ^ 2))
      ≤ r * (-1 / log s - -1 / log 2) := by
    rw [← int_inv_tlog2 (by norm_num) hs1, ← integral_const_mul]
    rcases le_or_gt 2 s with h | h
    · apply integral_mono_on h ((hF 2 s (by norm_num) hs1).intervalIntegrable)
        ((continuousOn_const.mul (hg 2 s (by norm_num) hs1)) |>.intervalIntegrable)
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hd : 0 < t * log t ^ 2 := by have := log_pos ht1; positivity
      have : √t ≤ r := sqrt_le_sqrt ht.2
      show √t / (t * log t ^ 2) ≤ r * (1 / (t * log t ^ 2))
      rw [mul_one_div, div_le_div_iff_of_pos_right hd]; exact this
    · rw [integral_symm s 2, integral_symm s 2, neg_le_neg_iff]
      apply integral_mono_on h.le ((continuousOn_const.mul (hg s 2 hs1 (by norm_num))) |>.intervalIntegrable)
        ((hF s 2 hs1 (by norm_num)).intervalIntegrable)
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hd : 0 < t * log t ^ 2 := by have := log_pos ht1; positivity
      have : r ≤ √t := sqrt_le_sqrt ht.1
      show r * (1 / (t * log t ^ 2)) ≤ √t / (t * log t ^ 2)
      rw [mul_one_div, div_le_div_iff_of_pos_right hd]; exact this
  -- part B
  have hB : (∫ t in s..x, √t / (t * log t ^ 2))
      ≤ 4 / log x ^ 2 * (2 * √x - 2 * √s) := by
    rw [← int_inv_sqrt (by linarith) (by linarith), ← integral_const_mul]
    apply integral_mono_on hsx ((hF s x hs1 (by linarith)).intervalIntegrable)
      ((continuousOn_const.mul hcs) |>.intervalIntegrable)
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hst : 0 < √t := sqrt_pos.2 ht0
    have hlt : log s ≤ log t := log_le_log (by linarith) ht.1
    have hlt0 : 0 < log t := log_pos ht1
    have hsq : t = √t * √t := (mul_self_sqrt ht0.le).symm
    have hlog2 : log x ^ 2 ≤ 4 * log t ^ 2 := by nlinarith
    show √t / (t * log t ^ 2) ≤ 4 / log x ^ 2 * (1 / √t)
    rw [show √t / (t * log t ^ 2) = 1 / (√t * log t ^ 2) by
      rw [div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, mul_self_sqrt ht0.le]; ring]
    rw [div_le_iff₀ (by positivity)]
    have : 1 / √t * (4 / log x ^ 2) * (√t * log t ^ 2) = 4 * log t ^ 2 / log x ^ 2 := by
      field_simp
    rw [mul_comm (4 / log x ^ 2), this, le_div_iff₀ (by positivity)]
    linarith
  rw [hconst, hsplit]
  have hfin : 1.4262 * (r * (-1 / log s - -1 / log 2) + 4 / log x ^ 2 * (2 * √x - 2 * √s))
      = display52RHS x := by
    unfold display52RHS
    rw [rpow_quarter x hx0, ← hs_def, ← hr_def, hlogs]
    field_simp
    ring
  rw [← hfin]
  have := add_le_add hA hB
  nlinarith

/-- EP2022 display (52) p. 44. Was a LEAF; PROVED by S70 from `rs62_thm13`,
`psiAP_sub_thetaAP_bounds` and the calculus LEAF `display_52_calc`. -/
theorem display_52 (q a : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : 2 ≤ x) :
    |∫ t in (2 : ℝ)..x, (thetaAP q a t - psiAP q a t) / (t * log t ^ 2)|
      ≤ display52RHS x := by
  have hcont : ContinuousOn (fun t : ℝ => 1.4262 * √t / (t * log t ^ 2)) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine ContinuousOn.mul continuousOn_id ((continuousOn_log.mono ?_).pow 2)
      intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]
    · intro t ht
      have h1 : 0 < t := by linarith [ht.1]
      have h2 : 0 < log t := log_pos (by linarith [ht.1])
      positivity
  refine le_trans ?_ (display_52_calc x hx)
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ (hcont.intervalIntegrable)
  refine Filter.Eventually.of_forall fun t ht => ?_
  have h1 : 0 < t := by linarith [ht.1]
  have h2 : 0 < log t := log_pos (by linarith [ht.1])
  have hd : 0 < t * log t ^ 2 := by positivity
  obtain ⟨h0, h3⟩ := psiAP_sub_thetaAP_bounds q a t
  have h4 := rs62_thm13 t h1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hd, abs_sub_comm, abs_of_nonneg h0]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

-- BEGIN fc support: prose helpers, cells and the assembly of `final_combination`.
-- Added by the OMOS lomos 20261204T0244Z session (one leaf of this file).
-- Everything here is `private` except the reclaimed `final_combination`.

private theorem log_quarter_le (v : ℝ) (hv : 0 < v) : Real.log v ≤ v / 4 + 3863 / 10000 := by
  have hv4 : 0 < v/4 := by linarith
  have h1 : Real.log (v/4) ≤ v/4 - 1 := Real.log_le_sub_one_of_pos hv4
  have h2 : Real.log v = Real.log 4 + Real.log (v/4) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  linarith

private theorem monoB_Y (Y Y' v : ℝ) (hY : 0 ≤ Y) (h : Y ≤ Y') (hv : 0 ≤ v) :
    ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
      + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605))
    ≤ ((51/400 * Y' + 571/100) * v^3 + (2841/250 * Y' + 7112/25) * v^2
      + (1262/125 * Y'^2 + 5233/20 * Y' + 4913/2) * v + (10096/125 * Y'^2 + 43829/25 * Y' + 11605)) := by
  have h2 : Y^2 ≤ Y'^2 := by nlinarith
  gcongr <;> nlinarith

private theorem monoB_v (Y v v' : ℝ) (hY : 0 ≤ Y) (hv : 0 ≤ v) (h : v ≤ v') :
    ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
      + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605))
    ≤ ((51/400 * Y + 571/100) * v'^3 + (2841/250 * Y + 7112/25) * v'^2
      + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v' + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  gcongr <;> nlinarith

private theorem monoP_A (v v' Y Y' : ℝ) (hv : 0 < v) (hY : 0 < Y) (hvv : v ≤ v') (hYY : Y ≤ Y') :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000
        + 403/800 * Y * v + 1556789/2000000 * Y)
    ≤ (59617/250 + 1443/1000 + 1377/500 * Y' + ((1809/100) * Y' + (2059/5)) + v'/8 + 3863/20000
        + 403/800 * Y' * v' + 1556789/2000000 * Y') := by
  gcongr <;> nlinarith

private theorem monoP_B (v v' Y Y' : ℝ) (hv : 0 < v) (hY : 0 < Y) (hvv : v ≤ v') (hYY : Y ≤ Y') :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20))
        + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y)
    ≤ (59617/250 + 1443/1000 + 1377/500 * Y' + ((2681/1000) * Y'^2 + (1327/250) * Y' + (3019/20))
        + v'/8 + 3863/20000 + 403/800 * Y' * v' + 1556789/2000000 * Y') := by
  gcongr <;> nlinarith

private theorem monoP_C (v v' Y Y' : ℝ) (hv : 0 < v) (hY : 0 < Y) (hvv : v ≤ v') (hYY : Y ≤ Y') :
    (59617/250 + 1443/1000 + 1377/500 * Y
        + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20))
        + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y)
    ≤ (59617/250 + 1443/1000 + 1377/500 * Y'
        + ((10713/100000) * Y'^3 + (2071/2000) * Y'^2 + (1327/250) * Y' + (3019/20))
        + v'/8 + 3863/20000 + 403/800 * Y' * v' + 1556789/2000000 * Y') := by
  gcongr <;> nlinarith

private theorem exp_big (v : ℝ) (hv : 52 ≤ v) : v^6/2949120 ≤ Real.exp (v/4) := by
  have h := Real.sum_le_exp_of_nonneg (x := v/4) (by linarith) 7
  have h6 : ((v/4)^6 / (Nat.factorial 6 : ℝ)) ≤ ∑ i ∈ Finset.range 7, ((v/4)^i / (Nat.factorial i : ℝ)) := by
    refine Finset.single_le_sum (f := fun i => (v/4)^i/(Nat.factorial i : ℝ)) (by intro i _; positivity) ?_
    exact Finset.mem_range.mpr (by norm_num)
  have e : ((v/4)^6 / (Nat.factorial 6 : ℝ)) = v^6/2949120 := by
    norm_num; ring
  linarith

private theorem fc_tail_A (v : ℝ) (hv : 52 ≤ v) :
    (59617/250 + 1443/1000 + 1377/500 * (1294/100) + (((1809/100) * (1294/100) + (2059/5)))
        + v/8 + 3863/20000
        + 403/800 * (1294/100) * v + 1556789/2000000 * (1294/100)) * v^3
      ≤ Real.exp (v/4) * ((571/100) * v^3) := by
  have h6 : (52:ℝ)^6 ≤ v^6 := pow_le_pow_left₀ (by norm_num) hv 6
  have hexp := exp_big v hv
  have hv0 : (0:ℝ) < v := by linarith
  have hP : (59617/250 + 1443/1000 + 1377/500 * (1294/100) + (((1809/100) * (1294/100) + (2059/5)))
      + v/8 + 3863/20000
      + 403/800 * (1294/100) * v + 1556789/2000000 * (1294/100)) ≤ (571/100) * v^6/2949120 := by
    have e1 : (52:ℝ)^5 * v ≤ v^6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hv 5, hv0]
    nlinarith [h6, hv0, e1]
  have hv3 : (0:ℝ) ≤ v^3 := by positivity
  calc (59617/250 + 1443/1000 + 1377/500 * (1294/100) + (((1809/100) * (1294/100) + (2059/5)))
        + v/8 + 3863/20000
        + 403/800 * (1294/100) * v + 1556789/2000000 * (1294/100)) * v^3
      ≤ ((571/100) * v^6/2949120) * v^3 := by
        refine mul_le_mul hP (le_refl _) hv3 (by nlinarith [h6])
    _ = (v^6/2949120) * ((571/100) * v^3) := by ring
    _ ≤ Real.exp (v/4) * ((571/100) * v^3) := by
        refine mul_le_mul hexp (le_refl _) (by positivity) (Real.exp_pos _).le

private theorem fc_tail_B (v : ℝ) (hv : 52 ≤ v) :
    (59617/250 + 1443/1000 + 1377/500 * v + ((2681/1000) * v^2 + (1327/250) * v + (3019/20))
        + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3
      ≤ Real.exp (v/4) * ((571/100) * v^3) := by
  have h6 : (52:ℝ)^6 ≤ v^6 := pow_le_pow_left₀ (by norm_num) hv 6
  have hexp := exp_big v hv
  have hv0 : (0:ℝ) < v := by linarith
  have hP : (59617/250 + 1443/1000 + 1377/500 * v + ((2681/1000) * v^2 + (1327/250) * v + (3019/20))
      + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) ≤ (571/100) * v^6/2949120 := by
    have h2 : (52:ℝ)^2 ≤ v^2 := pow_le_pow_left₀ (by norm_num) hv 2
    have e1 : (52:ℝ)^5 * v ≤ v^6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hv 5, hv0]
    have e2 : (52:ℝ)^4 * v^2 ≤ v^6 := by nlinarith [h2, pow_le_pow_left₀ (by norm_num) hv 4, hv0]
    nlinarith [h2, h6, hv0, e1, e2]
  have hv3 : (0:ℝ) ≤ v^3 := by positivity
  calc (59617/250 + 1443/1000 + 1377/500 * v + ((2681/1000) * v^2 + (1327/250) * v + (3019/20))
        + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3
      ≤ ((571/100) * v^6/2949120) * v^3 := by
        refine mul_le_mul hP (le_refl _) hv3 (by nlinarith [h6])
    _ = (v^6/2949120) * ((571/100) * v^3) := by ring
    _ ≤ Real.exp (v/4) * ((571/100) * v^3) := by
        refine mul_le_mul hexp (le_refl _) (by positivity) (Real.exp_pos _).le

private theorem fc_tail_C (v : ℝ) (hv : 52 ≤ v) :
    (59617/250 + 1443/1000 + 1377/500 * v
        + ((10713/100000) * v^3 + (2071/2000) * v^2 + (1327/250) * v + (3019/20))
        + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3
      ≤ Real.exp (v/4) * ((571/100) * v^3) := by
  have h6 : (52:ℝ)^6 ≤ v^6 := pow_le_pow_left₀ (by norm_num) hv 6
  have hexp := exp_big v hv
  have hv0 : (0:ℝ) < v := by linarith
  have hP : (59617/250 + 1443/1000 + 1377/500 * v
      + ((10713/100000) * v^3 + (2071/2000) * v^2 + (1327/250) * v + (3019/20))
      + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) ≤ (571/100) * v^6/2949120 := by
    have h2 : (52:ℝ)^2 ≤ v^2 := pow_le_pow_left₀ (by norm_num) hv 2
    have h3 : (52:ℝ)^3 ≤ v^3 := pow_le_pow_left₀ (by norm_num) hv 3
    have e1 : (52:ℝ)^5 * v ≤ v^6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hv 5, hv0]
    have e3 : (52:ℝ)^3 * v^3 ≤ v^6 := by nlinarith [h3, hv0]
    nlinarith [h2, h3, h6, hv0, e1, e3]
  have hv3 : (0:ℝ) ≤ v^3 := by positivity
  calc (59617/250 + 1443/1000 + 1377/500 * v
        + ((10713/100000) * v^3 + (2071/2000) * v^2 + (1327/250) * v + (3019/20))
        + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3
      ≤ ((571/100) * v^6/2949120) * v^3 := by
        refine mul_le_mul hP (le_refl _) hv3 (by nlinarith [h6])
    _ = (v^6/2949120) * ((571/100) * v^3) := by ring
    _ ≤ Real.exp (v/4) * ((571/100) * v^3) := by
        refine mul_le_mul hexp (le_refl _) (by positivity) (Real.exp_pos _).le


private theorem expL0 : (((26264869/20000000)):ℝ) ≤ Real.exp (((109/100))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((109/100):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((109/100))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((26264869/20000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((109/100):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL1 : (((3374647/2500000)):ℝ) ≤ Real.exp (((6/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((6/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((6/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((3374647/2500000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((6/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL2 : (((3503599/2500000)):ℝ) ≤ Real.exp (((27/20))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((27/20):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((27/20))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((3503599/2500000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((27/20):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL3 : (((145499141/100000000)):ℝ) ≤ Real.exp (((3/2))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((3/2):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((3/2))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((145499141/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((3/2):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL4 : (((152959041/100000000)):ℝ) ≤ Real.exp (((17/10))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((17/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((17/10))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((152959041/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((17/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL5 : (((160801419/100000000)):ℝ) ≤ Real.exp (((19/10))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((19/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((19/10))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((160801419/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((19/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL6 : (((42261471/25000000)):ℝ) ≤ Real.exp (((21/10))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((21/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((21/10))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((42261471/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((21/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL7 : (((4555297/2500000)):ℝ) ≤ Real.exp (((12/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((12/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((12/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((4555297/2500000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((12/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL8 : (((196403297/100000000)):ℝ) ≤ Real.exp (((27/10))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((27/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((27/10))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((196403297/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((27/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL9 : (((211700001/100000000)):ℝ) ≤ Real.exp ((3)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((3:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((3)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((211700001/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((3:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL10 : (((57047019/25000000)):ℝ) ≤ Real.exp (((33/10))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((33/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((33/10))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((57047019/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((33/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL11 : (((245960311/100000000)):ℝ) ≤ Real.exp (((18/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((18/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((18/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((245960311/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((18/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL12 : (((135914091/50000000)):ℝ) ≤ Real.exp ((4)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((4:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((4)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((135914091/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((4:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL13 : (((150208301/50000000)):ℝ) ≤ Real.exp (((22/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((22/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((22/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((150208301/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((22/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL14 : (((83002923/25000000)):ℝ) ≤ Real.exp (((24/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((24/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((24/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((83002923/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((24/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL15 : (((183464833/50000000)):ℝ) ≤ Real.exp (((26/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((26/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((26/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((183464833/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((26/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL16 : (((101379999/25000000)):ℝ) ≤ Real.exp (((28/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((28/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((28/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((101379999/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((28/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL17 : (((448168907/100000000)):ℝ) ≤ Real.exp ((6)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((6:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((6)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((448168907/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((6:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL18 : (((247651621/50000000)):ℝ) ≤ Real.exp (((32/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((32/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((32/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((247651621/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((32/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL19 : (((547394739/100000000)):ℝ) ≤ Real.exp (((34/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((34/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((34/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((547394739/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((34/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL20 : (((302482373/50000000)):ℝ) ≤ Real.exp (((36/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((36/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((36/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((302482373/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((36/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL21 : (((167147361/25000000)):ℝ) ≤ Real.exp (((38/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((38/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((38/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((167147361/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((38/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL22 : (((738905609/100000000)):ℝ) ≤ Real.exp ((8)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((8:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((8)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((738905609/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((8:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL23 : (((209322437/25000000)):ℝ) ≤ Real.exp (((17/2))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((17/2):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((17/2))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((209322437/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((17/2):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL24 : (((948773583/100000000)):ℝ) ≤ Real.exp ((9)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((9:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((9)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((948773583/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((9:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL25 : (((537550659/50000000)):ℝ) ≤ Real.exp (((19/2))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((19/2):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((19/2))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((537550659/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((19/2):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL26 : (((624544763/50000000)):ℝ) ≤ Real.exp (((101/10))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((101/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((101/10))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((624544763/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((101/10):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL27 : (((176925483/12500000)):ℝ) ≤ Real.exp (((53/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((53/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((53/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((176925483/12500000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((53/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL28 : (((1644464677/100000000)):ℝ) ≤ Real.exp (((56/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((56/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((56/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((1644464677/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((56/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL29 : (((502138423/25000000)):ℝ) ≤ Real.exp ((12)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((12:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((12)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((502138423/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((12:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL30 : (((2453253019/100000000)):ℝ) ≤ Real.exp (((64/5))/4) := by
  have h : (∑ i ∈ Finset.range 25, ((((64/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (((64/5))/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((2453253019/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, ((((64/5):ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL31 : (((2579033991/100000000)):ℝ) ≤ Real.exp ((13)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((13:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((13)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((2579033991/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((13:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL32 : (((662309039/20000000)):ℝ) ≤ Real.exp ((14)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((14:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((14)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((662309039/20000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((14:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL33 : (((5459815003/100000000)):ℝ) ≤ Real.exp ((16)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((16:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((16)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((5459815003/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((16:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL34 : (((9001713129/100000000)):ℝ) ≤ Real.exp ((18)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((18:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((18)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((9001713129/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((18:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL35 : (((19056626837/100000000)):ℝ) ≤ Real.exp ((21)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((21:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((21)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((19056626837/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((21:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL36 : (((40342879111/100000000)):ℝ) ≤ Real.exp ((24)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((24:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((24)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((40342879111/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((24:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL37 : (((109663304067/100000000)):ℝ) ≤ Real.exp ((28)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((28:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((28)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((109663304067/100000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((28:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL38 : (((122868812493/25000000)):ℝ) ≤ Real.exp ((34)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((34:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((34)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((122868812493/25000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((34:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem expL39 : (((1815594769699/50000000)):ℝ) ≤ Real.exp ((42)/4) := by
  have h : (∑ i ∈ Finset.range 25, (((42:ℝ))/4) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp ((42)/4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 25
  have h2 : (((1815594769699/50000000)):ℝ) ≤ ∑ i ∈ Finset.range 25, (((42:ℝ))/4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem cellA_0_0 (v Y : ℝ) (hv1 : (109/100) ≤ v) (hv2 : v ≤ (6/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (6/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((26264869/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL0 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (6/5) + ((1809/100) * (6/5) + (2059/5)) + (6/5)/8 + 3863/20000 + 403/800 * (6/5) * (6/5) + 1556789/2000000 * (6/5)) * (6/5)^3 ≤ ((26264869/20000000):ℝ) * ((51/400 * (109/100) + 571/100) * (109/100)^3 + (2841/250 * (109/100) + 7112/25) * (109/100)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (109/100) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (6/5) + ((1809/100) * (6/5) + (2059/5)) + (6/5)/8 + 3863/20000 + 403/800 * (6/5) * (6/5) + 1556789/2000000 * (6/5)) := monoP_A v (6/5) Y (6/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (109/100)^3 + (2841/250 * (109/100) + 7112/25) * (109/100)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (109/100) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (109/100) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (109/100) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (6/5) + ((1809/100) * (6/5) + (2059/5)) + (6/5)/8 + 3863/20000 + 403/800 * (6/5) * (6/5) + 1556789/2000000 * (6/5)) * (6/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_1_0 (v Y : ℝ) (hv1 : (6/5) ≤ v) (hv2 : v ≤ (27/20))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (27/20)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((3374647/2500000):ℝ) ≤ Real.exp (v/4) := le_trans expL1 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (27/20) + ((1809/100) * (27/20) + (2059/5)) + (27/20)/8 + 3863/20000 + 403/800 * (27/20) * (27/20) + 1556789/2000000 * (27/20)) * (27/20)^3 ≤ ((3374647/2500000):ℝ) * ((51/400 * (109/100) + 571/100) * (6/5)^3 + (2841/250 * (109/100) + 7112/25) * (6/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (6/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (27/20) + ((1809/100) * (27/20) + (2059/5)) + (27/20)/8 + 3863/20000 + 403/800 * (27/20) * (27/20) + 1556789/2000000 * (27/20)) := monoP_A v (27/20) Y (27/20) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (6/5)^3 + (2841/250 * (109/100) + 7112/25) * (6/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (6/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (6/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (6/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (27/20) + ((1809/100) * (27/20) + (2059/5)) + (27/20)/8 + 3863/20000 + 403/800 * (27/20) * (27/20) + 1556789/2000000 * (27/20)) * (27/20)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_2_0 (v Y : ℝ) (hv1 : (27/20) ≤ v) (hv2 : v ≤ (3/2))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (3/2)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((3503599/2500000):ℝ) ≤ Real.exp (v/4) := le_trans expL2 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (3/2) + ((1809/100) * (3/2) + (2059/5)) + (3/2)/8 + 3863/20000 + 403/800 * (3/2) * (3/2) + 1556789/2000000 * (3/2)) * (3/2)^3 ≤ ((3503599/2500000):ℝ) * ((51/400 * (109/100) + 571/100) * (27/20)^3 + (2841/250 * (109/100) + 7112/25) * (27/20)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/20) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (3/2) + ((1809/100) * (3/2) + (2059/5)) + (3/2)/8 + 3863/20000 + 403/800 * (3/2) * (3/2) + 1556789/2000000 * (3/2)) := monoP_A v (3/2) Y (3/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (27/20)^3 + (2841/250 * (109/100) + 7112/25) * (27/20)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/20) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (27/20) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (27/20) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (3/2) + ((1809/100) * (3/2) + (2059/5)) + (3/2)/8 + 3863/20000 + 403/800 * (3/2) * (3/2) + 1556789/2000000 * (3/2)) * (3/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_3_0 (v Y : ℝ) (hv1 : (3/2) ≤ v) (hv2 : v ≤ (17/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (17/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((145499141/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL3 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (17/10) + ((1809/100) * (17/10) + (2059/5)) + (17/10)/8 + 3863/20000 + 403/800 * (17/10) * (17/10) + 1556789/2000000 * (17/10)) * (17/10)^3 ≤ ((145499141/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (3/2)^3 + (2841/250 * (109/100) + 7112/25) * (3/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (3/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (17/10) + ((1809/100) * (17/10) + (2059/5)) + (17/10)/8 + 3863/20000 + 403/800 * (17/10) * (17/10) + 1556789/2000000 * (17/10)) := monoP_A v (17/10) Y (17/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (3/2)^3 + (2841/250 * (109/100) + 7112/25) * (3/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (3/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (3/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (3/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (17/10) + ((1809/100) * (17/10) + (2059/5)) + (17/10)/8 + 3863/20000 + 403/800 * (17/10) * (17/10) + 1556789/2000000 * (17/10)) * (17/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_4_0 (v Y : ℝ) (hv1 : (17/10) ≤ v) (hv2 : v ≤ (19/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (19/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((152959041/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL4 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (19/10) + ((1809/100) * (19/10) + (2059/5)) + (19/10)/8 + 3863/20000 + 403/800 * (19/10) * (19/10) + 1556789/2000000 * (19/10)) * (19/10)^3 ≤ ((152959041/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (17/10)^3 + (2841/250 * (109/100) + 7112/25) * (17/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (19/10) + ((1809/100) * (19/10) + (2059/5)) + (19/10)/8 + 3863/20000 + 403/800 * (19/10) * (19/10) + 1556789/2000000 * (19/10)) := monoP_A v (19/10) Y (19/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (17/10)^3 + (2841/250 * (109/100) + 7112/25) * (17/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (17/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (19/10) + ((1809/100) * (19/10) + (2059/5)) + (19/10)/8 + 3863/20000 + 403/800 * (19/10) * (19/10) + 1556789/2000000 * (19/10)) * (19/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_5_0 (v Y : ℝ) (hv1 : (19/10) ≤ v) (hv2 : v ≤ (21/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (21/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((160801419/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL5 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (21/10) + ((1809/100) * (21/10) + (2059/5)) + (21/10)/8 + 3863/20000 + 403/800 * (21/10) * (21/10) + 1556789/2000000 * (21/10)) * (21/10)^3 ≤ ((160801419/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (19/10)^3 + (2841/250 * (109/100) + 7112/25) * (19/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (21/10) + ((1809/100) * (21/10) + (2059/5)) + (21/10)/8 + 3863/20000 + 403/800 * (21/10) * (21/10) + 1556789/2000000 * (21/10)) := monoP_A v (21/10) Y (21/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (19/10)^3 + (2841/250 * (109/100) + 7112/25) * (19/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (19/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (21/10) + ((1809/100) * (21/10) + (2059/5)) + (21/10)/8 + 3863/20000 + 403/800 * (21/10) * (21/10) + 1556789/2000000 * (21/10)) * (21/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_6_0 (v Y : ℝ) (hv1 : (21/10) ≤ v) (hv2 : v ≤ (12/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (12/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((42261471/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL6 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (12/5) + ((1809/100) * (12/5) + (2059/5)) + (12/5)/8 + 3863/20000 + 403/800 * (12/5) * (12/5) + 1556789/2000000 * (12/5)) * (12/5)^3 ≤ ((42261471/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (21/10)^3 + (2841/250 * (109/100) + 7112/25) * (21/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (21/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (12/5) + ((1809/100) * (12/5) + (2059/5)) + (12/5)/8 + 3863/20000 + 403/800 * (12/5) * (12/5) + 1556789/2000000 * (12/5)) := monoP_A v (12/5) Y (12/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (21/10)^3 + (2841/250 * (109/100) + 7112/25) * (21/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (21/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (21/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (21/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (12/5) + ((1809/100) * (12/5) + (2059/5)) + (12/5)/8 + 3863/20000 + 403/800 * (12/5) * (12/5) + 1556789/2000000 * (12/5)) * (12/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_7_0 (v Y : ℝ) (hv1 : (12/5) ≤ v) (hv2 : v ≤ (27/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (27/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((4555297/2500000):ℝ) ≤ Real.exp (v/4) := le_trans expL7 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (27/10) + ((1809/100) * (27/10) + (2059/5)) + (27/10)/8 + 3863/20000 + 403/800 * (27/10) * (27/10) + 1556789/2000000 * (27/10)) * (27/10)^3 ≤ ((4555297/2500000):ℝ) * ((51/400 * (109/100) + 571/100) * (12/5)^3 + (2841/250 * (109/100) + 7112/25) * (12/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (12/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (27/10) + ((1809/100) * (27/10) + (2059/5)) + (27/10)/8 + 3863/20000 + 403/800 * (27/10) * (27/10) + 1556789/2000000 * (27/10)) := monoP_A v (27/10) Y (27/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (12/5)^3 + (2841/250 * (109/100) + 7112/25) * (12/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (12/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (12/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (12/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (27/10) + ((1809/100) * (27/10) + (2059/5)) + (27/10)/8 + 3863/20000 + 403/800 * (27/10) * (27/10) + 1556789/2000000 * (27/10)) * (27/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_8_0 (v Y : ℝ) (hv1 : (27/10) ≤ v) (hv2 : v ≤ 3)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 3) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((196403297/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL8 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 3 + ((1809/100) * 3 + (2059/5)) + 3/8 + 3863/20000 + 403/800 * 3 * 3 + 1556789/2000000 * 3) * 3^3 ≤ ((196403297/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (27/10)^3 + (2841/250 * (109/100) + 7112/25) * (27/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 3 + ((1809/100) * 3 + (2059/5)) + 3/8 + 3863/20000 + 403/800 * 3 * 3 + 1556789/2000000 * 3) := monoP_A v 3 Y 3 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (27/10)^3 + (2841/250 * (109/100) + 7112/25) * (27/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (27/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (27/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 3 + ((1809/100) * 3 + (2059/5)) + 3/8 + 3863/20000 + 403/800 * 3 * 3 + 1556789/2000000 * 3) * 3^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_9_0 (v Y : ℝ) (hv1 : 3 ≤ v) (hv2 : v ≤ (33/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (33/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((211700001/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL9 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (33/10) + ((1809/100) * (33/10) + (2059/5)) + (33/10)/8 + 3863/20000 + 403/800 * (33/10) * (33/10) + 1556789/2000000 * (33/10)) * (33/10)^3 ≤ ((211700001/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 3^3 + (2841/250 * (109/100) + 7112/25) * 3^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 3 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (33/10) + ((1809/100) * (33/10) + (2059/5)) + (33/10)/8 + 3863/20000 + 403/800 * (33/10) * (33/10) + 1556789/2000000 * (33/10)) := monoP_A v (33/10) Y (33/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 3^3 + (2841/250 * (109/100) + 7112/25) * 3^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 3 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 3 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 3 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (33/10) + ((1809/100) * (33/10) + (2059/5)) + (33/10)/8 + 3863/20000 + 403/800 * (33/10) * (33/10) + 1556789/2000000 * (33/10)) * (33/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_10_0 (v Y : ℝ) (hv1 : (33/10) ≤ v) (hv2 : v ≤ (18/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (18/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((57047019/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL10 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (18/5) + ((1809/100) * (18/5) + (2059/5)) + (18/5)/8 + 3863/20000 + 403/800 * (18/5) * (18/5) + 1556789/2000000 * (18/5)) * (18/5)^3 ≤ ((57047019/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (33/10)^3 + (2841/250 * (109/100) + 7112/25) * (33/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (33/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (18/5) + ((1809/100) * (18/5) + (2059/5)) + (18/5)/8 + 3863/20000 + 403/800 * (18/5) * (18/5) + 1556789/2000000 * (18/5)) := monoP_A v (18/5) Y (18/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (33/10)^3 + (2841/250 * (109/100) + 7112/25) * (33/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (33/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (33/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (33/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (18/5) + ((1809/100) * (18/5) + (2059/5)) + (18/5)/8 + 3863/20000 + 403/800 * (18/5) * (18/5) + 1556789/2000000 * (18/5)) * (18/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_11_0 (v Y : ℝ) (hv1 : (18/5) ≤ v) (hv2 : v ≤ 4)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 4) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((245960311/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL11 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 4 + ((1809/100) * 4 + (2059/5)) + 4/8 + 3863/20000 + 403/800 * 4 * 4 + 1556789/2000000 * 4) * 4^3 ≤ ((245960311/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (18/5)^3 + (2841/250 * (109/100) + 7112/25) * (18/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (18/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 4 + ((1809/100) * 4 + (2059/5)) + 4/8 + 3863/20000 + 403/800 * 4 * 4 + 1556789/2000000 * 4) := monoP_A v 4 Y 4 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (18/5)^3 + (2841/250 * (109/100) + 7112/25) * (18/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (18/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (18/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (18/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 4 + ((1809/100) * 4 + (2059/5)) + 4/8 + 3863/20000 + 403/800 * 4 * 4 + 1556789/2000000 * 4) * 4^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_12_0 (v Y : ℝ) (hv1 : 4 ≤ v) (hv2 : v ≤ (22/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (22/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((135914091/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL12 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (22/5) + ((1809/100) * (22/5) + (2059/5)) + (22/5)/8 + 3863/20000 + 403/800 * (22/5) * (22/5) + 1556789/2000000 * (22/5)) * (22/5)^3 ≤ ((135914091/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * 4^3 + (2841/250 * (109/100) + 7112/25) * 4^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 4 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (22/5) + ((1809/100) * (22/5) + (2059/5)) + (22/5)/8 + 3863/20000 + 403/800 * (22/5) * (22/5) + 1556789/2000000 * (22/5)) := monoP_A v (22/5) Y (22/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 4^3 + (2841/250 * (109/100) + 7112/25) * 4^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 4 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 4 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 4 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (22/5) + ((1809/100) * (22/5) + (2059/5)) + (22/5)/8 + 3863/20000 + 403/800 * (22/5) * (22/5) + 1556789/2000000 * (22/5)) * (22/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_13_0 (v Y : ℝ) (hv1 : (22/5) ≤ v) (hv2 : v ≤ (24/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (24/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((150208301/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL13 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (24/5) + ((1809/100) * (24/5) + (2059/5)) + (24/5)/8 + 3863/20000 + 403/800 * (24/5) * (24/5) + 1556789/2000000 * (24/5)) * (24/5)^3 ≤ ((150208301/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (22/5)^3 + (2841/250 * (109/100) + 7112/25) * (22/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (22/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (24/5) + ((1809/100) * (24/5) + (2059/5)) + (24/5)/8 + 3863/20000 + 403/800 * (24/5) * (24/5) + 1556789/2000000 * (24/5)) := monoP_A v (24/5) Y (24/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (22/5)^3 + (2841/250 * (109/100) + 7112/25) * (22/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (22/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (22/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (22/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (24/5) + ((1809/100) * (24/5) + (2059/5)) + (24/5)/8 + 3863/20000 + 403/800 * (24/5) * (24/5) + 1556789/2000000 * (24/5)) * (24/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_14_0 (v Y : ℝ) (hv1 : (24/5) ≤ v) (hv2 : v ≤ (26/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (26/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((83002923/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL14 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (26/5) + ((1809/100) * (26/5) + (2059/5)) + (26/5)/8 + 3863/20000 + 403/800 * (26/5) * (26/5) + 1556789/2000000 * (26/5)) * (26/5)^3 ≤ ((83002923/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (24/5)^3 + (2841/250 * (109/100) + 7112/25) * (24/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (24/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (26/5) + ((1809/100) * (26/5) + (2059/5)) + (26/5)/8 + 3863/20000 + 403/800 * (26/5) * (26/5) + 1556789/2000000 * (26/5)) := monoP_A v (26/5) Y (26/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (24/5)^3 + (2841/250 * (109/100) + 7112/25) * (24/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (24/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (24/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (24/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (26/5) + ((1809/100) * (26/5) + (2059/5)) + (26/5)/8 + 3863/20000 + 403/800 * (26/5) * (26/5) + 1556789/2000000 * (26/5)) * (26/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_15_0 (v Y : ℝ) (hv1 : (26/5) ≤ v) (hv2 : v ≤ (28/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (669/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((183464833/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL15 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (669/200) + ((1809/100) * (669/200) + (2059/5)) + (28/5)/8 + 3863/20000 + 403/800 * (669/200) * (28/5) + 1556789/2000000 * (669/200)) * (28/5)^3 ≤ ((183464833/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (26/5)^3 + (2841/250 * (109/100) + 7112/25) * (26/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (26/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (669/200) + ((1809/100) * (669/200) + (2059/5)) + (28/5)/8 + 3863/20000 + 403/800 * (669/200) * (28/5) + 1556789/2000000 * (669/200)) := monoP_A v (28/5) Y (669/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (26/5)^3 + (2841/250 * (109/100) + 7112/25) * (26/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (26/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (26/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (26/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (669/200) + ((1809/100) * (669/200) + (2059/5)) + (28/5)/8 + 3863/20000 + 403/800 * (669/200) * (28/5) + 1556789/2000000 * (669/200)) * (28/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_15_1 (v Y : ℝ) (hv1 : (26/5) ≤ v) (hv2 : v ≤ (28/5))
    (hY1 : (669/200) ≤ Y) (hY2 : Y ≤ (28/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((183464833/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL15 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (28/5) + ((1809/100) * (28/5) + (2059/5)) + (28/5)/8 + 3863/20000 + 403/800 * (28/5) * (28/5) + 1556789/2000000 * (28/5)) * (28/5)^3 ≤ ((183464833/50000000):ℝ) * ((51/400 * (669/200) + 571/100) * (26/5)^3 + (2841/250 * (669/200) + 7112/25) * (26/5)^2 + (1262/125 * (669/200)^2 + 5233/20 * (669/200) + 4913/2) * (26/5) + (10096/125 * (669/200)^2 + 43829/25 * (669/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (28/5) + ((1809/100) * (28/5) + (2059/5)) + (28/5)/8 + 3863/20000 + 403/800 * (28/5) * (28/5) + 1556789/2000000 * (28/5)) := monoP_A v (28/5) Y (28/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (669/200) + 571/100) * (26/5)^3 + (2841/250 * (669/200) + 7112/25) * (26/5)^2 + (1262/125 * (669/200)^2 + 5233/20 * (669/200) + 4913/2) * (26/5) + (10096/125 * (669/200)^2 + 43829/25 * (669/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (669/200) Y (26/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (26/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (28/5) + ((1809/100) * (28/5) + (2059/5)) + (28/5)/8 + 3863/20000 + 403/800 * (28/5) * (28/5) + 1556789/2000000 * (28/5)) * (28/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_16_0 (v Y : ℝ) (hv1 : (28/5) ≤ v) (hv2 : v ≤ 6)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (927/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((101379999/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL16 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (927/400) + ((1809/100) * (927/400) + (2059/5)) + 6/8 + 3863/20000 + 403/800 * (927/400) * 6 + 1556789/2000000 * (927/400)) * 6^3 ≤ ((101379999/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (28/5)^3 + (2841/250 * (109/100) + 7112/25) * (28/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (28/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (927/400) + ((1809/100) * (927/400) + (2059/5)) + 6/8 + 3863/20000 + 403/800 * (927/400) * 6 + 1556789/2000000 * (927/400)) := monoP_A v 6 Y (927/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (28/5)^3 + (2841/250 * (109/100) + 7112/25) * (28/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (28/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (28/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (28/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (927/400) + ((1809/100) * (927/400) + (2059/5)) + 6/8 + 3863/20000 + 403/800 * (927/400) * 6 + 1556789/2000000 * (927/400)) * 6^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_16_1 (v Y : ℝ) (hv1 : (28/5) ≤ v) (hv2 : v ≤ 6)
    (hY1 : (927/400) ≤ Y) (hY2 : Y ≤ (709/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((101379999/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL16 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (709/200) + ((1809/100) * (709/200) + (2059/5)) + 6/8 + 3863/20000 + 403/800 * (709/200) * 6 + 1556789/2000000 * (709/200)) * 6^3 ≤ ((101379999/25000000):ℝ) * ((51/400 * (927/400) + 571/100) * (28/5)^3 + (2841/250 * (927/400) + 7112/25) * (28/5)^2 + (1262/125 * (927/400)^2 + 5233/20 * (927/400) + 4913/2) * (28/5) + (10096/125 * (927/400)^2 + 43829/25 * (927/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (709/200) + ((1809/100) * (709/200) + (2059/5)) + 6/8 + 3863/20000 + 403/800 * (709/200) * 6 + 1556789/2000000 * (709/200)) := monoP_A v 6 Y (709/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (927/400) + 571/100) * (28/5)^3 + (2841/250 * (927/400) + 7112/25) * (28/5)^2 + (1262/125 * (927/400)^2 + 5233/20 * (927/400) + 4913/2) * (28/5) + (10096/125 * (927/400)^2 + 43829/25 * (927/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (927/400) Y (28/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (28/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (709/200) + ((1809/100) * (709/200) + (2059/5)) + 6/8 + 3863/20000 + 403/800 * (709/200) * 6 + 1556789/2000000 * (709/200)) * 6^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_16_2 (v Y : ℝ) (hv1 : (28/5) ≤ v) (hv2 : v ≤ 6)
    (hY1 : (709/200) ≤ Y) (hY2 : Y ≤ 6) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((101379999/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL16 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 6 + ((1809/100) * 6 + (2059/5)) + 6/8 + 3863/20000 + 403/800 * 6 * 6 + 1556789/2000000 * 6) * 6^3 ≤ ((101379999/25000000):ℝ) * ((51/400 * (709/200) + 571/100) * (28/5)^3 + (2841/250 * (709/200) + 7112/25) * (28/5)^2 + (1262/125 * (709/200)^2 + 5233/20 * (709/200) + 4913/2) * (28/5) + (10096/125 * (709/200)^2 + 43829/25 * (709/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 6 + ((1809/100) * 6 + (2059/5)) + 6/8 + 3863/20000 + 403/800 * 6 * 6 + 1556789/2000000 * 6) := monoP_A v 6 Y 6 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (709/200) + 571/100) * (28/5)^3 + (2841/250 * (709/200) + 7112/25) * (28/5)^2 + (1262/125 * (709/200)^2 + 5233/20 * (709/200) + 4913/2) * (28/5) + (10096/125 * (709/200)^2 + 43829/25 * (709/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (709/200) Y (28/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (28/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 6 + ((1809/100) * 6 + (2059/5)) + 6/8 + 3863/20000 + 403/800 * 6 * 6 + 1556789/2000000 * 6) * 6^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_17_0 (v Y : ℝ) (hv1 : 6 ≤ v) (hv2 : v ≤ (32/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1403/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((448168907/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL17 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1403/800) + ((1809/100) * (1403/800) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (1403/800) * (32/5) + 1556789/2000000 * (1403/800)) * (32/5)^3 ≤ ((448168907/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 6^3 + (2841/250 * (109/100) + 7112/25) * 6^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 6 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1403/800) + ((1809/100) * (1403/800) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (1403/800) * (32/5) + 1556789/2000000 * (1403/800)) := monoP_A v (32/5) Y (1403/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 6^3 + (2841/250 * (109/100) + 7112/25) * 6^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 6 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 6 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 6 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1403/800) + ((1809/100) * (1403/800) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (1403/800) * (32/5) + 1556789/2000000 * (1403/800)) * (32/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_17_1 (v Y : ℝ) (hv1 : 6 ≤ v) (hv2 : v ≤ (32/5))
    (hY1 : (1403/800) ≤ Y) (hY2 : Y ≤ (967/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((448168907/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL17 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (967/400) + ((1809/100) * (967/400) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (967/400) * (32/5) + 1556789/2000000 * (967/400)) * (32/5)^3 ≤ ((448168907/100000000):ℝ) * ((51/400 * (1403/800) + 571/100) * 6^3 + (2841/250 * (1403/800) + 7112/25) * 6^2 + (1262/125 * (1403/800)^2 + 5233/20 * (1403/800) + 4913/2) * 6 + (10096/125 * (1403/800)^2 + 43829/25 * (1403/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (967/400) + ((1809/100) * (967/400) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (967/400) * (32/5) + 1556789/2000000 * (967/400)) := monoP_A v (32/5) Y (967/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1403/800) + 571/100) * 6^3 + (2841/250 * (1403/800) + 7112/25) * 6^2 + (1262/125 * (1403/800)^2 + 5233/20 * (1403/800) + 4913/2) * 6 + (10096/125 * (1403/800)^2 + 43829/25 * (1403/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1403/800) Y 6 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 6 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (967/400) + ((1809/100) * (967/400) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (967/400) * (32/5) + 1556789/2000000 * (967/400)) * (32/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_17_2 (v Y : ℝ) (hv1 : 6 ≤ v) (hv2 : v ≤ (32/5))
    (hY1 : (967/400) ≤ Y) (hY2 : Y ≤ (749/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((448168907/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL17 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (749/200) + ((1809/100) * (749/200) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (749/200) * (32/5) + 1556789/2000000 * (749/200)) * (32/5)^3 ≤ ((448168907/100000000):ℝ) * ((51/400 * (967/400) + 571/100) * 6^3 + (2841/250 * (967/400) + 7112/25) * 6^2 + (1262/125 * (967/400)^2 + 5233/20 * (967/400) + 4913/2) * 6 + (10096/125 * (967/400)^2 + 43829/25 * (967/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (749/200) + ((1809/100) * (749/200) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (749/200) * (32/5) + 1556789/2000000 * (749/200)) := monoP_A v (32/5) Y (749/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (967/400) + 571/100) * 6^3 + (2841/250 * (967/400) + 7112/25) * 6^2 + (1262/125 * (967/400)^2 + 5233/20 * (967/400) + 4913/2) * 6 + (10096/125 * (967/400)^2 + 43829/25 * (967/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (967/400) Y 6 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 6 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (749/200) + ((1809/100) * (749/200) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (749/200) * (32/5) + 1556789/2000000 * (749/200)) * (32/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_17_3 (v Y : ℝ) (hv1 : 6 ≤ v) (hv2 : v ≤ (32/5))
    (hY1 : (749/200) ≤ Y) (hY2 : Y ≤ (32/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((448168907/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL17 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (32/5) + ((1809/100) * (32/5) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (32/5) * (32/5) + 1556789/2000000 * (32/5)) * (32/5)^3 ≤ ((448168907/100000000):ℝ) * ((51/400 * (749/200) + 571/100) * 6^3 + (2841/250 * (749/200) + 7112/25) * 6^2 + (1262/125 * (749/200)^2 + 5233/20 * (749/200) + 4913/2) * 6 + (10096/125 * (749/200)^2 + 43829/25 * (749/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (32/5) + ((1809/100) * (32/5) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (32/5) * (32/5) + 1556789/2000000 * (32/5)) := monoP_A v (32/5) Y (32/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (749/200) + 571/100) * 6^3 + (2841/250 * (749/200) + 7112/25) * 6^2 + (1262/125 * (749/200)^2 + 5233/20 * (749/200) + 4913/2) * 6 + (10096/125 * (749/200)^2 + 43829/25 * (749/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (749/200) Y 6 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 6 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (32/5) + ((1809/100) * (32/5) + (2059/5)) + (32/5)/8 + 3863/20000 + 403/800 * (32/5) * (32/5) + 1556789/2000000 * (32/5)) * (32/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_18_0 (v Y : ℝ) (hv1 : (32/5) ≤ v) (hv2 : v ≤ (34/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1443/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((247651621/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL18 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1443/800) + ((1809/100) * (1443/800) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (1443/800) * (34/5) + 1556789/2000000 * (1443/800)) * (34/5)^3 ≤ ((247651621/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (32/5)^3 + (2841/250 * (109/100) + 7112/25) * (32/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (32/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1443/800) + ((1809/100) * (1443/800) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (1443/800) * (34/5) + 1556789/2000000 * (1443/800)) := monoP_A v (34/5) Y (1443/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (32/5)^3 + (2841/250 * (109/100) + 7112/25) * (32/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (32/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (32/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (32/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1443/800) + ((1809/100) * (1443/800) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (1443/800) * (34/5) + 1556789/2000000 * (1443/800)) * (34/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_18_1 (v Y : ℝ) (hv1 : (32/5) ≤ v) (hv2 : v ≤ (34/5))
    (hY1 : (1443/800) ≤ Y) (hY2 : Y ≤ (1007/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((247651621/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL18 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1007/400) + ((1809/100) * (1007/400) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (1007/400) * (34/5) + 1556789/2000000 * (1007/400)) * (34/5)^3 ≤ ((247651621/50000000):ℝ) * ((51/400 * (1443/800) + 571/100) * (32/5)^3 + (2841/250 * (1443/800) + 7112/25) * (32/5)^2 + (1262/125 * (1443/800)^2 + 5233/20 * (1443/800) + 4913/2) * (32/5) + (10096/125 * (1443/800)^2 + 43829/25 * (1443/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1007/400) + ((1809/100) * (1007/400) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (1007/400) * (34/5) + 1556789/2000000 * (1007/400)) := monoP_A v (34/5) Y (1007/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1443/800) + 571/100) * (32/5)^3 + (2841/250 * (1443/800) + 7112/25) * (32/5)^2 + (1262/125 * (1443/800)^2 + 5233/20 * (1443/800) + 4913/2) * (32/5) + (10096/125 * (1443/800)^2 + 43829/25 * (1443/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1443/800) Y (32/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (32/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1007/400) + ((1809/100) * (1007/400) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (1007/400) * (34/5) + 1556789/2000000 * (1007/400)) * (34/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_18_2 (v Y : ℝ) (hv1 : (32/5) ≤ v) (hv2 : v ≤ (34/5))
    (hY1 : (1007/400) ≤ Y) (hY2 : Y ≤ (789/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((247651621/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL18 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (789/200) + ((1809/100) * (789/200) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (789/200) * (34/5) + 1556789/2000000 * (789/200)) * (34/5)^3 ≤ ((247651621/50000000):ℝ) * ((51/400 * (1007/400) + 571/100) * (32/5)^3 + (2841/250 * (1007/400) + 7112/25) * (32/5)^2 + (1262/125 * (1007/400)^2 + 5233/20 * (1007/400) + 4913/2) * (32/5) + (10096/125 * (1007/400)^2 + 43829/25 * (1007/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (789/200) + ((1809/100) * (789/200) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (789/200) * (34/5) + 1556789/2000000 * (789/200)) := monoP_A v (34/5) Y (789/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1007/400) + 571/100) * (32/5)^3 + (2841/250 * (1007/400) + 7112/25) * (32/5)^2 + (1262/125 * (1007/400)^2 + 5233/20 * (1007/400) + 4913/2) * (32/5) + (10096/125 * (1007/400)^2 + 43829/25 * (1007/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1007/400) Y (32/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (32/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (789/200) + ((1809/100) * (789/200) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (789/200) * (34/5) + 1556789/2000000 * (789/200)) * (34/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_18_3 (v Y : ℝ) (hv1 : (32/5) ≤ v) (hv2 : v ≤ (34/5))
    (hY1 : (789/200) ≤ Y) (hY2 : Y ≤ (34/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((247651621/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL18 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (34/5) + ((1809/100) * (34/5) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (34/5) * (34/5) + 1556789/2000000 * (34/5)) * (34/5)^3 ≤ ((247651621/50000000):ℝ) * ((51/400 * (789/200) + 571/100) * (32/5)^3 + (2841/250 * (789/200) + 7112/25) * (32/5)^2 + (1262/125 * (789/200)^2 + 5233/20 * (789/200) + 4913/2) * (32/5) + (10096/125 * (789/200)^2 + 43829/25 * (789/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (34/5) + ((1809/100) * (34/5) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (34/5) * (34/5) + 1556789/2000000 * (34/5)) := monoP_A v (34/5) Y (34/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (789/200) + 571/100) * (32/5)^3 + (2841/250 * (789/200) + 7112/25) * (32/5)^2 + (1262/125 * (789/200)^2 + 5233/20 * (789/200) + 4913/2) * (32/5) + (10096/125 * (789/200)^2 + 43829/25 * (789/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (789/200) Y (32/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (32/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (34/5) + ((1809/100) * (34/5) + (2059/5)) + (34/5)/8 + 3863/20000 + 403/800 * (34/5) * (34/5) + 1556789/2000000 * (34/5)) * (34/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_19_0 (v Y : ℝ) (hv1 : (34/5) ≤ v) (hv2 : v ≤ (36/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (471/320)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((547394739/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL19 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (471/320) + ((1809/100) * (471/320) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (471/320) * (36/5) + 1556789/2000000 * (471/320)) * (36/5)^3 ≤ ((547394739/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (34/5)^3 + (2841/250 * (109/100) + 7112/25) * (34/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (34/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (471/320) + ((1809/100) * (471/320) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (471/320) * (36/5) + 1556789/2000000 * (471/320)) := monoP_A v (36/5) Y (471/320) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (34/5)^3 + (2841/250 * (109/100) + 7112/25) * (34/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (34/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (34/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (34/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (471/320) + ((1809/100) * (471/320) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (471/320) * (36/5) + 1556789/2000000 * (471/320)) * (36/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_19_1 (v Y : ℝ) (hv1 : (34/5) ≤ v) (hv2 : v ≤ (36/5))
    (hY1 : (471/320) ≤ Y) (hY2 : Y ≤ (1483/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((547394739/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL19 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1483/800) + ((1809/100) * (1483/800) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (1483/800) * (36/5) + 1556789/2000000 * (1483/800)) * (36/5)^3 ≤ ((547394739/100000000):ℝ) * ((51/400 * (471/320) + 571/100) * (34/5)^3 + (2841/250 * (471/320) + 7112/25) * (34/5)^2 + (1262/125 * (471/320)^2 + 5233/20 * (471/320) + 4913/2) * (34/5) + (10096/125 * (471/320)^2 + 43829/25 * (471/320) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1483/800) + ((1809/100) * (1483/800) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (1483/800) * (36/5) + 1556789/2000000 * (1483/800)) := monoP_A v (36/5) Y (1483/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (471/320) + 571/100) * (34/5)^3 + (2841/250 * (471/320) + 7112/25) * (34/5)^2 + (1262/125 * (471/320)^2 + 5233/20 * (471/320) + 4913/2) * (34/5) + (10096/125 * (471/320)^2 + 43829/25 * (471/320) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (471/320) Y (34/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (34/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1483/800) + ((1809/100) * (1483/800) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (1483/800) * (36/5) + 1556789/2000000 * (1483/800)) * (36/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_19_2 (v Y : ℝ) (hv1 : (34/5) ≤ v) (hv2 : v ≤ (36/5))
    (hY1 : (1483/800) ≤ Y) (hY2 : Y ≤ (1047/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((547394739/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL19 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1047/400) + ((1809/100) * (1047/400) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (1047/400) * (36/5) + 1556789/2000000 * (1047/400)) * (36/5)^3 ≤ ((547394739/100000000):ℝ) * ((51/400 * (1483/800) + 571/100) * (34/5)^3 + (2841/250 * (1483/800) + 7112/25) * (34/5)^2 + (1262/125 * (1483/800)^2 + 5233/20 * (1483/800) + 4913/2) * (34/5) + (10096/125 * (1483/800)^2 + 43829/25 * (1483/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1047/400) + ((1809/100) * (1047/400) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (1047/400) * (36/5) + 1556789/2000000 * (1047/400)) := monoP_A v (36/5) Y (1047/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1483/800) + 571/100) * (34/5)^3 + (2841/250 * (1483/800) + 7112/25) * (34/5)^2 + (1262/125 * (1483/800)^2 + 5233/20 * (1483/800) + 4913/2) * (34/5) + (10096/125 * (1483/800)^2 + 43829/25 * (1483/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1483/800) Y (34/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (34/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1047/400) + ((1809/100) * (1047/400) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (1047/400) * (36/5) + 1556789/2000000 * (1047/400)) * (36/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_19_3 (v Y : ℝ) (hv1 : (34/5) ≤ v) (hv2 : v ≤ (36/5))
    (hY1 : (1047/400) ≤ Y) (hY2 : Y ≤ (829/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((547394739/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL19 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (829/200) + ((1809/100) * (829/200) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (829/200) * (36/5) + 1556789/2000000 * (829/200)) * (36/5)^3 ≤ ((547394739/100000000):ℝ) * ((51/400 * (1047/400) + 571/100) * (34/5)^3 + (2841/250 * (1047/400) + 7112/25) * (34/5)^2 + (1262/125 * (1047/400)^2 + 5233/20 * (1047/400) + 4913/2) * (34/5) + (10096/125 * (1047/400)^2 + 43829/25 * (1047/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (829/200) + ((1809/100) * (829/200) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (829/200) * (36/5) + 1556789/2000000 * (829/200)) := monoP_A v (36/5) Y (829/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1047/400) + 571/100) * (34/5)^3 + (2841/250 * (1047/400) + 7112/25) * (34/5)^2 + (1262/125 * (1047/400)^2 + 5233/20 * (1047/400) + 4913/2) * (34/5) + (10096/125 * (1047/400)^2 + 43829/25 * (1047/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1047/400) Y (34/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (34/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (829/200) + ((1809/100) * (829/200) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (829/200) * (36/5) + 1556789/2000000 * (829/200)) * (36/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_19_4 (v Y : ℝ) (hv1 : (34/5) ≤ v) (hv2 : v ≤ (36/5))
    (hY1 : (829/200) ≤ Y) (hY2 : Y ≤ (36/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((547394739/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL19 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (36/5) + ((1809/100) * (36/5) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (36/5) * (36/5) + 1556789/2000000 * (36/5)) * (36/5)^3 ≤ ((547394739/100000000):ℝ) * ((51/400 * (829/200) + 571/100) * (34/5)^3 + (2841/250 * (829/200) + 7112/25) * (34/5)^2 + (1262/125 * (829/200)^2 + 5233/20 * (829/200) + 4913/2) * (34/5) + (10096/125 * (829/200)^2 + 43829/25 * (829/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (36/5) + ((1809/100) * (36/5) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (36/5) * (36/5) + 1556789/2000000 * (36/5)) := monoP_A v (36/5) Y (36/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (829/200) + 571/100) * (34/5)^3 + (2841/250 * (829/200) + 7112/25) * (34/5)^2 + (1262/125 * (829/200)^2 + 5233/20 * (829/200) + 4913/2) * (34/5) + (10096/125 * (829/200)^2 + 43829/25 * (829/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (829/200) Y (34/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (34/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (36/5) + ((1809/100) * (36/5) + (2059/5)) + (36/5)/8 + 3863/20000 + 403/800 * (36/5) * (36/5) + 1556789/2000000 * (36/5)) * (36/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_20_0 (v Y : ℝ) (hv1 : (36/5) ≤ v) (hv2 : v ≤ (38/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (479/320)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((302482373/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL20 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (479/320) + ((1809/100) * (479/320) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (479/320) * (38/5) + 1556789/2000000 * (479/320)) * (38/5)^3 ≤ ((302482373/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (36/5)^3 + (2841/250 * (109/100) + 7112/25) * (36/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (36/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (479/320) + ((1809/100) * (479/320) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (479/320) * (38/5) + 1556789/2000000 * (479/320)) := monoP_A v (38/5) Y (479/320) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (36/5)^3 + (2841/250 * (109/100) + 7112/25) * (36/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (36/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (36/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (36/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (479/320) + ((1809/100) * (479/320) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (479/320) * (38/5) + 1556789/2000000 * (479/320)) * (38/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_20_1 (v Y : ℝ) (hv1 : (36/5) ≤ v) (hv2 : v ≤ (38/5))
    (hY1 : (479/320) ≤ Y) (hY2 : Y ≤ (1523/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((302482373/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL20 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1523/800) + ((1809/100) * (1523/800) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (1523/800) * (38/5) + 1556789/2000000 * (1523/800)) * (38/5)^3 ≤ ((302482373/50000000):ℝ) * ((51/400 * (479/320) + 571/100) * (36/5)^3 + (2841/250 * (479/320) + 7112/25) * (36/5)^2 + (1262/125 * (479/320)^2 + 5233/20 * (479/320) + 4913/2) * (36/5) + (10096/125 * (479/320)^2 + 43829/25 * (479/320) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1523/800) + ((1809/100) * (1523/800) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (1523/800) * (38/5) + 1556789/2000000 * (1523/800)) := monoP_A v (38/5) Y (1523/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (479/320) + 571/100) * (36/5)^3 + (2841/250 * (479/320) + 7112/25) * (36/5)^2 + (1262/125 * (479/320)^2 + 5233/20 * (479/320) + 4913/2) * (36/5) + (10096/125 * (479/320)^2 + 43829/25 * (479/320) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (479/320) Y (36/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (36/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1523/800) + ((1809/100) * (1523/800) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (1523/800) * (38/5) + 1556789/2000000 * (1523/800)) * (38/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_20_2 (v Y : ℝ) (hv1 : (36/5) ≤ v) (hv2 : v ≤ (38/5))
    (hY1 : (1523/800) ≤ Y) (hY2 : Y ≤ (1087/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((302482373/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL20 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1087/400) + ((1809/100) * (1087/400) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (1087/400) * (38/5) + 1556789/2000000 * (1087/400)) * (38/5)^3 ≤ ((302482373/50000000):ℝ) * ((51/400 * (1523/800) + 571/100) * (36/5)^3 + (2841/250 * (1523/800) + 7112/25) * (36/5)^2 + (1262/125 * (1523/800)^2 + 5233/20 * (1523/800) + 4913/2) * (36/5) + (10096/125 * (1523/800)^2 + 43829/25 * (1523/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1087/400) + ((1809/100) * (1087/400) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (1087/400) * (38/5) + 1556789/2000000 * (1087/400)) := monoP_A v (38/5) Y (1087/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1523/800) + 571/100) * (36/5)^3 + (2841/250 * (1523/800) + 7112/25) * (36/5)^2 + (1262/125 * (1523/800)^2 + 5233/20 * (1523/800) + 4913/2) * (36/5) + (10096/125 * (1523/800)^2 + 43829/25 * (1523/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1523/800) Y (36/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (36/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1087/400) + ((1809/100) * (1087/400) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (1087/400) * (38/5) + 1556789/2000000 * (1087/400)) * (38/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_20_3 (v Y : ℝ) (hv1 : (36/5) ≤ v) (hv2 : v ≤ (38/5))
    (hY1 : (1087/400) ≤ Y) (hY2 : Y ≤ (869/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((302482373/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL20 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (869/200) + ((1809/100) * (869/200) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (869/200) * (38/5) + 1556789/2000000 * (869/200)) * (38/5)^3 ≤ ((302482373/50000000):ℝ) * ((51/400 * (1087/400) + 571/100) * (36/5)^3 + (2841/250 * (1087/400) + 7112/25) * (36/5)^2 + (1262/125 * (1087/400)^2 + 5233/20 * (1087/400) + 4913/2) * (36/5) + (10096/125 * (1087/400)^2 + 43829/25 * (1087/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (869/200) + ((1809/100) * (869/200) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (869/200) * (38/5) + 1556789/2000000 * (869/200)) := monoP_A v (38/5) Y (869/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1087/400) + 571/100) * (36/5)^3 + (2841/250 * (1087/400) + 7112/25) * (36/5)^2 + (1262/125 * (1087/400)^2 + 5233/20 * (1087/400) + 4913/2) * (36/5) + (10096/125 * (1087/400)^2 + 43829/25 * (1087/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1087/400) Y (36/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (36/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (869/200) + ((1809/100) * (869/200) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (869/200) * (38/5) + 1556789/2000000 * (869/200)) * (38/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_20_4 (v Y : ℝ) (hv1 : (36/5) ≤ v) (hv2 : v ≤ (38/5))
    (hY1 : (869/200) ≤ Y) (hY2 : Y ≤ (38/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((302482373/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL20 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (38/5) + ((1809/100) * (38/5) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (38/5) * (38/5) + 1556789/2000000 * (38/5)) * (38/5)^3 ≤ ((302482373/50000000):ℝ) * ((51/400 * (869/200) + 571/100) * (36/5)^3 + (2841/250 * (869/200) + 7112/25) * (36/5)^2 + (1262/125 * (869/200)^2 + 5233/20 * (869/200) + 4913/2) * (36/5) + (10096/125 * (869/200)^2 + 43829/25 * (869/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (38/5) + ((1809/100) * (38/5) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (38/5) * (38/5) + 1556789/2000000 * (38/5)) := monoP_A v (38/5) Y (38/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (869/200) + 571/100) * (36/5)^3 + (2841/250 * (869/200) + 7112/25) * (36/5)^2 + (1262/125 * (869/200)^2 + 5233/20 * (869/200) + 4913/2) * (36/5) + (10096/125 * (869/200)^2 + 43829/25 * (869/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (869/200) Y (36/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (36/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (38/5) + ((1809/100) * (38/5) + (2059/5)) + (38/5)/8 + 3863/20000 + 403/800 * (38/5) * (38/5) + 1556789/2000000 * (38/5)) * (38/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_21_0 (v Y : ℝ) (hv1 : (38/5) ≤ v) (hv2 : v ≤ 8)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (487/320)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((167147361/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL21 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (487/320) + ((1809/100) * (487/320) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (487/320) * 8 + 1556789/2000000 * (487/320)) * 8^3 ≤ ((167147361/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (38/5)^3 + (2841/250 * (109/100) + 7112/25) * (38/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (38/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (487/320) + ((1809/100) * (487/320) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (487/320) * 8 + 1556789/2000000 * (487/320)) := monoP_A v 8 Y (487/320) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (38/5)^3 + (2841/250 * (109/100) + 7112/25) * (38/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (38/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (38/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (38/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (487/320) + ((1809/100) * (487/320) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (487/320) * 8 + 1556789/2000000 * (487/320)) * 8^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_21_1 (v Y : ℝ) (hv1 : (38/5) ≤ v) (hv2 : v ≤ 8)
    (hY1 : (487/320) ≤ Y) (hY2 : Y ≤ (1563/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((167147361/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL21 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1563/800) + ((1809/100) * (1563/800) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (1563/800) * 8 + 1556789/2000000 * (1563/800)) * 8^3 ≤ ((167147361/25000000):ℝ) * ((51/400 * (487/320) + 571/100) * (38/5)^3 + (2841/250 * (487/320) + 7112/25) * (38/5)^2 + (1262/125 * (487/320)^2 + 5233/20 * (487/320) + 4913/2) * (38/5) + (10096/125 * (487/320)^2 + 43829/25 * (487/320) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1563/800) + ((1809/100) * (1563/800) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (1563/800) * 8 + 1556789/2000000 * (1563/800)) := monoP_A v 8 Y (1563/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (487/320) + 571/100) * (38/5)^3 + (2841/250 * (487/320) + 7112/25) * (38/5)^2 + (1262/125 * (487/320)^2 + 5233/20 * (487/320) + 4913/2) * (38/5) + (10096/125 * (487/320)^2 + 43829/25 * (487/320) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (487/320) Y (38/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (38/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1563/800) + ((1809/100) * (1563/800) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (1563/800) * 8 + 1556789/2000000 * (1563/800)) * 8^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_21_2 (v Y : ℝ) (hv1 : (38/5) ≤ v) (hv2 : v ≤ 8)
    (hY1 : (1563/800) ≤ Y) (hY2 : Y ≤ (1127/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((167147361/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL21 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1127/400) + ((1809/100) * (1127/400) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (1127/400) * 8 + 1556789/2000000 * (1127/400)) * 8^3 ≤ ((167147361/25000000):ℝ) * ((51/400 * (1563/800) + 571/100) * (38/5)^3 + (2841/250 * (1563/800) + 7112/25) * (38/5)^2 + (1262/125 * (1563/800)^2 + 5233/20 * (1563/800) + 4913/2) * (38/5) + (10096/125 * (1563/800)^2 + 43829/25 * (1563/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1127/400) + ((1809/100) * (1127/400) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (1127/400) * 8 + 1556789/2000000 * (1127/400)) := monoP_A v 8 Y (1127/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1563/800) + 571/100) * (38/5)^3 + (2841/250 * (1563/800) + 7112/25) * (38/5)^2 + (1262/125 * (1563/800)^2 + 5233/20 * (1563/800) + 4913/2) * (38/5) + (10096/125 * (1563/800)^2 + 43829/25 * (1563/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1563/800) Y (38/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (38/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1127/400) + ((1809/100) * (1127/400) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (1127/400) * 8 + 1556789/2000000 * (1127/400)) * 8^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_21_3 (v Y : ℝ) (hv1 : (38/5) ≤ v) (hv2 : v ≤ 8)
    (hY1 : (1127/400) ≤ Y) (hY2 : Y ≤ (909/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((167147361/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL21 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (909/200) + ((1809/100) * (909/200) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (909/200) * 8 + 1556789/2000000 * (909/200)) * 8^3 ≤ ((167147361/25000000):ℝ) * ((51/400 * (1127/400) + 571/100) * (38/5)^3 + (2841/250 * (1127/400) + 7112/25) * (38/5)^2 + (1262/125 * (1127/400)^2 + 5233/20 * (1127/400) + 4913/2) * (38/5) + (10096/125 * (1127/400)^2 + 43829/25 * (1127/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (909/200) + ((1809/100) * (909/200) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (909/200) * 8 + 1556789/2000000 * (909/200)) := monoP_A v 8 Y (909/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1127/400) + 571/100) * (38/5)^3 + (2841/250 * (1127/400) + 7112/25) * (38/5)^2 + (1262/125 * (1127/400)^2 + 5233/20 * (1127/400) + 4913/2) * (38/5) + (10096/125 * (1127/400)^2 + 43829/25 * (1127/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1127/400) Y (38/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (38/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (909/200) + ((1809/100) * (909/200) + (2059/5)) + 8/8 + 3863/20000 + 403/800 * (909/200) * 8 + 1556789/2000000 * (909/200)) * 8^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_21_4 (v Y : ℝ) (hv1 : (38/5) ≤ v) (hv2 : v ≤ 8)
    (hY1 : (909/200) ≤ Y) (hY2 : Y ≤ 8) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((167147361/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL21 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 8 + ((1809/100) * 8 + (2059/5)) + 8/8 + 3863/20000 + 403/800 * 8 * 8 + 1556789/2000000 * 8) * 8^3 ≤ ((167147361/25000000):ℝ) * ((51/400 * (909/200) + 571/100) * (38/5)^3 + (2841/250 * (909/200) + 7112/25) * (38/5)^2 + (1262/125 * (909/200)^2 + 5233/20 * (909/200) + 4913/2) * (38/5) + (10096/125 * (909/200)^2 + 43829/25 * (909/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 8 + ((1809/100) * 8 + (2059/5)) + 8/8 + 3863/20000 + 403/800 * 8 * 8 + 1556789/2000000 * 8) := monoP_A v 8 Y 8 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (909/200) + 571/100) * (38/5)^3 + (2841/250 * (909/200) + 7112/25) * (38/5)^2 + (1262/125 * (909/200)^2 + 5233/20 * (909/200) + 4913/2) * (38/5) + (10096/125 * (909/200)^2 + 43829/25 * (909/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (909/200) Y (38/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (38/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 8 + ((1809/100) * 8 + (2059/5)) + 8/8 + 3863/20000 + 403/800 * 8 * 8 + 1556789/2000000 * 8) * 8^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_0 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (7717/6400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (7717/6400) + ((1809/100) * (7717/6400) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (7717/6400) * (17/2) + 1556789/2000000 * (7717/6400)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 8^3 + (2841/250 * (109/100) + 7112/25) * 8^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 8 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (7717/6400) + ((1809/100) * (7717/6400) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (7717/6400) * (17/2) + 1556789/2000000 * (7717/6400)) := monoP_A v (17/2) Y (7717/6400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 8^3 + (2841/250 * (109/100) + 7112/25) * 8^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 8 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (7717/6400) + ((1809/100) * (7717/6400) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (7717/6400) * (17/2) + 1556789/2000000 * (7717/6400)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_1 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (7717/6400) ≤ Y) (hY2 : Y ≤ (4229/3200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (4229/3200) + ((1809/100) * (4229/3200) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (4229/3200) * (17/2) + 1556789/2000000 * (4229/3200)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (7717/6400) + 571/100) * 8^3 + (2841/250 * (7717/6400) + 7112/25) * 8^2 + (1262/125 * (7717/6400)^2 + 5233/20 * (7717/6400) + 4913/2) * 8 + (10096/125 * (7717/6400)^2 + 43829/25 * (7717/6400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (4229/3200) + ((1809/100) * (4229/3200) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (4229/3200) * (17/2) + 1556789/2000000 * (4229/3200)) := monoP_A v (17/2) Y (4229/3200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (7717/6400) + 571/100) * 8^3 + (2841/250 * (7717/6400) + 7112/25) * 8^2 + (1262/125 * (7717/6400)^2 + 5233/20 * (7717/6400) + 4913/2) * 8 + (10096/125 * (7717/6400)^2 + 43829/25 * (7717/6400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (7717/6400) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (4229/3200) + ((1809/100) * (4229/3200) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (4229/3200) * (17/2) + 1556789/2000000 * (4229/3200)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_2 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (4229/3200) ≤ Y) (hY2 : Y ≤ (497/320)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (497/320) + ((1809/100) * (497/320) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (497/320) * (17/2) + 1556789/2000000 * (497/320)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (4229/3200) + 571/100) * 8^3 + (2841/250 * (4229/3200) + 7112/25) * 8^2 + (1262/125 * (4229/3200)^2 + 5233/20 * (4229/3200) + 4913/2) * 8 + (10096/125 * (4229/3200)^2 + 43829/25 * (4229/3200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (497/320) + ((1809/100) * (497/320) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (497/320) * (17/2) + 1556789/2000000 * (497/320)) := monoP_A v (17/2) Y (497/320) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (4229/3200) + 571/100) * 8^3 + (2841/250 * (4229/3200) + 7112/25) * 8^2 + (1262/125 * (4229/3200)^2 + 5233/20 * (4229/3200) + 4913/2) * 8 + (10096/125 * (4229/3200)^2 + 43829/25 * (4229/3200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (4229/3200) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (497/320) + ((1809/100) * (497/320) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (497/320) * (17/2) + 1556789/2000000 * (497/320)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_3 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (497/320) ≤ Y) (hY2 : Y ≤ (1613/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1613/800) + ((1809/100) * (1613/800) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (1613/800) * (17/2) + 1556789/2000000 * (1613/800)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (497/320) + 571/100) * 8^3 + (2841/250 * (497/320) + 7112/25) * 8^2 + (1262/125 * (497/320)^2 + 5233/20 * (497/320) + 4913/2) * 8 + (10096/125 * (497/320)^2 + 43829/25 * (497/320) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1613/800) + ((1809/100) * (1613/800) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (1613/800) * (17/2) + 1556789/2000000 * (1613/800)) := monoP_A v (17/2) Y (1613/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (497/320) + 571/100) * 8^3 + (2841/250 * (497/320) + 7112/25) * 8^2 + (1262/125 * (497/320)^2 + 5233/20 * (497/320) + 4913/2) * 8 + (10096/125 * (497/320)^2 + 43829/25 * (497/320) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (497/320) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1613/800) + ((1809/100) * (1613/800) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (1613/800) * (17/2) + 1556789/2000000 * (1613/800)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_4 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (1613/800) ≤ Y) (hY2 : Y ≤ (1177/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1177/400) + ((1809/100) * (1177/400) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (1177/400) * (17/2) + 1556789/2000000 * (1177/400)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (1613/800) + 571/100) * 8^3 + (2841/250 * (1613/800) + 7112/25) * 8^2 + (1262/125 * (1613/800)^2 + 5233/20 * (1613/800) + 4913/2) * 8 + (10096/125 * (1613/800)^2 + 43829/25 * (1613/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1177/400) + ((1809/100) * (1177/400) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (1177/400) * (17/2) + 1556789/2000000 * (1177/400)) := monoP_A v (17/2) Y (1177/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1613/800) + 571/100) * 8^3 + (2841/250 * (1613/800) + 7112/25) * 8^2 + (1262/125 * (1613/800)^2 + 5233/20 * (1613/800) + 4913/2) * 8 + (10096/125 * (1613/800)^2 + 43829/25 * (1613/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1613/800) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1177/400) + ((1809/100) * (1177/400) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (1177/400) * (17/2) + 1556789/2000000 * (1177/400)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_5 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (1177/400) ≤ Y) (hY2 : Y ≤ (959/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (959/200) + ((1809/100) * (959/200) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (959/200) * (17/2) + 1556789/2000000 * (959/200)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (1177/400) + 571/100) * 8^3 + (2841/250 * (1177/400) + 7112/25) * 8^2 + (1262/125 * (1177/400)^2 + 5233/20 * (1177/400) + 4913/2) * 8 + (10096/125 * (1177/400)^2 + 43829/25 * (1177/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (959/200) + ((1809/100) * (959/200) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (959/200) * (17/2) + 1556789/2000000 * (959/200)) := monoP_A v (17/2) Y (959/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1177/400) + 571/100) * 8^3 + (2841/250 * (1177/400) + 7112/25) * 8^2 + (1262/125 * (1177/400)^2 + 5233/20 * (1177/400) + 4913/2) * 8 + (10096/125 * (1177/400)^2 + 43829/25 * (1177/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1177/400) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (959/200) + ((1809/100) * (959/200) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (959/200) * (17/2) + 1556789/2000000 * (959/200)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_22_6 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (959/200) ≤ Y) (hY2 : Y ≤ (17/2)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (17/2) + ((1809/100) * (17/2) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (17/2) * (17/2) + 1556789/2000000 * (17/2)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (959/200) + 571/100) * 8^3 + (2841/250 * (959/200) + 7112/25) * 8^2 + (1262/125 * (959/200)^2 + 5233/20 * (959/200) + 4913/2) * 8 + (10096/125 * (959/200)^2 + 43829/25 * (959/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (17/2) + ((1809/100) * (17/2) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (17/2) * (17/2) + 1556789/2000000 * (17/2)) := monoP_A v (17/2) Y (17/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (959/200) + 571/100) * 8^3 + (2841/250 * (959/200) + 7112/25) * 8^2 + (1262/125 * (959/200)^2 + 5233/20 * (959/200) + 4913/2) * 8 + (10096/125 * (959/200)^2 + 43829/25 * (959/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (959/200) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (17/2) + ((1809/100) * (17/2) + (2059/5)) + (17/2)/8 + 3863/20000 + 403/800 * (17/2) * (17/2) + 1556789/2000000 * (17/2)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_23_0 (v Y : ℝ) (hv1 : (17/2) ≤ v) (hv2 : v ≤ 9)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (507/320)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((209322437/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL23 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (507/320) + ((1809/100) * (507/320) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (507/320) * 9 + 1556789/2000000 * (507/320)) * 9^3 ≤ ((209322437/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (17/2)^3 + (2841/250 * (109/100) + 7112/25) * (17/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (507/320) + ((1809/100) * (507/320) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (507/320) * 9 + 1556789/2000000 * (507/320)) := monoP_A v 9 Y (507/320) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (17/2)^3 + (2841/250 * (109/100) + 7112/25) * (17/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (17/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (507/320) + ((1809/100) * (507/320) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (507/320) * 9 + 1556789/2000000 * (507/320)) * 9^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_23_1 (v Y : ℝ) (hv1 : (17/2) ≤ v) (hv2 : v ≤ 9)
    (hY1 : (507/320) ≤ Y) (hY2 : Y ≤ (1663/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((209322437/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL23 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1663/800) + ((1809/100) * (1663/800) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1663/800) * 9 + 1556789/2000000 * (1663/800)) * 9^3 ≤ ((209322437/25000000):ℝ) * ((51/400 * (507/320) + 571/100) * (17/2)^3 + (2841/250 * (507/320) + 7112/25) * (17/2)^2 + (1262/125 * (507/320)^2 + 5233/20 * (507/320) + 4913/2) * (17/2) + (10096/125 * (507/320)^2 + 43829/25 * (507/320) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1663/800) + ((1809/100) * (1663/800) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1663/800) * 9 + 1556789/2000000 * (1663/800)) := monoP_A v 9 Y (1663/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (507/320) + 571/100) * (17/2)^3 + (2841/250 * (507/320) + 7112/25) * (17/2)^2 + (1262/125 * (507/320)^2 + 5233/20 * (507/320) + 4913/2) * (17/2) + (10096/125 * (507/320)^2 + 43829/25 * (507/320) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (507/320) Y (17/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1663/800) + ((1809/100) * (1663/800) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1663/800) * 9 + 1556789/2000000 * (1663/800)) * 9^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_23_2 (v Y : ℝ) (hv1 : (17/2) ≤ v) (hv2 : v ≤ 9)
    (hY1 : (1663/800) ≤ Y) (hY2 : Y ≤ (1227/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((209322437/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL23 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1227/400) + ((1809/100) * (1227/400) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1227/400) * 9 + 1556789/2000000 * (1227/400)) * 9^3 ≤ ((209322437/25000000):ℝ) * ((51/400 * (1663/800) + 571/100) * (17/2)^3 + (2841/250 * (1663/800) + 7112/25) * (17/2)^2 + (1262/125 * (1663/800)^2 + 5233/20 * (1663/800) + 4913/2) * (17/2) + (10096/125 * (1663/800)^2 + 43829/25 * (1663/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1227/400) + ((1809/100) * (1227/400) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1227/400) * 9 + 1556789/2000000 * (1227/400)) := monoP_A v 9 Y (1227/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1663/800) + 571/100) * (17/2)^3 + (2841/250 * (1663/800) + 7112/25) * (17/2)^2 + (1262/125 * (1663/800)^2 + 5233/20 * (1663/800) + 4913/2) * (17/2) + (10096/125 * (1663/800)^2 + 43829/25 * (1663/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1663/800) Y (17/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1227/400) + ((1809/100) * (1227/400) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1227/400) * 9 + 1556789/2000000 * (1227/400)) * 9^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_23_3 (v Y : ℝ) (hv1 : (17/2) ≤ v) (hv2 : v ≤ 9)
    (hY1 : (1227/400) ≤ Y) (hY2 : Y ≤ (1009/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((209322437/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL23 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1009/200) + ((1809/100) * (1009/200) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1009/200) * 9 + 1556789/2000000 * (1009/200)) * 9^3 ≤ ((209322437/25000000):ℝ) * ((51/400 * (1227/400) + 571/100) * (17/2)^3 + (2841/250 * (1227/400) + 7112/25) * (17/2)^2 + (1262/125 * (1227/400)^2 + 5233/20 * (1227/400) + 4913/2) * (17/2) + (10096/125 * (1227/400)^2 + 43829/25 * (1227/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1009/200) + ((1809/100) * (1009/200) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1009/200) * 9 + 1556789/2000000 * (1009/200)) := monoP_A v 9 Y (1009/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1227/400) + 571/100) * (17/2)^3 + (2841/250 * (1227/400) + 7112/25) * (17/2)^2 + (1262/125 * (1227/400)^2 + 5233/20 * (1227/400) + 4913/2) * (17/2) + (10096/125 * (1227/400)^2 + 43829/25 * (1227/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1227/400) Y (17/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1009/200) + ((1809/100) * (1009/200) + (2059/5)) + 9/8 + 3863/20000 + 403/800 * (1009/200) * 9 + 1556789/2000000 * (1009/200)) * 9^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_23_4 (v Y : ℝ) (hv1 : (17/2) ≤ v) (hv2 : v ≤ 9)
    (hY1 : (1009/200) ≤ Y) (hY2 : Y ≤ 9) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((209322437/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL23 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 9 + ((1809/100) * 9 + (2059/5)) + 9/8 + 3863/20000 + 403/800 * 9 * 9 + 1556789/2000000 * 9) * 9^3 ≤ ((209322437/25000000):ℝ) * ((51/400 * (1009/200) + 571/100) * (17/2)^3 + (2841/250 * (1009/200) + 7112/25) * (17/2)^2 + (1262/125 * (1009/200)^2 + 5233/20 * (1009/200) + 4913/2) * (17/2) + (10096/125 * (1009/200)^2 + 43829/25 * (1009/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 9 + ((1809/100) * 9 + (2059/5)) + 9/8 + 3863/20000 + 403/800 * 9 * 9 + 1556789/2000000 * 9) := monoP_A v 9 Y 9 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1009/200) + 571/100) * (17/2)^3 + (2841/250 * (1009/200) + 7112/25) * (17/2)^2 + (1262/125 * (1009/200)^2 + 5233/20 * (1009/200) + 4913/2) * (17/2) + (10096/125 * (1009/200)^2 + 43829/25 * (1009/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1009/200) Y (17/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 9 + ((1809/100) * 9 + (2059/5)) + 9/8 + 3863/20000 + 403/800 * 9 * 9 + 1556789/2000000 * 9) * 9^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_24_0 (v Y : ℝ) (hv1 : 9 ≤ v) (hv2 : v ≤ (19/2))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1713/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((948773583/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL24 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1713/800) + ((1809/100) * (1713/800) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1713/800) * (19/2) + 1556789/2000000 * (1713/800)) * (19/2)^3 ≤ ((948773583/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 9^3 + (2841/250 * (109/100) + 7112/25) * 9^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 9 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1713/800) + ((1809/100) * (1713/800) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1713/800) * (19/2) + 1556789/2000000 * (1713/800)) := monoP_A v (19/2) Y (1713/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 9^3 + (2841/250 * (109/100) + 7112/25) * 9^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 9 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 9 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 9 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1713/800) + ((1809/100) * (1713/800) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1713/800) * (19/2) + 1556789/2000000 * (1713/800)) * (19/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_24_1 (v Y : ℝ) (hv1 : 9 ≤ v) (hv2 : v ≤ (19/2))
    (hY1 : (1713/800) ≤ Y) (hY2 : Y ≤ (1277/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((948773583/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL24 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1277/400) + ((1809/100) * (1277/400) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1277/400) * (19/2) + 1556789/2000000 * (1277/400)) * (19/2)^3 ≤ ((948773583/100000000):ℝ) * ((51/400 * (1713/800) + 571/100) * 9^3 + (2841/250 * (1713/800) + 7112/25) * 9^2 + (1262/125 * (1713/800)^2 + 5233/20 * (1713/800) + 4913/2) * 9 + (10096/125 * (1713/800)^2 + 43829/25 * (1713/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1277/400) + ((1809/100) * (1277/400) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1277/400) * (19/2) + 1556789/2000000 * (1277/400)) := monoP_A v (19/2) Y (1277/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1713/800) + 571/100) * 9^3 + (2841/250 * (1713/800) + 7112/25) * 9^2 + (1262/125 * (1713/800)^2 + 5233/20 * (1713/800) + 4913/2) * 9 + (10096/125 * (1713/800)^2 + 43829/25 * (1713/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1713/800) Y 9 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 9 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1277/400) + ((1809/100) * (1277/400) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1277/400) * (19/2) + 1556789/2000000 * (1277/400)) * (19/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_24_2 (v Y : ℝ) (hv1 : 9 ≤ v) (hv2 : v ≤ (19/2))
    (hY1 : (1277/400) ≤ Y) (hY2 : Y ≤ (1059/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((948773583/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL24 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1059/200) + ((1809/100) * (1059/200) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1059/200) * (19/2) + 1556789/2000000 * (1059/200)) * (19/2)^3 ≤ ((948773583/100000000):ℝ) * ((51/400 * (1277/400) + 571/100) * 9^3 + (2841/250 * (1277/400) + 7112/25) * 9^2 + (1262/125 * (1277/400)^2 + 5233/20 * (1277/400) + 4913/2) * 9 + (10096/125 * (1277/400)^2 + 43829/25 * (1277/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1059/200) + ((1809/100) * (1059/200) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1059/200) * (19/2) + 1556789/2000000 * (1059/200)) := monoP_A v (19/2) Y (1059/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1277/400) + 571/100) * 9^3 + (2841/250 * (1277/400) + 7112/25) * 9^2 + (1262/125 * (1277/400)^2 + 5233/20 * (1277/400) + 4913/2) * 9 + (10096/125 * (1277/400)^2 + 43829/25 * (1277/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1277/400) Y 9 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 9 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1059/200) + ((1809/100) * (1059/200) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (1059/200) * (19/2) + 1556789/2000000 * (1059/200)) * (19/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_24_3 (v Y : ℝ) (hv1 : 9 ≤ v) (hv2 : v ≤ (19/2))
    (hY1 : (1059/200) ≤ Y) (hY2 : Y ≤ (19/2)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((948773583/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL24 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (19/2) + ((1809/100) * (19/2) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (19/2) * (19/2) + 1556789/2000000 * (19/2)) * (19/2)^3 ≤ ((948773583/100000000):ℝ) * ((51/400 * (1059/200) + 571/100) * 9^3 + (2841/250 * (1059/200) + 7112/25) * 9^2 + (1262/125 * (1059/200)^2 + 5233/20 * (1059/200) + 4913/2) * 9 + (10096/125 * (1059/200)^2 + 43829/25 * (1059/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (19/2) + ((1809/100) * (19/2) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (19/2) * (19/2) + 1556789/2000000 * (19/2)) := monoP_A v (19/2) Y (19/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1059/200) + 571/100) * 9^3 + (2841/250 * (1059/200) + 7112/25) * 9^2 + (1262/125 * (1059/200)^2 + 5233/20 * (1059/200) + 4913/2) * 9 + (10096/125 * (1059/200)^2 + 43829/25 * (1059/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1059/200) Y 9 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 9 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (19/2) + ((1809/100) * (19/2) + (2059/5)) + (19/2)/8 + 3863/20000 + 403/800 * (19/2) * (19/2) + 1556789/2000000 * (19/2)) * (19/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_25_0 (v Y : ℝ) (hv1 : (19/2) ≤ v) (hv2 : v ≤ (101/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1773/800)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((537550659/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL25 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1773/800) + ((1809/100) * (1773/800) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1773/800) * (101/10) + 1556789/2000000 * (1773/800)) * (101/10)^3 ≤ ((537550659/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (19/2)^3 + (2841/250 * (109/100) + 7112/25) * (19/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1773/800) + ((1809/100) * (1773/800) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1773/800) * (101/10) + 1556789/2000000 * (1773/800)) := monoP_A v (101/10) Y (1773/800) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (19/2)^3 + (2841/250 * (109/100) + 7112/25) * (19/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (19/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1773/800) + ((1809/100) * (1773/800) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1773/800) * (101/10) + 1556789/2000000 * (1773/800)) * (101/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_25_1 (v Y : ℝ) (hv1 : (19/2) ≤ v) (hv2 : v ≤ (101/10))
    (hY1 : (1773/800) ≤ Y) (hY2 : Y ≤ (1337/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((537550659/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL25 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1337/400) + ((1809/100) * (1337/400) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1337/400) * (101/10) + 1556789/2000000 * (1337/400)) * (101/10)^3 ≤ ((537550659/50000000):ℝ) * ((51/400 * (1773/800) + 571/100) * (19/2)^3 + (2841/250 * (1773/800) + 7112/25) * (19/2)^2 + (1262/125 * (1773/800)^2 + 5233/20 * (1773/800) + 4913/2) * (19/2) + (10096/125 * (1773/800)^2 + 43829/25 * (1773/800) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1337/400) + ((1809/100) * (1337/400) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1337/400) * (101/10) + 1556789/2000000 * (1337/400)) := monoP_A v (101/10) Y (1337/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1773/800) + 571/100) * (19/2)^3 + (2841/250 * (1773/800) + 7112/25) * (19/2)^2 + (1262/125 * (1773/800)^2 + 5233/20 * (1773/800) + 4913/2) * (19/2) + (10096/125 * (1773/800)^2 + 43829/25 * (1773/800) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1773/800) Y (19/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1337/400) + ((1809/100) * (1337/400) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1337/400) * (101/10) + 1556789/2000000 * (1337/400)) * (101/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_25_2 (v Y : ℝ) (hv1 : (19/2) ≤ v) (hv2 : v ≤ (101/10))
    (hY1 : (1337/400) ≤ Y) (hY2 : Y ≤ (1119/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((537550659/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL25 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1119/200) + ((1809/100) * (1119/200) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1119/200) * (101/10) + 1556789/2000000 * (1119/200)) * (101/10)^3 ≤ ((537550659/50000000):ℝ) * ((51/400 * (1337/400) + 571/100) * (19/2)^3 + (2841/250 * (1337/400) + 7112/25) * (19/2)^2 + (1262/125 * (1337/400)^2 + 5233/20 * (1337/400) + 4913/2) * (19/2) + (10096/125 * (1337/400)^2 + 43829/25 * (1337/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1119/200) + ((1809/100) * (1119/200) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1119/200) * (101/10) + 1556789/2000000 * (1119/200)) := monoP_A v (101/10) Y (1119/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1337/400) + 571/100) * (19/2)^3 + (2841/250 * (1337/400) + 7112/25) * (19/2)^2 + (1262/125 * (1337/400)^2 + 5233/20 * (1337/400) + 4913/2) * (19/2) + (10096/125 * (1337/400)^2 + 43829/25 * (1337/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1337/400) Y (19/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1119/200) + ((1809/100) * (1119/200) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (1119/200) * (101/10) + 1556789/2000000 * (1119/200)) * (101/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_25_3 (v Y : ℝ) (hv1 : (19/2) ≤ v) (hv2 : v ≤ (101/10))
    (hY1 : (1119/200) ≤ Y) (hY2 : Y ≤ (101/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((537550659/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL25 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (101/10) + ((1809/100) * (101/10) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (101/10) * (101/10) + 1556789/2000000 * (101/10)) * (101/10)^3 ≤ ((537550659/50000000):ℝ) * ((51/400 * (1119/200) + 571/100) * (19/2)^3 + (2841/250 * (1119/200) + 7112/25) * (19/2)^2 + (1262/125 * (1119/200)^2 + 5233/20 * (1119/200) + 4913/2) * (19/2) + (10096/125 * (1119/200)^2 + 43829/25 * (1119/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (101/10) + ((1809/100) * (101/10) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (101/10) * (101/10) + 1556789/2000000 * (101/10)) := monoP_A v (101/10) Y (101/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1119/200) + 571/100) * (19/2)^3 + (2841/250 * (1119/200) + 7112/25) * (19/2)^2 + (1262/125 * (1119/200)^2 + 5233/20 * (1119/200) + 4913/2) * (19/2) + (10096/125 * (1119/200)^2 + 43829/25 * (1119/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1119/200) Y (19/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (101/10) + ((1809/100) * (101/10) + (2059/5)) + (101/10)/8 + 3863/20000 + 403/800 * (101/10) * (101/10) + 1556789/2000000 * (101/10)) * (101/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_26_0 (v Y : ℝ) (hv1 : (101/10) ≤ v) (hv2 : v ≤ (53/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1387/400)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((624544763/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL26 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1387/400) + ((1809/100) * (1387/400) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (1387/400) * (53/5) + 1556789/2000000 * (1387/400)) * (53/5)^3 ≤ ((624544763/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (101/10)^3 + (2841/250 * (109/100) + 7112/25) * (101/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (101/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1387/400) + ((1809/100) * (1387/400) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (1387/400) * (53/5) + 1556789/2000000 * (1387/400)) := monoP_A v (53/5) Y (1387/400) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (101/10)^3 + (2841/250 * (109/100) + 7112/25) * (101/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (101/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (101/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (101/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1387/400) + ((1809/100) * (1387/400) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (1387/400) * (53/5) + 1556789/2000000 * (1387/400)) * (53/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_26_1 (v Y : ℝ) (hv1 : (101/10) ≤ v) (hv2 : v ≤ (53/5))
    (hY1 : (1387/400) ≤ Y) (hY2 : Y ≤ (1169/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((624544763/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL26 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1169/200) + ((1809/100) * (1169/200) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (1169/200) * (53/5) + 1556789/2000000 * (1169/200)) * (53/5)^3 ≤ ((624544763/50000000):ℝ) * ((51/400 * (1387/400) + 571/100) * (101/10)^3 + (2841/250 * (1387/400) + 7112/25) * (101/10)^2 + (1262/125 * (1387/400)^2 + 5233/20 * (1387/400) + 4913/2) * (101/10) + (10096/125 * (1387/400)^2 + 43829/25 * (1387/400) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1169/200) + ((1809/100) * (1169/200) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (1169/200) * (53/5) + 1556789/2000000 * (1169/200)) := monoP_A v (53/5) Y (1169/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1387/400) + 571/100) * (101/10)^3 + (2841/250 * (1387/400) + 7112/25) * (101/10)^2 + (1262/125 * (1387/400)^2 + 5233/20 * (1387/400) + 4913/2) * (101/10) + (10096/125 * (1387/400)^2 + 43829/25 * (1387/400) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1387/400) Y (101/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (101/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1169/200) + ((1809/100) * (1169/200) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (1169/200) * (53/5) + 1556789/2000000 * (1169/200)) * (53/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_26_2 (v Y : ℝ) (hv1 : (101/10) ≤ v) (hv2 : v ≤ (53/5))
    (hY1 : (1169/200) ≤ Y) (hY2 : Y ≤ (53/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((624544763/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL26 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (53/5) + ((1809/100) * (53/5) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (53/5) * (53/5) + 1556789/2000000 * (53/5)) * (53/5)^3 ≤ ((624544763/50000000):ℝ) * ((51/400 * (1169/200) + 571/100) * (101/10)^3 + (2841/250 * (1169/200) + 7112/25) * (101/10)^2 + (1262/125 * (1169/200)^2 + 5233/20 * (1169/200) + 4913/2) * (101/10) + (10096/125 * (1169/200)^2 + 43829/25 * (1169/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (53/5) + ((1809/100) * (53/5) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (53/5) * (53/5) + 1556789/2000000 * (53/5)) := monoP_A v (53/5) Y (53/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1169/200) + 571/100) * (101/10)^3 + (2841/250 * (1169/200) + 7112/25) * (101/10)^2 + (1262/125 * (1169/200)^2 + 5233/20 * (1169/200) + 4913/2) * (101/10) + (10096/125 * (1169/200)^2 + 43829/25 * (1169/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1169/200) Y (101/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (101/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (53/5) + ((1809/100) * (53/5) + (2059/5)) + (53/5)/8 + 3863/20000 + 403/800 * (53/5) * (53/5) + 1556789/2000000 * (53/5)) * (53/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_27_0 (v Y : ℝ) (hv1 : (53/5) ≤ v) (hv2 : v ≤ (56/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1229/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((176925483/12500000):ℝ) ≤ Real.exp (v/4) := le_trans expL27 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1229/200) + ((1809/100) * (1229/200) + (2059/5)) + (56/5)/8 + 3863/20000 + 403/800 * (1229/200) * (56/5) + 1556789/2000000 * (1229/200)) * (56/5)^3 ≤ ((176925483/12500000):ℝ) * ((51/400 * (109/100) + 571/100) * (53/5)^3 + (2841/250 * (109/100) + 7112/25) * (53/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (53/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1229/200) + ((1809/100) * (1229/200) + (2059/5)) + (56/5)/8 + 3863/20000 + 403/800 * (1229/200) * (56/5) + 1556789/2000000 * (1229/200)) := monoP_A v (56/5) Y (1229/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (53/5)^3 + (2841/250 * (109/100) + 7112/25) * (53/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (53/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (53/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (53/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1229/200) + ((1809/100) * (1229/200) + (2059/5)) + (56/5)/8 + 3863/20000 + 403/800 * (1229/200) * (56/5) + 1556789/2000000 * (1229/200)) * (56/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_27_1 (v Y : ℝ) (hv1 : (53/5) ≤ v) (hv2 : v ≤ (56/5))
    (hY1 : (1229/200) ≤ Y) (hY2 : Y ≤ (56/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((176925483/12500000):ℝ) ≤ Real.exp (v/4) := le_trans expL27 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (56/5) + ((1809/100) * (56/5) + (2059/5)) + (56/5)/8 + 3863/20000 + 403/800 * (56/5) * (56/5) + 1556789/2000000 * (56/5)) * (56/5)^3 ≤ ((176925483/12500000):ℝ) * ((51/400 * (1229/200) + 571/100) * (53/5)^3 + (2841/250 * (1229/200) + 7112/25) * (53/5)^2 + (1262/125 * (1229/200)^2 + 5233/20 * (1229/200) + 4913/2) * (53/5) + (10096/125 * (1229/200)^2 + 43829/25 * (1229/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (56/5) + ((1809/100) * (56/5) + (2059/5)) + (56/5)/8 + 3863/20000 + 403/800 * (56/5) * (56/5) + 1556789/2000000 * (56/5)) := monoP_A v (56/5) Y (56/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1229/200) + 571/100) * (53/5)^3 + (2841/250 * (1229/200) + 7112/25) * (53/5)^2 + (1262/125 * (1229/200)^2 + 5233/20 * (1229/200) + 4913/2) * (53/5) + (10096/125 * (1229/200)^2 + 43829/25 * (1229/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1229/200) Y (53/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (53/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (56/5) + ((1809/100) * (56/5) + (2059/5)) + (56/5)/8 + 3863/20000 + 403/800 * (56/5) * (56/5) + 1556789/2000000 * (56/5)) * (56/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_28_0 (v Y : ℝ) (hv1 : (56/5) ≤ v) (hv2 : v ≤ 12)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1309/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1644464677/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL28 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1309/200) + ((1809/100) * (1309/200) + (2059/5)) + 12/8 + 3863/20000 + 403/800 * (1309/200) * 12 + 1556789/2000000 * (1309/200)) * 12^3 ≤ ((1644464677/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (56/5)^3 + (2841/250 * (109/100) + 7112/25) * (56/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (56/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1309/200) + ((1809/100) * (1309/200) + (2059/5)) + 12/8 + 3863/20000 + 403/800 * (1309/200) * 12 + 1556789/2000000 * (1309/200)) := monoP_A v 12 Y (1309/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (56/5)^3 + (2841/250 * (109/100) + 7112/25) * (56/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (56/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (56/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (56/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1309/200) + ((1809/100) * (1309/200) + (2059/5)) + 12/8 + 3863/20000 + 403/800 * (1309/200) * 12 + 1556789/2000000 * (1309/200)) * 12^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_28_1 (v Y : ℝ) (hv1 : (56/5) ≤ v) (hv2 : v ≤ 12)
    (hY1 : (1309/200) ≤ Y) (hY2 : Y ≤ 12) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1644464677/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL28 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 12 + ((1809/100) * 12 + (2059/5)) + 12/8 + 3863/20000 + 403/800 * 12 * 12 + 1556789/2000000 * 12) * 12^3 ≤ ((1644464677/100000000):ℝ) * ((51/400 * (1309/200) + 571/100) * (56/5)^3 + (2841/250 * (1309/200) + 7112/25) * (56/5)^2 + (1262/125 * (1309/200)^2 + 5233/20 * (1309/200) + 4913/2) * (56/5) + (10096/125 * (1309/200)^2 + 43829/25 * (1309/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 12 + ((1809/100) * 12 + (2059/5)) + 12/8 + 3863/20000 + 403/800 * 12 * 12 + 1556789/2000000 * 12) := monoP_A v 12 Y 12 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1309/200) + 571/100) * (56/5)^3 + (2841/250 * (1309/200) + 7112/25) * (56/5)^2 + (1262/125 * (1309/200)^2 + 5233/20 * (1309/200) + 4913/2) * (56/5) + (10096/125 * (1309/200)^2 + 43829/25 * (1309/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1309/200) Y (56/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (56/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 12 + ((1809/100) * 12 + (2059/5)) + 12/8 + 3863/20000 + 403/800 * 12 * 12 + 1556789/2000000 * 12) * 12^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_29_0 (v Y : ℝ) (hv1 : 12 ≤ v) (hv2 : v ≤ 13)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1403/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((502138423/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL29 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1403/200) + ((1809/100) * (1403/200) + (2059/5)) + 13/8 + 3863/20000 + 403/800 * (1403/200) * 13 + 1556789/2000000 * (1403/200)) * 13^3 ≤ ((502138423/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * 12^3 + (2841/250 * (109/100) + 7112/25) * 12^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 12 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1403/200) + ((1809/100) * (1403/200) + (2059/5)) + 13/8 + 3863/20000 + 403/800 * (1403/200) * 13 + 1556789/2000000 * (1403/200)) := monoP_A v 13 Y (1403/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 12^3 + (2841/250 * (109/100) + 7112/25) * 12^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 12 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 12 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 12 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1403/200) + ((1809/100) * (1403/200) + (2059/5)) + 13/8 + 3863/20000 + 403/800 * (1403/200) * 13 + 1556789/2000000 * (1403/200)) * 13^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_29_1 (v Y : ℝ) (hv1 : 12 ≤ v) (hv2 : v ≤ 13)
    (hY1 : (1403/200) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((502138423/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL29 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 13/8 + 3863/20000 + 403/800 * (647/50) * 13 + 1556789/2000000 * (647/50)) * 13^3 ≤ ((502138423/25000000):ℝ) * ((51/400 * (1403/200) + 571/100) * 12^3 + (2841/250 * (1403/200) + 7112/25) * 12^2 + (1262/125 * (1403/200)^2 + 5233/20 * (1403/200) + 4913/2) * 12 + (10096/125 * (1403/200)^2 + 43829/25 * (1403/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 13/8 + 3863/20000 + 403/800 * (647/50) * 13 + 1556789/2000000 * (647/50)) := monoP_A v 13 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1403/200) + 571/100) * 12^3 + (2841/250 * (1403/200) + 7112/25) * 12^2 + (1262/125 * (1403/200)^2 + 5233/20 * (1403/200) + 4913/2) * 12 + (10096/125 * (1403/200)^2 + 43829/25 * (1403/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1403/200) Y 12 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 12 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 13/8 + 3863/20000 + 403/800 * (647/50) * 13 + 1556789/2000000 * (647/50)) * 13^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_30_0 (v Y : ℝ) (hv1 : 13 ≤ v) (hv2 : v ≤ 14)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((2579033991/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL31 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 14/8 + 3863/20000 + 403/800 * (647/50) * 14 + 1556789/2000000 * (647/50)) * 14^3 ≤ ((2579033991/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 13^3 + (2841/250 * (109/100) + 7112/25) * 13^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 13 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 14/8 + 3863/20000 + 403/800 * (647/50) * 14 + 1556789/2000000 * (647/50)) := monoP_A v 14 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 13^3 + (2841/250 * (109/100) + 7112/25) * 13^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 13 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 13 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 13 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 14/8 + 3863/20000 + 403/800 * (647/50) * 14 + 1556789/2000000 * (647/50)) * 14^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_31_0 (v Y : ℝ) (hv1 : 14 ≤ v) (hv2 : v ≤ 16)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1403/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((662309039/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL32 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1403/200) + ((1809/100) * (1403/200) + (2059/5)) + 16/8 + 3863/20000 + 403/800 * (1403/200) * 16 + 1556789/2000000 * (1403/200)) * 16^3 ≤ ((662309039/20000000):ℝ) * ((51/400 * (109/100) + 571/100) * 14^3 + (2841/250 * (109/100) + 7112/25) * 14^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 14 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1403/200) + ((1809/100) * (1403/200) + (2059/5)) + 16/8 + 3863/20000 + 403/800 * (1403/200) * 16 + 1556789/2000000 * (1403/200)) := monoP_A v 16 Y (1403/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 14^3 + (2841/250 * (109/100) + 7112/25) * 14^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 14 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 14 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 14 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1403/200) + ((1809/100) * (1403/200) + (2059/5)) + 16/8 + 3863/20000 + 403/800 * (1403/200) * 16 + 1556789/2000000 * (1403/200)) * 16^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_31_1 (v Y : ℝ) (hv1 : 14 ≤ v) (hv2 : v ≤ 16)
    (hY1 : (1403/200) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((662309039/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL32 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 16/8 + 3863/20000 + 403/800 * (647/50) * 16 + 1556789/2000000 * (647/50)) * 16^3 ≤ ((662309039/20000000):ℝ) * ((51/400 * (1403/200) + 571/100) * 14^3 + (2841/250 * (1403/200) + 7112/25) * 14^2 + (1262/125 * (1403/200)^2 + 5233/20 * (1403/200) + 4913/2) * 14 + (10096/125 * (1403/200)^2 + 43829/25 * (1403/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 16/8 + 3863/20000 + 403/800 * (647/50) * 16 + 1556789/2000000 * (647/50)) := monoP_A v 16 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1403/200) + 571/100) * 14^3 + (2841/250 * (1403/200) + 7112/25) * 14^2 + (1262/125 * (1403/200)^2 + 5233/20 * (1403/200) + 4913/2) * 14 + (10096/125 * (1403/200)^2 + 43829/25 * (1403/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1403/200) Y 14 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 14 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 16/8 + 3863/20000 + 403/800 * (647/50) * 16 + 1556789/2000000 * (647/50)) * 16^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_32_0 (v Y : ℝ) (hv1 : 16 ≤ v) (hv2 : v ≤ 18)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((5459815003/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL33 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 18/8 + 3863/20000 + 403/800 * (647/50) * 18 + 1556789/2000000 * (647/50)) * 18^3 ≤ ((5459815003/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 16^3 + (2841/250 * (109/100) + 7112/25) * 16^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 16 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 18/8 + 3863/20000 + 403/800 * (647/50) * 18 + 1556789/2000000 * (647/50)) := monoP_A v 18 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 16^3 + (2841/250 * (109/100) + 7112/25) * 16^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 16 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 16 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 16 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 18/8 + 3863/20000 + 403/800 * (647/50) * 18 + 1556789/2000000 * (647/50)) * 18^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_33_0 (v Y : ℝ) (hv1 : 18 ≤ v) (hv2 : v ≤ 21)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((9001713129/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL34 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 21/8 + 3863/20000 + 403/800 * (647/50) * 21 + 1556789/2000000 * (647/50)) * 21^3 ≤ ((9001713129/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 18^3 + (2841/250 * (109/100) + 7112/25) * 18^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 18 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 21/8 + 3863/20000 + 403/800 * (647/50) * 21 + 1556789/2000000 * (647/50)) := monoP_A v 21 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 18^3 + (2841/250 * (109/100) + 7112/25) * 18^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 18 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 18 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 18 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 21/8 + 3863/20000 + 403/800 * (647/50) * 21 + 1556789/2000000 * (647/50)) * 21^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_34_0 (v Y : ℝ) (hv1 : 21 ≤ v) (hv2 : v ≤ 24)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((19056626837/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL35 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 24/8 + 3863/20000 + 403/800 * (647/50) * 24 + 1556789/2000000 * (647/50)) * 24^3 ≤ ((19056626837/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 21^3 + (2841/250 * (109/100) + 7112/25) * 21^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 21 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 24/8 + 3863/20000 + 403/800 * (647/50) * 24 + 1556789/2000000 * (647/50)) := monoP_A v 24 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 21^3 + (2841/250 * (109/100) + 7112/25) * 21^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 21 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 21 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 21 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 24/8 + 3863/20000 + 403/800 * (647/50) * 24 + 1556789/2000000 * (647/50)) * 24^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_35_0 (v Y : ℝ) (hv1 : 24 ≤ v) (hv2 : v ≤ 28)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((40342879111/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL36 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 28/8 + 3863/20000 + 403/800 * (647/50) * 28 + 1556789/2000000 * (647/50)) * 28^3 ≤ ((40342879111/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 24^3 + (2841/250 * (109/100) + 7112/25) * 24^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 24 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 28/8 + 3863/20000 + 403/800 * (647/50) * 28 + 1556789/2000000 * (647/50)) := monoP_A v 28 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 24^3 + (2841/250 * (109/100) + 7112/25) * 24^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 24 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 24 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 24 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 28/8 + 3863/20000 + 403/800 * (647/50) * 28 + 1556789/2000000 * (647/50)) * 28^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_36_0 (v Y : ℝ) (hv1 : 28 ≤ v) (hv2 : v ≤ 34)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((109663304067/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL37 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 34/8 + 3863/20000 + 403/800 * (647/50) * 34 + 1556789/2000000 * (647/50)) * 34^3 ≤ ((109663304067/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 28^3 + (2841/250 * (109/100) + 7112/25) * 28^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 28 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 34/8 + 3863/20000 + 403/800 * (647/50) * 34 + 1556789/2000000 * (647/50)) := monoP_A v 34 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 28^3 + (2841/250 * (109/100) + 7112/25) * 28^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 28 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 28 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 28 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 34/8 + 3863/20000 + 403/800 * (647/50) * 34 + 1556789/2000000 * (647/50)) * 34^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_37_0 (v Y : ℝ) (hv1 : 34 ≤ v) (hv2 : v ≤ 42)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((122868812493/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL38 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 42/8 + 3863/20000 + 403/800 * (647/50) * 42 + 1556789/2000000 * (647/50)) * 42^3 ≤ ((122868812493/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * 34^3 + (2841/250 * (109/100) + 7112/25) * 34^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 34 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 42/8 + 3863/20000 + 403/800 * (647/50) * 42 + 1556789/2000000 * (647/50)) := monoP_A v 42 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 34^3 + (2841/250 * (109/100) + 7112/25) * 34^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 34 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 34 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 34 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 42/8 + 3863/20000 + 403/800 * (647/50) * 42 + 1556789/2000000 * (647/50)) * 42^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellA_38_0 (v Y : ℝ) (hv1 : 42 ≤ v) (hv2 : v ≤ 52)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (647/50)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1815594769699/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL39 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 52/8 + 3863/20000 + 403/800 * (647/50) * 52 + 1556789/2000000 * (647/50)) * 52^3 ≤ ((1815594769699/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * 42^3 + (2841/250 * (109/100) + 7112/25) * 42^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 42 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 52/8 + 3863/20000 + 403/800 * (647/50) * 52 + 1556789/2000000 * (647/50)) := monoP_A v 52 Y (647/50) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 42^3 + (2841/250 * (109/100) + 7112/25) * 42^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 42 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 42 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 42 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (647/50) + ((1809/100) * (647/50) + (2059/5)) + 52/8 + 3863/20000 + 403/800 * (647/50) * 52 + 1556789/2000000 * (647/50)) * 52^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_0_0 (v Y : ℝ) (hv1 : (64/5) ≤ v) (hv2 : v ≤ 13)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 13) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((2453253019/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL30 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 13 + ((2681/1000) * 13^2 + (1327/250) * 13 + (3019/20)) + 13/8 + 3863/20000 + 403/800 * 13 * 13 + 1556789/2000000 * 13) * 13^3 ≤ ((2453253019/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * (64/5)^3 + (2841/250 * (64/5) + 7112/25) * (64/5)^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * (64/5) + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 13 + ((2681/1000) * 13^2 + (1327/250) * 13 + (3019/20)) + 13/8 + 3863/20000 + 403/800 * 13 * 13 + 1556789/2000000 * 13) := monoP_B v 13 Y 13 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * (64/5)^3 + (2841/250 * (64/5) + 7112/25) * (64/5)^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * (64/5) + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y (64/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (64/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 13 + ((2681/1000) * 13^2 + (1327/250) * 13 + (3019/20)) + 13/8 + 3863/20000 + 403/800 * 13 * 13 + 1556789/2000000 * 13) * 13^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_1_0 (v Y : ℝ) (hv1 : 13 ≤ v) (hv2 : v ≤ 14)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 14) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((2579033991/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL31 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 14 + ((2681/1000) * 14^2 + (1327/250) * 14 + (3019/20)) + 14/8 + 3863/20000 + 403/800 * 14 * 14 + 1556789/2000000 * 14) * 14^3 ≤ ((2579033991/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * 13^3 + (2841/250 * (64/5) + 7112/25) * 13^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 13 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 14 + ((2681/1000) * 14^2 + (1327/250) * 14 + (3019/20)) + 14/8 + 3863/20000 + 403/800 * 14 * 14 + 1556789/2000000 * 14) := monoP_B v 14 Y 14 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 13^3 + (2841/250 * (64/5) + 7112/25) * 13^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 13 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 13 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 13 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 14 + ((2681/1000) * 14^2 + (1327/250) * 14 + (3019/20)) + 14/8 + 3863/20000 + 403/800 * 14 * 14 + 1556789/2000000 * 14) * 14^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_2_0 (v Y : ℝ) (hv1 : 14 ≤ v) (hv2 : v ≤ 16)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 16) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((662309039/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL32 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 16 + ((2681/1000) * 16^2 + (1327/250) * 16 + (3019/20)) + 16/8 + 3863/20000 + 403/800 * 16 * 16 + 1556789/2000000 * 16) * 16^3 ≤ ((662309039/20000000):ℝ) * ((51/400 * (64/5) + 571/100) * 14^3 + (2841/250 * (64/5) + 7112/25) * 14^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 14 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 16 + ((2681/1000) * 16^2 + (1327/250) * 16 + (3019/20)) + 16/8 + 3863/20000 + 403/800 * 16 * 16 + 1556789/2000000 * 16) := monoP_B v 16 Y 16 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 14^3 + (2841/250 * (64/5) + 7112/25) * 14^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 14 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 14 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 14 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 16 + ((2681/1000) * 16^2 + (1327/250) * 16 + (3019/20)) + 16/8 + 3863/20000 + 403/800 * 16 * 16 + 1556789/2000000 * 16) * 16^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_3_0 (v Y : ℝ) (hv1 : 16 ≤ v) (hv2 : v ≤ 18)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 18) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((5459815003/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL33 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 18 + ((2681/1000) * 18^2 + (1327/250) * 18 + (3019/20)) + 18/8 + 3863/20000 + 403/800 * 18 * 18 + 1556789/2000000 * 18) * 18^3 ≤ ((5459815003/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * 16^3 + (2841/250 * (64/5) + 7112/25) * 16^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 16 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 18 + ((2681/1000) * 18^2 + (1327/250) * 18 + (3019/20)) + 18/8 + 3863/20000 + 403/800 * 18 * 18 + 1556789/2000000 * 18) := monoP_B v 18 Y 18 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 16^3 + (2841/250 * (64/5) + 7112/25) * 16^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 16 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 16 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 16 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 18 + ((2681/1000) * 18^2 + (1327/250) * 18 + (3019/20)) + 18/8 + 3863/20000 + 403/800 * 18 * 18 + 1556789/2000000 * 18) * 18^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_4_0 (v Y : ℝ) (hv1 : 18 ≤ v) (hv2 : v ≤ 21)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 21) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((9001713129/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL34 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 21 + ((2681/1000) * 21^2 + (1327/250) * 21 + (3019/20)) + 21/8 + 3863/20000 + 403/800 * 21 * 21 + 1556789/2000000 * 21) * 21^3 ≤ ((9001713129/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * 18^3 + (2841/250 * (64/5) + 7112/25) * 18^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 18 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 21 + ((2681/1000) * 21^2 + (1327/250) * 21 + (3019/20)) + 21/8 + 3863/20000 + 403/800 * 21 * 21 + 1556789/2000000 * 21) := monoP_B v 21 Y 21 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 18^3 + (2841/250 * (64/5) + 7112/25) * 18^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 18 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 18 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 18 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 21 + ((2681/1000) * 21^2 + (1327/250) * 21 + (3019/20)) + 21/8 + 3863/20000 + 403/800 * 21 * 21 + 1556789/2000000 * 21) * 21^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_5_0 (v Y : ℝ) (hv1 : 21 ≤ v) (hv2 : v ≤ 24)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 24) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((19056626837/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL35 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 24 + ((2681/1000) * 24^2 + (1327/250) * 24 + (3019/20)) + 24/8 + 3863/20000 + 403/800 * 24 * 24 + 1556789/2000000 * 24) * 24^3 ≤ ((19056626837/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * 21^3 + (2841/250 * (64/5) + 7112/25) * 21^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 21 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 24 + ((2681/1000) * 24^2 + (1327/250) * 24 + (3019/20)) + 24/8 + 3863/20000 + 403/800 * 24 * 24 + 1556789/2000000 * 24) := monoP_B v 24 Y 24 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 21^3 + (2841/250 * (64/5) + 7112/25) * 21^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 21 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 21 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 21 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 24 + ((2681/1000) * 24^2 + (1327/250) * 24 + (3019/20)) + 24/8 + 3863/20000 + 403/800 * 24 * 24 + 1556789/2000000 * 24) * 24^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_6_0 (v Y : ℝ) (hv1 : 24 ≤ v) (hv2 : v ≤ 28)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 28) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((40342879111/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL36 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 28 + ((2681/1000) * 28^2 + (1327/250) * 28 + (3019/20)) + 28/8 + 3863/20000 + 403/800 * 28 * 28 + 1556789/2000000 * 28) * 28^3 ≤ ((40342879111/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * 24^3 + (2841/250 * (64/5) + 7112/25) * 24^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 24 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 28 + ((2681/1000) * 28^2 + (1327/250) * 28 + (3019/20)) + 28/8 + 3863/20000 + 403/800 * 28 * 28 + 1556789/2000000 * 28) := monoP_B v 28 Y 28 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 24^3 + (2841/250 * (64/5) + 7112/25) * 24^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 24 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 24 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 24 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 28 + ((2681/1000) * 28^2 + (1327/250) * 28 + (3019/20)) + 28/8 + 3863/20000 + 403/800 * 28 * 28 + 1556789/2000000 * 28) * 28^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_7_0 (v Y : ℝ) (hv1 : 28 ≤ v) (hv2 : v ≤ 34)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 34) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((109663304067/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL37 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 34 + ((2681/1000) * 34^2 + (1327/250) * 34 + (3019/20)) + 34/8 + 3863/20000 + 403/800 * 34 * 34 + 1556789/2000000 * 34) * 34^3 ≤ ((109663304067/100000000):ℝ) * ((51/400 * (64/5) + 571/100) * 28^3 + (2841/250 * (64/5) + 7112/25) * 28^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 28 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 34 + ((2681/1000) * 34^2 + (1327/250) * 34 + (3019/20)) + 34/8 + 3863/20000 + 403/800 * 34 * 34 + 1556789/2000000 * 34) := monoP_B v 34 Y 34 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 28^3 + (2841/250 * (64/5) + 7112/25) * 28^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 28 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 28 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 28 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 34 + ((2681/1000) * 34^2 + (1327/250) * 34 + (3019/20)) + 34/8 + 3863/20000 + 403/800 * 34 * 34 + 1556789/2000000 * 34) * 34^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_8_0 (v Y : ℝ) (hv1 : 34 ≤ v) (hv2 : v ≤ 42)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 42) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((122868812493/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL38 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 42 + ((2681/1000) * 42^2 + (1327/250) * 42 + (3019/20)) + 42/8 + 3863/20000 + 403/800 * 42 * 42 + 1556789/2000000 * 42) * 42^3 ≤ ((122868812493/25000000):ℝ) * ((51/400 * (64/5) + 571/100) * 34^3 + (2841/250 * (64/5) + 7112/25) * 34^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 34 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 42 + ((2681/1000) * 42^2 + (1327/250) * 42 + (3019/20)) + 42/8 + 3863/20000 + 403/800 * 42 * 42 + 1556789/2000000 * 42) := monoP_B v 42 Y 42 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 34^3 + (2841/250 * (64/5) + 7112/25) * 34^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 34 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 34 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 34 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 42 + ((2681/1000) * 42^2 + (1327/250) * 42 + (3019/20)) + 42/8 + 3863/20000 + 403/800 * 42 * 42 + 1556789/2000000 * 42) * 42^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellB_9_0 (v Y : ℝ) (hv1 : 42 ≤ v) (hv2 : v ≤ 52)
    (hY1 : (64/5) ≤ Y) (hY2 : Y ≤ 52) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1815594769699/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL39 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 52 + ((2681/1000) * 52^2 + (1327/250) * 52 + (3019/20)) + 52/8 + 3863/20000 + 403/800 * 52 * 52 + 1556789/2000000 * 52) * 52^3 ≤ ((1815594769699/50000000):ℝ) * ((51/400 * (64/5) + 571/100) * 42^3 + (2841/250 * (64/5) + 7112/25) * 42^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 42 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 52 + ((2681/1000) * 52^2 + (1327/250) * 52 + (3019/20)) + 52/8 + 3863/20000 + 403/800 * 52 * 52 + 1556789/2000000 * 52) := monoP_B v 52 Y 52 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (64/5) + 571/100) * 42^3 + (2841/250 * (64/5) + 7112/25) * 42^2 + (1262/125 * (64/5)^2 + 5233/20 * (64/5) + 4913/2) * 42 + (10096/125 * (64/5)^2 + 43829/25 * (64/5) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (64/5) Y 42 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 42 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 52 + ((2681/1000) * 52^2 + (1327/250) * 52 + (3019/20)) + 52/8 + 3863/20000 + 403/800 * 52 * 52 + 1556789/2000000 * 52) * 52^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_0_0 (v Y : ℝ) (hv1 : (109/100) ≤ v) (hv2 : v ≤ (6/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (6/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((26264869/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL0 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (6/5) + ((10713/100000) * (6/5)^3 + (2071/2000) * (6/5)^2 + (1327/250) * (6/5) + (3019/20)) + (6/5)/8 + 3863/20000 + 403/800 * (6/5) * (6/5) + 1556789/2000000 * (6/5)) * (6/5)^3 ≤ ((26264869/20000000):ℝ) * ((51/400 * (109/100) + 571/100) * (109/100)^3 + (2841/250 * (109/100) + 7112/25) * (109/100)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (109/100) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (6/5) + ((10713/100000) * (6/5)^3 + (2071/2000) * (6/5)^2 + (1327/250) * (6/5) + (3019/20)) + (6/5)/8 + 3863/20000 + 403/800 * (6/5) * (6/5) + 1556789/2000000 * (6/5)) := monoP_C v (6/5) Y (6/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (109/100)^3 + (2841/250 * (109/100) + 7112/25) * (109/100)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (109/100) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (109/100) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (109/100) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (6/5) + ((10713/100000) * (6/5)^3 + (2071/2000) * (6/5)^2 + (1327/250) * (6/5) + (3019/20)) + (6/5)/8 + 3863/20000 + 403/800 * (6/5) * (6/5) + 1556789/2000000 * (6/5)) * (6/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_1_0 (v Y : ℝ) (hv1 : (6/5) ≤ v) (hv2 : v ≤ (27/20))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (27/20)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((3374647/2500000):ℝ) ≤ Real.exp (v/4) := le_trans expL1 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (27/20) + ((10713/100000) * (27/20)^3 + (2071/2000) * (27/20)^2 + (1327/250) * (27/20) + (3019/20)) + (27/20)/8 + 3863/20000 + 403/800 * (27/20) * (27/20) + 1556789/2000000 * (27/20)) * (27/20)^3 ≤ ((3374647/2500000):ℝ) * ((51/400 * (109/100) + 571/100) * (6/5)^3 + (2841/250 * (109/100) + 7112/25) * (6/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (6/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (27/20) + ((10713/100000) * (27/20)^3 + (2071/2000) * (27/20)^2 + (1327/250) * (27/20) + (3019/20)) + (27/20)/8 + 3863/20000 + 403/800 * (27/20) * (27/20) + 1556789/2000000 * (27/20)) := monoP_C v (27/20) Y (27/20) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (6/5)^3 + (2841/250 * (109/100) + 7112/25) * (6/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (6/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (6/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (6/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (27/20) + ((10713/100000) * (27/20)^3 + (2071/2000) * (27/20)^2 + (1327/250) * (27/20) + (3019/20)) + (27/20)/8 + 3863/20000 + 403/800 * (27/20) * (27/20) + 1556789/2000000 * (27/20)) * (27/20)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_2_0 (v Y : ℝ) (hv1 : (27/20) ≤ v) (hv2 : v ≤ (3/2))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (3/2)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((3503599/2500000):ℝ) ≤ Real.exp (v/4) := le_trans expL2 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (3/2) + ((10713/100000) * (3/2)^3 + (2071/2000) * (3/2)^2 + (1327/250) * (3/2) + (3019/20)) + (3/2)/8 + 3863/20000 + 403/800 * (3/2) * (3/2) + 1556789/2000000 * (3/2)) * (3/2)^3 ≤ ((3503599/2500000):ℝ) * ((51/400 * (109/100) + 571/100) * (27/20)^3 + (2841/250 * (109/100) + 7112/25) * (27/20)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/20) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (3/2) + ((10713/100000) * (3/2)^3 + (2071/2000) * (3/2)^2 + (1327/250) * (3/2) + (3019/20)) + (3/2)/8 + 3863/20000 + 403/800 * (3/2) * (3/2) + 1556789/2000000 * (3/2)) := monoP_C v (3/2) Y (3/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (27/20)^3 + (2841/250 * (109/100) + 7112/25) * (27/20)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/20) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (27/20) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (27/20) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (3/2) + ((10713/100000) * (3/2)^3 + (2071/2000) * (3/2)^2 + (1327/250) * (3/2) + (3019/20)) + (3/2)/8 + 3863/20000 + 403/800 * (3/2) * (3/2) + 1556789/2000000 * (3/2)) * (3/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_3_0 (v Y : ℝ) (hv1 : (3/2) ≤ v) (hv2 : v ≤ (17/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (17/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((145499141/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL3 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (17/10) + ((10713/100000) * (17/10)^3 + (2071/2000) * (17/10)^2 + (1327/250) * (17/10) + (3019/20)) + (17/10)/8 + 3863/20000 + 403/800 * (17/10) * (17/10) + 1556789/2000000 * (17/10)) * (17/10)^3 ≤ ((145499141/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (3/2)^3 + (2841/250 * (109/100) + 7112/25) * (3/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (3/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (17/10) + ((10713/100000) * (17/10)^3 + (2071/2000) * (17/10)^2 + (1327/250) * (17/10) + (3019/20)) + (17/10)/8 + 3863/20000 + 403/800 * (17/10) * (17/10) + 1556789/2000000 * (17/10)) := monoP_C v (17/10) Y (17/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (3/2)^3 + (2841/250 * (109/100) + 7112/25) * (3/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (3/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (3/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (3/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (17/10) + ((10713/100000) * (17/10)^3 + (2071/2000) * (17/10)^2 + (1327/250) * (17/10) + (3019/20)) + (17/10)/8 + 3863/20000 + 403/800 * (17/10) * (17/10) + 1556789/2000000 * (17/10)) * (17/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_4_0 (v Y : ℝ) (hv1 : (17/10) ≤ v) (hv2 : v ≤ (19/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (19/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((152959041/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL4 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (19/10) + ((10713/100000) * (19/10)^3 + (2071/2000) * (19/10)^2 + (1327/250) * (19/10) + (3019/20)) + (19/10)/8 + 3863/20000 + 403/800 * (19/10) * (19/10) + 1556789/2000000 * (19/10)) * (19/10)^3 ≤ ((152959041/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (17/10)^3 + (2841/250 * (109/100) + 7112/25) * (17/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (19/10) + ((10713/100000) * (19/10)^3 + (2071/2000) * (19/10)^2 + (1327/250) * (19/10) + (3019/20)) + (19/10)/8 + 3863/20000 + 403/800 * (19/10) * (19/10) + 1556789/2000000 * (19/10)) := monoP_C v (19/10) Y (19/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (17/10)^3 + (2841/250 * (109/100) + 7112/25) * (17/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (17/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (19/10) + ((10713/100000) * (19/10)^3 + (2071/2000) * (19/10)^2 + (1327/250) * (19/10) + (3019/20)) + (19/10)/8 + 3863/20000 + 403/800 * (19/10) * (19/10) + 1556789/2000000 * (19/10)) * (19/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_5_0 (v Y : ℝ) (hv1 : (19/10) ≤ v) (hv2 : v ≤ (21/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (21/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((160801419/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL5 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (21/10) + ((10713/100000) * (21/10)^3 + (2071/2000) * (21/10)^2 + (1327/250) * (21/10) + (3019/20)) + (21/10)/8 + 3863/20000 + 403/800 * (21/10) * (21/10) + 1556789/2000000 * (21/10)) * (21/10)^3 ≤ ((160801419/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (19/10)^3 + (2841/250 * (109/100) + 7112/25) * (19/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (21/10) + ((10713/100000) * (21/10)^3 + (2071/2000) * (21/10)^2 + (1327/250) * (21/10) + (3019/20)) + (21/10)/8 + 3863/20000 + 403/800 * (21/10) * (21/10) + 1556789/2000000 * (21/10)) := monoP_C v (21/10) Y (21/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (19/10)^3 + (2841/250 * (109/100) + 7112/25) * (19/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (19/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (21/10) + ((10713/100000) * (21/10)^3 + (2071/2000) * (21/10)^2 + (1327/250) * (21/10) + (3019/20)) + (21/10)/8 + 3863/20000 + 403/800 * (21/10) * (21/10) + 1556789/2000000 * (21/10)) * (21/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_6_0 (v Y : ℝ) (hv1 : (21/10) ≤ v) (hv2 : v ≤ (12/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (12/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((42261471/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL6 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (12/5) + ((10713/100000) * (12/5)^3 + (2071/2000) * (12/5)^2 + (1327/250) * (12/5) + (3019/20)) + (12/5)/8 + 3863/20000 + 403/800 * (12/5) * (12/5) + 1556789/2000000 * (12/5)) * (12/5)^3 ≤ ((42261471/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (21/10)^3 + (2841/250 * (109/100) + 7112/25) * (21/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (21/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (12/5) + ((10713/100000) * (12/5)^3 + (2071/2000) * (12/5)^2 + (1327/250) * (12/5) + (3019/20)) + (12/5)/8 + 3863/20000 + 403/800 * (12/5) * (12/5) + 1556789/2000000 * (12/5)) := monoP_C v (12/5) Y (12/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (21/10)^3 + (2841/250 * (109/100) + 7112/25) * (21/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (21/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (21/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (21/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (12/5) + ((10713/100000) * (12/5)^3 + (2071/2000) * (12/5)^2 + (1327/250) * (12/5) + (3019/20)) + (12/5)/8 + 3863/20000 + 403/800 * (12/5) * (12/5) + 1556789/2000000 * (12/5)) * (12/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_7_0 (v Y : ℝ) (hv1 : (12/5) ≤ v) (hv2 : v ≤ (27/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (27/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((4555297/2500000):ℝ) ≤ Real.exp (v/4) := le_trans expL7 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (27/10) + ((10713/100000) * (27/10)^3 + (2071/2000) * (27/10)^2 + (1327/250) * (27/10) + (3019/20)) + (27/10)/8 + 3863/20000 + 403/800 * (27/10) * (27/10) + 1556789/2000000 * (27/10)) * (27/10)^3 ≤ ((4555297/2500000):ℝ) * ((51/400 * (109/100) + 571/100) * (12/5)^3 + (2841/250 * (109/100) + 7112/25) * (12/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (12/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (27/10) + ((10713/100000) * (27/10)^3 + (2071/2000) * (27/10)^2 + (1327/250) * (27/10) + (3019/20)) + (27/10)/8 + 3863/20000 + 403/800 * (27/10) * (27/10) + 1556789/2000000 * (27/10)) := monoP_C v (27/10) Y (27/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (12/5)^3 + (2841/250 * (109/100) + 7112/25) * (12/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (12/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (12/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (12/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (27/10) + ((10713/100000) * (27/10)^3 + (2071/2000) * (27/10)^2 + (1327/250) * (27/10) + (3019/20)) + (27/10)/8 + 3863/20000 + 403/800 * (27/10) * (27/10) + 1556789/2000000 * (27/10)) * (27/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_8_0 (v Y : ℝ) (hv1 : (27/10) ≤ v) (hv2 : v ≤ 3)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 3) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((196403297/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL8 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 3 + ((10713/100000) * 3^3 + (2071/2000) * 3^2 + (1327/250) * 3 + (3019/20)) + 3/8 + 3863/20000 + 403/800 * 3 * 3 + 1556789/2000000 * 3) * 3^3 ≤ ((196403297/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (27/10)^3 + (2841/250 * (109/100) + 7112/25) * (27/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 3 + ((10713/100000) * 3^3 + (2071/2000) * 3^2 + (1327/250) * 3 + (3019/20)) + 3/8 + 3863/20000 + 403/800 * 3 * 3 + 1556789/2000000 * 3) := monoP_C v 3 Y 3 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (27/10)^3 + (2841/250 * (109/100) + 7112/25) * (27/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (27/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (27/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (27/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 3 + ((10713/100000) * 3^3 + (2071/2000) * 3^2 + (1327/250) * 3 + (3019/20)) + 3/8 + 3863/20000 + 403/800 * 3 * 3 + 1556789/2000000 * 3) * 3^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_9_0 (v Y : ℝ) (hv1 : 3 ≤ v) (hv2 : v ≤ (33/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (33/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((211700001/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL9 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (33/10) + ((10713/100000) * (33/10)^3 + (2071/2000) * (33/10)^2 + (1327/250) * (33/10) + (3019/20)) + (33/10)/8 + 3863/20000 + 403/800 * (33/10) * (33/10) + 1556789/2000000 * (33/10)) * (33/10)^3 ≤ ((211700001/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 3^3 + (2841/250 * (109/100) + 7112/25) * 3^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 3 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (33/10) + ((10713/100000) * (33/10)^3 + (2071/2000) * (33/10)^2 + (1327/250) * (33/10) + (3019/20)) + (33/10)/8 + 3863/20000 + 403/800 * (33/10) * (33/10) + 1556789/2000000 * (33/10)) := monoP_C v (33/10) Y (33/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 3^3 + (2841/250 * (109/100) + 7112/25) * 3^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 3 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 3 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 3 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (33/10) + ((10713/100000) * (33/10)^3 + (2071/2000) * (33/10)^2 + (1327/250) * (33/10) + (3019/20)) + (33/10)/8 + 3863/20000 + 403/800 * (33/10) * (33/10) + 1556789/2000000 * (33/10)) * (33/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_10_0 (v Y : ℝ) (hv1 : (33/10) ≤ v) (hv2 : v ≤ (18/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (18/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((57047019/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL10 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (18/5) + ((10713/100000) * (18/5)^3 + (2071/2000) * (18/5)^2 + (1327/250) * (18/5) + (3019/20)) + (18/5)/8 + 3863/20000 + 403/800 * (18/5) * (18/5) + 1556789/2000000 * (18/5)) * (18/5)^3 ≤ ((57047019/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (33/10)^3 + (2841/250 * (109/100) + 7112/25) * (33/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (33/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (18/5) + ((10713/100000) * (18/5)^3 + (2071/2000) * (18/5)^2 + (1327/250) * (18/5) + (3019/20)) + (18/5)/8 + 3863/20000 + 403/800 * (18/5) * (18/5) + 1556789/2000000 * (18/5)) := monoP_C v (18/5) Y (18/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (33/10)^3 + (2841/250 * (109/100) + 7112/25) * (33/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (33/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (33/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (33/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (18/5) + ((10713/100000) * (18/5)^3 + (2071/2000) * (18/5)^2 + (1327/250) * (18/5) + (3019/20)) + (18/5)/8 + 3863/20000 + 403/800 * (18/5) * (18/5) + 1556789/2000000 * (18/5)) * (18/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_11_0 (v Y : ℝ) (hv1 : (18/5) ≤ v) (hv2 : v ≤ 4)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 4) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((245960311/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL11 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 4 + ((10713/100000) * 4^3 + (2071/2000) * 4^2 + (1327/250) * 4 + (3019/20)) + 4/8 + 3863/20000 + 403/800 * 4 * 4 + 1556789/2000000 * 4) * 4^3 ≤ ((245960311/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (18/5)^3 + (2841/250 * (109/100) + 7112/25) * (18/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (18/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 4 + ((10713/100000) * 4^3 + (2071/2000) * 4^2 + (1327/250) * 4 + (3019/20)) + 4/8 + 3863/20000 + 403/800 * 4 * 4 + 1556789/2000000 * 4) := monoP_C v 4 Y 4 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (18/5)^3 + (2841/250 * (109/100) + 7112/25) * (18/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (18/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (18/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (18/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 4 + ((10713/100000) * 4^3 + (2071/2000) * 4^2 + (1327/250) * 4 + (3019/20)) + 4/8 + 3863/20000 + 403/800 * 4 * 4 + 1556789/2000000 * 4) * 4^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_12_0 (v Y : ℝ) (hv1 : 4 ≤ v) (hv2 : v ≤ (22/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (22/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((135914091/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL12 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (22/5) + ((10713/100000) * (22/5)^3 + (2071/2000) * (22/5)^2 + (1327/250) * (22/5) + (3019/20)) + (22/5)/8 + 3863/20000 + 403/800 * (22/5) * (22/5) + 1556789/2000000 * (22/5)) * (22/5)^3 ≤ ((135914091/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * 4^3 + (2841/250 * (109/100) + 7112/25) * 4^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 4 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (22/5) + ((10713/100000) * (22/5)^3 + (2071/2000) * (22/5)^2 + (1327/250) * (22/5) + (3019/20)) + (22/5)/8 + 3863/20000 + 403/800 * (22/5) * (22/5) + 1556789/2000000 * (22/5)) := monoP_C v (22/5) Y (22/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 4^3 + (2841/250 * (109/100) + 7112/25) * 4^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 4 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 4 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 4 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (22/5) + ((10713/100000) * (22/5)^3 + (2071/2000) * (22/5)^2 + (1327/250) * (22/5) + (3019/20)) + (22/5)/8 + 3863/20000 + 403/800 * (22/5) * (22/5) + 1556789/2000000 * (22/5)) * (22/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_13_0 (v Y : ℝ) (hv1 : (22/5) ≤ v) (hv2 : v ≤ (24/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (24/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((150208301/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL13 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (24/5) + ((10713/100000) * (24/5)^3 + (2071/2000) * (24/5)^2 + (1327/250) * (24/5) + (3019/20)) + (24/5)/8 + 3863/20000 + 403/800 * (24/5) * (24/5) + 1556789/2000000 * (24/5)) * (24/5)^3 ≤ ((150208301/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (22/5)^3 + (2841/250 * (109/100) + 7112/25) * (22/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (22/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (24/5) + ((10713/100000) * (24/5)^3 + (2071/2000) * (24/5)^2 + (1327/250) * (24/5) + (3019/20)) + (24/5)/8 + 3863/20000 + 403/800 * (24/5) * (24/5) + 1556789/2000000 * (24/5)) := monoP_C v (24/5) Y (24/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (22/5)^3 + (2841/250 * (109/100) + 7112/25) * (22/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (22/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (22/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (22/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (24/5) + ((10713/100000) * (24/5)^3 + (2071/2000) * (24/5)^2 + (1327/250) * (24/5) + (3019/20)) + (24/5)/8 + 3863/20000 + 403/800 * (24/5) * (24/5) + 1556789/2000000 * (24/5)) * (24/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_14_0 (v Y : ℝ) (hv1 : (24/5) ≤ v) (hv2 : v ≤ (26/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (26/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((83002923/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL14 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (26/5) + ((10713/100000) * (26/5)^3 + (2071/2000) * (26/5)^2 + (1327/250) * (26/5) + (3019/20)) + (26/5)/8 + 3863/20000 + 403/800 * (26/5) * (26/5) + 1556789/2000000 * (26/5)) * (26/5)^3 ≤ ((83002923/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (24/5)^3 + (2841/250 * (109/100) + 7112/25) * (24/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (24/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (26/5) + ((10713/100000) * (26/5)^3 + (2071/2000) * (26/5)^2 + (1327/250) * (26/5) + (3019/20)) + (26/5)/8 + 3863/20000 + 403/800 * (26/5) * (26/5) + 1556789/2000000 * (26/5)) := monoP_C v (26/5) Y (26/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (24/5)^3 + (2841/250 * (109/100) + 7112/25) * (24/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (24/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (24/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (24/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (26/5) + ((10713/100000) * (26/5)^3 + (2071/2000) * (26/5)^2 + (1327/250) * (26/5) + (3019/20)) + (26/5)/8 + 3863/20000 + 403/800 * (26/5) * (26/5) + 1556789/2000000 * (26/5)) * (26/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_15_0 (v Y : ℝ) (hv1 : (26/5) ≤ v) (hv2 : v ≤ (28/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (28/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((183464833/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL15 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (28/5) + ((10713/100000) * (28/5)^3 + (2071/2000) * (28/5)^2 + (1327/250) * (28/5) + (3019/20)) + (28/5)/8 + 3863/20000 + 403/800 * (28/5) * (28/5) + 1556789/2000000 * (28/5)) * (28/5)^3 ≤ ((183464833/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (26/5)^3 + (2841/250 * (109/100) + 7112/25) * (26/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (26/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (28/5) + ((10713/100000) * (28/5)^3 + (2071/2000) * (28/5)^2 + (1327/250) * (28/5) + (3019/20)) + (28/5)/8 + 3863/20000 + 403/800 * (28/5) * (28/5) + 1556789/2000000 * (28/5)) := monoP_C v (28/5) Y (28/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (26/5)^3 + (2841/250 * (109/100) + 7112/25) * (26/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (26/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (26/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (26/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (28/5) + ((10713/100000) * (28/5)^3 + (2071/2000) * (28/5)^2 + (1327/250) * (28/5) + (3019/20)) + (28/5)/8 + 3863/20000 + 403/800 * (28/5) * (28/5) + 1556789/2000000 * (28/5)) * (28/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_16_0 (v Y : ℝ) (hv1 : (28/5) ≤ v) (hv2 : v ≤ 6)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 6) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((101379999/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL16 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 6 + ((10713/100000) * 6^3 + (2071/2000) * 6^2 + (1327/250) * 6 + (3019/20)) + 6/8 + 3863/20000 + 403/800 * 6 * 6 + 1556789/2000000 * 6) * 6^3 ≤ ((101379999/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (28/5)^3 + (2841/250 * (109/100) + 7112/25) * (28/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (28/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 6 + ((10713/100000) * 6^3 + (2071/2000) * 6^2 + (1327/250) * 6 + (3019/20)) + 6/8 + 3863/20000 + 403/800 * 6 * 6 + 1556789/2000000 * 6) := monoP_C v 6 Y 6 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (28/5)^3 + (2841/250 * (109/100) + 7112/25) * (28/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (28/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (28/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (28/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 6 + ((10713/100000) * 6^3 + (2071/2000) * 6^2 + (1327/250) * 6 + (3019/20)) + 6/8 + 3863/20000 + 403/800 * 6 * 6 + 1556789/2000000 * 6) * 6^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_17_0 (v Y : ℝ) (hv1 : 6 ≤ v) (hv2 : v ≤ (32/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (32/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((448168907/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL17 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (32/5) + ((10713/100000) * (32/5)^3 + (2071/2000) * (32/5)^2 + (1327/250) * (32/5) + (3019/20)) + (32/5)/8 + 3863/20000 + 403/800 * (32/5) * (32/5) + 1556789/2000000 * (32/5)) * (32/5)^3 ≤ ((448168907/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 6^3 + (2841/250 * (109/100) + 7112/25) * 6^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 6 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (32/5) + ((10713/100000) * (32/5)^3 + (2071/2000) * (32/5)^2 + (1327/250) * (32/5) + (3019/20)) + (32/5)/8 + 3863/20000 + 403/800 * (32/5) * (32/5) + 1556789/2000000 * (32/5)) := monoP_C v (32/5) Y (32/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 6^3 + (2841/250 * (109/100) + 7112/25) * 6^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 6 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 6 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 6 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (32/5) + ((10713/100000) * (32/5)^3 + (2071/2000) * (32/5)^2 + (1327/250) * (32/5) + (3019/20)) + (32/5)/8 + 3863/20000 + 403/800 * (32/5) * (32/5) + 1556789/2000000 * (32/5)) * (32/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_18_0 (v Y : ℝ) (hv1 : (32/5) ≤ v) (hv2 : v ≤ (34/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (34/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((247651621/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL18 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (34/5) + ((10713/100000) * (34/5)^3 + (2071/2000) * (34/5)^2 + (1327/250) * (34/5) + (3019/20)) + (34/5)/8 + 3863/20000 + 403/800 * (34/5) * (34/5) + 1556789/2000000 * (34/5)) * (34/5)^3 ≤ ((247651621/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (32/5)^3 + (2841/250 * (109/100) + 7112/25) * (32/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (32/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (34/5) + ((10713/100000) * (34/5)^3 + (2071/2000) * (34/5)^2 + (1327/250) * (34/5) + (3019/20)) + (34/5)/8 + 3863/20000 + 403/800 * (34/5) * (34/5) + 1556789/2000000 * (34/5)) := monoP_C v (34/5) Y (34/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (32/5)^3 + (2841/250 * (109/100) + 7112/25) * (32/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (32/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (32/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (32/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (34/5) + ((10713/100000) * (34/5)^3 + (2071/2000) * (34/5)^2 + (1327/250) * (34/5) + (3019/20)) + (34/5)/8 + 3863/20000 + 403/800 * (34/5) * (34/5) + 1556789/2000000 * (34/5)) * (34/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_19_0 (v Y : ℝ) (hv1 : (34/5) ≤ v) (hv2 : v ≤ (36/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (36/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((547394739/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL19 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (36/5) + ((10713/100000) * (36/5)^3 + (2071/2000) * (36/5)^2 + (1327/250) * (36/5) + (3019/20)) + (36/5)/8 + 3863/20000 + 403/800 * (36/5) * (36/5) + 1556789/2000000 * (36/5)) * (36/5)^3 ≤ ((547394739/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (34/5)^3 + (2841/250 * (109/100) + 7112/25) * (34/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (34/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (36/5) + ((10713/100000) * (36/5)^3 + (2071/2000) * (36/5)^2 + (1327/250) * (36/5) + (3019/20)) + (36/5)/8 + 3863/20000 + 403/800 * (36/5) * (36/5) + 1556789/2000000 * (36/5)) := monoP_C v (36/5) Y (36/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (34/5)^3 + (2841/250 * (109/100) + 7112/25) * (34/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (34/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (34/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (34/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (36/5) + ((10713/100000) * (36/5)^3 + (2071/2000) * (36/5)^2 + (1327/250) * (36/5) + (3019/20)) + (36/5)/8 + 3863/20000 + 403/800 * (36/5) * (36/5) + 1556789/2000000 * (36/5)) * (36/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_20_0 (v Y : ℝ) (hv1 : (36/5) ≤ v) (hv2 : v ≤ (38/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (38/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((302482373/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL20 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (38/5) + ((10713/100000) * (38/5)^3 + (2071/2000) * (38/5)^2 + (1327/250) * (38/5) + (3019/20)) + (38/5)/8 + 3863/20000 + 403/800 * (38/5) * (38/5) + 1556789/2000000 * (38/5)) * (38/5)^3 ≤ ((302482373/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (36/5)^3 + (2841/250 * (109/100) + 7112/25) * (36/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (36/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (38/5) + ((10713/100000) * (38/5)^3 + (2071/2000) * (38/5)^2 + (1327/250) * (38/5) + (3019/20)) + (38/5)/8 + 3863/20000 + 403/800 * (38/5) * (38/5) + 1556789/2000000 * (38/5)) := monoP_C v (38/5) Y (38/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (36/5)^3 + (2841/250 * (109/100) + 7112/25) * (36/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (36/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (36/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (36/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (38/5) + ((10713/100000) * (38/5)^3 + (2071/2000) * (38/5)^2 + (1327/250) * (38/5) + (3019/20)) + (38/5)/8 + 3863/20000 + 403/800 * (38/5) * (38/5) + 1556789/2000000 * (38/5)) * (38/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_21_0 (v Y : ℝ) (hv1 : (38/5) ≤ v) (hv2 : v ≤ 8)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 8) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((167147361/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL21 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 8 + ((10713/100000) * 8^3 + (2071/2000) * 8^2 + (1327/250) * 8 + (3019/20)) + 8/8 + 3863/20000 + 403/800 * 8 * 8 + 1556789/2000000 * 8) * 8^3 ≤ ((167147361/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (38/5)^3 + (2841/250 * (109/100) + 7112/25) * (38/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (38/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 8 + ((10713/100000) * 8^3 + (2071/2000) * 8^2 + (1327/250) * 8 + (3019/20)) + 8/8 + 3863/20000 + 403/800 * 8 * 8 + 1556789/2000000 * 8) := monoP_C v 8 Y 8 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (38/5)^3 + (2841/250 * (109/100) + 7112/25) * (38/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (38/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (38/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (38/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 8 + ((10713/100000) * 8^3 + (2071/2000) * 8^2 + (1327/250) * 8 + (3019/20)) + 8/8 + 3863/20000 + 403/800 * 8 * 8 + 1556789/2000000 * 8) * 8^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_22_0 (v Y : ℝ) (hv1 : 8 ≤ v) (hv2 : v ≤ (17/2))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (17/2)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((738905609/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL22 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (17/2) + ((10713/100000) * (17/2)^3 + (2071/2000) * (17/2)^2 + (1327/250) * (17/2) + (3019/20)) + (17/2)/8 + 3863/20000 + 403/800 * (17/2) * (17/2) + 1556789/2000000 * (17/2)) * (17/2)^3 ≤ ((738905609/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 8^3 + (2841/250 * (109/100) + 7112/25) * 8^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 8 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (17/2) + ((10713/100000) * (17/2)^3 + (2071/2000) * (17/2)^2 + (1327/250) * (17/2) + (3019/20)) + (17/2)/8 + 3863/20000 + 403/800 * (17/2) * (17/2) + 1556789/2000000 * (17/2)) := monoP_C v (17/2) Y (17/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 8^3 + (2841/250 * (109/100) + 7112/25) * 8^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 8 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 8 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 8 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (17/2) + ((10713/100000) * (17/2)^3 + (2071/2000) * (17/2)^2 + (1327/250) * (17/2) + (3019/20)) + (17/2)/8 + 3863/20000 + 403/800 * (17/2) * (17/2) + 1556789/2000000 * (17/2)) * (17/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_23_0 (v Y : ℝ) (hv1 : (17/2) ≤ v) (hv2 : v ≤ 9)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 9) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((209322437/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL23 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 9 + ((10713/100000) * 9^3 + (2071/2000) * 9^2 + (1327/250) * 9 + (3019/20)) + 9/8 + 3863/20000 + 403/800 * 9 * 9 + 1556789/2000000 * 9) * 9^3 ≤ ((209322437/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * (17/2)^3 + (2841/250 * (109/100) + 7112/25) * (17/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 9 + ((10713/100000) * 9^3 + (2071/2000) * 9^2 + (1327/250) * 9 + (3019/20)) + 9/8 + 3863/20000 + 403/800 * 9 * 9 + 1556789/2000000 * 9) := monoP_C v 9 Y 9 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (17/2)^3 + (2841/250 * (109/100) + 7112/25) * (17/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (17/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (17/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (17/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 9 + ((10713/100000) * 9^3 + (2071/2000) * 9^2 + (1327/250) * 9 + (3019/20)) + 9/8 + 3863/20000 + 403/800 * 9 * 9 + 1556789/2000000 * 9) * 9^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_24_0 (v Y : ℝ) (hv1 : 9 ≤ v) (hv2 : v ≤ (19/2))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (19/2)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((948773583/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL24 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (19/2) + ((10713/100000) * (19/2)^3 + (2071/2000) * (19/2)^2 + (1327/250) * (19/2) + (3019/20)) + (19/2)/8 + 3863/20000 + 403/800 * (19/2) * (19/2) + 1556789/2000000 * (19/2)) * (19/2)^3 ≤ ((948773583/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 9^3 + (2841/250 * (109/100) + 7112/25) * 9^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 9 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (19/2) + ((10713/100000) * (19/2)^3 + (2071/2000) * (19/2)^2 + (1327/250) * (19/2) + (3019/20)) + (19/2)/8 + 3863/20000 + 403/800 * (19/2) * (19/2) + 1556789/2000000 * (19/2)) := monoP_C v (19/2) Y (19/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 9^3 + (2841/250 * (109/100) + 7112/25) * 9^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 9 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 9 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 9 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (19/2) + ((10713/100000) * (19/2)^3 + (2071/2000) * (19/2)^2 + (1327/250) * (19/2) + (3019/20)) + (19/2)/8 + 3863/20000 + 403/800 * (19/2) * (19/2) + 1556789/2000000 * (19/2)) * (19/2)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_25_0 (v Y : ℝ) (hv1 : (19/2) ≤ v) (hv2 : v ≤ (101/10))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1119/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((537550659/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL25 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1119/200) + ((10713/100000) * (1119/200)^3 + (2071/2000) * (1119/200)^2 + (1327/250) * (1119/200) + (3019/20)) + (101/10)/8 + 3863/20000 + 403/800 * (1119/200) * (101/10) + 1556789/2000000 * (1119/200)) * (101/10)^3 ≤ ((537550659/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (19/2)^3 + (2841/250 * (109/100) + 7112/25) * (19/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1119/200) + ((10713/100000) * (1119/200)^3 + (2071/2000) * (1119/200)^2 + (1327/250) * (1119/200) + (3019/20)) + (101/10)/8 + 3863/20000 + 403/800 * (1119/200) * (101/10) + 1556789/2000000 * (1119/200)) := monoP_C v (101/10) Y (1119/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (19/2)^3 + (2841/250 * (109/100) + 7112/25) * (19/2)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (19/2) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (19/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1119/200) + ((10713/100000) * (1119/200)^3 + (2071/2000) * (1119/200)^2 + (1327/250) * (1119/200) + (3019/20)) + (101/10)/8 + 3863/20000 + 403/800 * (1119/200) * (101/10) + 1556789/2000000 * (1119/200)) * (101/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_25_1 (v Y : ℝ) (hv1 : (19/2) ≤ v) (hv2 : v ≤ (101/10))
    (hY1 : (1119/200) ≤ Y) (hY2 : Y ≤ (101/10)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((537550659/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL25 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (101/10) + ((10713/100000) * (101/10)^3 + (2071/2000) * (101/10)^2 + (1327/250) * (101/10) + (3019/20)) + (101/10)/8 + 3863/20000 + 403/800 * (101/10) * (101/10) + 1556789/2000000 * (101/10)) * (101/10)^3 ≤ ((537550659/50000000):ℝ) * ((51/400 * (1119/200) + 571/100) * (19/2)^3 + (2841/250 * (1119/200) + 7112/25) * (19/2)^2 + (1262/125 * (1119/200)^2 + 5233/20 * (1119/200) + 4913/2) * (19/2) + (10096/125 * (1119/200)^2 + 43829/25 * (1119/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (101/10) + ((10713/100000) * (101/10)^3 + (2071/2000) * (101/10)^2 + (1327/250) * (101/10) + (3019/20)) + (101/10)/8 + 3863/20000 + 403/800 * (101/10) * (101/10) + 1556789/2000000 * (101/10)) := monoP_C v (101/10) Y (101/10) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1119/200) + 571/100) * (19/2)^3 + (2841/250 * (1119/200) + 7112/25) * (19/2)^2 + (1262/125 * (1119/200)^2 + 5233/20 * (1119/200) + 4913/2) * (19/2) + (10096/125 * (1119/200)^2 + 43829/25 * (1119/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1119/200) Y (19/2) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (19/2) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (101/10) + ((10713/100000) * (101/10)^3 + (2071/2000) * (101/10)^2 + (1327/250) * (101/10) + (3019/20)) + (101/10)/8 + 3863/20000 + 403/800 * (101/10) * (101/10) + 1556789/2000000 * (101/10)) * (101/10)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_26_0 (v Y : ℝ) (hv1 : (101/10) ≤ v) (hv2 : v ≤ (53/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (53/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((624544763/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL26 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (53/5) + ((10713/100000) * (53/5)^3 + (2071/2000) * (53/5)^2 + (1327/250) * (53/5) + (3019/20)) + (53/5)/8 + 3863/20000 + 403/800 * (53/5) * (53/5) + 1556789/2000000 * (53/5)) * (53/5)^3 ≤ ((624544763/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * (101/10)^3 + (2841/250 * (109/100) + 7112/25) * (101/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (101/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (53/5) + ((10713/100000) * (53/5)^3 + (2071/2000) * (53/5)^2 + (1327/250) * (53/5) + (3019/20)) + (53/5)/8 + 3863/20000 + 403/800 * (53/5) * (53/5) + 1556789/2000000 * (53/5)) := monoP_C v (53/5) Y (53/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (101/10)^3 + (2841/250 * (109/100) + 7112/25) * (101/10)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (101/10) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (101/10) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (101/10) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (53/5) + ((10713/100000) * (53/5)^3 + (2071/2000) * (53/5)^2 + (1327/250) * (53/5) + (3019/20)) + (53/5)/8 + 3863/20000 + 403/800 * (53/5) * (53/5) + 1556789/2000000 * (53/5)) * (53/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_27_0 (v Y : ℝ) (hv1 : (53/5) ≤ v) (hv2 : v ≤ (56/5))
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1229/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((176925483/12500000):ℝ) ≤ Real.exp (v/4) := le_trans expL27 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1229/200) + ((10713/100000) * (1229/200)^3 + (2071/2000) * (1229/200)^2 + (1327/250) * (1229/200) + (3019/20)) + (56/5)/8 + 3863/20000 + 403/800 * (1229/200) * (56/5) + 1556789/2000000 * (1229/200)) * (56/5)^3 ≤ ((176925483/12500000):ℝ) * ((51/400 * (109/100) + 571/100) * (53/5)^3 + (2841/250 * (109/100) + 7112/25) * (53/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (53/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1229/200) + ((10713/100000) * (1229/200)^3 + (2071/2000) * (1229/200)^2 + (1327/250) * (1229/200) + (3019/20)) + (56/5)/8 + 3863/20000 + 403/800 * (1229/200) * (56/5) + 1556789/2000000 * (1229/200)) := monoP_C v (56/5) Y (1229/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (53/5)^3 + (2841/250 * (109/100) + 7112/25) * (53/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (53/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (53/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (53/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1229/200) + ((10713/100000) * (1229/200)^3 + (2071/2000) * (1229/200)^2 + (1327/250) * (1229/200) + (3019/20)) + (56/5)/8 + 3863/20000 + 403/800 * (1229/200) * (56/5) + 1556789/2000000 * (1229/200)) * (56/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_27_1 (v Y : ℝ) (hv1 : (53/5) ≤ v) (hv2 : v ≤ (56/5))
    (hY1 : (1229/200) ≤ Y) (hY2 : Y ≤ (56/5)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((176925483/12500000):ℝ) ≤ Real.exp (v/4) := le_trans expL27 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (56/5) + ((10713/100000) * (56/5)^3 + (2071/2000) * (56/5)^2 + (1327/250) * (56/5) + (3019/20)) + (56/5)/8 + 3863/20000 + 403/800 * (56/5) * (56/5) + 1556789/2000000 * (56/5)) * (56/5)^3 ≤ ((176925483/12500000):ℝ) * ((51/400 * (1229/200) + 571/100) * (53/5)^3 + (2841/250 * (1229/200) + 7112/25) * (53/5)^2 + (1262/125 * (1229/200)^2 + 5233/20 * (1229/200) + 4913/2) * (53/5) + (10096/125 * (1229/200)^2 + 43829/25 * (1229/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (56/5) + ((10713/100000) * (56/5)^3 + (2071/2000) * (56/5)^2 + (1327/250) * (56/5) + (3019/20)) + (56/5)/8 + 3863/20000 + 403/800 * (56/5) * (56/5) + 1556789/2000000 * (56/5)) := monoP_C v (56/5) Y (56/5) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1229/200) + 571/100) * (53/5)^3 + (2841/250 * (1229/200) + 7112/25) * (53/5)^2 + (1262/125 * (1229/200)^2 + 5233/20 * (1229/200) + 4913/2) * (53/5) + (10096/125 * (1229/200)^2 + 43829/25 * (1229/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1229/200) Y (53/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (53/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (56/5) + ((10713/100000) * (56/5)^3 + (2071/2000) * (56/5)^2 + (1327/250) * (56/5) + (3019/20)) + (56/5)/8 + 3863/20000 + 403/800 * (56/5) * (56/5) + 1556789/2000000 * (56/5)) * (56/5)^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_28_0 (v Y : ℝ) (hv1 : (56/5) ≤ v) (hv2 : v ≤ 12)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1309/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1644464677/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL28 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1309/200) + ((10713/100000) * (1309/200)^3 + (2071/2000) * (1309/200)^2 + (1327/250) * (1309/200) + (3019/20)) + 12/8 + 3863/20000 + 403/800 * (1309/200) * 12 + 1556789/2000000 * (1309/200)) * 12^3 ≤ ((1644464677/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * (56/5)^3 + (2841/250 * (109/100) + 7112/25) * (56/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (56/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1309/200) + ((10713/100000) * (1309/200)^3 + (2071/2000) * (1309/200)^2 + (1327/250) * (1309/200) + (3019/20)) + 12/8 + 3863/20000 + 403/800 * (1309/200) * 12 + 1556789/2000000 * (1309/200)) := monoP_C v 12 Y (1309/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * (56/5)^3 + (2841/250 * (109/100) + 7112/25) * (56/5)^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * (56/5) + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y (56/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (56/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1309/200) + ((10713/100000) * (1309/200)^3 + (2071/2000) * (1309/200)^2 + (1327/250) * (1309/200) + (3019/20)) + 12/8 + 3863/20000 + 403/800 * (1309/200) * 12 + 1556789/2000000 * (1309/200)) * 12^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_28_1 (v Y : ℝ) (hv1 : (56/5) ≤ v) (hv2 : v ≤ 12)
    (hY1 : (1309/200) ≤ Y) (hY2 : Y ≤ 12) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1644464677/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL28 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 12 + ((10713/100000) * 12^3 + (2071/2000) * 12^2 + (1327/250) * 12 + (3019/20)) + 12/8 + 3863/20000 + 403/800 * 12 * 12 + 1556789/2000000 * 12) * 12^3 ≤ ((1644464677/100000000):ℝ) * ((51/400 * (1309/200) + 571/100) * (56/5)^3 + (2841/250 * (1309/200) + 7112/25) * (56/5)^2 + (1262/125 * (1309/200)^2 + 5233/20 * (1309/200) + 4913/2) * (56/5) + (10096/125 * (1309/200)^2 + 43829/25 * (1309/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 12 + ((10713/100000) * 12^3 + (2071/2000) * 12^2 + (1327/250) * 12 + (3019/20)) + 12/8 + 3863/20000 + 403/800 * 12 * 12 + 1556789/2000000 * 12) := monoP_C v 12 Y 12 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1309/200) + 571/100) * (56/5)^3 + (2841/250 * (1309/200) + 7112/25) * (56/5)^2 + (1262/125 * (1309/200)^2 + 5233/20 * (1309/200) + 4913/2) * (56/5) + (10096/125 * (1309/200)^2 + 43829/25 * (1309/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1309/200) Y (56/5) (by linarith) (by linarith) (by linarith))
      (monoB_v Y (56/5) v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 12 + ((10713/100000) * 12^3 + (2071/2000) * 12^2 + (1327/250) * 12 + (3019/20)) + 12/8 + 3863/20000 + 403/800 * 12 * 12 + 1556789/2000000 * 12) * 12^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_29_0 (v Y : ℝ) (hv1 : 12 ≤ v) (hv2 : v ≤ 13)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1409/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((502138423/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL29 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1409/200) + ((10713/100000) * (1409/200)^3 + (2071/2000) * (1409/200)^2 + (1327/250) * (1409/200) + (3019/20)) + 13/8 + 3863/20000 + 403/800 * (1409/200) * 13 + 1556789/2000000 * (1409/200)) * 13^3 ≤ ((502138423/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * 12^3 + (2841/250 * (109/100) + 7112/25) * 12^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 12 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1409/200) + ((10713/100000) * (1409/200)^3 + (2071/2000) * (1409/200)^2 + (1327/250) * (1409/200) + (3019/20)) + 13/8 + 3863/20000 + 403/800 * (1409/200) * 13 + 1556789/2000000 * (1409/200)) := monoP_C v 13 Y (1409/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 12^3 + (2841/250 * (109/100) + 7112/25) * 12^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 12 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 12 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 12 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1409/200) + ((10713/100000) * (1409/200)^3 + (2071/2000) * (1409/200)^2 + (1327/250) * (1409/200) + (3019/20)) + 13/8 + 3863/20000 + 403/800 * (1409/200) * 13 + 1556789/2000000 * (1409/200)) * 13^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_29_1 (v Y : ℝ) (hv1 : 12 ≤ v) (hv2 : v ≤ 13)
    (hY1 : (1409/200) ≤ Y) (hY2 : Y ≤ 13) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((502138423/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL29 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 13 + ((10713/100000) * 13^3 + (2071/2000) * 13^2 + (1327/250) * 13 + (3019/20)) + 13/8 + 3863/20000 + 403/800 * 13 * 13 + 1556789/2000000 * 13) * 13^3 ≤ ((502138423/25000000):ℝ) * ((51/400 * (1409/200) + 571/100) * 12^3 + (2841/250 * (1409/200) + 7112/25) * 12^2 + (1262/125 * (1409/200)^2 + 5233/20 * (1409/200) + 4913/2) * 12 + (10096/125 * (1409/200)^2 + 43829/25 * (1409/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 13 + ((10713/100000) * 13^3 + (2071/2000) * 13^2 + (1327/250) * 13 + (3019/20)) + 13/8 + 3863/20000 + 403/800 * 13 * 13 + 1556789/2000000 * 13) := monoP_C v 13 Y 13 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1409/200) + 571/100) * 12^3 + (2841/250 * (1409/200) + 7112/25) * 12^2 + (1262/125 * (1409/200)^2 + 5233/20 * (1409/200) + 4913/2) * 12 + (10096/125 * (1409/200)^2 + 43829/25 * (1409/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1409/200) Y 12 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 12 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 13 + ((10713/100000) * 13^3 + (2071/2000) * 13^2 + (1327/250) * 13 + (3019/20)) + 13/8 + 3863/20000 + 403/800 * 13 * 13 + 1556789/2000000 * 13) * 13^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_30_0 (v Y : ℝ) (hv1 : 13 ≤ v) (hv2 : v ≤ 14)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1509/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((2579033991/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL31 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1509/200) + ((10713/100000) * (1509/200)^3 + (2071/2000) * (1509/200)^2 + (1327/250) * (1509/200) + (3019/20)) + 14/8 + 3863/20000 + 403/800 * (1509/200) * 14 + 1556789/2000000 * (1509/200)) * 14^3 ≤ ((2579033991/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 13^3 + (2841/250 * (109/100) + 7112/25) * 13^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 13 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1509/200) + ((10713/100000) * (1509/200)^3 + (2071/2000) * (1509/200)^2 + (1327/250) * (1509/200) + (3019/20)) + 14/8 + 3863/20000 + 403/800 * (1509/200) * 14 + 1556789/2000000 * (1509/200)) := monoP_C v 14 Y (1509/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 13^3 + (2841/250 * (109/100) + 7112/25) * 13^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 13 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 13 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 13 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1509/200) + ((10713/100000) * (1509/200)^3 + (2071/2000) * (1509/200)^2 + (1327/250) * (1509/200) + (3019/20)) + 14/8 + 3863/20000 + 403/800 * (1509/200) * 14 + 1556789/2000000 * (1509/200)) * 14^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_30_1 (v Y : ℝ) (hv1 : 13 ≤ v) (hv2 : v ≤ 14)
    (hY1 : (1509/200) ≤ Y) (hY2 : Y ≤ 14) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((2579033991/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL31 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 14 + ((10713/100000) * 14^3 + (2071/2000) * 14^2 + (1327/250) * 14 + (3019/20)) + 14/8 + 3863/20000 + 403/800 * 14 * 14 + 1556789/2000000 * 14) * 14^3 ≤ ((2579033991/100000000):ℝ) * ((51/400 * (1509/200) + 571/100) * 13^3 + (2841/250 * (1509/200) + 7112/25) * 13^2 + (1262/125 * (1509/200)^2 + 5233/20 * (1509/200) + 4913/2) * 13 + (10096/125 * (1509/200)^2 + 43829/25 * (1509/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 14 + ((10713/100000) * 14^3 + (2071/2000) * 14^2 + (1327/250) * 14 + (3019/20)) + 14/8 + 3863/20000 + 403/800 * 14 * 14 + 1556789/2000000 * 14) := monoP_C v 14 Y 14 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1509/200) + 571/100) * 13^3 + (2841/250 * (1509/200) + 7112/25) * 13^2 + (1262/125 * (1509/200)^2 + 5233/20 * (1509/200) + 4913/2) * 13 + (10096/125 * (1509/200)^2 + 43829/25 * (1509/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1509/200) Y 13 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 13 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 14 + ((10713/100000) * 14^3 + (2071/2000) * 14^2 + (1327/250) * 14 + (3019/20)) + 14/8 + 3863/20000 + 403/800 * 14 * 14 + 1556789/2000000 * 14) * 14^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_31_0 (v Y : ℝ) (hv1 : 14 ≤ v) (hv2 : v ≤ 16)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1709/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((662309039/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL32 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1709/200) + ((10713/100000) * (1709/200)^3 + (2071/2000) * (1709/200)^2 + (1327/250) * (1709/200) + (3019/20)) + 16/8 + 3863/20000 + 403/800 * (1709/200) * 16 + 1556789/2000000 * (1709/200)) * 16^3 ≤ ((662309039/20000000):ℝ) * ((51/400 * (109/100) + 571/100) * 14^3 + (2841/250 * (109/100) + 7112/25) * 14^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 14 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1709/200) + ((10713/100000) * (1709/200)^3 + (2071/2000) * (1709/200)^2 + (1327/250) * (1709/200) + (3019/20)) + 16/8 + 3863/20000 + 403/800 * (1709/200) * 16 + 1556789/2000000 * (1709/200)) := monoP_C v 16 Y (1709/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 14^3 + (2841/250 * (109/100) + 7112/25) * 14^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 14 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 14 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 14 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1709/200) + ((10713/100000) * (1709/200)^3 + (2071/2000) * (1709/200)^2 + (1327/250) * (1709/200) + (3019/20)) + 16/8 + 3863/20000 + 403/800 * (1709/200) * 16 + 1556789/2000000 * (1709/200)) * 16^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_31_1 (v Y : ℝ) (hv1 : 14 ≤ v) (hv2 : v ≤ 16)
    (hY1 : (1709/200) ≤ Y) (hY2 : Y ≤ 16) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((662309039/20000000):ℝ) ≤ Real.exp (v/4) := le_trans expL32 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 16 + ((10713/100000) * 16^3 + (2071/2000) * 16^2 + (1327/250) * 16 + (3019/20)) + 16/8 + 3863/20000 + 403/800 * 16 * 16 + 1556789/2000000 * 16) * 16^3 ≤ ((662309039/20000000):ℝ) * ((51/400 * (1709/200) + 571/100) * 14^3 + (2841/250 * (1709/200) + 7112/25) * 14^2 + (1262/125 * (1709/200)^2 + 5233/20 * (1709/200) + 4913/2) * 14 + (10096/125 * (1709/200)^2 + 43829/25 * (1709/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 16 + ((10713/100000) * 16^3 + (2071/2000) * 16^2 + (1327/250) * 16 + (3019/20)) + 16/8 + 3863/20000 + 403/800 * 16 * 16 + 1556789/2000000 * 16) := monoP_C v 16 Y 16 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1709/200) + 571/100) * 14^3 + (2841/250 * (1709/200) + 7112/25) * 14^2 + (1262/125 * (1709/200)^2 + 5233/20 * (1709/200) + 4913/2) * 14 + (10096/125 * (1709/200)^2 + 43829/25 * (1709/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1709/200) Y 14 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 14 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 16 + ((10713/100000) * 16^3 + (2071/2000) * 16^2 + (1327/250) * 16 + (3019/20)) + 16/8 + 3863/20000 + 403/800 * 16 * 16 + 1556789/2000000 * 16) * 16^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_32_0 (v Y : ℝ) (hv1 : 16 ≤ v) (hv2 : v ≤ 18)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (1909/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((5459815003/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL33 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (1909/200) + ((10713/100000) * (1909/200)^3 + (2071/2000) * (1909/200)^2 + (1327/250) * (1909/200) + (3019/20)) + 18/8 + 3863/20000 + 403/800 * (1909/200) * 18 + 1556789/2000000 * (1909/200)) * 18^3 ≤ ((5459815003/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 16^3 + (2841/250 * (109/100) + 7112/25) * 16^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 16 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (1909/200) + ((10713/100000) * (1909/200)^3 + (2071/2000) * (1909/200)^2 + (1327/250) * (1909/200) + (3019/20)) + 18/8 + 3863/20000 + 403/800 * (1909/200) * 18 + 1556789/2000000 * (1909/200)) := monoP_C v 18 Y (1909/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 16^3 + (2841/250 * (109/100) + 7112/25) * 16^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 16 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 16 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 16 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1909/200) + ((10713/100000) * (1909/200)^3 + (2071/2000) * (1909/200)^2 + (1327/250) * (1909/200) + (3019/20)) + 18/8 + 3863/20000 + 403/800 * (1909/200) * 18 + 1556789/2000000 * (1909/200)) * 18^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_32_1 (v Y : ℝ) (hv1 : 16 ≤ v) (hv2 : v ≤ 18)
    (hY1 : (1909/200) ≤ Y) (hY2 : Y ≤ 18) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((5459815003/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL33 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 18 + ((10713/100000) * 18^3 + (2071/2000) * 18^2 + (1327/250) * 18 + (3019/20)) + 18/8 + 3863/20000 + 403/800 * 18 * 18 + 1556789/2000000 * 18) * 18^3 ≤ ((5459815003/100000000):ℝ) * ((51/400 * (1909/200) + 571/100) * 16^3 + (2841/250 * (1909/200) + 7112/25) * 16^2 + (1262/125 * (1909/200)^2 + 5233/20 * (1909/200) + 4913/2) * 16 + (10096/125 * (1909/200)^2 + 43829/25 * (1909/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 18 + ((10713/100000) * 18^3 + (2071/2000) * 18^2 + (1327/250) * 18 + (3019/20)) + 18/8 + 3863/20000 + 403/800 * 18 * 18 + 1556789/2000000 * 18) := monoP_C v 18 Y 18 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (1909/200) + 571/100) * 16^3 + (2841/250 * (1909/200) + 7112/25) * 16^2 + (1262/125 * (1909/200)^2 + 5233/20 * (1909/200) + 4913/2) * 16 + (10096/125 * (1909/200)^2 + 43829/25 * (1909/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (1909/200) Y 16 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 16 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 18 + ((10713/100000) * 18^3 + (2071/2000) * 18^2 + (1327/250) * 18 + (3019/20)) + 18/8 + 3863/20000 + 403/800 * 18 * 18 + 1556789/2000000 * 18) * 18^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_33_0 (v Y : ℝ) (hv1 : 18 ≤ v) (hv2 : v ≤ 21)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ (2209/200)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((9001713129/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL34 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * (2209/200) + ((10713/100000) * (2209/200)^3 + (2071/2000) * (2209/200)^2 + (1327/250) * (2209/200) + (3019/20)) + 21/8 + 3863/20000 + 403/800 * (2209/200) * 21 + 1556789/2000000 * (2209/200)) * 21^3 ≤ ((9001713129/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 18^3 + (2841/250 * (109/100) + 7112/25) * 18^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 18 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * (2209/200) + ((10713/100000) * (2209/200)^3 + (2071/2000) * (2209/200)^2 + (1327/250) * (2209/200) + (3019/20)) + 21/8 + 3863/20000 + 403/800 * (2209/200) * 21 + 1556789/2000000 * (2209/200)) := monoP_C v 21 Y (2209/200) (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 18^3 + (2841/250 * (109/100) + 7112/25) * 18^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 18 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 18 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 18 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (2209/200) + ((10713/100000) * (2209/200)^3 + (2071/2000) * (2209/200)^2 + (1327/250) * (2209/200) + (3019/20)) + 21/8 + 3863/20000 + 403/800 * (2209/200) * 21 + 1556789/2000000 * (2209/200)) * 21^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_33_1 (v Y : ℝ) (hv1 : 18 ≤ v) (hv2 : v ≤ 21)
    (hY1 : (2209/200) ≤ Y) (hY2 : Y ≤ 21) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((9001713129/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL34 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 21 + ((10713/100000) * 21^3 + (2071/2000) * 21^2 + (1327/250) * 21 + (3019/20)) + 21/8 + 3863/20000 + 403/800 * 21 * 21 + 1556789/2000000 * 21) * 21^3 ≤ ((9001713129/100000000):ℝ) * ((51/400 * (2209/200) + 571/100) * 18^3 + (2841/250 * (2209/200) + 7112/25) * 18^2 + (1262/125 * (2209/200)^2 + 5233/20 * (2209/200) + 4913/2) * 18 + (10096/125 * (2209/200)^2 + 43829/25 * (2209/200) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 21 + ((10713/100000) * 21^3 + (2071/2000) * 21^2 + (1327/250) * 21 + (3019/20)) + 21/8 + 3863/20000 + 403/800 * 21 * 21 + 1556789/2000000 * 21) := monoP_C v 21 Y 21 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (2209/200) + 571/100) * 18^3 + (2841/250 * (2209/200) + 7112/25) * 18^2 + (1262/125 * (2209/200)^2 + 5233/20 * (2209/200) + 4913/2) * 18 + (10096/125 * (2209/200)^2 + 43829/25 * (2209/200) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (2209/200) Y 18 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 18 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 21 + ((10713/100000) * 21^3 + (2071/2000) * 21^2 + (1327/250) * 21 + (3019/20)) + 21/8 + 3863/20000 + 403/800 * 21 * 21 + 1556789/2000000 * 21) * 21^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_34_0 (v Y : ℝ) (hv1 : 21 ≤ v) (hv2 : v ≤ 24)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 24) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((19056626837/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL35 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 24 + ((10713/100000) * 24^3 + (2071/2000) * 24^2 + (1327/250) * 24 + (3019/20)) + 24/8 + 3863/20000 + 403/800 * 24 * 24 + 1556789/2000000 * 24) * 24^3 ≤ ((19056626837/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 21^3 + (2841/250 * (109/100) + 7112/25) * 21^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 21 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 24 + ((10713/100000) * 24^3 + (2071/2000) * 24^2 + (1327/250) * 24 + (3019/20)) + 24/8 + 3863/20000 + 403/800 * 24 * 24 + 1556789/2000000 * 24) := monoP_C v 24 Y 24 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 21^3 + (2841/250 * (109/100) + 7112/25) * 21^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 21 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 21 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 21 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 24 + ((10713/100000) * 24^3 + (2071/2000) * 24^2 + (1327/250) * 24 + (3019/20)) + 24/8 + 3863/20000 + 403/800 * 24 * 24 + 1556789/2000000 * 24) * 24^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_35_0 (v Y : ℝ) (hv1 : 24 ≤ v) (hv2 : v ≤ 28)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 28) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((40342879111/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL36 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 28 + ((10713/100000) * 28^3 + (2071/2000) * 28^2 + (1327/250) * 28 + (3019/20)) + 28/8 + 3863/20000 + 403/800 * 28 * 28 + 1556789/2000000 * 28) * 28^3 ≤ ((40342879111/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 24^3 + (2841/250 * (109/100) + 7112/25) * 24^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 24 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 28 + ((10713/100000) * 28^3 + (2071/2000) * 28^2 + (1327/250) * 28 + (3019/20)) + 28/8 + 3863/20000 + 403/800 * 28 * 28 + 1556789/2000000 * 28) := monoP_C v 28 Y 28 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 24^3 + (2841/250 * (109/100) + 7112/25) * 24^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 24 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 24 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 24 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 28 + ((10713/100000) * 28^3 + (2071/2000) * 28^2 + (1327/250) * 28 + (3019/20)) + 28/8 + 3863/20000 + 403/800 * 28 * 28 + 1556789/2000000 * 28) * 28^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_36_0 (v Y : ℝ) (hv1 : 28 ≤ v) (hv2 : v ≤ 34)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 34) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((109663304067/100000000):ℝ) ≤ Real.exp (v/4) := le_trans expL37 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 34 + ((10713/100000) * 34^3 + (2071/2000) * 34^2 + (1327/250) * 34 + (3019/20)) + 34/8 + 3863/20000 + 403/800 * 34 * 34 + 1556789/2000000 * 34) * 34^3 ≤ ((109663304067/100000000):ℝ) * ((51/400 * (109/100) + 571/100) * 28^3 + (2841/250 * (109/100) + 7112/25) * 28^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 28 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 34 + ((10713/100000) * 34^3 + (2071/2000) * 34^2 + (1327/250) * 34 + (3019/20)) + 34/8 + 3863/20000 + 403/800 * 34 * 34 + 1556789/2000000 * 34) := monoP_C v 34 Y 34 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 28^3 + (2841/250 * (109/100) + 7112/25) * 28^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 28 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 28 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 28 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 34 + ((10713/100000) * 34^3 + (2071/2000) * 34^2 + (1327/250) * 34 + (3019/20)) + 34/8 + 3863/20000 + 403/800 * 34 * 34 + 1556789/2000000 * 34) * 34^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_37_0 (v Y : ℝ) (hv1 : 34 ≤ v) (hv2 : v ≤ 42)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 42) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((122868812493/25000000):ℝ) ≤ Real.exp (v/4) := le_trans expL38 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 42 + ((10713/100000) * 42^3 + (2071/2000) * 42^2 + (1327/250) * 42 + (3019/20)) + 42/8 + 3863/20000 + 403/800 * 42 * 42 + 1556789/2000000 * 42) * 42^3 ≤ ((122868812493/25000000):ℝ) * ((51/400 * (109/100) + 571/100) * 34^3 + (2841/250 * (109/100) + 7112/25) * 34^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 34 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 42 + ((10713/100000) * 42^3 + (2071/2000) * 42^2 + (1327/250) * 42 + (3019/20)) + 42/8 + 3863/20000 + 403/800 * 42 * 42 + 1556789/2000000 * 42) := monoP_C v 42 Y 42 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 34^3 + (2841/250 * (109/100) + 7112/25) * 34^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 34 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 34 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 34 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 42 + ((10713/100000) * 42^3 + (2071/2000) * 42^2 + (1327/250) * 42 + (3019/20)) + 42/8 + 3863/20000 + 403/800 * 42 * 42 + 1556789/2000000 * 42) * 42^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

private theorem cellC_38_0 (v Y : ℝ) (hv1 : 42 ≤ v) (hv2 : v ≤ 52)
    (hY1 : (109/100) ≤ Y) (hY2 : Y ≤ 52) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  have hE : ((1815594769699/50000000):ℝ) ≤ Real.exp (v/4) := le_trans expL39 (Real.exp_le_exp.2 (by linarith))
  have c1 : (59617/250 + 1443/1000 + 1377/500 * 52 + ((10713/100000) * 52^3 + (2071/2000) * 52^2 + (1327/250) * 52 + (3019/20)) + 52/8 + 3863/20000 + 403/800 * 52 * 52 + 1556789/2000000 * 52) * 52^3 ≤ ((1815594769699/50000000):ℝ) * ((51/400 * (109/100) + 571/100) * 42^3 + (2841/250 * (109/100) + 7112/25) * 42^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 42 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) := by norm_num
  have c2 : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) ≤ (59617/250 + 1443/1000 + 1377/500 * 52 + ((10713/100000) * 52^3 + (2071/2000) * 52^2 + (1327/250) * 52 + (3019/20)) + 52/8 + 3863/20000 + 403/800 * 52 * 52 + 1556789/2000000 * 52) := monoP_C v 52 Y 52 (by linarith) (by linarith) (by linarith) (by linarith)
  have c3 : ((51/400 * (109/100) + 571/100) * 42^3 + (2841/250 * (109/100) + 7112/25) * 42^2 + (1262/125 * (109/100)^2 + 5233/20 * (109/100) + 4913/2) * 42 + (10096/125 * (109/100)^2 + 43829/25 * (109/100) + 11605)) ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) :=
    le_trans (monoB_Y (109/100) Y 42 (by linarith) (by linarith) (by linarith))
      (monoB_v Y 42 v (by linarith) (by linarith) (by linarith))
  have step : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * 52 + ((10713/100000) * 52^3 + (2071/2000) * 52^2 + (1327/250) * 52 + (3019/20)) + 52/8 + 3863/20000 + 403/800 * 52 * 52 + 1556789/2000000 * 52) * 52^3 := by
    refine mul_le_mul c2 (by nlinarith) (by positivity) (by norm_num)
  exact le_trans step (le_trans c1 (mul_le_mul hE c3 (by norm_num) (Real.exp_pos (v/4)).le))

set_option maxHeartbeats 1000000 in
private theorem fc_core_A (v Y : ℝ) (hv : 109/100 ≤ v) (hY : 109/100 ≤ Y) (hYv : Y ≤ v) (hYm : Y ≤ (1294/100)) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  rcases lt_or_ge v (6/5) with hvlt0 | hvge0
  · have hv1 : (109/100) ≤ v := by linarith
    have hv2 : v ≤ (6/5) := by linarith
    exact cellA_0_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (27/20) with hvlt1 | hvge1
  · have hv1 : (6/5) ≤ v := by linarith
    have hv2 : v ≤ (27/20) := by linarith
    exact cellA_1_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (3/2) with hvlt2 | hvge2
  · have hv1 : (27/20) ≤ v := by linarith
    have hv2 : v ≤ (3/2) := by linarith
    exact cellA_2_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (17/10) with hvlt3 | hvge3
  · have hv1 : (3/2) ≤ v := by linarith
    have hv2 : v ≤ (17/10) := by linarith
    exact cellA_3_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (19/10) with hvlt4 | hvge4
  · have hv1 : (17/10) ≤ v := by linarith
    have hv2 : v ≤ (19/10) := by linarith
    exact cellA_4_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (21/10) with hvlt5 | hvge5
  · have hv1 : (19/10) ≤ v := by linarith
    have hv2 : v ≤ (21/10) := by linarith
    exact cellA_5_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (12/5) with hvlt6 | hvge6
  · have hv1 : (21/10) ≤ v := by linarith
    have hv2 : v ≤ (12/5) := by linarith
    exact cellA_6_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (27/10) with hvlt7 | hvge7
  · have hv1 : (12/5) ≤ v := by linarith
    have hv2 : v ≤ (27/10) := by linarith
    exact cellA_7_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 3 with hvlt8 | hvge8
  · have hv1 : (27/10) ≤ v := by linarith
    have hv2 : v ≤ 3 := by linarith
    exact cellA_8_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (33/10) with hvlt9 | hvge9
  · have hv1 : 3 ≤ v := by linarith
    have hv2 : v ≤ (33/10) := by linarith
    exact cellA_9_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (18/5) with hvlt10 | hvge10
  · have hv1 : (33/10) ≤ v := by linarith
    have hv2 : v ≤ (18/5) := by linarith
    exact cellA_10_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 4 with hvlt11 | hvge11
  · have hv1 : (18/5) ≤ v := by linarith
    have hv2 : v ≤ 4 := by linarith
    exact cellA_11_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (22/5) with hvlt12 | hvge12
  · have hv1 : 4 ≤ v := by linarith
    have hv2 : v ≤ (22/5) := by linarith
    exact cellA_12_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (24/5) with hvlt13 | hvge13
  · have hv1 : (22/5) ≤ v := by linarith
    have hv2 : v ≤ (24/5) := by linarith
    exact cellA_13_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (26/5) with hvlt14 | hvge14
  · have hv1 : (24/5) ≤ v := by linarith
    have hv2 : v ≤ (26/5) := by linarith
    exact cellA_14_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (28/5) with hvlt15 | hvge15
  · have hv1 : (26/5) ≤ v := by linarith
    have hv2 : v ≤ (28/5) := by linarith
    rcases lt_or_ge Y (669/200) with hYlt0 | hYge0
    · exact cellA_15_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (669/200) ≤ Y := by linarith
    exact cellA_15_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 6 with hvlt16 | hvge16
  · have hv1 : (28/5) ≤ v := by linarith
    have hv2 : v ≤ 6 := by linarith
    rcases lt_or_ge Y (927/400) with hYlt0 | hYge0
    · exact cellA_16_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (927/400) ≤ Y := by linarith
    rcases lt_or_ge Y (709/200) with hYlt1 | hYge1
    · exact cellA_16_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (709/200) ≤ Y := by linarith
    exact cellA_16_2 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (32/5) with hvlt17 | hvge17
  · have hv1 : 6 ≤ v := by linarith
    have hv2 : v ≤ (32/5) := by linarith
    rcases lt_or_ge Y (1403/800) with hYlt0 | hYge0
    · exact cellA_17_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1403/800) ≤ Y := by linarith
    rcases lt_or_ge Y (967/400) with hYlt1 | hYge1
    · exact cellA_17_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (967/400) ≤ Y := by linarith
    rcases lt_or_ge Y (749/200) with hYlt2 | hYge2
    · exact cellA_17_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (749/200) ≤ Y := by linarith
    exact cellA_17_3 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (34/5) with hvlt18 | hvge18
  · have hv1 : (32/5) ≤ v := by linarith
    have hv2 : v ≤ (34/5) := by linarith
    rcases lt_or_ge Y (1443/800) with hYlt0 | hYge0
    · exact cellA_18_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1443/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1007/400) with hYlt1 | hYge1
    · exact cellA_18_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1007/400) ≤ Y := by linarith
    rcases lt_or_ge Y (789/200) with hYlt2 | hYge2
    · exact cellA_18_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (789/200) ≤ Y := by linarith
    exact cellA_18_3 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (36/5) with hvlt19 | hvge19
  · have hv1 : (34/5) ≤ v := by linarith
    have hv2 : v ≤ (36/5) := by linarith
    rcases lt_or_ge Y (471/320) with hYlt0 | hYge0
    · exact cellA_19_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (471/320) ≤ Y := by linarith
    rcases lt_or_ge Y (1483/800) with hYlt1 | hYge1
    · exact cellA_19_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1483/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1047/400) with hYlt2 | hYge2
    · exact cellA_19_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1047/400) ≤ Y := by linarith
    rcases lt_or_ge Y (829/200) with hYlt3 | hYge3
    · exact cellA_19_3 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (829/200) ≤ Y := by linarith
    exact cellA_19_4 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (38/5) with hvlt20 | hvge20
  · have hv1 : (36/5) ≤ v := by linarith
    have hv2 : v ≤ (38/5) := by linarith
    rcases lt_or_ge Y (479/320) with hYlt0 | hYge0
    · exact cellA_20_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (479/320) ≤ Y := by linarith
    rcases lt_or_ge Y (1523/800) with hYlt1 | hYge1
    · exact cellA_20_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1523/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1087/400) with hYlt2 | hYge2
    · exact cellA_20_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1087/400) ≤ Y := by linarith
    rcases lt_or_ge Y (869/200) with hYlt3 | hYge3
    · exact cellA_20_3 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (869/200) ≤ Y := by linarith
    exact cellA_20_4 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 8 with hvlt21 | hvge21
  · have hv1 : (38/5) ≤ v := by linarith
    have hv2 : v ≤ 8 := by linarith
    rcases lt_or_ge Y (487/320) with hYlt0 | hYge0
    · exact cellA_21_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (487/320) ≤ Y := by linarith
    rcases lt_or_ge Y (1563/800) with hYlt1 | hYge1
    · exact cellA_21_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1563/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1127/400) with hYlt2 | hYge2
    · exact cellA_21_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1127/400) ≤ Y := by linarith
    rcases lt_or_ge Y (909/200) with hYlt3 | hYge3
    · exact cellA_21_3 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (909/200) ≤ Y := by linarith
    exact cellA_21_4 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (17/2) with hvlt22 | hvge22
  · have hv1 : 8 ≤ v := by linarith
    have hv2 : v ≤ (17/2) := by linarith
    rcases lt_or_ge Y (7717/6400) with hYlt0 | hYge0
    · exact cellA_22_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (7717/6400) ≤ Y := by linarith
    rcases lt_or_ge Y (4229/3200) with hYlt1 | hYge1
    · exact cellA_22_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (4229/3200) ≤ Y := by linarith
    rcases lt_or_ge Y (497/320) with hYlt2 | hYge2
    · exact cellA_22_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (497/320) ≤ Y := by linarith
    rcases lt_or_ge Y (1613/800) with hYlt3 | hYge3
    · exact cellA_22_3 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1613/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1177/400) with hYlt4 | hYge4
    · exact cellA_22_4 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1177/400) ≤ Y := by linarith
    rcases lt_or_ge Y (959/200) with hYlt5 | hYge5
    · exact cellA_22_5 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (959/200) ≤ Y := by linarith
    exact cellA_22_6 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 9 with hvlt23 | hvge23
  · have hv1 : (17/2) ≤ v := by linarith
    have hv2 : v ≤ 9 := by linarith
    rcases lt_or_ge Y (507/320) with hYlt0 | hYge0
    · exact cellA_23_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (507/320) ≤ Y := by linarith
    rcases lt_or_ge Y (1663/800) with hYlt1 | hYge1
    · exact cellA_23_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1663/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1227/400) with hYlt2 | hYge2
    · exact cellA_23_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1227/400) ≤ Y := by linarith
    rcases lt_or_ge Y (1009/200) with hYlt3 | hYge3
    · exact cellA_23_3 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1009/200) ≤ Y := by linarith
    exact cellA_23_4 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (19/2) with hvlt24 | hvge24
  · have hv1 : 9 ≤ v := by linarith
    have hv2 : v ≤ (19/2) := by linarith
    rcases lt_or_ge Y (1713/800) with hYlt0 | hYge0
    · exact cellA_24_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1713/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1277/400) with hYlt1 | hYge1
    · exact cellA_24_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1277/400) ≤ Y := by linarith
    rcases lt_or_ge Y (1059/200) with hYlt2 | hYge2
    · exact cellA_24_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1059/200) ≤ Y := by linarith
    exact cellA_24_3 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (101/10) with hvlt25 | hvge25
  · have hv1 : (19/2) ≤ v := by linarith
    have hv2 : v ≤ (101/10) := by linarith
    rcases lt_or_ge Y (1773/800) with hYlt0 | hYge0
    · exact cellA_25_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1773/800) ≤ Y := by linarith
    rcases lt_or_ge Y (1337/400) with hYlt1 | hYge1
    · exact cellA_25_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1337/400) ≤ Y := by linarith
    rcases lt_or_ge Y (1119/200) with hYlt2 | hYge2
    · exact cellA_25_2 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1119/200) ≤ Y := by linarith
    exact cellA_25_3 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (53/5) with hvlt26 | hvge26
  · have hv1 : (101/10) ≤ v := by linarith
    have hv2 : v ≤ (53/5) := by linarith
    rcases lt_or_ge Y (1387/400) with hYlt0 | hYge0
    · exact cellA_26_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1387/400) ≤ Y := by linarith
    rcases lt_or_ge Y (1169/200) with hYlt1 | hYge1
    · exact cellA_26_1 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1169/200) ≤ Y := by linarith
    exact cellA_26_2 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (56/5) with hvlt27 | hvge27
  · have hv1 : (53/5) ≤ v := by linarith
    have hv2 : v ≤ (56/5) := by linarith
    rcases lt_or_ge Y (1229/200) with hYlt0 | hYge0
    · exact cellA_27_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1229/200) ≤ Y := by linarith
    exact cellA_27_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 12 with hvlt28 | hvge28
  · have hv1 : (56/5) ≤ v := by linarith
    have hv2 : v ≤ 12 := by linarith
    rcases lt_or_ge Y (1309/200) with hYlt0 | hYge0
    · exact cellA_28_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1309/200) ≤ Y := by linarith
    exact cellA_28_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 13 with hvlt29 | hvge29
  · have hv1 : 12 ≤ v := by linarith
    have hv2 : v ≤ 13 := by linarith
    rcases lt_or_ge Y (1403/200) with hYlt0 | hYge0
    · exact cellA_29_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1403/200) ≤ Y := by linarith
    exact cellA_29_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 14 with hvlt30 | hvge30
  · have hv1 : 13 ≤ v := by linarith
    have hv2 : v ≤ 14 := by linarith
    exact cellA_30_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 16 with hvlt31 | hvge31
  · have hv1 : 14 ≤ v := by linarith
    have hv2 : v ≤ 16 := by linarith
    rcases lt_or_ge Y (1403/200) with hYlt0 | hYge0
    · exact cellA_31_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1403/200) ≤ Y := by linarith
    exact cellA_31_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 18 with hvlt32 | hvge32
  · have hv1 : 16 ≤ v := by linarith
    have hv2 : v ≤ 18 := by linarith
    exact cellA_32_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 21 with hvlt33 | hvge33
  · have hv1 : 18 ≤ v := by linarith
    have hv2 : v ≤ 21 := by linarith
    exact cellA_33_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 24 with hvlt34 | hvge34
  · have hv1 : 21 ≤ v := by linarith
    have hv2 : v ≤ 24 := by linarith
    exact cellA_34_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 28 with hvlt35 | hvge35
  · have hv1 : 24 ≤ v := by linarith
    have hv2 : v ≤ 28 := by linarith
    exact cellA_35_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 34 with hvlt36 | hvge36
  · have hv1 : 28 ≤ v := by linarith
    have hv2 : v ≤ 34 := by linarith
    exact cellA_36_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 42 with hvlt37 | hvge37
  · have hv1 : 34 ≤ v := by linarith
    have hv2 : v ≤ 42 := by linarith
    exact cellA_37_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 52 with hvlt38 | hvge38
  · have hv1 : 42 ≤ v := by linarith
    have hv2 : v ≤ 52 := by linarith
    exact cellA_38_0 v Y hv1 hv2 (by linarith) (by linarith)
  · have hv1 : 52 ≤ v := by linarith
    have hP : (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1294/100) + ((1809/100) * (1294/100) + (2059/5)) + v/8 + 3863/20000 + 403/800 * (1294/100) * v + 1556789/2000000 * (1294/100)) * v^3 := by
      refine mul_le_mul (monoP_A v v Y (1294/100) (by linarith) (by linarith) (le_refl v) hYm) (le_refl _) (by positivity) (by positivity)
    have hB1 : (571/100) * v^3 ≤ ((51/400 * 0 + 571/100) * v^3 + (2841/250 * 0 + 7112/25) * v^2 + (1262/125 * 0^2 + 5233/20 * 0 + 4913/2) * v + (10096/125 * 0^2 + 43829/25 * 0 + 11605)) := by nlinarith
    have hB : (571/100) * v^3 ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := le_trans hB1 (monoB_Y 0 Y v (by linarith) (by linarith) (by linarith))
    have htail : (59617/250 + 1443/1000 + 1377/500 * (1294/100) + ((1809/100) * (1294/100) + (2059/5)) + v/8 + 3863/20000 + 403/800 * (1294/100) * v + 1556789/2000000 * (1294/100)) * v^3 ≤ Real.exp (v/4) * ((571/100) * v^3) := fc_tail_A v hv1
    calc (59617/250 + 1443/1000 + 1377/500 * Y + ((1809/100) * Y + (2059/5)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * (1294/100) + ((1809/100) * (1294/100) + (2059/5)) + v/8 + 3863/20000 + 403/800 * (1294/100) * v + 1556789/2000000 * (1294/100)) * v^3 := hP
      _ ≤ Real.exp (v/4) * ((571/100) * v^3) := htail
      _ ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
          refine mul_le_mul (le_refl _) hB (by positivity) (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
private theorem fc_core_B (v Y : ℝ) (hv : 109/100 ≤ v) (hY : 109/100 ≤ Y) (hYv : Y ≤ v) (hYm : 12.8 ≤ Y) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  rcases lt_or_ge v 12.8 with hvt | hvt
  · exfalso; linarith
  have hvstart : (12.8:ℝ) ≤ v := hvt
  rcases lt_or_ge v 13 with hvlt0 | hvge0
  · have hv1 : (64/5) ≤ v := by linarith
    have hv2 : v ≤ 13 := by linarith
    exact cellB_0_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 14 with hvlt1 | hvge1
  · have hv1 : 13 ≤ v := by linarith
    have hv2 : v ≤ 14 := by linarith
    exact cellB_1_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 16 with hvlt2 | hvge2
  · have hv1 : 14 ≤ v := by linarith
    have hv2 : v ≤ 16 := by linarith
    exact cellB_2_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 18 with hvlt3 | hvge3
  · have hv1 : 16 ≤ v := by linarith
    have hv2 : v ≤ 18 := by linarith
    exact cellB_3_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 21 with hvlt4 | hvge4
  · have hv1 : 18 ≤ v := by linarith
    have hv2 : v ≤ 21 := by linarith
    exact cellB_4_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 24 with hvlt5 | hvge5
  · have hv1 : 21 ≤ v := by linarith
    have hv2 : v ≤ 24 := by linarith
    exact cellB_5_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 28 with hvlt6 | hvge6
  · have hv1 : 24 ≤ v := by linarith
    have hv2 : v ≤ 28 := by linarith
    exact cellB_6_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 34 with hvlt7 | hvge7
  · have hv1 : 28 ≤ v := by linarith
    have hv2 : v ≤ 34 := by linarith
    exact cellB_7_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 42 with hvlt8 | hvge8
  · have hv1 : 34 ≤ v := by linarith
    have hv2 : v ≤ 42 := by linarith
    exact cellB_8_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 52 with hvlt9 | hvge9
  · have hv1 : 42 ≤ v := by linarith
    have hv2 : v ≤ 52 := by linarith
    exact cellB_9_0 v Y hv1 hv2 (by linarith) (by linarith)
  · have hv1 : 52 ≤ v := by linarith
    have hP : (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * v + ((2681/1000) * v^2 + (1327/250) * v + (3019/20)) + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3 := by
      refine mul_le_mul (monoP_B v v Y v (by linarith) (by linarith) (le_refl v) hYv) (le_refl _) (by positivity) (by positivity)
    have hB1 : (571/100) * v^3 ≤ ((51/400 * 0 + 571/100) * v^3 + (2841/250 * 0 + 7112/25) * v^2 + (1262/125 * 0^2 + 5233/20 * 0 + 4913/2) * v + (10096/125 * 0^2 + 43829/25 * 0 + 11605)) := by nlinarith
    have hB : (571/100) * v^3 ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := le_trans hB1 (monoB_Y 0 Y v (by linarith) (by linarith) (by linarith))
    have htail : (59617/250 + 1443/1000 + 1377/500 * v + ((2681/1000) * v^2 + (1327/250) * v + (3019/20)) + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3 ≤ Real.exp (v/4) * ((571/100) * v^3) := fc_tail_B v hv1
    calc (59617/250 + 1443/1000 + 1377/500 * Y + ((2681/1000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * v + ((2681/1000) * v^2 + (1327/250) * v + (3019/20)) + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3 := hP
      _ ≤ Real.exp (v/4) * ((571/100) * v^3) := htail
      _ ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
          refine mul_le_mul (le_refl _) hB (by positivity) (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
private theorem fc_core_C (v Y : ℝ) (hv : 109/100 ≤ v) (hY : 109/100 ≤ Y) (hYv : Y ≤ v) :
    (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
  rcases lt_or_ge v (6/5) with hvlt0 | hvge0
  · have hv1 : (109/100) ≤ v := by linarith
    have hv2 : v ≤ (6/5) := by linarith
    exact cellC_0_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (27/20) with hvlt1 | hvge1
  · have hv1 : (6/5) ≤ v := by linarith
    have hv2 : v ≤ (27/20) := by linarith
    exact cellC_1_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (3/2) with hvlt2 | hvge2
  · have hv1 : (27/20) ≤ v := by linarith
    have hv2 : v ≤ (3/2) := by linarith
    exact cellC_2_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (17/10) with hvlt3 | hvge3
  · have hv1 : (3/2) ≤ v := by linarith
    have hv2 : v ≤ (17/10) := by linarith
    exact cellC_3_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (19/10) with hvlt4 | hvge4
  · have hv1 : (17/10) ≤ v := by linarith
    have hv2 : v ≤ (19/10) := by linarith
    exact cellC_4_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (21/10) with hvlt5 | hvge5
  · have hv1 : (19/10) ≤ v := by linarith
    have hv2 : v ≤ (21/10) := by linarith
    exact cellC_5_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (12/5) with hvlt6 | hvge6
  · have hv1 : (21/10) ≤ v := by linarith
    have hv2 : v ≤ (12/5) := by linarith
    exact cellC_6_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (27/10) with hvlt7 | hvge7
  · have hv1 : (12/5) ≤ v := by linarith
    have hv2 : v ≤ (27/10) := by linarith
    exact cellC_7_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 3 with hvlt8 | hvge8
  · have hv1 : (27/10) ≤ v := by linarith
    have hv2 : v ≤ 3 := by linarith
    exact cellC_8_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (33/10) with hvlt9 | hvge9
  · have hv1 : 3 ≤ v := by linarith
    have hv2 : v ≤ (33/10) := by linarith
    exact cellC_9_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (18/5) with hvlt10 | hvge10
  · have hv1 : (33/10) ≤ v := by linarith
    have hv2 : v ≤ (18/5) := by linarith
    exact cellC_10_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 4 with hvlt11 | hvge11
  · have hv1 : (18/5) ≤ v := by linarith
    have hv2 : v ≤ 4 := by linarith
    exact cellC_11_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (22/5) with hvlt12 | hvge12
  · have hv1 : 4 ≤ v := by linarith
    have hv2 : v ≤ (22/5) := by linarith
    exact cellC_12_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (24/5) with hvlt13 | hvge13
  · have hv1 : (22/5) ≤ v := by linarith
    have hv2 : v ≤ (24/5) := by linarith
    exact cellC_13_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (26/5) with hvlt14 | hvge14
  · have hv1 : (24/5) ≤ v := by linarith
    have hv2 : v ≤ (26/5) := by linarith
    exact cellC_14_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (28/5) with hvlt15 | hvge15
  · have hv1 : (26/5) ≤ v := by linarith
    have hv2 : v ≤ (28/5) := by linarith
    exact cellC_15_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 6 with hvlt16 | hvge16
  · have hv1 : (28/5) ≤ v := by linarith
    have hv2 : v ≤ 6 := by linarith
    exact cellC_16_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (32/5) with hvlt17 | hvge17
  · have hv1 : 6 ≤ v := by linarith
    have hv2 : v ≤ (32/5) := by linarith
    exact cellC_17_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (34/5) with hvlt18 | hvge18
  · have hv1 : (32/5) ≤ v := by linarith
    have hv2 : v ≤ (34/5) := by linarith
    exact cellC_18_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (36/5) with hvlt19 | hvge19
  · have hv1 : (34/5) ≤ v := by linarith
    have hv2 : v ≤ (36/5) := by linarith
    exact cellC_19_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (38/5) with hvlt20 | hvge20
  · have hv1 : (36/5) ≤ v := by linarith
    have hv2 : v ≤ (38/5) := by linarith
    exact cellC_20_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 8 with hvlt21 | hvge21
  · have hv1 : (38/5) ≤ v := by linarith
    have hv2 : v ≤ 8 := by linarith
    exact cellC_21_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (17/2) with hvlt22 | hvge22
  · have hv1 : 8 ≤ v := by linarith
    have hv2 : v ≤ (17/2) := by linarith
    exact cellC_22_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 9 with hvlt23 | hvge23
  · have hv1 : (17/2) ≤ v := by linarith
    have hv2 : v ≤ 9 := by linarith
    exact cellC_23_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (19/2) with hvlt24 | hvge24
  · have hv1 : 9 ≤ v := by linarith
    have hv2 : v ≤ (19/2) := by linarith
    exact cellC_24_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (101/10) with hvlt25 | hvge25
  · have hv1 : (19/2) ≤ v := by linarith
    have hv2 : v ≤ (101/10) := by linarith
    rcases lt_or_ge Y (1119/200) with hYlt0 | hYge0
    · exact cellC_25_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1119/200) ≤ Y := by linarith
    exact cellC_25_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (53/5) with hvlt26 | hvge26
  · have hv1 : (101/10) ≤ v := by linarith
    have hv2 : v ≤ (53/5) := by linarith
    exact cellC_26_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v (56/5) with hvlt27 | hvge27
  · have hv1 : (53/5) ≤ v := by linarith
    have hv2 : v ≤ (56/5) := by linarith
    rcases lt_or_ge Y (1229/200) with hYlt0 | hYge0
    · exact cellC_27_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1229/200) ≤ Y := by linarith
    exact cellC_27_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 12 with hvlt28 | hvge28
  · have hv1 : (56/5) ≤ v := by linarith
    have hv2 : v ≤ 12 := by linarith
    rcases lt_or_ge Y (1309/200) with hYlt0 | hYge0
    · exact cellC_28_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1309/200) ≤ Y := by linarith
    exact cellC_28_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 13 with hvlt29 | hvge29
  · have hv1 : 12 ≤ v := by linarith
    have hv2 : v ≤ 13 := by linarith
    rcases lt_or_ge Y (1409/200) with hYlt0 | hYge0
    · exact cellC_29_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1409/200) ≤ Y := by linarith
    exact cellC_29_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 14 with hvlt30 | hvge30
  · have hv1 : 13 ≤ v := by linarith
    have hv2 : v ≤ 14 := by linarith
    rcases lt_or_ge Y (1509/200) with hYlt0 | hYge0
    · exact cellC_30_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1509/200) ≤ Y := by linarith
    exact cellC_30_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 16 with hvlt31 | hvge31
  · have hv1 : 14 ≤ v := by linarith
    have hv2 : v ≤ 16 := by linarith
    rcases lt_or_ge Y (1709/200) with hYlt0 | hYge0
    · exact cellC_31_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1709/200) ≤ Y := by linarith
    exact cellC_31_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 18 with hvlt32 | hvge32
  · have hv1 : 16 ≤ v := by linarith
    have hv2 : v ≤ 18 := by linarith
    rcases lt_or_ge Y (1909/200) with hYlt0 | hYge0
    · exact cellC_32_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (1909/200) ≤ Y := by linarith
    exact cellC_32_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 21 with hvlt33 | hvge33
  · have hv1 : 18 ≤ v := by linarith
    have hv2 : v ≤ 21 := by linarith
    rcases lt_or_ge Y (2209/200) with hYlt0 | hYge0
    · exact cellC_33_0 v Y hv1 hv2 (by linarith) (by linarith)
    have hY1 : (2209/200) ≤ Y := by linarith
    exact cellC_33_1 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 24 with hvlt34 | hvge34
  · have hv1 : 21 ≤ v := by linarith
    have hv2 : v ≤ 24 := by linarith
    exact cellC_34_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 28 with hvlt35 | hvge35
  · have hv1 : 24 ≤ v := by linarith
    have hv2 : v ≤ 28 := by linarith
    exact cellC_35_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 34 with hvlt36 | hvge36
  · have hv1 : 28 ≤ v := by linarith
    have hv2 : v ≤ 34 := by linarith
    exact cellC_36_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 42 with hvlt37 | hvge37
  · have hv1 : 34 ≤ v := by linarith
    have hv2 : v ≤ 42 := by linarith
    exact cellC_37_0 v Y hv1 hv2 (by linarith) (by linarith)
  rcases lt_or_ge v 52 with hvlt38 | hvge38
  · have hv1 : 42 ≤ v := by linarith
    have hv2 : v ≤ 52 := by linarith
    exact cellC_38_0 v Y hv1 hv2 (by linarith) (by linarith)
  · have hv1 : 52 ≤ v := by linarith
    have hP : (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * v + ((10713/100000) * v^3 + (2071/2000) * v^2 + (1327/250) * v + (3019/20)) + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3 := by
      refine mul_le_mul (monoP_C v v Y v (by linarith) (by linarith) (le_refl v) hYv) (le_refl _) (by positivity) (by positivity)
    have hB1 : (571/100) * v^3 ≤ ((51/400 * 0 + 571/100) * v^3 + (2841/250 * 0 + 7112/25) * v^2 + (1262/125 * 0^2 + 5233/20 * 0 + 4913/2) * v + (10096/125 * 0^2 + 43829/25 * 0 + 11605)) := by nlinarith
    have hB : (571/100) * v^3 ≤ ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := le_trans hB1 (monoB_Y 0 Y v (by linarith) (by linarith) (by linarith))
    have htail : (59617/250 + 1443/1000 + 1377/500 * v + ((10713/100000) * v^3 + (2071/2000) * v^2 + (1327/250) * v + (3019/20)) + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3 ≤ Real.exp (v/4) * ((571/100) * v^3) := fc_tail_C v hv1
    calc (59617/250 + 1443/1000 + 1377/500 * Y + ((10713/100000) * Y^3 + (2071/2000) * Y^2 + (1327/250) * Y + (3019/20)) + v/8 + 3863/20000 + 403/800 * Y * v + 1556789/2000000 * Y) * v^3 ≤ (59617/250 + 1443/1000 + 1377/500 * v + ((10713/100000) * v^3 + (2071/2000) * v^2 + (1327/250) * v + (3019/20)) + v/8 + 3863/20000 + 403/800 * v * v + 1556789/2000000 * v) * v^3 := hP
      _ ≤ Real.exp (v/4) * ((571/100) * v^3) := htail
      _ ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2 + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v + (10096/125 * Y^2 + 43829/25 * Y + 11605)) := by
          refine mul_le_mul (le_refl _) hB (by positivity) (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
/-- PROVED HELPER (this chat, OMOS 20261203T2029Z): the exact algebraic content of
`final_combination`.  After cancelling the common `√x log x`, `√x`, `√x/log x`,
`5.048 log q² + 152.085 log q` blocks, the `x^(1/4) log (log x)` block, the `li` constant and
`R1 q / log 2`, the deficit of the two sides of `final_combination` is
`(bounded positive part) - (four x^(1/4) blocks) - (two tiny √x blocks)`, using
`x^(1/4) * x^(1/4) = √x` and `log (log √x) = log (log x) - log 2`.
So `final_combination` reduces to the single inequality `fc_residual ≤ 0` below. -/
theorem fc_deficit (q : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : (q : ℝ) ≤ x) :
    lemma31RHS q x + 1.4262 * √x / log x + display52RHS x
        + |- liPV 2 + 2 / log 2| / (q.totient : ℝ)
        - ((1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x
          + (0.184 * log q + 8.396) * √x
          + (6.05 * log q + 158.745) * √x / log x
          + (5.048 * log q ^ 2 + 152.085 * log q + 1731.270) * √x / log x ^ 2
          + (0.184 * log q + 8.250) * x ^ ((1 : ℝ) / 4) * log (log x)
          + (5.254 * log q ^ 2 + 121.765 * log q + 939.260) * x ^ ((1 : ℝ) / 4)
          + (80.768 * log q ^ 2 + 1753.168 * log q + 11605.056) * √x / log x ^ 3
          - 237.934)
      = 59617 / 250 + log (log x) / 2 + 1377 * log q / 500
        + 403 * log q * log (log x) / 200
        + |- liPV 2 + 2 / log 2| / (q.totient : ℝ) + R1 q / log 2
        - x ^ ((1 : ℝ) / 4) * (23 * log 2 * log q / 125 + 33 * log 2 / 4 + 1029 / 500
            - 7131 / (5000 * log 2))
        - x ^ ((1 : ℝ) / 4) / log x * (2841 * log q / 250 + 711221 / 2500)
        - x ^ ((1 : ℝ) / 4) / log x ^ 2
            * (1262 * log q ^ 2 / 125 + 130829 * log q / 500 + 1535366 / 625)
        - x ^ ((1 : ℝ) / 4) / log x ^ 3
            * (10096 * log q ^ 2 / 125 + 219146 * log q / 125 + 1450632 / 125)
        - √x / log x / 1250 - √x / log x ^ 2 / 2500 := by
  have h3 : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast hq) hx
  have hx3 : (0 : ℝ) < x := by linarith
  have hlx : 0 < log x := log_pos (by linarith)
  have h2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hPpos : (0 : ℝ) < (q.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsq : √x = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    rw [rpow_quarter x hx3.le, mul_self_sqrt (sqrt_nonneg x)]
  have hloglog : log (log √x) = log (log x) - log 2 := by
    rw [log_sqrt hx3.le, Real.log_div (ne_of_gt hlx) (by norm_num)]
  unfold lemma31RHS display52RHS
  rw [hloglog]
  rw [hsq]
  field_simp
  all_goals first
    | ring
    | positivity
    | linarith [hPpos, h2, hlx]

private theorem log_fourE5_le : Real.log (4 * 10^5) ≤ 1294/100 := by
  have h5 : Real.log 5 ≤ 7/3 * Real.log 2 := by
    have h : Real.log ((5:ℝ)^3) ≤ Real.log ((2:ℝ)^7) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have e : (4 * (10:ℝ)^5) = 2^7 * 5^5 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  have h2 := Real.log_two_lt_d9
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

private theorem log_fourE5_ge : (12.8:ℝ) ≤ Real.log (4 * 10^5) := by
  have h5 : 23/10 * Real.log 2 ≤ Real.log 5 := by
    have h : Real.log ((2:ℝ)^23) ≤ Real.log ((5:ℝ)^10) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have e : (4 * (10:ℝ)^5) = 2^7 * 5^5 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  have h2 := Real.log_two_gt_d9
  nlinarith

private theorem inv_log_two_le : 1 / Real.log 2 ≤ 14428 / 10000 := by
  have h2 := Real.log_two_gt_d9
  have h2p : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ h2p]
  nlinarith

set_option maxHeartbeats 1000000 in
private theorem fc_assemble (v Y w R1q phit M : ℝ) (hv19 : 109/100 ≤ v) (hY19 : 109/100 ≤ Y)
    (hv0 : 0 < v) (hphit : 2 ≤ phit) (hl2 : 0 < Real.log 2)
    (hli : |- liPV 2 + 2 / Real.log 2| ≤ 28855 / 10000)
    (hlogv : Real.log v ≤ v / 4 + 3863 / 10000)
    (hw : w = Real.exp (v/4))
    (hR1 : R1q / Real.log 2 ≤ M)
    (hkey : (59617/250 + 1443/1000 + 1377/500 * Y + M + v/8 + 3863/20000
        + 403/800 * Y * v + 1556789/2000000 * Y) * v^3
        ≤ Real.exp (v/4) * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
          + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v
          + (10096/125 * Y^2 + 43829/25 * Y + 11605)))
    (hbracket : ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
          + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v
          + (10096/125 * Y^2 + 43829/25 * Y + 11605))
        ≤ (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
          + (2841 * Y / 250 + 711221 / 2500) / v
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3) * v ^ 3) :
    59617/250 + Real.log v / 2 + 1377 * Y / 500 + 403 * Y * Real.log v / 200
      + |- liPV 2 + 2 / Real.log 2| / phit + R1q / Real.log 2
      - w * (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
          + (2841 * Y / 250 + 711221 / 2500) / v
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3) ≤ 0 := by
  have hv3 : (0:ℝ) < v^3 := by positivity
  have hY0 : (0:ℝ) ≤ Y := by linarith
  have hw0 : (0:ℝ) ≤ w := by rw [hw]; positivity
  -- the three single-term bounds
  have e1 : Real.log v / 2 ≤ v / 8 + 3863 / 20000 := by linarith
  have e2 : 403 * Y * Real.log v / 200 ≤ 403 / 800 * Y * v + 1556789 / 2000000 * Y := by
    nlinarith [hlogv, hY0]
  have e3 : |- liPV 2 + 2 / Real.log 2| / phit ≤ 1443 / 1000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hli, hphit]
  -- the bracket bound, divided
  have e4 : w * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
          + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v
          + (10096/125 * Y^2 + 43829/25 * Y + 11605)) / v^3
      ≤ w * (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
          + (2841 * Y / 250 + 711221 / 2500) / v
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3) := by
    rw [div_le_iff₀ hv3]
    nlinarith [hbracket, hw0]
  -- the core, divided
  have e5 : (59617/250 + 1443/1000 + 1377/500 * Y + M + v/8 + 3863/20000
        + 403/800 * Y * v + 1556789/2000000 * Y)
      ≤ w * ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
          + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v
          + (10096/125 * Y^2 + 43829/25 * Y + 11605)) / v^3 := by
    rw [le_div_iff₀ hv3, hw]
    exact hkey
  linarith [e1, e2, e3, e4, e5, hR1]

-- END fc support

set_option maxHeartbeats 4000000 in
/-- EP2022 pp. 45 to 46, the simplification of the assembled bound to the form of
Theorem 1, with Lemmas 11 and 32 and the value of `li 2`. Was a LEAF `MEDIUM`; PROVED here by
the exact deficit identity `fc_deficit`, the four `x^(1/4)` blocks bounded below by a rational
bracket in `log q` and `log x`, the positive part by a linear form in `log x`
(`log v <= v/4 + 3863/10000`), and the resulting one-variable inequality
`P * v^3 <= exp (v/4) * B` discharged on the intervals of `log x` below 52 and, below
`log x = 12.94`, on cells of `log q`; every cell is a rational check with `exp` replaced by a
25-term Taylor lower bound. -/
theorem final_combination (q : ℕ) (x : ℝ) (hq : 3 ≤ q) (hx : (q : ℝ) ≤ x) :
    lemma31RHS q x + 1.4262 * √x / log x + display52RHS x
        + |-liPV 2 + 2 / log 2| / (q.totient : ℝ) ≤
      (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x
      + (0.184 * log q + 8.396) * √x
      + (6.05 * log q + 158.745) * √x / log x
      + (5.048 * log q ^ 2 + 152.085 * log q + 1731.270) * √x / log x ^ 2
      + (0.184 * log q + 8.250) * x ^ ((1 : ℝ) / 4) * log (log x)
      + (5.254 * log q ^ 2 + 121.765 * log q + 939.260) * x ^ ((1 : ℝ) / 4)
      + (80.768 * log q ^ 2 + 1753.168 * log q + 11605.056) * √x / log x ^ 3
      - 237.934 := by
  have hq3 : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hx3 : (3:ℝ) ≤ x := le_trans hq3 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hq0 : (0:ℝ) < (q:ℝ) := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hphit : (2:ℝ) ≤ (q.totient : ℝ) := by
    have hpos : 0 < q.totient := Nat.totient_pos.2 (by omega)
    obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < q)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; simp at hk; omega
      · exact h
    have h2 : 2 ≤ q.totient := by rw [hk]; omega
    exact_mod_cast h2
  have hd := fc_deficit q x hq hx
  suffices hres :
      59617 / 250 + log (log x) / 2 + 1377 * log q / 500
        + 403 * log q * log (log x) / 200
        + |- liPV 2 + 2 / log 2| / (q.totient : ℝ) + R1 q / log 2
        - x ^ ((1 : ℝ) / 4) * (23 * log 2 * log q / 125 + 33 * log 2 / 4 + 1029 / 500
            - 7131 / (5000 * log 2))
        - x ^ ((1 : ℝ) / 4) / log x * (2841 * log q / 250 + 711221 / 2500)
        - x ^ ((1 : ℝ) / 4) / log x ^ 2
            * (1262 * log q ^ 2 / 125 + 130829 * log q / 500 + 1535366 / 625)
        - x ^ ((1 : ℝ) / 4) / log x ^ 3
            * (10096 * log q ^ 2 / 125 + 219146 * log q / 125 + 1450632 / 125)
        - √x / log x / 1250 - √x / log x ^ 2 / 2500 ≤ 0 by linarith [hd]
  set v : ℝ := Real.log x with hvdef
  set Y : ℝ := Real.log q with hYdef
  set w : ℝ := x ^ ((1 : ℝ) / 4) with hwdef
  have hv19 : (109/100:ℝ) ≤ v := by
    rw [hvdef]
    have h1 : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
    have h2 := Real.log_three_gt_d9
    linarith
  have hY19 : (109/100:ℝ) ≤ Y := by
    rw [hYdef]
    have h1 : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) hq3
    have h2 := Real.log_three_gt_d9
    linarith
  have hYv : Y ≤ v := by
    rw [hvdef, hYdef]
    exact Real.log_le_log hq0 hx
  have hv0 : (0:ℝ) < v := by rw [hvdef]; exact hlx
  have hw_eq : w = Real.exp (v/4) := by
    rw [hwdef, Real.rpow_def_of_pos hx0, ← hvdef]
    congr 1
    ring
  have hlogv : Real.log v ≤ v / 4 + 3863 / 10000 := log_quarter_le v hv0
  have hli : |- liPV 2 + 2 / Real.log 2| ≤ 28855 / 10000 := by
    have hlo : (0:ℝ) ≤ liPV 2 := liPV_two_le.1
    have hhi : liPV 2 ≤ 2 := liPV_two_le.2
    have h2u : 2 / Real.log 2 ≤ 2.8855 := by
      rw [div_le_iff₀ hl2]
      nlinarith [Real.log_two_gt_d9]
    have h2l : 2.8853 ≤ 2 / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      nlinarith [Real.log_two_lt_d9]
    rw [abs_le]
    constructor <;> linarith
  have hbr : ((51/400 * Y + 571/100) * v^3 + (2841/250 * Y + 7112/25) * v^2
          + (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v
          + (10096/125 * Y^2 + 43829/25 * Y + 11605))
        ≤ (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
          + (2841 * Y / 250 + 711221 / 2500) / v
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3) * v ^ 3 := by
    have hv3 : (0:ℝ) < v^3 := by positivity
    have k0 : 23 * Real.log 2 * Y / 125 ≥ 51/400 * Y := by nlinarith [Real.log_two_gt_d9, hY19]
    have k1 : 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2) ≥ 571/100 := by
      have hd1 : 7131 / (5000 * Real.log 2) ≤ 7131 / (5000 * 0.6931471803) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        nlinarith [Real.log_two_gt_d9]
      have h2 := Real.log_two_gt_d9
      nlinarith [hd1, h2]
    have k2 : 2841 * Y / 250 + 711221 / 2500 ≥ 2841/250 * Y + 7112/25 := by
      have h : (711221:ℝ)/2500 ≥ 7112/25 := by norm_num
      linarith
    have k3 : 1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625
        ≥ 1262/125 * Y^2 + 5233/20 * Y + 4913/2 := by
      have h1 : (130829:ℝ)/500 ≥ 5233/20 := by norm_num
      have h2 : (1535366:ℝ)/625 ≥ 4913/2 := by norm_num
      linarith
    have k4 : 10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125
        ≥ 10096/125 * Y^2 + 43829/25 * Y + 11605 := by
      have h1 : (219146:ℝ)/125 ≥ 43829/25 := by norm_num
      have h2 : (1450632:ℝ)/125 ≥ 11605 := by norm_num
      linarith
    have m1 : (51/400 * Y + 571/100) * v^3 ≤ (23 * Real.log 2 * Y / 125
        + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)) * v^3 := by
      have h : (51/400 * Y + 571/100) ≤ 23 * Real.log 2 * Y / 125
          + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2) := by linarith
      exact mul_le_mul_of_nonneg_right h hv3.le
    have m2 : (2841/250 * Y + 7112/25) * v^2 ≤ (2841 * Y / 250 + 711221 / 2500) * v^2 :=
      mul_le_mul_of_nonneg_right k2 (by positivity)
    have m3 : (1262/125 * Y^2 + 5233/20 * Y + 4913/2) * v
        ≤ (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) * v :=
      mul_le_mul_of_nonneg_right k3 hv0.le
    have m4 : (10096/125 * Y^2 + 43829/25 * Y + 11605)
        ≤ (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) := k4
    have hid : (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
          + (2841 * Y / 250 + 711221 / 2500) / v
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3) * v^3
        = (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)) * v^3
          + (2841 * Y / 250 + 711221 / 2500) * v^2
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) * v
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) := by
      first | (field_simp; ring) | field_simp
    rw [hid]
    linarith [m1, m2, m3, m4]
  have hAsm : 59617/250 + Real.log v / 2 + 1377 * Y / 500 + 403 * Y * Real.log v / 200
      + |- liPV 2 + 2 / Real.log 2| / (q.totient : ℝ) + R1 q / Real.log 2
      - w * (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
          + (2841 * Y / 250 + 711221 / 2500) / v
          + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
          + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3) ≤ 0 := by
    rcases lt_or_ge ((q:ℝ)) (4*10^5) with hA | hA
    · have hYmax : Y ≤ (1294/100) := by
        rw [hYdef]
        exact le_trans (Real.log_le_log hq0 hA.le) log_fourE5_le
      have hcore := fc_core_A v Y hv19 hY19 hYv hYmax
      have hsq : Real.sqrt (q:ℝ) ≤ 632.46 := by
        have h2 : Real.sqrt (4*10^5) ≤ 632.46 := by
          rw [show (632.46:ℝ) = Real.sqrt (632.46^2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact le_trans (Real.sqrt_le_sqrt hA.le) h2
      have hR1 : R1 q / Real.log 2 ≤ 1809/100 * Y + 2059/5 := by
        have hR1v : R1 q = 0.014 * Real.sqrt (q:ℝ) * Real.log q + 0.034 * Real.sqrt (q:ℝ)
            + 3.679 * Real.log q + 263.886 := by
          unfold R1
          rw [if_pos hA]
        rw [hR1v, div_le_iff₀ hl2]
        have hb : 0.014 * Real.sqrt (q:ℝ) * Real.log q + 0.034 * Real.sqrt (q:ℝ)
            + 3.679 * Real.log q + 263.886 ≤ 12534/1000 * Y + 28539/100 := by
          nlinarith [hsq, hY19]
        have hp : (1809/100 * Y + 2059/5) * Real.log 2 ≥ (1809/100 * Y + 2059/5) * 0.6931471803 :=
          mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith)
        nlinarith [hb, hp]
      exact fc_assemble v Y w (R1 q) (q.totient : ℝ) (1809/100 * Y + 2059/5)
        hv19 hY19 hv0 hphit hl2 hli hlogv hw_eq hR1 hcore hbr
    rcases lt_or_ge ((q:ℝ)) (10^29) with hB | hB
    · have hYmin : (12.8:ℝ) ≤ Y := by
        rw [hYdef]
        exact le_trans log_fourE5_ge (Real.log_le_log (by norm_num) hA)
      have hcore := fc_core_B v Y hv19 hY19 hYv hYmin
      have hR1 : R1 q / Real.log 2 ≤ 2681/1000 * Y^2 + 1327/250 * Y + 3019/20 := by
        have hR1v : R1 q = 1.858 * Real.log q ^ 2 + 3.679 * Real.log q + 104.626 := by
          unfold R1
          rw [if_neg (not_lt.mpr hA), if_pos hB]
        rw [hR1v, div_le_iff₀ hl2]
        have hp : (2681/1000 * Y^2 + 1327/250 * Y + 3019/20) * Real.log 2
            ≥ (2681/1000 * Y^2 + 1327/250 * Y + 3019/20) * 0.6931471803 :=
          mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by nlinarith [sq_nonneg Y])
        nlinarith [hp, sq_nonneg Y, hY19]
      exact fc_assemble v Y w (R1 q) (q.totient : ℝ) (2681/1000 * Y^2 + 1327/250 * Y + 3019/20)
        hv19 hY19 hv0 hphit hl2 hli hlogv hw_eq hR1 hcore hbr
    · have hll : Real.log Y ≤ Y / 4 + 3863 / 10000 := by
        have h := log_quarter_le (Real.log q) hlq
        rw [← hYdef] at h
        exact h
      have hcore := fc_core_C v Y hv19 hY19 hYv
      have hR1 : R1 q / Real.log 2
          ≤ 10713/100000 * Y^3 + 2071/2000 * Y^2 + 1327/250 * Y + 3019/20 := by
        have hR1v : R1 q = (0.297 * Real.log (Real.log q) + 0.603) * Real.log q ^ 2
            + 3.679 * Real.log q + 104.626 := by
          unfold R1
          rw [if_neg (not_lt.mpr hA), if_neg (not_lt.mpr hB)]
        rw [hR1v, div_le_iff₀ hl2]
        have hp : (10713/100000 * Y^3 + 2071/2000 * Y^2 + 1327/250 * Y + 3019/20) * Real.log 2
            ≥ (10713/100000 * Y^3 + 2071/2000 * Y^2 + 1327/250 * Y + 3019/20) * 0.6931471803 :=
          mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by nlinarith [sq_nonneg Y, hY19])
        nlinarith [hp, hll, sq_nonneg Y, hY19, pow_nonneg (by linarith : (0:ℝ) ≤ Y) 2]
      exact fc_assemble v Y w (R1 q) (q.totient : ℝ)
        (10713/100000 * Y^3 + 2071/2000 * Y^2 + 1327/250 * Y + 3019/20)
        hv19 hY19 hv0 hphit hl2 hli hlogv hw_eq hR1 hcore hbr
  have h1 : (0:ℝ) ≤ √x / Real.log x / 1250 := by positivity
  have h2 : (0:ℝ) ≤ √x / Real.log x ^ 2 / 2500 := by positivity
  have hsplit :
      59617 / 250 + Real.log v / 2 + 1377 * Y / 500 + 403 * Y * Real.log v / 200
        + |- liPV 2 + 2 / Real.log 2| / (q.totient : ℝ) + R1 q / Real.log 2
        - w * (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2))
        - w / v * (2841 * Y / 250 + 711221 / 2500)
        - w / v ^ 2 * (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625)
        - w / v ^ 3 * (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125)
        - √x / Real.log x / 1250 - √x / Real.log x ^ 2 / 2500
      = (59617 / 250 + Real.log v / 2 + 1377 * Y / 500 + 403 * Y * Real.log v / 200
        + |- liPV 2 + 2 / Real.log 2| / (q.totient : ℝ) + R1 q / Real.log 2
        - w * (23 * Real.log 2 * Y / 125 + 33 * Real.log 2 / 4 + 1029 / 500 - 7131 / (5000 * Real.log 2)
            + (2841 * Y / 250 + 711221 / 2500) / v
            + (1262 * Y ^ 2 / 125 + 130829 * Y / 500 + 1535366 / 625) / v ^ 2
            + (10096 * Y ^ 2 / 125 + 219146 * Y / 125 + 1450632 / 125) / v ^ 3))
        - √x / Real.log x / 1250 - √x / Real.log x ^ 2 / 2500 := by
    first | (field_simp; ring) | field_simp
  linarith [hAsm, h1, h2, hsplit]

/-- PROVED from the LEAFs above: EP2022 Theorem 1 p. 2, in the exact form of
`ProgressionS63.ep2022_theorem1`. -/
theorem ep2022_theorem1_of_leaves (hG : GRH) (q a : ℕ) (x : ℝ)
    (ha : Nat.Coprime a q) (hq : 3 ≤ q) (hx : (q : ℝ) ≤ x) :
    |((((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℕ) : ℝ)
        - liPV x / (q.totient : ℝ)| <
      (1 / (8 * π * (q.totient : ℝ)) + 1 / (6 * π)) * √x * log x
      + (0.184 * log q + 8.396) * √x
      + (6.05 * log q + 158.745) * √x / log x
      + (5.048 * log q ^ 2 + 152.085 * log q + 1731.270) * √x / log x ^ 2
      + (0.184 * log q + 8.250) * x ^ ((1 : ℝ) / 4) * log (log x)
      + (5.254 * log q ^ 2 + 121.765 * log q + 939.260) * x ^ ((1 : ℝ) / 4)
      + (80.768 * log q ^ 2 + 1753.168 * log q + 11605.056) * √x / log x ^ 3
      - 237.934 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  rw [display_50_53 q a x hq hx2]
  have hA := lemma31 q a x hq hx (fun t ht1 _ => thm3 hG q a t ha hq ht1)
  have hB := display_51 q a x hq hx2
  have hC := display_52 q a x hq hx2
  have hD : |(-liPV 2 + 2 / log 2) / (q.totient : ℝ)| = |-liPV 2 + 2 / log 2| / (q.totient : ℝ) := by
    rw [abs_div, abs_of_pos hphi]
  have hF := final_combination q x hq hx
  calc _ ≤ |(psiAP q a x - x / (q.totient : ℝ)) / log x
          + ∫ t in (2 : ℝ)..x, (psiAP q a t - t / (q.totient : ℝ)) / (t * log t ^ 2)|
        + |(thetaAP q a x - psiAP q a x) / log x|
        + |∫ t in (2 : ℝ)..x, (thetaAP q a t - psiAP q a t) / (t * log t ^ 2)|
        + |(-liPV 2 + 2 / log 2) / (q.totient : ℝ)| := by
          refine le_trans (abs_add_le _ _) ?_
          gcongr
          refine le_trans (abs_add_le _ _) ?_
          gcongr
          exact abs_add_le _ _
    _ < _ := by rw [hD]; linarith

end

end LeanLab.BS2022GRH.ProgressionEPS70

#print axioms LeanLab.BS2022GRH.ProgressionEPS70.ep2022_theorem1_of_leaves
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.thetaAP_eq
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.psiAP_sub_thetaAP_bounds
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.display_51
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.display_52
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.integral_inv_log_sq
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.display_50_53
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.display_50_partial
#print axioms LeanLab.BS2022GRH.ProgressionEPS70.display_52_calc

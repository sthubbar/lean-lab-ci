import LeanLab.ExceptionalSet.KnapowskiSections78_1129

/-!
Split of the LEAF `KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129`,
Knapowski 1962 page 176 from display (7.2) on, page 177, section 8.

Source read on the rendered page images, pages 176 and 177: S. Knapowski, On
Linnik's theorem concerning exceptional L-zeros, Publ. Math. Debrecen 9 (1962)
168 to 178, https://publi.math.unideb.hu/paper/2861 . In Lean `X` is the
printed `kU`, `m` is the printed `k`, `δ₁ = 1 - β₁`, and the Mellin parameter
printed `X = (kU)^(-3/2)` is `Y = X ^ (-3/2)` here.

Printed steps and the LEAF for each.
* Page 176, the two displays after the definition of `S` and `a_n`: the
  counting argument, `S P ≤ 2 (c₃₂ + 2) / c₃₁ · T` with `P` the sum (7.2) and
  `T` the sum of `a_n / n` over `(kU)^c₃₁ ≤ n ≤ (kU)^(c₃₂ + 2)`.
  `leaf_d72_count_1129`, MEDIUM.
* Page 176 last display, cited to Prachar page 362: the hyperbola formula for
  the sum of `a_n / n`. `leaf_d72_prachar362_1129`, MEDIUM.
* Page 177, the Mellin identity for the sum of `a_n n^(-β₁) e^(-Yn)` on
  `σ = 2`. `leaf_d72_mellin_1129`, MEDIUM.
* Page 177, display (8.1), moving the line to `σ = -1/2` by the theorem of
  residues: the residues at `s = 1`, `s = β₁` which vanishes, and
  `s = β₁ - 1`. `leaf_d72_contour_shift_1129`, HARD.
* Page 177, display (8.1), the `O((kU)^(-1/2))`: the residue at `β₁ - 1` and
  the integral on `σ = -1/2` are small. `leaf_d72_shifted_bound_1129`, HARD.
* Page 177, display (8.2): the tail `n > (kU)^2` is at most `c₃₉ / kU`.
  `leaf_d72_tail82_1129`, split off as EASY and PROVED in this file.
* Page 177, the rest: the head bound by `(kU)^(2δ₁) S`, the inequality
  `S > c₄₁ L(1, χ₁) / δ₁ - c₄₂ / (kU)^(1/2)`, the combination with (7.3) and
  (1.4)'. PROVED here as `knapowski_display72_to_21_of_display81_1129`, with
  `a_n ≥ 0`, `a_1 = 1` and `Γ(δ) ≥ 3 / (4 δ)` PROVED.

DECISION 1. The shift to `σ = -1/2` is stated for `3/4 ≤ β₁` only: for
`β₁ = 1/2` the pole of `Γ(s - β₁)` at `s = -1/2` lies on the new line, and the
print tacitly has `β₁` near 1. The assembly treats `β₁ < 3/4` directly, as
there `δ₁ log X > 1/4`.
DECISION 2. The print divides by `S` using `S ≥ a_1 = 1`; the same is done
here. The print's last step, `exp (- c₄₃ λ) < δ₁ log kU + log kU / kU`, is
done here with the error `log X / X` of the Prachar formula absorbed by (1.4)'.
DECISION 3. If `L(1, χ₁)` had negative real part the bound for `S` would be
void; the assembly uses only the positive part of `L(1, χ₁)`, so no sign fact
about `L(1, χ₁)` is needed.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

/-- Knapowski 1962 page 176: `a_n = ∑_{d ∣ n} χ₁(d)`, real for a real character;
the real part is taken so that it is a real number for every character.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re

/-- Knapowski 1962 page 177: the integrand `Y^(β₁ - s) Γ(s - β₁) ζ(s) L(s, χ₁)`
of the Mellin identity before display (8.1), with the printed `X` named `Y`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ :=
  (Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s

/-! ## Elementary facts used on page 177 -/

/-- The values of a real character are `0`, `1` or `-1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapChar_trichotomy1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (x : ZMod m) : χ₁ x = 0 ∨ χ₁ x = 1 ∨ χ₁ x = -1 := by
  by_cases hu : IsUnit x
  · have h2 : χ₁ x * χ₁ x = 1 := by
      rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ₁ hu)

/-- A partial geometric sum of `r ∈ {0, 1, -1}` is nonnegative.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem geom_sum_trichotomy_nonneg1129 {r : ℝ} (hr : r = 0 ∨ r = 1 ∨ r = -1) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, r ^ i := by
  rcases hr with h | h | h
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · rw [h, geom_sum_eq (by norm_num)]
    rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h'] <;> norm_num

/-- Knapowski 1962 page 176: `a_n ≥ 0` for a real character, from the product
formula for `a_n` printed there.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_nonneg1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (n : ℕ) : 0 ≤ knapA1129 χ₁ n := by
  have htri := knapChar_trichotomy1129 χ₁ hq
  have hre : ∀ x y : ZMod m, (χ₁ x * χ₁ y).re = (χ₁ x).re * (χ₁ y).re := by
    intro x y
    rcases htri x with h | h | h <;> rcases htri y with h' | h' | h' <;> simp [h, h']
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else (χ₁ ((d : ℕ) : ZMod m)).re, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b _
    by_cases ha : a = 0
    · simp [f, ha]
    by_cases hb : b = 0
    · simp [f, hb]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ite_false,
      Nat.cast_mul, map_mul, hre]
  have hfz : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA : knapA1129 χ₁ n = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    unfold knapA1129
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, this]
  rw [hA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hfz hn.ne']
  unfold Finsupp.prod
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  show 0 ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ n.factorization p)
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  have hterm : ∀ i : ℕ, f (p ^ i) = (χ₁ ((p : ℕ) : ZMod m)).re ^ i := by
    intro i
    have hpi : p ^ i ≠ 0 := pow_ne_zero _ hpp.ne_zero
    simp only [f, ArithmeticFunction.coe_mk, hpi, ite_false, Nat.cast_pow, map_pow]
    have hpow : ∀ r : ℝ, ((r : ℂ) ^ i).re = r ^ i := fun r => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rcases htri ((p : ℕ) : ZMod m) with h | h | h
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((0 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((-1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
  simp only [hterm]
  apply geom_sum_trichotomy_nonneg1129
  rcases htri ((p : ℕ) : ZMod m) with h | h | h <;> simp [h]

/-- `a_1 = 1`. AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_one1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) : knapA1129 χ₁ 1 = 1 := by
  simp [knapA1129]

/-- `a_0 = 0`, as `Nat.divisors 0` is empty.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_zero1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) : knapA1129 χ₁ 0 = 0 := by
  simp [knapA1129]

/-- Page 177, the step from (8.1) to `S > c₄₁ L(1, χ₁) / δ₁ - ...`, which uses
`Γ(δ₁) ≫ 1 / δ₁`. Here `Γ(δ) ≥ 3 / (4 δ)` for `0 < δ ≤ 1/4`, from the
reflection formula and the convexity of `Γ`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem gamma_lower1129 {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) :
    3 / (4 * δ) ≤ Real.Gamma δ := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub δ
  have hπ := Real.pi_pos
  have hsin0 : 0 < Real.sin (π * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
  have hsin1 : Real.sin (π * δ) ≤ π * δ := Real.sin_le (by positivity)
  have hG1 : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos (by linarith)
  -- `Γ(2 - δ) ≤ 1` by convexity between `Γ(1) = Γ(2) = 1`
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) h0.le (show 0 ≤ 1 - δ by linarith)
    (show δ + (1 - δ) = 1 by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  have h2 : δ * 1 + (1 - δ) * 2 = (1 - δ) + 1 := by ring
  rw [h2, Real.Gamma_add_one (by linarith)] at hconv
  have hG1' : Real.Gamma (1 - δ) ≤ 4 / 3 := by nlinarith
  have hprod : 1 / δ ≤ Real.Gamma δ * Real.Gamma (1 - δ) := by
    rw [hrefl, div_le_div_iff₀ h0 hsin0]; nlinarith
  have hGδ : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos h0
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ Real.Gamma δ * Real.Gamma (1 - δ) * δ := by
    rw [div_le_iff₀ h0] at hprod; linarith
  nlinarith

/-! ## The LEAF statements -/

/-- LEAF: Knapowski 1962 page 176, the counting argument, the two displays
`S e^(-c₃₆λ) < ...` after the definition of `S` and `a_n`. Class MEDIUM. With
`S` the sum of `a_n / n` over `n ≤ X^2` and `P` the sum (7.2), `S P` is at most
`2 (b + 2) / a` times the sum of `a_n / n` over `X^a ≤ n ≤ X^(b+2)`: each prime
power of (7.2) is replaced by `p^(m(p))`, `a_{n₁} ≤ a_{n₁ p^(m(p))}`, and an
`n ≤ X^(b+2)` has at most `(b + 2) / a` such representations.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_count_1129 : ∀ a b : ℝ, 6 ≤ a → a ≤ b → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ * χ₁ = 1 →
      ∀ X : ℝ, K ≤ X →
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ₁ n / n) * posPrimePowSum1129 χ₁ a b X ≤
          2 * ((b + 2) / a) *
            ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n := by
  sorry

/-- LEAF: Knapowski 1962 page 176, last display, cited to Prachar,
Primzahlverteilung, page 362. Class MEDIUM. The hyperbola method formula
`∑_{n ≤ x} a_n / n = L(1, χ₁)(log x + c₃₇) + L'(1, χ₁) + O(k log x / x^(1/2))`
for a real nonprincipal `χ₁` mod `m`, uniformly in `m`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_prachar362_1129 : ∃ C c₃₇ : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, knapA1129 χ₁ n / n -
          (χ₁.LFunction 1 * ((Real.log x + c₃₇ : ℝ) : ℂ) + deriv χ₁.LFunction 1).re| ≤
          C * m * Real.log x / Real.sqrt x := by
  sorry

/-! ## Ingredients for the Mellin identity of page 177 -/

/-- Page 176, `a_n = ∑_{d ∣ n} χ₁(d)` as a complex number; the real part in
`knapA1129` is the same number because a real character takes the values
`0`, `1`, `-1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_cast1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1) (n : ℕ) :
    ((knapA1129 χ₁ n : ℝ) : ℂ) = ∑ d ∈ n.divisors, χ₁ ((d : ℕ) : ZMod m) := by
  unfold knapA1129
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]

/-- Vertical decay of `Γ` in the strip `1/2 ≤ Re ≤ 3/2`, for both signs of the
ordinate, from `norm_Gamma_le_PL` and `Γ(conj s) = conj (Γ s)`:
`‖Γ(σ + it)‖ ≤ √(2π) (‖σ + it‖ + 1) exp (-π |t| / 2)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem norm_Gamma_vertical_le1129 {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 2) (t : ℝ) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * |t| / 2)) := by
  have hbase : ∀ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * u / 2)) := by
    intro u
    have hPL := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL
      (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simpa using h1) (by simpa using h2)
    have him : (((σ : ℂ) + (u : ℂ) * Complex.I)).im = u := by simp
    rw [him] at hPL
    have hle : ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1 := by
      simpa using norm_add_le ((σ : ℂ) + (u : ℂ) * Complex.I) 1
    have h0 : 0 ≤ Real.exp (-(π * u / 2)) := (Real.exp_pos _).le
    calc ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ Real.sqrt (2 * π) * ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ *
            Real.exp (-(π * u / 2)) := hPL
      _ ≤ Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
            Real.exp (-(π * u / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  rcases le_or_gt (0 : ℝ) t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hbase t
  · have hstar : star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (σ : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e1 : Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) =
        star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      calc Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)
          = Complex.Gamma (star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by rw [hstar]
        _ = star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) :=
            Complex.Gamma_conj _
    have hnorm : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ =
        ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ := by
      rw [← hstar, norm_star]
    rw [e1, norm_star, abs_of_neg ht, hnorm]
    exact hbase (-t)

/-- `t ↦ exp (-(a |t|))` is integrable on `ℝ` for `a > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem integrable_exp_neg_abs1129 {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(a * |t|))) := by
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)).congr_fun ?_
      measurableSet_Ioi
    intro t ht
    show Real.exp ((-a) * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonneg (le_of_lt ht)]
    congr 1
    ring
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha (0 : ℝ)).congr_fun ?_ measurableSet_Iic
    intro t ht
    show Real.exp (a * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonpos ht]
    congr 1
    ring
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-- `Γ` on the vertical line `Re = τ + k` with `1/2 ≤ τ ≤ 3/2`: the strip bound
carried up `k` steps by `Γ(w) = (w - 1) Γ(w - 1)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem Gamma_vertical_shift_bound1129 (k : ℕ) {τ : ℝ} (h1 : 1 / 2 ≤ τ) (h2 : τ ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
  induction k with
  | zero =>
      refine ⟨Real.sqrt (2 * π), Real.sqrt_pos.mpr (by positivity), fun t => ?_⟩
      have hb : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤ 2 + |t| := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(τ : ℂ)‖ = τ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        linarith
      have h0 : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ + 1 ≤ 3 + |t| := by linarith
      have he : 0 ≤ Real.exp (-(π * |t| / 2)) := (Real.exp_pos _).le
      have hstep := norm_Gamma_vertical_le1129 h1 h2 t
      simp only [Nat.cast_zero, add_zero] at *
      refine hstep.trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _))
        he).trans_eq ?_
      ring
  | succ k ih =>
      obtain ⟨C, hC, hCb⟩ := ih
      refine ⟨C * ((k : ℝ) + 2), by positivity, fun t => ?_⟩
      have harg : (((τ + ((k + 1) : ℕ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) =
          (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) + 1 := by push_cast; ring
      have hne : (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith
      rw [harg, Complex.Gamma_add_one _ hne, norm_mul]
      have hnb : ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤
          ((k : ℝ) + 2) * (3 + |t|) := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(((τ + k : ℝ)) : ℂ)‖ = τ + k := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_pos (by linarith)
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        nlinarith [abs_nonneg t, h2, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have hsecond : 0 ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
        have := hC.le
        positivity
      calc ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
          ≤ ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_left (hCb t) (norm_nonneg _)
        _ ≤ (((k : ℝ) + 2) * (3 + |t|)) *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_right hnb hsecond
        _ ≤ (C * ((k : ℝ) + 2)) * (3 + |t|) ^ (k + 1 + 1) *
              Real.exp (-(π * |t| / 2)) := by
            have e1 : (3 + |t|) ^ (k + 1 + 1) = (3 + |t|) ^ (k + 1) * (3 + |t|) := by
              rw [pow_succ]
            rw [e1]
            exact le_of_eq (by ring)

/-- `Γ` is integrable along every vertical line with `Re ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem integrable_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  set k : ℕ := ⌊σ - 1 / 2⌋₊ with hk
  set τ : ℝ := σ - k with hτ
  have hk1 : (k : ℝ) ≤ σ - 1 / 2 := Nat.floor_le (by linarith)
  have hk2 : σ - 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 / 2 ≤ τ := by rw [hτ]; linarith
  have h2 : τ ≤ 3 / 2 := by rw [hτ]; linarith
  have hστ : (σ : ℂ) = ((τ + k : ℝ) : ℂ) := by rw [hτ]; push_cast; ring
  obtain ⟨C, hC, hb⟩ := Gamma_vertical_shift_bound1129 k h1 h2
  have hmaj : ∀ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
      (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) := by
    intro t
    rw [hστ]
    have hy : (0 : ℝ) ≤ |t| := abs_nonneg t
    have h4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have hz : (3 + |t|) ≤ ((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt h4)]
      linarith
    have hstep : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤ Real.exp |t| := by
      have h1' : 1 + |t| / ((k : ℝ) + 4) ≤ Real.exp (|t| / ((k : ℝ) + 4)) := by
        linarith [Real.add_one_le_exp (|t| / ((k : ℝ) + 4))]
      have h2' : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤
          Real.exp (|t| / ((k : ℝ) + 4)) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) h1' (k + 1)
      rw [← Real.exp_nat_mul] at h2'
      refine h2'.trans (Real.exp_le_exp.mpr ?_)
      have hlt : ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4)) ≤ |t| := by
        calc ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4))
            ≤ ((k : ℝ) + 4) * (|t| / ((k : ℝ) + 4)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = |t| := by field_simp
      push_cast
      exact hlt
    have hpow : (3 + |t|) ^ (k + 1) ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| := by
      calc (3 + |t|) ^ (k + 1)
          ≤ (((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hz (k + 1)
        _ = ((k : ℝ) + 4) ^ (k + 1) * (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) := by rw [mul_pow]
        _ ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
    have hexp2 : Real.exp |t| * Real.exp (-(π * |t| / 2)) ≤ Real.exp (-(|t| / 8)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hp := Real.pi_gt_three
      nlinarith
    calc ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
        ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := hb t
      _ ≤ C * (((k : ℝ) + 4) ^ (k + 1) * Real.exp |t|) *
            Real.exp (-(π * |t| / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C * ((k : ℝ) + 4) ^ (k + 1)) *
            (Real.exp |t| * Real.exp (-(π * |t| / 2))) := by ring
      _ ≤ (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have hcont : Continuous fun t : ℝ =>
      Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
      Complex.differentiableAt_Gamma _ (by
        intro m hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith)
    have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
      have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.differentiableAt
      have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
        h1'.mul_const Complex.I
      exact h2'.const_add (σ : ℂ)
    exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt
  have hbaseint : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(|t| / 8))) := by
    refine (integrable_exp_neg_abs1129 (by norm_num : (0 : ℝ) < 1 / 8)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    show Real.exp (-(1 / 8 * |t|)) = Real.exp (-(|t| / 8))
    congr 1
    ring
  refine MeasureTheory.Integrable.mono'
    (hbaseint.const_mul (C * ((k : ℝ) + 4) ^ (k + 1))) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hmaj t)

/-- Page 176: `a_n` is the arithmetic convolution of `χ₁` with the constant `1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_convolution1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) :
    LSeries.convolution (fun n : ℕ => χ₁ ((n : ℕ) : ZMod m)) (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
  have hone : toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    ext m'
    by_cases hm : m' = 0 <;> simp [toArithmeticFunction, ArithmeticFunction.zeta_apply, hm]
  funext n
  unfold LSeries.convolution
  rw [hone, ArithmeticFunction.coe_mul_zeta_apply, knapA_cast1129 χ₁ hq n]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  show (if d = 0 then (0 : ℂ) else χ₁ ((d : ℕ) : ZMod m)) = χ₁ ((d : ℕ) : ZMod m)
  rw [if_neg hd0]

/-- `∑ |a_n| n^{-σ}` converges for `σ > 1`: `a_n` is a convolution of bounded
sequences.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_summable1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s := by
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖χ₁ ((n : ℕ) : ZMod m)‖ ≤ 1 := by
    intro n _
    rcases knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [h]
  have hgs : LSeriesSummable (fun n => χ₁ ((n : ℕ) : ZMod m)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have h := LSeriesSummable.convolution hgs h1s
  rwa [knapA_convolution1129 χ₁ hq] at h

/-- Page 176: the Dirichlet series of `a_n` is `ζ(s) · L(s, χ₁)` for `Re s > 1`,
because `a_n` is the convolution of `χ₁` with `1`. Used for the Mellin identity.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_LSeries1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s = riemannZeta s * χ₁.LFunction s := by
  set g : ℕ → ℂ := fun n => χ₁ ((n : ℕ) : ZMod m) with hg
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ 1 := by
    intro n _
    rcases knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [hg, h]
  have hgs : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have hcoef : LSeries.convolution g (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
    rw [hg]
    exact knapA_convolution1129 χ₁ hq
  have hzeta : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
    rw [LSeries_congr (f := fun _ : ℕ => (1 : ℂ))
      (g := fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) (fun {n} hn => ?_) s,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    show (1 : ℂ) = ((ArithmeticFunction.zeta n : ℕ) : ℂ)
    rw [ArithmeticFunction.zeta_apply]
    simp [hn]
  have hL : LSeries g s = χ₁.LFunction s :=
    (DirichletCharacter.LFunction_eq_LSeries χ₁ hs).symm
  have hconv := LSeries_convolution' hgs h1s
  rw [hcoef] at hconv
  rw [hconv, hL, hzeta, mul_comm]

/-- `mellin (exp (-·)) = Γ` on `Re w > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem mellin_exp_eq_Gamma1129 {w : ℂ} (hw : 0 < w.re) :
    mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) w = Complex.Gamma w := by
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hw]

/-- `exp (-·)` is Mellin convergent on `Re = σ`, `σ > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem mellinConvergent_exp1129 {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) (σ : ℂ) := by
  have h := Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  exact mul_comm _ _

/-- `mellin (exp (-·))` is vertically integrable on `Re = σ`, `σ ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem verticalIntegrable_exp1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) σ := by
  have hfun : (fun y : ℝ => mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) (↑σ + ↑y * Complex.I))
      = fun y : ℝ => Complex.Gamma (↑σ + ↑y * Complex.I) := by
    funext y
    refine mellin_exp_eq_Gamma1129 ?_
    simp
    linarith
  unfold Complex.VerticalIntegrable
  rw [hfun]
  exact integrable_Gamma_vertical1129 hσ

/-- The Mellin inversion formula for `e^{-x}` on the line `Re = σ ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exp_eq_integral1129 {σ x : ℝ} (hσ : 1 / 2 ≤ σ) (hx : 0 < x) :
    (Real.exp (-x) : ℂ) = 1 / (2 * (π : ℂ)) *
      ∫ y : ℝ, ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  have hσ0 : 0 < σ := by linarith
  have h := mellinInv_mellin_eq σ (fun y : ℝ => (Real.exp (-y) : ℂ)) hx
    (mellinConvergent_exp1129 hσ0) (verticalIntegrable_exp1129 hσ) (by fun_prop)
  have hfun : (fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    funext y
    rw [mellin_exp_eq_Gamma1129 (by
      have : (((σ : ℂ) + (y : ℂ) * Complex.I)).re = σ := by simp
      linarith)]
  rw [← h, mellinInv]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
  rw [hfun]
  congr 1 <;> simp [mul_comm]

/-- The pointwise Mellin representation of `a_n n^{-β₁} e^{-Yn}`: the substitution
`w = (2 - β₁) + it` in the inversion formula for `e^{-·}`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem mellin_term1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {β₁ Y : ℝ}
    (hβ1 : β₁ < 1) (hY : 0 < Y) {n : ℕ} (hn : n ≠ 0) :
    ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        ((Y : ℂ) ^ (-(((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          Complex.Gamma (((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (((n : ℕ)) : ℂ) ≠ 0 := by
    have h : ((n : ℝ)) ≠ 0 := ne_of_gt hnpos
    exact_mod_cast h
  have hσ : 1 / 2 ≤ 2 - β₁ := by linarith
  have hYn : (0 : ℝ) < Y * (n : ℝ) := mul_pos hY hnpos
  have hm := exp_eq_integral1129 (σ := 2 - β₁) (x := Y * (n : ℝ)) hσ hYn
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hW
  set c : ℂ := ((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) with hc
  have hmain : ∀ t : ℝ, c * (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)) =
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
    intro t
    have hsplit : (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t))) =
        ((Y : ℂ) ^ (-(W t))) * ((((n : ℝ)) : ℂ) ^ (-(W t))) := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := Y) (b := (n : ℝ)) hY.le hnpos.le (-(W t))
      simpa using h
    have hcp : ((((n : ℝ) ^ (-β₁) : ℝ)) : ℂ) = (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) := by
      rw [Complex.ofReal_cpow hnpos.le]
      norm_num
    have hcomb : (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) * ((((n : ℝ)) : ℂ) ^ (-(W t))) =
        (((n : ℕ) : ℂ)) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← Complex.cpow_add _ _ (by simpa using hnC)]
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hc, hcp, hsplit, ← hcomb]
    ring
  have hcast : ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ)
      = c * (Real.exp (-(Y * n)) : ℂ) := by
    rw [hc]
    push_cast
    ring
  rw [hcast, hm]
  rw [show c * (1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)))
      = 1 / (2 * (π : ℂ)) * (c * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t))) by ring]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => hmain t)

/-- `t ↦ Γ(σ + it)` is continuous on the vertical line `Re = σ`, `σ ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem continuous_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Continuous fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
    Complex.differentiableAt_Gamma _ (by
      intro m hh
      have := congr_arg Complex.re hh
      simp at this
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
    have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.differentiableAt
    have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
      h1'.mul_const Complex.I
    exact h2'.const_add (σ : ℂ)
  exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt

/-- Continuity of `Y ^ (-(c + it))` in `t` for `Y > 0`, from `x ^ y = exp (log x * y)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem continuous_cpow_vertical1129 {Y β₁ : ℝ} (hY : 0 < Y) :
    Continuous fun t : ℝ =>
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  have hYc : (Y : ℂ) ≠ 0 := by simpa using hY.ne'
  have hfun : ∀ t : ℝ,
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.log (Y : ℂ) *
          (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero hYc]
  simp only [hfun]
  refine Complex.continuous_exp.comp ?_
  have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
    Complex.continuous_ofReal.mul_const Complex.I
  have h2 : Continuous fun t : ℝ =>
      (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
  exact continuous_const.mul h2.neg


set_option maxHeartbeats 1600000 in
/-- LEAF: Knapowski 1962 page 177, the identity before display (8.1). Class
MEDIUM. From `ζ(s) L(s, χ₁) = ∑ a_n n^(-s)` for `σ > 1` and the Mellin
inversion `e^(-y) = (1/2πi) ∫_(c) Γ(w) y^(-w) dw`:
`∑ a_n n^(-β₁) e^(-Yn) = (1/2πi) ∫_(2) Y^(β₁ - s) Γ(s - β₁) ζ(s) L(s, χ₁) ds`,
written with `s = 2 + it`, `ds = i dt`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_mellin_1129 : ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m)
    (β₁ Y : ℝ), χ₁ * χ₁ = 1 → β₁ < 1 → 0 < Y →
      (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
  intro m hm0 χ₁ β₁ Y hq hβ1 hY
  haveI : NeZero m := hm0
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I with hW
  set g : ℕ → ℝ → ℂ := fun n t =>
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) with hg
  -- (1) the identity term by term
  have hterm : ∀ n : ℕ, n ≠ 0 →
      (((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, g n t := by
    intro n hn
    have h := mellin_term1129 (χ₁ := χ₁) (β₁ := β₁) (Y := Y) hβ1 hY (n := n) hn
    simpa [hg, hW] using h
  have hzero : ∀ t : ℝ, g 0 t = 0 := by
    intro t; simp [hg, knapA_zero1129]
  have hterm0 : (((knapA1129 χ₁ 0 * (((0 : ℕ) : ℝ)) ^ (-β₁) * Real.exp (-(Y * ((0 : ℕ) : ℝ))) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, g 0 t := by
    simp [hzero, knapA_zero1129]
  -- (2) `a_n ≥ 0` and `a_n ≤ n`
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  -- (3) the real series is summable
  obtain ⟨K, hK⟩ : ∃ K : ℕ, -β₁ ≤ (K : ℝ) := exists_nat_ge (-β₁)
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul (K + 1) hY
  have hreal_summ : Summable (fun n : ℕ =>
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
    · exact mul_nonneg (mul_nonneg (knapA_nonneg1129 χ₁ hq n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [knapA_zero1129]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hp : (n : ℝ) ^ (-β₁) ≤ (n : ℝ) ^ K := by
          rw [← Real.rpow_natCast (n : ℝ) K]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hK
        have ha0 : 0 ≤ knapA1129 χ₁ n := knapA_nonneg1129 χ₁ hq n
        have hK0 : 0 ≤ (n : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg n) K
        have step1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ (n : ℝ) * (n : ℝ) ^ K := by
          have h1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ knapA1129 χ₁ n * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hp ha0
          have h2 : knapA1129 χ₁ n * (n : ℝ) ^ K ≤ (n : ℝ) * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right (ha_le n) hK0
          linarith
        calc knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))
            ≤ ((n : ℝ) * (n : ℝ) ^ K) * Real.exp (-(Y * n)) :=
              mul_le_mul_of_nonneg_right step1 (Real.exp_pos _).le
          _ = (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n)) := by
              rw [pow_succ]; ring
  -- (4) `∑ a_n n^(-2)` is summable, from the L-series at `s = 2`
  have hLs := knapA_summable1129 (m := m) (χ₁ := χ₁) hq (s := (2 : ℂ)) (by norm_num)
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) (2 : ℂ) n‖ =
        knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [LSeries.term, knapA_zero1129]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (knapA_nonneg1129 χ₁ hq n)]
      have h2 : ((2 : ℂ)).re = 2 := by simp
      rw [h2, Real.rpow_neg (le_of_lt hnpos), div_eq_mul_inv]
  have hb_summable : Summable (fun n : ℕ => knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) :=
    hLs.norm.congr hterm_norm
  -- (5) continuity and integrability of the integrand
  have hWcont : Continuous W := by
    have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul_const Complex.I
    have h2 : Continuous fun t : ℝ =>
        (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
    simpa [hW] using h2
  have hGcont : Continuous fun t : ℝ => Complex.Gamma (W t) := by
    have h := continuous_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hYcont : Continuous fun t : ℝ => (Y : ℂ) ^ (-(W t)) := by
    have h := continuous_cpow_vertical1129 (Y := Y) (β₁ := β₁) hY
    simpa [hW] using h
  have hcontg : ∀ n : ℕ, Continuous fun t : ℝ => g n t := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hzz : (fun t : ℝ => g 0 t) = fun _ => 0 := by
        funext t; simp [hg, knapA_zero1129]
      rw [hzz]; exact continuous_const
    · have hnc : ((n : ℕ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]; exact hn.ne'
      have hN : Continuous fun t : ℝ =>
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
        have hfun : ∀ t : ℝ,
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) =
              Complex.exp (Complex.log ((n : ℕ) : ℂ) *
                (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
          intro t
          rw [Complex.cpow_def_of_ne_zero hnc]
        simp only [hfun]
        refine Complex.continuous_exp.comp ?_
        have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
          Complex.continuous_ofReal.mul_const Complex.I
        have h2 : Continuous fun t : ℝ => ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
          h1.const_add _
        exact continuous_const.mul h2.neg
      have hshape : (fun t : ℝ => g n t) = fun t =>
          ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
            ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
              (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        funext t; simp [hg]
      rw [hshape]
      exact (hYcont.mul hGcont).mul (continuous_const.mul hN)
  have hGint : MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma (W t)) := by
    have h := integrable_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hGnorm_int : MeasureTheory.Integrable (fun t : ℝ => ‖Complex.Gamma (W t)‖) :=
    hGint.norm
  have hYnorm : ∀ t : ℝ, ‖(Y : ℂ) ^ (-(W t))‖ = Y ^ (β₁ - 2) := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    congr 1
    simp [hW]
  have hNnorm : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      ‖(((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))‖ =
        (n : ℝ) ^ (-2 : ℝ) := by
    intro n hn t
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcast : (((n : ℕ) : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    congr 1
    simp
  have hbound : ∀ (n : ℕ) (t : ℝ), ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖ := by
    intro n t
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [hg, knapA_zero1129]
    · have han : 0 ≤ knapA1129 χ₁ n := knapA_nonneg1129 χ₁ hq n
      have hgv : g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
          ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        simp [hg]
      rw [hgv]
      simp only [norm_mul, hYnorm t, hNnorm n hn.ne' t, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg han]
      refine le_of_eq ?_
      ring
  have hIntg : ∀ n : ℕ, MeasureTheory.Integrable (fun t : ℝ => g n t) := by
    intro n
    have hb : MeasureTheory.Integrable (fun t : ℝ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖) :=
      hGnorm_int.const_mul _
    refine MeasureTheory.Integrable.mono' hb ((hcontg n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    exact hbound n t
  have hint_le : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
        ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := by
    intro n
    calc ∫ t : ℝ, ‖g n t‖ ≤
          ∫ t : ℝ, (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ‖Complex.Gamma (W t)‖ :=
          MeasureTheory.integral_mono_ae (hIntg n).norm (hGnorm_int.const_mul _)
            (Filter.Eventually.of_forall fun t => hbound n t)
      _ = (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := MeasureTheory.integral_const_mul _ _
  have hSumm : Summable (fun n : ℕ => ∫ t : ℝ, ‖g n t‖) := by
    have hprod : Summable (fun n : ℕ =>
        Y ^ (β₁ - 2) * (knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ))) :=
      hb_summable.mul_left (Y ^ (β₁ - 2))
    have hbJ : Summable (fun n : ℕ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
          ∫ t : ℝ, ‖Complex.Gamma (W t)‖) := by
      refine (hprod.mul_right (∫ t : ℝ, ‖Complex.Gamma (W t)‖)).congr fun n => ?_
      ring
    exact Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun t => norm_nonneg _)
      hint_le hbJ
  -- (6) the pointwise identity
  have hpoint : ∀ t : ℝ, ∑' n : ℕ, g n t =
      knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
    intro t
    have hs : (1 : ℝ) < (2 + ((t : ℝ) : ℂ) * Complex.I).re := by simp
    have hL := knapA_LSeries1129 (m := m) (χ₁ := χ₁) hq
      (s := (2 + ((t : ℝ) : ℂ) * Complex.I)) hs
    have hsplit : ∀ n : ℕ, g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [hg, knapA_zero1129]
      · simp only [hg, Complex.cpow_neg, div_eq_mul_inv]
    have hf0 : ((fun n : ℕ => ((knapA1129 χ₁ n : ℝ) : ℂ)) 0) = 0 := by
      simp [knapA_zero1129]
    have hsum_eq : ∑' n : ℕ, (((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        riemannZeta (2 + ((t : ℝ) : ℂ) * Complex.I) *
          χ₁.LFunction (2 + ((t : ℝ) : ℂ) * Complex.I) := by
      rw [← hL, LSeries_def₀ hf0]
    rw [funext hsplit, tsum_mul_left, hsum_eq]
    have hA : (Y : ℂ) ^ (-(W t)) =
        (Y : ℂ) ^ ((β₁ : ℂ) - (2 + ((t : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    have hB : Complex.Gamma (W t) =
        Complex.Gamma ((2 + ((t : ℝ) : ℂ) * Complex.I) - (β₁ : ℂ)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hA, hB]
    unfold knapMellin1129
    ring
  -- (7) assembly
  have hchain : (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∑' n : ℕ, ∫ t : ℝ, g n t := by
    rw [Complex.ofReal_tsum]
    rw [tsum_congr fun n => ?_]
    · rw [tsum_mul_left]
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; exact hterm0
      · exact hterm n hn.ne'
  rw [hchain, MeasureTheory.integral_tsum_of_summable_integral_norm hIntg hSumm]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]


/-- LEAF: Knapowski 1962 page 177, display (8.1), "moving the line of
integration from `σ = 2` to `σ = -1/2` and using the theorem of residues".
Class HARD. In the strip the integrand has the residue
`Y^(β₁ - 1) Γ(1 - β₁) L(1, χ₁)` at `s = 1`, a removable point at `s = β₁` since
`L(β₁, χ₁) = 0`, and the residue `-Y ζ(β₁ - 1) L(β₁ - 1, χ₁)` at `s = β₁ - 1`
from the pole of `Γ` at `-1`. See DECISION 1 for `3/4 ≤ β₁`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_contour_shift_1129 : ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  sorry

/-- LEAF: Knapowski 1962 page 177, display (8.1), its error term
`O((kU)^(-1/2))`. Class HARD. With `Y = X^(-3/2)` and `X ≥ m`, the residue at
`s = β₁ - 1` and the integral on `σ = -1/2` are `O(X^(-1/2))`: it needs the
convexity bounds for `ζ` and `L(s, χ₁)` at `σ = -1/2` and on `[-1/4, 0]` from
the functional equation, and the exponential decay of `Γ`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_shifted_bound_1129 : ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  sorry

/-- Knapowski 1962 page 177, display (8.2), PROVED; it was split off as an EASY
LEAF and is proved here. The series of (8.1) converges, and by
`a_n ≤ d(n) ≤ n` its tail `n > X^2` is at most `∑_{n > X^2} n e^(-Yn) ≤ c₃₉ / X`
with `Y = X^(-3/2)`; here `c₃₉ = 14! π² / 6`, from `e^t ≥ t^14 / 14!`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_tail82_1129 : ∃ c₃₉ K : ℝ, 0 < c₃₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      χ₁ * χ₁ = 1 → 0 ≤ β₁ → ∀ X : ℝ, K ≤ X →
        Summable (fun n : ℕ =>
          knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))) ∧
        ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
            knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤
          c₃₉ / X := by
  refine ⟨(Nat.factorial 14 : ℝ) * (π ^ 2 / 6), 1, by positivity, ?_⟩
  intro m hm0 χ₁ β₁ hq hβ0 X hX
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY14 : (X ^ (-3 / 2 : ℝ)) ^ 14 * X ^ 21 = 1 := by
    rw [← Real.rpow_natCast (X ^ (-3 / 2 : ℝ)) 14, ← Real.rpow_mul hX0.le,
      ← Real.rpow_natCast X 21, ← Real.rpow_add hX0]
    norm_num
  set Y : ℝ := X ^ (-3 / 2 : ℝ) with hY
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;>
              simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hterm : ∀ n : ℕ, 0 ≤ knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ∧
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ≤
        (n : ℝ) ^ 1 * Real.exp (-Y * n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [knapA_zero1129]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp1 : (n : ℝ) ^ (-β₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hp0 : 0 ≤ (n : ℝ) ^ (-β₁) := (Real.rpow_pos_of_pos (by linarith) _).le
    have ha0 := knapA_nonneg1129 χ₁ hq n
    have he0 := Real.exp_pos (-(Y * n))
    refine ⟨by positivity, ?_⟩
    have : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ n :=
      (mul_le_of_le_one_right ha0 hp1).trans (ha_le n)
    rw [pow_one, show -Y * n = -(Y * n) by ring]
    exact mul_le_mul_of_nonneg_right this he0.le
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-Y * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 hY0
  have hfs := Summable.of_nonneg_of_le (fun n => (hterm n).1) (fun n => (hterm n).2) hsumm
  refine ⟨hfs, ?_⟩
  have hbound : ∀ n : ℕ, (if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) ≤
        (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) := by
    intro n
    split_ifs with hn
    · have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
      have h1 := (hterm n).2
      rw [pow_one, show -Y * n = -(Y * n) by ring] at h1
      refine h1.trans ?_
      have hE : 0 < Real.exp (Y * n) := Real.exp_pos _
      have hexp := Real.pow_div_factorial_le_exp (Y * n) (by positivity) 14
      have hn11 : X ^ 22 ≤ (n : ℝ) ^ 11 := by
        have := pow_le_pow_left₀ (by positivity) hn.le 11
        calc X ^ 22 = (X ^ 2) ^ 11 := by ring
          _ ≤ _ := this
      have key : X * (n : ℝ) ^ 3 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
        have h1 : (Y * n) ^ 14 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
          rw [div_le_iff₀ (by positivity)] at hexp; linarith
        have h3 : X ≤ Y ^ 14 * (n : ℝ) ^ 11 := by
          calc X = Y ^ 14 * X ^ 21 * X := by rw [hY14]; ring
            _ = Y ^ 14 * X ^ 22 := by ring
            _ ≤ Y ^ 14 * (n : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hn11 (by positivity)
        have h2 : X * (n : ℝ) ^ 3 ≤ (Y * n) ^ 14 := by
          have e : (Y * n) ^ 14 = Y ^ 14 * (n : ℝ) ^ 11 * (n : ℝ) ^ 3 := by ring
          rw [e]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
      rw [Real.exp_neg]
      have e1 : (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) =
          (Nat.factorial 14 : ℝ) / (X * (n : ℝ) ^ 2) := by field_simp
      have e2 : (n : ℝ) * (Real.exp (Y * n))⁻¹ * (X * (n : ℝ) ^ 2) =
          X * (n : ℝ) ^ 3 / Real.exp (Y * n) := by field_simp
      rw [e1, le_div_iff₀ (by positivity), e2, div_le_iff₀ hE]
      exact key
    · positivity
  have hzs : HasSum (fun n : ℕ => (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2))
      ((Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6)) := hasSum_zeta_two.mul_left _
  have hgs : Summable (fun n : ℕ => if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [(hterm n).1, le_rfl])
      hbound hzs.summable
  calc _ ≤ ∑' n : ℕ, (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hbound hgs hzs.summable
    _ = (Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6) := hzs.tsum_eq
    _ = _ := by ring

/-! ## Display (8.1) from the three analytic LEAFs -/

/-- Knapowski 1962 page 177, display (8.1) in real form, with the residue at
`s = 1` written as `Y^(β₁ - 1) Γ(1 - β₁) Re L(1, χ₁)`.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display81_1129 : Prop := ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → ∀ X : ℝ, (m : ℝ) ≤ X →
        |∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
          (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) * (χ₁.LFunction 1).re| ≤
          C * X ^ (-1 / 2 : ℝ)

/-- Display (8.1) from the Mellin identity, the contour shift and the bound of
the shifted terms. CONDITIONAL ON the three LEAFs.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display81_of_leaves1129
    (hM : type_of% @leaf_d72_mellin_1129)
    (hS : type_of% @leaf_d72_contour_shift_1129)
    (hB : type_of% @leaf_d72_shifted_bound_1129) : Display81_1129 := by
  obtain ⟨C, K, hC, hB⟩ := hB
  refine ⟨C, max K 1, hC, ?_⟩
  intro m hm0 χ₁ β₁ hK hχ hq hβ hβ1 hz X hX
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_right K 1).trans (hK.trans hX))
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have h3 := hM m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hq hβ1 hY0
  have h4 := hS m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hχ hq hβ hβ1 hz hY0
  have h5 := hB m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hχ hq hβ hβ1 X hX
  set Sg : ℝ := ∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) *
    Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) with hSg
  set r : ℝ := (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) with hr
  have hR : ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      ((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) *
        χ₁.LFunction 1 := by
    rw [hr, Complex.ofReal_mul, Complex.ofReal_cpow hY0.le, ← Complex.Gamma_ofReal]
    push_cast; ring
  have hdiff : ((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      -((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
          χ₁.LFunction ((β₁ : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
            knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I) := by
    rw [h3, h4, hR]; ring
  have hre : (((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1).re =
      Sg - r * (χ₁.LFunction 1).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hgoal : Sg - (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) *
      (χ₁.LFunction 1).re = Sg - r * (χ₁.LFunction 1).re := by rw [hr]
  rw [hgoal, ← hre]
  calc _ ≤ ‖((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [hdiff]
    _ ≤ _ := h5

/-! ## The final comparison of page 177 -/

set_option maxHeartbeats 1600000 in
/-- Knapowski 1962 page 176 from (7.2) on and page 177: (7.2) gives (2.1),
from the counting argument, the Prachar formula, display (8.1), display (8.2)
and (1.4)', the lab theorem `page_real_zero_lower1129`. The steps are those of
the print: the head of the series is at most `(kU)^(2δ₁) S`, so
`S ≫ L(1, χ₁) / δ₁ - O((kU)^(-1/2))`; with the counting argument and the
Prachar formula this gives `S e^(-c₃₆λ) ≪ S δ₁ log kU + log kU / kU`, and
dividing by `S ≥ 1` and using (1.4)' gives (2.1) with `c₇ = c₃₆`.
CONDITIONAL ON the four LEAFs named in the hypotheses and on `Display81_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display72_to_21_of_display81_1129
    (hC : type_of% @leaf_d72_count_1129)
    (hP : type_of% @leaf_d72_prachar362_1129)
    (h81 : Display81_1129)
    (hT : type_of% @leaf_d72_tail82_1129) :
    type_of% @leaf_knapowski_display72_to_21_1129 := by
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  obtain ⟨K₁, hK₁⟩ := hC a b ha hab
  obtain ⟨C₂, c₃₇, hC₂, hPr⟩ := hP
  obtain ⟨C₃, K₃, hC₃, h81⟩ := h81
  obtain ⟨c₃₉, K₆, hc₃₉, hTl⟩ := hT
  obtain ⟨c₅, hc₅, hpage⟩ := page_real_zero_lower1129
  have ha0 : 0 < a := by linarith
  have hA0 : 0 ≤ 2 * ((b + 2) / a) := by
    have : 0 < b + 2 := by linarith
    positivity
  have hD0 : 0 ≤ c₃₉ + C₃ := by linarith
  have hcoef0 : 0 ≤ 4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅ := by
    have : 0 < b + 2 := by linarith
    have : 0 < Real.exp 2 := Real.exp_pos 2
    positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * ((b + 2) / a) *
      (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; nlinarith [mul_nonneg hA0 hcoef0]
  refine ⟨min (1 / 4) (1 / M), c₃₆, max (max K₁ K₃) (max K₆ 3),
    lt_min (by norm_num) (by positivity), hc₃₆, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hKX : max (max K₁ K₃) (max K₆ 3) ≤ X := hK.trans hX
  have hm3 : (3 : ℝ) ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hX3 : (3 : ℝ) ≤ X := hm3.trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam
  have hδ : 0 < 1 - β₁ := by linarith
  have hc₆0 : 0 < min (1 / 4 : ℝ) (1 / M) := lt_min (by norm_num) (by positivity)
  have he0 : 0 < Real.exp (-(c₃₆ * lam)) := Real.exp_pos _
  have he1 : Real.exp (-(c₃₆ * lam)) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(c₃₆ * lam) < 0 by
      have := mul_pos hc₃₆ hlam0; linarith)
    rwa [Real.exp_zero] at h
  have hc₆e : min (1 / 4) (1 / M) * Real.exp (-(c₃₆ * lam)) < 1 / 4 := by
    have h1 := min_le_left (1 / 4 : ℝ) (1 / M)
    nlinarith
  -- the case `β₁ < 3/4`, not in the print: there `δ₁ log X > 1/4`
  by_cases hβ : β₁ < 3 / 4
  · have : 1 / 4 < (1 - β₁) * Real.log X := by nlinarith
    linarith
  push Not at hβ
  -- the case `δ₁ log X ≥ 1`: (2.1) at once
  by_cases hsmall : 1 ≤ (1 - β₁) * Real.log X
  · linarith
  push Not at hsmall
  -- main case, as printed
  suffices key : Real.exp (-(c₃₆ * lam)) < M * ((1 - β₁) * Real.log X) by
    calc min (1 / 4) (1 / M) * Real.exp (-(c₃₆ * lam))
        ≤ 1 / M * Real.exp (-(c₃₆ * lam)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) he0.le
      _ < 1 / M * (M * ((1 - β₁) * Real.log X)) :=
          mul_lt_mul_of_pos_left key (by positivity)
      _ = (1 - β₁) * Real.log X := by field_simp
  have hK₁X : K₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hKX
  have hK₃m : K₃ ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK₆X : K₆ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hKX
  set L : ℝ := Real.log X with hL
  have hL0 : 0 ≤ L := by linarith
  set ℓ : ℝ := (χ₁.LFunction 1).re with hℓ
  -- the sum `S` and `S ≥ a_1 = 1`
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ₁ n / n with hSdef
  have hS1 : 1 ≤ S := by
    have h1mem : 1 ∈ Finset.Icc 1 ⌊X ^ 2⌋₊ := by
      rw [Finset.mem_Icc]; refine ⟨le_rfl, Nat.le_floor ?_⟩; push_cast; nlinarith
    have := Finset.single_le_sum (f := fun n : ℕ => knapA1129 χ₁ n / n)
      (fun n _ => div_nonneg (knapA_nonneg1129 χ₁ hq n) (Nat.cast_nonneg n)) h1mem
    simpa [knapA_one1129] using this
  have hS0 : 0 < S := by linarith
  -- the counting argument
  set T : ℝ := ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n with hTdef
  have hcount : S * posPrimePowSum1129 χ₁ a b X ≤ 2 * ((b + 2) / a) * T :=
    hK₁ m hm0 χ₁ hq X hK₁X
  have hSe : S * Real.exp (-(c₃₆ * lam)) < 2 * ((b + 2) / a) * T :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hs hS0) hcount
  -- the Prachar formula at `x₁ = X^(b+2)` and `x₀ = ⌈X^a⌉ - 1`
  have hX5 : (243 : ℝ) ≤ X ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hX3 5
    norm_num at this; linarith
  have hX5e : Real.exp 2 ≤ X ^ 5 := by
    have h9 : Real.exp 2 ≤ 9 := by
      have h := Real.exp_one_lt_d9
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith [Real.exp_pos 1]
    linarith
  have hErr : ∀ x : ℝ, X ^ 5 ≤ x →
      C₂ * m * Real.log x / Real.sqrt x ≤ 5 * C₂ * L / X := by
    intro x hx
    have h1 : Real.log x / Real.sqrt x ≤ Real.log (X ^ 5) / Real.sqrt (X ^ 5) :=
      Real.log_div_sqrt_antitoneOn (Set.mem_Ici.mpr hX5e) (Set.mem_Ici.mpr (hX5e.trans hx)) hx
    have hsq : X ^ 2 ≤ Real.sqrt (X ^ 5) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : X ^ 4 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
      have e : (X ^ 2) ^ 2 = X ^ 4 := by ring
      linarith
    have h2 : Real.log (X ^ 5) / Real.sqrt (X ^ 5) ≤ 5 * L / X ^ 2 := by
      rw [Real.log_pow]; push_cast
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hsq
    have hlx : 0 ≤ Real.log x / Real.sqrt x :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    have hmX : (m : ℝ) ≤ X := hX
    calc C₂ * m * Real.log x / Real.sqrt x = (C₂ * m) * (Real.log x / Real.sqrt x) := by ring
      _ ≤ (C₂ * X) * (5 * L / X ^ 2) :=
          mul_le_mul (by gcongr) (h1.trans h2) hlx (by positivity)
      _ = 5 * C₂ * L / X := by field_simp
  have hc1 : 0 < ⌈X ^ a⌉₊ := Nat.lt_ceil.mpr (by norm_num; positivity)
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, ⌈X ^ a⌉₊ = c' + 1 := ⟨⌈X ^ a⌉₊ - 1, by omega⟩
  have hc'up : (c' : ℝ) < X ^ a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X ^ a by positivity)
    rw [hc'] at this; push_cast at this; linarith
  have hX6 : X ^ (6 : ℝ) = X ^ (6 : ℕ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hXa6 : X ^ (6 : ℕ) ≤ X ^ a := by
    rw [← hX6]; exact Real.rpow_le_rpow_of_exponent_le hX1 ha
  have hX65 : X ^ 5 + 1 ≤ X ^ 6 := by
    have : X ^ 6 = X * X ^ 5 := by ring
    nlinarith
  have hc'lo : X ^ 5 ≤ (c' : ℝ) := by
    have := Nat.le_ceil (X ^ a); rw [hc'] at this; push_cast at this; linarith
  have hab2 : X ^ a ≤ X ^ (b + 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hx₁ : X ^ 5 ≤ X ^ (b + 2) := by linarith
  have hlog₁ : Real.log (X ^ (b + 2)) = (b + 2) * L := Real.log_rpow hX0 _
  have hreF : ∀ x : ℝ, (χ₁.LFunction 1 * ((Real.log x + c₃₇ : ℝ) : ℂ) +
      deriv χ₁.LFunction 1).re = ℓ * (Real.log x + c₃₇) + (deriv χ₁.LFunction 1).re := by
    intro x; rw [Complex.add_re, Complex.re_mul_ofReal]
  have hF₁ := hPr m hm0 χ₁ hχ₁ hq (X ^ (b + 2)) (by linarith)
  have hF₀ := hPr m hm0 χ₁ hχ₁ hq (c' : ℝ) (by linarith)
  rw [Nat.floor_natCast] at hF₀
  rw [hreF] at hF₁ hF₀
  have hE₁ := hErr _ hx₁
  have hE₀ := hErr _ hc'lo
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n =
      ∑ n ∈ Finset.Icc 1 c', knapA1129 χ₁ n / n + T := by
    have hN : c' ≤ ⌊X ^ (b + 2)⌋₊ := Nat.le_floor (by linarith)
    have e1 : ∀ N : ℕ, Finset.Icc 1 N = Finset.Ioc 0 N := fun N =>
      Finset.Icc_add_one_left_eq_Ioc 0 N
    rw [hTdef, hc', e1, e1, Finset.Icc_add_one_left_eq_Ioc]
    exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hN).symm
  have hΔ0 : Real.log c' ≤ Real.log (X ^ (b + 2)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlc0 : 0 ≤ Real.log c' := Real.log_nonneg (by linarith)
  have hT_le : T ≤ max ℓ 0 * ((b + 2) * L) + 10 * C₂ * L / X := by
    have h1 := (abs_le.mp hF₁).2
    have h0 := (abs_le.mp hF₀).1
    have hΔ : ℓ * (Real.log (X ^ (b + 2)) - Real.log c') ≤ max ℓ 0 * ((b + 2) * L) := by
      calc ℓ * (Real.log (X ^ (b + 2)) - Real.log c')
          ≤ max ℓ 0 * (Real.log (X ^ (b + 2)) - Real.log c') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max ℓ 0 * ((b + 2) * L) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    have hT' : T = ∑ n ∈ Finset.Icc 1 ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n -
        ∑ n ∈ Finset.Icc 1 c', knapA1129 χ₁ n / n := by rw [hsplit]; ring
    rw [hT']
    generalize (∑ n ∈ Finset.Icc 1 ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / (n : ℝ)) = F₁ at h1 ⊢
    generalize (∑ n ∈ Finset.Icc 1 c', knapA1129 χ₁ n / (n : ℝ)) = F₀ at h0 ⊢
    generalize C₂ * (m : ℝ) * Real.log (X ^ (b + 2)) / Real.sqrt (X ^ (b + 2)) = e₁ at h1 hE₁
    generalize C₂ * (m : ℝ) * Real.log (c' : ℝ) / Real.sqrt (c' : ℝ) = e₀ at h0 hE₀
    generalize Real.log (X ^ (b + 2)) = l₁ at h1 hΔ
    generalize Real.log (c' : ℝ) = l₀ at h0 hΔ
    generalize (deriv χ₁.LFunction 1).re = R at h1 h0
    generalize max ℓ 0 * ((b + 2) * L) = W at hΔ ⊢
    have e10 : 10 * C₂ * L / X = 5 * C₂ * L / X + 5 * C₂ * L / X := by ring
    rw [e10]
    generalize 5 * C₂ * L / X = V at hE₁ hE₀ ⊢
    have hm1 : ℓ * (l₁ + c₃₇) + R - (ℓ * (l₀ + c₃₇) + R) = ℓ * (l₁ - l₀) := by ring
    linarith
  -- display (8.1) and display (8.2)
  have h81i := h81 m hm0 χ₁ β₁ hK₃m hχ₁ hq hβ hβ1 hz X hX
  obtain ⟨hsum, htail⟩ := hTl m hm0 χ₁ β₁ hq (by linarith) X hK₆X
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY1 : X ^ (-3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  set f : ℕ → ℝ := fun n =>
    knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) with hf
  set g : ℕ → ℝ := fun n => if X ^ 2 < (n : ℝ) then f n else 0 with hg
  set h : ℕ → ℝ := fun n => if X ^ 2 < (n : ℝ) then 0 else f n with hh
  have htail' : ∑' n, g n ≤ c₃₉ / X := htail
  have hhs : HasSum h (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n) := by
    have hfh : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n = ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, h n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hnX : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn.2
      simp [hh, not_lt.mpr hnX]
    rw [hfh]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hn | hn
    · have : n = 0 := by omega
      subst this; simp [hh, hf, knapA_zero1129]
    · have : X ^ 2 < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
      simp [hh, this]
  have hgs : Summable g := (hsum.sub hhs.summable).congr (fun n => by
    simp only [hg, hh]; split_ifs <;> ring)
  have hsplit2 : ∑' n, f n = ∑' n, g n + ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n := by
    have := hgs.hasSum.add hhs
    have hfe : (fun n => g n + h n) = f := by
      funext n; simp only [hg, hh]; split_ifs <;> ring
    rw [hfe] at this
    exact this.tsum_eq
  have hhead : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n ≤ S * Real.exp 2 := by
    rw [hSdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < n := by linarith
    have hnX : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn.2
    have ha0 := knapA_nonneg1129 χ₁ hq n
    have hexp1 : Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow : (n : ℝ) ^ (-β₁) = (n : ℝ) ^ (1 - β₁) * (n : ℝ)⁻¹ := by
      have e : -β₁ = (1 - β₁) + (-1) := by ring
      rw [e, Real.rpow_add hn0, Real.rpow_neg_one]
    have hpowδ : (n : ℝ) ^ (1 - β₁) ≤ Real.exp 2 := by
      calc (n : ℝ) ^ (1 - β₁) ≤ (X ^ 2) ^ (1 - β₁) := Real.rpow_le_rpow hn0.le hnX hδ.le
        _ = Real.exp (2 * ((1 - β₁) * L)) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]; congr 1; push_cast; ring
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by nlinarith)
    have hp0 : 0 ≤ (n : ℝ) ^ (-β₁) := (Real.rpow_pos_of_pos hn0 _).le
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
    calc f n = knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) := rfl
      _ ≤ knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) := mul_le_of_le_one_right (mul_nonneg ha0 hp0) hexp1
      _ = knapA1129 χ₁ n * (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β₁) := by rw [hpow]; ring
      _ ≤ knapA1129 χ₁ n * (n : ℝ)⁻¹ * Real.exp 2 :=
          mul_le_mul_of_nonneg_left hpowδ (mul_nonneg ha0 hinv)
      _ = knapA1129 χ₁ n / n * Real.exp 2 := by ring
  have hXh1 : X ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hXh0 : 0 ≤ X ^ (-1 / 2 : ℝ) := (Real.rpow_pos_of_pos hX0 _).le
  have hXinv : 1 / X ≤ X ^ (-1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hX1 (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hc39 : c₃₉ / X ≤ c₃₉ * X ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hXinv hc₃₉.le
  have hW : (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) * ℓ ≤
      S * Real.exp 2 + (c₃₉ + C₃) * X ^ (-1 / 2 : ℝ) := by
    have := (abs_le.mp h81i).1
    have hsf : ∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) *
        Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) = ∑' n, f n := rfl
    rw [hsf] at this
    linarith [hsplit2, htail', hhead, hc39]
  have hW2 : S * Real.exp 2 + (c₃₉ + C₃) * X ^ (-1 / 2 : ℝ) ≤
      (Real.exp 2 + (c₃₉ + C₃)) * S := by
    have h1 : (c₃₉ + C₃) * X ^ (-1 / 2 : ℝ) ≤ (c₃₉ + C₃) * 1 :=
      mul_le_mul_of_nonneg_left hXh1 hD0
    have h2 : (c₃₉ + C₃) * 1 ≤ (c₃₉ + C₃) * S := mul_le_mul_of_nonneg_left hS1 hD0
    nlinarith
  have hℓp : max ℓ 0 ≤ 4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) := by
    have hWpos : 0 ≤ (Real.exp 2 + (c₃₉ + C₃)) * S :=
      mul_nonneg (by linarith [Real.exp_pos 2]) hS0.le
    rcases le_or_gt ℓ 0 with hl | hl
    · rw [max_eq_right hl]; positivity
    · rw [max_eq_left hl.le]
      have hG := gamma_lower1129 hδ (by linarith)
      have hYb : 1 ≤ (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hY0 hY1 (by linarith)
      have h1 : 3 / (4 * (1 - β₁)) * ℓ ≤ (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) *
          Real.Gamma (1 - β₁) * ℓ := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        calc 3 / (4 * (1 - β₁)) = 1 * (3 / (4 * (1 - β₁))) := by ring
          _ ≤ (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) :=
              mul_le_mul hYb hG (by positivity) (by linarith)
      have h2 : 3 / (4 * (1 - β₁)) * ℓ ≤ (Real.exp 2 + (c₃₉ + C₃)) * S :=
        (h1.trans hW).trans hW2
      calc ℓ = 4 / 3 * (1 - β₁) * (3 / (4 * (1 - β₁)) * ℓ) := by field_simp
        _ ≤ 4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  -- (1.4)': `1 / X ≤ δ₁ / c₅`
  have hδX : 1 / X ≤ (1 - β₁) / c₅ := by
    have h1 : c₅ / (m : ℝ) ≤ 1 - β₁ := hpage m hm0 χ₁ β₁ hχ₁ hβ1 hz
    have hm0' : (0 : ℝ) < m := by linarith
    have h2 : c₅ / X ≤ c₅ / m := div_le_div_of_nonneg_left hc₅.le hm0' hX
    have h3 := h2.trans h1
    rw [div_le_iff₀ hX0] at h3
    rw [div_le_div_iff₀ hX0 hc₅]; linarith
  have hu0 : 0 ≤ (1 - β₁) * L := mul_nonneg hδ.le hL0
  have hE10 : 10 * C₂ * L / X ≤ 10 * C₂ / c₅ * S * ((1 - β₁) * L) := by
    have hk0 : 0 ≤ 10 * C₂ / c₅ := by positivity
    calc 10 * C₂ * L / X = (10 * C₂ * L) * (1 / X) := by ring
      _ ≤ (10 * C₂ * L) * ((1 - β₁) / c₅) :=
          mul_le_mul_of_nonneg_left hδX (by positivity)
      _ = 10 * C₂ / c₅ * 1 * ((1 - β₁) * L) := by field_simp
      _ ≤ 10 * C₂ / c₅ * S * ((1 - β₁) * L) := by
          apply mul_le_mul_of_nonneg_right _ hu0
          exact mul_le_mul_of_nonneg_left hS1 hk0
  have hT_le2 : T ≤ (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) * S *
      ((1 - β₁) * L) := by
    have hbL : 0 ≤ (b + 2) * L := mul_nonneg (by linarith) hL0
    have h1 : max ℓ 0 * ((b + 2) * L) ≤
        4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) * ((b + 2) * L) :=
      mul_le_mul_of_nonneg_right hℓp hbL
    have e : 4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) * ((b + 2) * L) +
        10 * C₂ / c₅ * S * ((1 - β₁) * L) =
        (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) * S *
          ((1 - β₁) * L) := by ring
    linarith [h1, hE10, hT_le]
  have hfin : S * Real.exp (-(c₃₆ * lam)) < S * (M * ((1 - β₁) * L)) := by
    have h1 := mul_le_mul_of_nonneg_left hT_le2 hA0
    have hSu : 0 ≤ S * ((1 - β₁) * L) := mul_nonneg hS0.le hu0
    have e : S * ((2 * ((b + 2) / a) *
        (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) + 1) * ((1 - β₁) * L)) =
        2 * ((b + 2) / a) * ((4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) *
          S * ((1 - β₁) * L)) + S * ((1 - β₁) * L) := by ring
    rw [hMdef, e]
    linarith [hSe, h1, hSu]
  exact lt_of_mul_lt_mul_left hfin hS0.le

/-- Knapowski 1962 page 176 from (7.2) on and page 177: the LEAF
`leaf_knapowski_display72_to_21_1129` from the six LEAFs of this file.
CONDITIONAL ON `leaf_d72_count_1129`, `leaf_d72_prachar362_1129`,
`leaf_d72_mellin_1129`, `leaf_d72_contour_shift_1129`,
`leaf_d72_shifted_bound_1129` and `leaf_d72_tail82_1129`; the conclusion is
`type_of%` of the parent LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display72_to_21_of_split1129
    (hC : type_of% @leaf_d72_count_1129)
    (hP : type_of% @leaf_d72_prachar362_1129)
    (hM : type_of% @leaf_d72_mellin_1129)
    (hS : type_of% @leaf_d72_contour_shift_1129)
    (hB : type_of% @leaf_d72_shifted_bound_1129)
    (hT : type_of% @leaf_d72_tail82_1129) :
    type_of% @leaf_knapowski_display72_to_21_1129 :=
  knapowski_display72_to_21_of_display81_1129 hC hP (display81_of_leaves1129 hM hS hB) hT

/-- The LEAF `leaf_knapowski_display72_to_21_1129` from the five LEAFs of this
file that remain open, display (8.2) being PROVED as `leaf_d72_tail82_1129`.
CONDITIONAL ON `leaf_d72_count_1129`, `leaf_d72_prachar362_1129`,
`leaf_d72_mellin_1129`, `leaf_d72_contour_shift_1129` and
`leaf_d72_shifted_bound_1129`; the conclusion is `type_of%` of the parent LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display72_to_21_of_five1129
    (hC : type_of% @leaf_d72_count_1129)
    (hP : type_of% @leaf_d72_prachar362_1129)
    (hM : type_of% @leaf_d72_mellin_1129)
    (hS : type_of% @leaf_d72_contour_shift_1129)
    (hB : type_of% @leaf_d72_shifted_bound_1129) :
    type_of% @leaf_knapowski_display72_to_21_1129 :=
  knapowski_display72_to_21_of_split1129 hC hP hM hS hB leaf_d72_tail82_1129

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

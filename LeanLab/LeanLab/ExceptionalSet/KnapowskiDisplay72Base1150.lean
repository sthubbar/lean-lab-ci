import LeanLab.ExceptionalSet.KnapowskiSplit1129
import LeanLab.PNTSieve.MertensLower
import LeanLab.Linnik1951.Mellin473
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Base file for closing the sealed leaf `leaf_knapowski_display72_to_21_1129`
of `KnapowskiSections78_1129.lean` without a circular import. The proved route
in `SPLIT_knapowski_display72_1129.lean` and
`SPLIT_KnapowskiSections78_1129_814.lean` sits above the sealed file in the
import order, so the sealed file cannot cite it. This file carries the same
proved material one step lower. It contains no new mathematics, no new sorry,
and no statement of an existing declaration. The only new definition is a
definitionally equal copy of `posPrimePowSum1129`, needed because the leaf
statement mentions it. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

open scoped Classical in
/-- The prime power sum of Knapowski display (7.2), page 176. This is a
definitionally equal copy of the sealed definition `posPrimePowSum1129` in
`KnapowskiSections78_1129.lean`, so the route leaves below can be stated with
it and the sealed leaf can be closed without a circular import. The two
definitions have the same body, so they are interchangeable by `rfl`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ)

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

/-! The count leaf. The proof is the in-tree development
`LeanLab.ExceptionalSet.Task752.leaf_d72_count_1129_proved`, transplanted here
because that module imports this one. -/
section CountLeaf752

open scoped ComplexOrder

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
  classical
  intro a b ha hab
  refine ⟨2, ?_⟩
  intro m _ χ hχ X hX
  have hχ2 : χ ^ 2 = 1 := by rwa [pow_two]
  have coefficient_le_mul_prime_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
      (hχq : χ (p ^ k : ℕ) = 1) : knapA1129 χ n ≤ knapA1129 χ (n * p ^ k) := by
    have hr (u : ℕ) : (χ.zetaMul u).re = knapA1129 χ u := by
      rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
    have hmul {u v : ℕ} (hcop : u.Coprime v) :
        knapA1129 χ (u * v) = knapA1129 χ u * knapA1129 χ v := by
      rw [← hr, ← hr, ← hr, χ.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
        ← (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).2, zero_mul, sub_zero]
    have hval := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (p : ZMod m)
    let r := (χ (p : ZMod m)).re
    have hcast : (r : ℂ) = χ (p : ZMod m) := by
      rcases hval with h | h | h <;> simp [r, h]
    have hpow (i : ℕ) : (χ (p ^ i : ℕ)).re = r ^ i := by
      rw [Nat.cast_pow, map_pow, ← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hlocal (j : ℕ) :
        knapA1129 χ (p ^ j) = ∑ i ∈ Finset.range (j + 1), r ^ i := by
      rw [knapA1129, Nat.sum_divisors_prime_pow hp]
      exact Finset.sum_congr rfl (fun i _ => hpow i)
    have hk : r ^ k = 1 := by
      rw [← hpow, hχq, Complex.one_re]
    have hhead (u : ℕ) : 0 ≤ ∑ i ∈ Finset.range u, r ^ i := by
      rcases hval with h | h | h
      · simp only [r, h, Complex.zero_re]; positivity
      · simp only [r, h, Complex.one_re, one_pow]; positivity
      · simp only [r, h, Complex.neg_re, Complex.one_re, neg_one_geom_sum]
        split <;> norm_num
    let j := n.factorization p
    let u := n / p ^ j
    have hfac : p ^ j * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop (i : ℕ) : (p ^ i).Coprime u := (Nat.coprime_ordCompl hp hn).pow_left _
    have hlocal_le : knapA1129 χ (p ^ j) ≤ knapA1129 χ (p ^ (j + k)) := by
      rw [hlocal, hlocal, show j + k + 1 = k + (j + 1) by omega,
        Finset.sum_range_add (fun i : ℕ => r ^ i) k (j + 1)]
      simp only [pow_add, hk, one_mul]
      exact le_add_of_nonneg_left (hhead k)
    calc
      _ = knapA1129 χ (p ^ j) * knapA1129 χ u := by rw [← hmul (hcop j), hfac]
      _ ≤ knapA1129 χ (p ^ (j + k)) * knapA1129 χ u :=
        mul_le_mul_of_nonneg_right hlocal_le (by
          rw [← hr]
          exact (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).1)
      _ = _ := by rw [← hmul (hcop (j + k)), pow_add, mul_right_comm, hfac]
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  -- Group prime powers by their prime base and retain the least eligible power.
  let powers := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun q : ℕ => IsPrimePow q ∧ χ (q : ZMod m) = 1)
  let primes := powers.image Nat.minFac
  let powersOf (p : ℕ) := powers.filter (fun q => q.minFac = p)
  have hnonempty (p : ℕ) (hp : p ∈ primes) : (powersOf p).Nonempty := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  let first (p : ℕ) := if hp : p ∈ primes then (powersOf p).min' (hnonempty p hp) else 1
  have hfirst (p : ℕ) (hp : p ∈ primes) : first p ∈ powersOf p := by
    simp only [first, dite_eq_left hp]
    exact Finset.min'_mem _ _
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.minFac_prime ((Finset.mem_filter.mp hq).2.1.ne_one)
  have hpower (p q : ℕ) (hq : q ∈ powersOf p) : p ^ q.factorization p = q := by
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    rw [← hmin]
    exact (Finset.mem_filter.mp hq).2.1.minFac_pow_factorization_eq
  have hbounds {q : ℕ} (hq : q ∈ powers) : X ^ a ≤ (q : ℝ) ∧ (q : ℝ) ≤ X ^ b :=
    ⟨Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
  have hfirstbounds (p : ℕ) (hp : p ∈ primes) : X ^ a ≤ (first p : ℝ) ∧ (first p : ℝ) ≤ X ^ b :=
    hbounds (Finset.mem_filter.mp (hfirst p hp)).1
  have hgeometric (p : ℕ) (hp : p ∈ primes) :
      (∑ q ∈ powersOf p, 1 / (q : ℝ)) ≤ 2 * (1 / (first p : ℝ)) := by
    let e := (first p).factorization p
    have hpp := hprime p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hinv : (1 / (p : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpos : 0 < 1 / (p : ℝ) := by positivity
    have hlt : 1 / (p : ℝ) < 1 := by linarith
    have hfirstPow : p ^ e = first p := hpower p _ (hfirst p hp)
    have hweight (q : ℕ) (hq : q ∈ powersOf p) :
        (1 / (p : ℝ)) ^ q.factorization p = 1 / (q : ℝ) := by
      rw [div_pow, one_pow, ← Nat.cast_pow, hpower p q hq]
    calc
      _ ≤ ∑ k ∈ Finset.Ico e (⌊X ^ b⌋₊ + 1), (1 / (p : ℝ)) ^ k := by
        apply Finset.sum_le_sum_of_injOn (fun q => q.factorization p)
        · intro q hq r hr hEq
          exact (hpower p q hq).symm.trans
            ((congrArg (fun i : ℕ => p ^ i) hEq).trans (hpower p r hr))
        · intro k hk
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
          have hf : first p ≤ q := by
            simp only [first, dite_eq_left hp]
            exact Finset.min'_le _ _ hq
          have hlow : e ≤ q.factorization p := by
            apply (Nat.pow_le_pow_iff_right hpp.one_lt).mp
            rwa [hfirstPow, hpower p q hq]
          have hhigh : q.factorization p ≤ ⌊X ^ b⌋₊ := by
            have hbq := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
            have hle : 2 ^ q.factorization p ≤ p ^ q.factorization p :=
              Nat.pow_le_pow_left hpp.two_le _
            rw [hpower p q hq] at hle
            exact Nat.lt_two_pow_self.le.trans (hle.trans hbq)
          exact Finset.mem_Ico.mpr ⟨hlow, Nat.lt_succ_of_le hhigh⟩
        · intro q hq
          exact (hweight q hq).symm.le
        · intro k _ _
          positivity
      _ ≤ (1 / (p : ℝ)) ^ e / (1 - 1 / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one hpos.le hlt
      _ ≤ _ := by
        rw [hweight (first p) (hfirst p hp), div_le_iff₀ (sub_pos.mpr hlt)]
        have hden : 0 ≤ 1 - 2 * (1 / (p : ℝ)) := by linarith
        nlinarith [mul_nonneg (show 0 ≤ 1 / (first p : ℝ) by positivity) hden]
  have hprimeSum : posPrimePowSum1129 χ a b X ≤ 2 * ∑ p ∈ primes, 1 / (first p : ℝ) := by
    unfold posPrimePowSum1129
    change (∑ q ∈ powers, 1 / (q : ℝ)) ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)
      (t := primes) (fun q hq => Finset.mem_image_of_mem _ hq) (fun q => 1 / (q : ℝ)),
      Finset.mul_sum]
    exact Finset.sum_le_sum hgeometric
  let shorts := Finset.Icc 1 ⌊X ^ 2⌋₊
  let targets := Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊
  let pairs := shorts ×ˢ primes
  let prodValue (ip : ℕ × ℕ) := ip.1 * first ip.2
  have hmaps : (pairs : Set (ℕ × ℕ)).MapsTo prodValue targets := by
    intro ip hip
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hfa, hfb⟩ := hfirstbounds _ hp
    have hi1r : (1 : ℝ) ≤ ip.1 := by exact_mod_cast hi1
    have hi2r : (ip.1 : ℝ) ≤ X ^ (2 : ℕ) := (Nat.le_floor_iff (by positivity)).mp hi2
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    · dsimp [prodValue]
      push_cast
      exact hfa.trans (le_mul_of_one_le_left (by positivity) hi1r)
    · dsimp [prodValue]
      rw [Nat.cast_mul, Real.rpow_add hX0, Real.rpow_two, mul_comm]
      exact mul_le_mul hfb hi2r (by positivity) (by positivity)
  -- For a fixed product the base determines the short factor.
  have hcard (v : ℕ) (hv : v ∈ targets) :
      (((pairs.filter (fun ip => prodValue ip = v)).card : ℕ) : ℝ) ≤ (b + 2) / a := by
    let pairsAt := pairs.filter (fun ip => prodValue ip = v)
    let bases := pairsAt.image Prod.snd
    have hcardEq : bases.card = pairsAt.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      have hxv := (Finset.mem_filter.mp hx).2
      have hyv := (Finset.mem_filter.mp hy).2
      have hpx := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hpos : 0 < first x.2 := by
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst _ hpx)).1).2.1.pos
      apply Prod.ext
      · have heq := hxv.trans hyv.symm
        dsimp [prodValue] at heq
        rw [← he] at heq
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      · exact he
    have hbase (p : ℕ) (hp : p ∈ bases) : p ∈ primes ∧ first p ∣ v := by
      obtain ⟨ip, hi, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2, ?_⟩
      exact ⟨ip.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hi).2.symm⟩
    have hv0 : 0 < v := by
      have hv' := Nat.ceil_le.mp (Finset.mem_Icc.mp hv).1
      exact_mod_cast (show (0 : ℝ) < v from (Real.rpow_pos_of_pos hX0 _).trans_le hv')
    have hsub : bases ⊆ v.primeFactors := by
      intro p hp
      obtain ⟨hp', hd⟩ := hbase p hp
      have hpp := hprime p hp'
      refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hv0.ne'⟩
      have he : (first p).factorization p ≠ 0 := by
        intro hzero
        have hq := hpower p (first p) (hfirst p hp')
        rw [hzero, pow_zero] at hq
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst p hp')).1).2.1.ne_one hq.symm
      have hq := hpower p (first p) (hfirst p hp')
      exact (dvd_pow_self p he).trans (by rwa [hq])
    have hfdiv : (∏ p ∈ bases, first p) ∣ v := by
      calc
        (∏ p ∈ bases, first p) ∣ ∏ p ∈ bases, p ^ v.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          obtain ⟨hp', hd⟩ := hbase p hp
          have hpp := hprime p hp'
          have hq := hpower p (first p) (hfirst p hp')
          rw [← hq]
          exact Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hv0.ne').mp (by rwa [hq]))
        _ ∣ ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = v := (Nat.prod_primeFactors_pow_factorization hv0.ne').symm
    -- The product of the selected prime powers divides the fixed product.
    have hsize : X ^ (a * (bases.card : ℝ)) ≤ X ^ (b + 2) := by
      calc
        _ = ∏ p ∈ bases, X ^ a := by rw [Finset.prod_const, Real.rpow_mul hX0.le, Real.rpow_natCast]
        _ ≤ ∏ p ∈ bases, (first p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => (hfirstbounds p (hbase p hp).1).1)
        _ = ((∏ p ∈ bases, first p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (v : ℝ) := by exact_mod_cast Nat.le_of_dvd hv0 hfdiv
        _ ≤ _ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2
    rw [← hcardEq, le_div_iff₀ ha0, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hX1).mp hsize
  have hA (u : ℕ) : 0 ≤ knapA1129 χ u := knapA_nonneg1129 χ hχ u
  have hpair (ip : ℕ × ℕ) (hip : ip ∈ pairs) :
      knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) ≤
        knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) := by
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    have hu : ip.1 ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hq := hpower ip.2 (first ip.2) (hfirst ip.2 hp)
    have hχq := (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst ip.2 hp)).1).2.2
    have hmono : knapA1129 χ ip.1 ≤ knapA1129 χ (prodValue ip) := by
      dsimp [prodValue]
      rw [← hq]
      exact coefficient_le_mul_prime_pow hu (hprime _ hp) (by rwa [hq])
    rw [div_mul_div_comm, mul_one, show (ip.1 : ℝ) * (first ip.2 : ℝ) =
      (prodValue ip : ℝ) by simp [prodValue]]
    exact div_le_div_of_nonneg_right hmono (by positivity)
  have hfibers :
      (∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) ≤
        ((b + 2) / a) * ∑ v ∈ targets, knapA1129 χ v / (v : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ip =>
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hsum : (∑ ip ∈ pairs.filter (fun ip => prodValue ip = v),
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) =
      ((pairs.filter (fun ip => prodValue ip = v)).card : ℝ) * (knapA1129 χ v / (v : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun ip hip => by rw [(Finset.mem_filter.mp hip).2])
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (hcard v hv) (div_nonneg (hA v) (by positivity))
  let S := ∑ u ∈ shorts, knapA1129 χ u / (u : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun u _ => div_nonneg (hA u) (by positivity))
  change S * posPrimePowSum1129 χ a b X ≤ 2 * ((b + 2) / a) *
    ∑ v ∈ targets, knapA1129 χ v / (v : ℝ)
  calc
    _ ≤ S * (2 * ∑ p ∈ primes, 1 / (first p : ℝ)) := mul_le_mul_of_nonneg_left hprimeSum hS
    _ = 2 * ∑ ip ∈ pairs, knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) := by
      rw [mul_left_comm, Finset.sum_product]
      congr 1
      dsimp only [S]
      rw [Finset.sum_mul_sum]
    _ ≤ 2 * ∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) (by norm_num)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfibers (by norm_num)
end CountLeaf752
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


section Port752ContourShift1129

open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate

/-! Lifted from `LeanLab/ExceptionalSet/KnapowskiResidues752.lean`, another chat's
uncommitted working-tree material for this LEAF (unit Task752), statements unchanged.
The `Hurwitz`-based growth input of that file is replaced here by a Phragmen-Lindelof
bound, `contourGrowthAux1129`. -/


private theorem cpow_continuous (Y β : ℝ) (hY : 0 < Y) :
    Continuous (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))

/-- The residue at one in the shift giving display 8.1. -/
theorem knapowski_mellin_residue_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hχ : χ ≠ 1) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - 1) * knapMellin1129 χ β Y z) (𝓝[≠] 1)
      (𝓝 ((Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1)) := by
  have hG : ContinuousAt (fun z : ℂ => Gamma (z - β)) 1 := by
    apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
    intro n h
    have hr := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
  have hK := (cpow_continuous Y β hY).continuousAt (x := 1)
  have h := ((hK.continuousWithinAt.tendsto.mul hG.continuousWithinAt.tendsto).mul
    riemannZeta_residue_one).mul hL.continuousWithinAt.tendsto
  refine (show Tendsto (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z) *
      Gamma (z - β) * ((z - 1) * riemannZeta z) * χ.LFunction z)
    (𝓝[≠] 1) _ from by simpa only [mul_one] using h).congr' ?_
  exact Eventually.of_forall fun z => by unfold knapMellin1129; ring


private theorem tendsto_sub_punctured (p : ℂ) :
    Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [sub_ne_zero] using hz

private theorem gamma_rec_residue :
    Tendsto (fun w : ℂ => (w + 1) * Gamma w) (𝓝[≠] (-1)) (𝓝 (-1)) := by
  have htranslate : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    simpa only [sub_neg_eq_add] using tendsto_sub_punctured (-1)
  have hshift := tendsto_self_mul_Gamma_nhds_zero.comp htranslate
  have hden : Tendsto (fun w : ℂ => w) (𝓝[≠] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w : ℂ => (w + 1) * Gamma (w + 1) / w)
      (𝓝[≠] (-1)) (𝓝 ((1 : ℂ) / -1)) := hshift.div hden (by norm_num)
  rw [show (1 : ℂ) / -1 = -1 by norm_num] at hlim
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (-1), w ≠ 0 :=
    nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num))
  apply hlim.congr'
  filter_upwards [he] with w hw
  rw [Gamma_add_one w hw]
  field_simp

/-- The residue at beta minus one in the shift giving display 8.1. -/
theorem knapowski_mellin_residue_beta_sub_one {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - ((β : ℂ) - 1)) * knapMellin1129 χ β Y z)
      (𝓝[≠] ((β : ℂ) - 1))
      (𝓝 (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))) := by
  let p : ℂ := (β : ℂ) - 1
  have hp : p ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [p] at hr
    linarith
  have htranslate : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝[≠] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝 (p - (β : ℂ))) :=
        (tendsto_id.sub_const _).mono_left nhdsWithin_le_nhds
      rw [show p - (β : ℂ) = -1 by dsimp [p]; ring] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro he
      apply hz
      dsimp [p]
      linear_combination he
  have hG := gamma_rec_residue.comp htranslate
  have hZ : Tendsto riemannZeta (𝓝[≠] p) (𝓝 (riemannZeta p)) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] p) (𝓝 (χ.LFunction p)) :=
    (χ.differentiableAt_LFunction p (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := p)
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  have hpow : (Y : ℂ) ^ ((β : ℂ) - p) = (Y : ℂ) := by
    rw [show (β : ℂ) - p = 1 by dsimp [p]; ring, cpow_one]
  rw [hpow, mul_neg_one] at h
  refine h.congr' ?_
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, knapMellin1129]; ring


/-- At the real zero beta the Gamma pole cancels. -/
theorem knapowski_mellin_removable_beta {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (hzero : χ.LFunction (β : ℂ) = 0) :
    Tendsto (knapMellin1129 χ β Y) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * deriv χ.LFunction (β : ℂ))) := by
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hD := (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).hasDerivAt.tendsto_slope
  simp only [slope_fun_def_field, hzero, sub_zero] at hD
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hD
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 *
      riemannZeta (β : ℂ) * deriv χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z - (β : ℂ) ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
  simp only [Function.comp_apply, knapMellin1129]
  field_simp

private theorem knap_mellin_meromorphic {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β Y : ℝ) (hY : 0 < Y) (p : ℂ) :
    MeromorphicAt (knapMellin1129 χ β Y) p := by
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  have hG : MeromorphicAt (fun z : ℂ => Complex.Gamma (z - β)) p :=
    (Meromorphic.Gamma (p - β)).comp_analyticAt (g := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).meromorphicAt.mul hG).mul (meromorphicAt_zeta p)).mul
    (((DirichletCharacter.differentiable_LFunction hχ).analyticAt p).meromorphicAt)

private theorem knap_mellin_analytic_off_candidates {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (p : ℂ) (hp : -1 / 2 ≤ p.re) (hp1 : p ≠ 1) (hpβ : p ≠ (β : ℂ))
    (hpβ1 : p ≠ (β : ℂ) - 1) : AnalyticAt ℂ (knapMellin1129 χ β Y) p := by
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  let U : Set ℂ := ({z : ℂ | -2 < z.re} ∩ {0}ᶜ) ∩ {-1}ᶜ
  have hopen : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton).inter isOpen_compl_singleton
  have hgp : p - (β : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (-2 : ℝ) < (p - (β : ℂ)).re
      simp only [sub_re, ofReal_re]
      linarith
    · exact sub_ne_zero.mpr hpβ
    · intro he
      apply hpβ1
      change p - (β : ℂ) = -1 at he
      linear_combination he
  have hgOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n hn
    have hr : -2 < z.re := hz.1.1
    have hnr := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hnr
    have hn₂ : (n : ℝ) < 2 := by linarith
    have hN : n < 2 := by exact_mod_cast hn₂
    interval_cases n
    · exact hz.1.2 (by simpa using hn)
    · exact hz.2 (by simpa using hn)
  have hG := (hgOn.analyticOnNhd hopen (p - β) hgp).comp
    (f := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).mul hG).mul (analyticAt_zeta hp1)).mul
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt p)

private theorem order_ge_neg_one_of_residue {f : ℂ → ℂ} {p c : ℂ}
    (hm : MeromorphicAt f p) (hL : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 c)) :
    (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hz : MeromorphicAt (fun z : ℂ => z - p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hz.mul hm)).mp ⟨c, hL⟩
  rw [meromorphicOrderAt_mul hz hm, meromorphicOrderAt_id_sub_const] at hord
  by_cases he : meromorphicOrderAt f p = ⊤
  · simp [he]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp he
    rw [← hk] at hord ⊢
    have hi : (0 : ℤ) ≤ 1 + k := by exact_mod_cast hord
    exact_mod_cast (show (-1 : ℤ) ≤ k by omega)

private theorem knapowski_mellin_residue_beta {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - (β : ℂ)) * knapMellin1129 χ β Y z) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) := by
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] (β : ℂ)) (𝓝 (χ.LFunction (β : ℂ))) :=
    (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 * riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' <| Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply, knapMellin1129]
  ring

/-- The normalized finite rectangle identity for the contour move in display 8.1. -/
theorem knapowski_mellin_finite_contour {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y T : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1) (hY : 0 < Y) (hT : 0 < T) :
    RectangleIntegral' (knapMellin1129 χ β Y) ⟨-1 / 2, -T⟩ ⟨2, T⟩ =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1 +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)) +
        (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)) := by
  classical
  let z : ℂ := ⟨-1 / 2, -T⟩
  let w : ℂ := ⟨2, T⟩
  let F := knapMellin1129 χ β Y
  let R := Rectangle z w
  let P : Finset ℂ := {1, (β : ℂ), (β : ℂ) - 1}
  have hzwRe : z.re ≤ w.re := by norm_num [z, w]
  have hzwIm : z.im ≤ w.im := by dsimp [z, w]; linarith
  have hmem (p : ℂ) : p ∈ P ↔ p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) := by
    simp [P]
  have hp_coordinates (p : ℂ) (hp : p ∈ P) : -1 / 2 < p.re ∧ p.re < 2 ∧ p.im = 0 := by
    rcases (hmem p).mp hp with rfl | rfl | rfl
    · norm_num
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
  have hPsub : (P : Set ℂ) ⊆ R := by
    intro p hp
    obtain ⟨hreL, hreR, him⟩ := hp_coordinates p hp
    change p ∈ Rectangle z w
    rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe, Set.uIcc_of_le hzwIm]
    simp only [z, w, Set.mem_Icc]
    exact ⟨⟨hreL.le, hreR.le⟩, by rw [him]; constructor <;> linarith⟩
  have hFa (p : ℂ) (hp : p ∈ R) (hnot : p ∉ P) : AnalyticAt ℂ F p := by
    have hre : -1 / 2 ≤ p.re := by
      change p ∈ Rectangle z w at hp
      rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe] at hp
      exact hp.1.1
    have hh := fun h : p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) => hnot ((hmem p).mpr h)
    exact knap_mellin_analytic_off_candidates χ hχ β Y hβ₁ hY p hre (fun e => hh (.inl e))
      (fun e => hh (.inr (.inl e))) (fun e => hh (.inr (.inr e)))
  have hFmerom : MeromorphicOn F R := fun p _ => knap_mellin_meromorphic χ hχ β Y hY p
  have hFpos (p : ℂ) (hp : p ∈ R) (hn : p ∉ P) : 0 ≤ meromorphicOrderAt F p := by
    have ha := hFa p hp hn
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg ha.meromorphicAt).mp
      ⟨F p, ha.continuousAt.continuousWithinAt.tendsto⟩
  have hres₁ := knapowski_mellin_residue_one χ β Y hχ hβ₁ hY
  have hresβ := knapowski_mellin_residue_beta χ β Y hβ₁ hY
  have hresβ₁ := knapowski_mellin_residue_beta_sub_one χ β Y hβ₁ hY
  have hsimple : HasSimplePolesOn F R := by
    intro p hp
    by_cases hPp : p ∈ P
    · rcases (hmem p).mp hPp with rfl | rfl | rfl
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hres₁
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ₁
    · have h01 : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
      exact h01.trans (hFpos _ hp hPp)
  have hpoles (p : ℂ) (hp : p ∈ R) (hneg : meromorphicOrderAt F p < 0) : p ∈ P := by
    by_contra hnot
    exact (not_lt_of_ge (hFpos p hp hnot)) hneg
  have hborder : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt F p < 0} := by
    rw [Set.disjoint_left]
    intro p hp hneg
    obtain ⟨hreL, hreR, him⟩ :=
      hp_coordinates p (hpoles p (rectangleBorder_subset_rectangle _ _ hp) hneg)
    rcases hp with ((hp | hp) | hp) | hp
    · have hn : p.im = -T := hp.2
      linarith
    · have hn : p.re = -1 / 2 := hp.1
      linarith
    · have hn : p.im = T := hp.2
      linarith
    · have hn : p.re = 2 := hp.1
      linarith
  have hfinite : (R ∩ {p | meromorphicOrderAt F p < 0}).Finite :=
    (P : Set ℂ).toFinite.subset (fun p hp => hpoles p hp.1 hp.2)
  have hS : R ∩ {p | meromorphicOrderAt F p < 0} =
      (P : Set ℂ) ∩ {p | meromorphicOrderAt F p < 0} := by
    ext p
    exact ⟨fun h => ⟨hpoles p h.1 h.2, h.2⟩, fun h => ⟨hPsub h.1, h.2⟩⟩
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn hzwRe hzwIm hFmerom hborder hfinite hsimple]
  rw [sumResiduesIn_inter_eq_of_set_eq hS (fun p hp hneg =>
    residue_eq_zero_of_not_pole_of_meromorphicAt (hFmerom p (hPsub hp)) (not_lt.mp hneg))]
  rw [sumResiduesIn, Finset.tsum_subtype' P (fun p => residue F p)]
  have hnβ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hn1 : (1 : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hn2 : (β : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have houter : (1 : ℂ) ∉ ({(β : ℂ), (β : ℂ) - 1} : Finset ℂ) := by
    simp [hnβ.symm, hn1]
  have hinner : (β : ℂ) ∉ ({(β : ℂ) - 1} : Finset ℂ) := by simpa only [Finset.mem_singleton] using hn2
  change ∑ p ∈ ({1, (β : ℂ), (β : ℂ) - 1} : Finset ℂ), residue F p = _
  rw [Finset.sum_insert houter, Finset.sum_insert hinner, Finset.sum_singleton]
  dsimp only [F]
  rw [residue_eq_of_tendsto hres₁, residue_eq_of_tendsto hresβ, residue_eq_of_tendsto hresβ₁]
  ring


private theorem gamma_strip_high_bound (z : ℂ) (hlo : -3 / 2 ≤ z.re) (hhi : z.re ≤ 3 / 2)
    (hIm : 1 ≤ |z.im|) :
    ‖Gamma z‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |z.im|) *
      Real.exp (-((π / 2) * |z.im|)) := by
  have hbase {w : ℂ} (hleft : 1 / 2 ≤ w.re) (hright : w.re ≤ 3 / 2) :
      ‖Gamma w‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |w.im|) *
        Real.exp (-((π / 2) * |w.im|)) := by
    have h1 := LeanLab.Linnik1951.gamma_absolute_decay442 w hleft hright
    have h2 : ‖w + 1‖ ≤ 3 * (1 + |w.im|) := by
      refine (norm_le_abs_re_add_abs_im (w + 1)).trans ?_
      simp only [add_re, one_re, add_im, one_im, add_zero,
        abs_of_nonneg (by linarith : 0 ≤ w.re + 1)]
      linarith [abs_nonneg w.im]
    calc
      _ ≤ _ := h1
      _ ≤ (Real.sqrt (2 * π) * (3 * (1 + |w.im|))) * Real.exp (-(π * |w.im| / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = _ := by rw [show -(π * |w.im| / 2) = -((π / 2) * |w.im|) by ring]; ring
  have hstep {w : ℂ} (hw : w.im = z.im) : ‖Gamma w‖ ≤ ‖Gamma (w + 1)‖ := by
    have hn : 1 ≤ ‖w‖ := hIm.trans (by rw [← hw]; exact abs_im_le_norm w)
    have hne : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hn)
    rw [Gamma_add_one w hne, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hn
  by_cases h : 1 / 2 ≤ z.re
  · exact hbase h hhi
  · by_cases h' : -1 / 2 ≤ z.re
    · exact (hstep rfl).trans (by
        have H := hbase (w := z + 1) (by simp; linarith) (by simp; linarith)
        simpa using H)
    · have H := hbase (w := z + 1 + 1) (by simp; linarith) (by simp; linarith)
      exact (hstep rfl).trans ((hstep (w := z + 1) (by simp)).trans (by simpa using H))

open MeasureTheory
open scoped Real

private theorem decay_quintic_tendsto :
    Tendsto (fun T : ℝ => (1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) atTop (𝓝 0) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (π / 2) (by positivity)
  have he₂ : Tendsto (fun T : ℝ =>
      (2 : ℝ) ^ 5 * (T ^ (5 : ℝ) * Real.exp (-((π / 2) * T)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using he.const_mul ((2 : ℝ) ^ 5)
  apply squeeze_zero_norm' _ he₂
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hT0]
  calc
    _ ≤ (2 * T) ^ 5 * Real.exp (-((π / 2) * T)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

private theorem vertical_integrable_of_quintic_bound (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0 < C) (hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖f t‖ ≤ C * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hg : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))) :
    Integrable f := by
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (f := fun t : ℝ => ‖f t‖)
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hf.norm.continuousOn
  let D := max C (‖f v‖ / Real.exp (-(π / 2)))
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  apply (hg.const_mul D).mono' hf.aestronglyMeasurable
  filter_upwards with t
  change ‖f t‖ ≤ D * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))
  by_cases ht : 1 ≤ |t|
  · exact (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have htab : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hTm : Real.exp (-(π / 2)) ≤ Real.exp (-((π / 2) * |t|)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht))
        (show (0 : ℝ) ≤ π / 2 by positivity)
      linarith
    have htOne : 1 ≤ (1 + |t|) ^ 5 := one_le_pow₀ (by linarith [abs_nonneg t])
    have hLo := (div_le_iff₀ (Real.exp_pos (-(π / 2)))).1
      (le_max_right C (‖f v‖ / Real.exp (-(π / 2))))
    exact (hv htab).trans (hLo.trans
      (mul_le_mul_of_nonneg_left (hTm.trans (le_mul_of_one_le_left (Real.exp_pos _).le htOne)) hD))

private theorem knapowski_contour_of_growth {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1)
    (hY : 0 < Y) (hzero : χ.LFunction (β : ℂ) = 0)
    (hgInt : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hGrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|)))) :
    1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I) =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        - (Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I) := by
  obtain ⟨C, hC, hG⟩ := hGrowth
  let F := knapMellin1129 χ β Y
  let V := fun (σ t : ℝ) => F ((σ : ℂ) + (t : ℂ) * I)
  let H := fun T : ℝ => ∫ x : ℝ in -(1 / 2)..2, F ((x : ℂ) + (T : ℂ) * I)
  have hv (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) : Integrable (V σ) := by
    have hlo : -1 / 2 ≤ σ := hσ.elim (by intro he; rw [he]) (by intro he; rw [he]; norm_num)
    have hhi : σ ≤ 2 := hσ.elim (by intro he; rw [he]; norm_num) (by intro he; rw [he])
    have hContinuity : Continuous (V σ) := by
      apply continuous_iff_continuousAt.2
      intro t
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hs : s.re = σ := by simp [s]
      have hunique (x : ℝ) (hx₀ : -1 / 2 < x) (hx₁ : x < 2) : s ≠ (x : ℂ) := by
        intro he
        have hr : σ = x := by simpa only [hs, Complex.ofReal_re] using congrArg Complex.re he
        rcases hσ with h | h <;> linarith
      have hlast : s ≠ (β : ℂ) - 1 := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hunique (β - 1) (by linarith) (by linarith)
      have hl : ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) t := by fun_prop
      exact (knap_mellin_analytic_off_candidates χ hχ β Y hβ hY s (hs ▸ hlo)
        (by simpa using hunique 1 (by norm_num) (by norm_num))
        (hunique β (by linarith) (by linarith)) hlast).continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) hl
    apply vertical_integrable_of_quintic_bound (V σ) hContinuity C hC _ hgInt
    intro t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    simpa only [him] using hG ((σ : ℂ) + (t : ℂ) * I)
      (hre.symm ▸ hlo) (hre.symm ▸ hhi) (him.symm ▸ ht)
  have hH (T : ℝ) (hT : 1 ≤ |T|) :
      ‖H T‖ ≤ (5 / 2) * C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -(1 / 2 : ℝ)) (b := 2)
      (C := C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I)) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        simpa using hG ((x : ℂ) + (T : ℂ) * I) (by simp; simpa only [neg_div] using hx.1.le)
          (by simp; exact hx.2) (by simpa using hT))
    dsimp [H]
    convert h using 1
    norm_num
    ring
  have hM := decay_quintic_tendsto.const_mul ((5 / 2 : ℝ) * C)
  have hHT : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact hH T (hT.trans (le_abs_self _))
  have hHB : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [abs_neg] using hH (-T) (by rw [abs_neg]; exact hT.trans (le_abs_self _))
  have hV (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, V σ t) atTop (𝓝 (∫ t : ℝ, V σ t)) :=
    intervalIntegral_tendsto_integral (hv σ hσ) tendsto_neg_atTop_atBot tendsto_id
  have hR :
      Tendsto (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) atTop
        (𝓝 (1 / (2 * (π : ℂ) * I) *
          (I * (∫ t : ℝ, V 2 t) - I * (∫ t : ℝ, V (-1 / 2) t)))) := by
    have hd := (((hHB.sub hHT).add ((hV 2 (.inr rfl)).const_mul I)).sub
      ((hV (-1 / 2) (.inl rfl)).const_mul I)).const_mul (1 / (2 * (π : ℂ) * I))
    simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul,
      zero_sub, neg_zero, zero_add, H, V, neg_div] using hd
  let R := (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        + (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))
  have hRconst : (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) =ᶠ[atTop] (fun _ => R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [hzero, mul_zero, add_zero, R, F] using
      knapowski_mellin_finite_contour χ β Y T hχ hβ₀ hβ hY hT
  have heq := tendsto_nhds_unique hR (tendsto_const_nhds.congr' hRconst.symm)
  have hi : I ≠ 0 := I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let L := ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I)
  let U := ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I)
  have heq' : 1 / (2 * (π : ℂ) * I) * (I * U - I * L) = R := by
    dsimp only [R, V, F] at heq
    simpa only [U, L, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using heq
  change 1 / (2 * (π : ℂ)) * U = _ + 1 / (2 * (π : ℂ)) * L
  calc
    _ = (1 / (2 * (π : ℂ) * I)) * (I * U - I * L) + 1 / (2 * (π : ℂ)) * L := by
      field_simp
      ring
    _ = _ := by rw [heq']; dsimp [R]; ring

end Port752ContourShift1129

section Port752HurwitzEM1129

open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

/-! Lifted from `LeanLab/HelfgottMajor/SPLIT_S1_LFunction_EM2.lean`,
`SPLIT_S1_hurwitzZeta_EM2_eq.lean`, `SPLIT_S1_hurwitzZeta_EM2.lean`,
`LeanLab/ExceptionalSet/KnapowskiResidues752.lean` and
`LeanLab/Linnik1951/Burst1122LineShift.lean` (other chats' working-tree material),
statements unchanged: the two-term Euler-Maclaurin identity for `ζ(s, α)` and the
resulting strip bounds, so that the growth input of the contour shift is proved
inside this file. -/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex

variable {q : ℕ} [NeZero q]

theorem LFunction_eq_sum_Icc_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]

open MeasureTheory

lemma em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
    (hs2 : -s - 2 ≠ 0) :
    (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']
      congr 1
      ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)))
      volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: the two term Euler Maclaurin
identity for `ζ(s, α)` in the half plane of absolute convergence `Re s > 1`, `0 < α ≤ 1`:
`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
- s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`. Edwards, Riemann's Zeta Function, Chapter 6,
and Titchmarsh Section 2.1 display 2.1.5 shifted by `α`: `em2_unit` on each `[n+α, n+α+1]`,
`n ≥ N`, where `B₂({u-α}) = P(u)` on the closed interval, summed by induction, then `k → ∞`
against `hasSum_hurwitzZeta_of_one_lt_re`, using `(N+k+α)^r → 0` for `Re r < 0`. -/
theorem hurwitzZeta_EM2_eq_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 with hQdef
  set Bf : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2) with hBfdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs2).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      (((u : ℂ) - (y k : ℂ)) ^ 2 - ((u : ℂ) - (y k : ℂ)) + 1 / 6) * (u : ℂ) ^ (-s - 2)) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) - s * (s + 1) / 2 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em2_unit (hypos k) hs0 hs1 hsm hs2
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  -- the limit `k → ∞`
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have := (h1.add h2).add h3
    simp only [zero_div, mul_zero, add_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((hf.pow_const 2).sub hf).add_const _
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 2 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Set.mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) / 2 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: for `c > 0` the remainder
integral `s ↦ ∫_c^∞ B₂({u-α}) u^(-s-2) du` is analytic on `Re s > -1`. Titchmarsh Section 2.1,
after display 2.1.5: the integral converges absolutely and locally uniformly there since
`|B₂| ≤ 1/6`. In Lean the integral is the Mellin transform at `-s-1` of the bounded weight
`1_{u>c} B₂({u-α})`, which vanishes near `0`, so `mellin_differentiableAt_of_isBigO_rpow` gives
differentiability and `DifferentiableOn.analyticOnNhd` analyticity on the open half plane. -/
theorem EM2_shift_int_analyticOnNhd {α c : ℝ} (hc : 0 < c) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ)
    with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      mellin g (-s - 1) := by
    intro s
    calc (∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 1 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 1 - 1 = -s - 2 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 1 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 1) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      fun s => mellin g (-s - 1) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 1)) {s : ℂ | -1 < s.re} := by
    intro z hz
    have hz' : -1 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 1).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [Set.mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, one_re]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 1)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)


theorem norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx


end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-- Textbook integrability step for P0093 page 157: every power of the absolute value
times a two sided exponential decay is integrable on the real line. -/
theorem abs_pow_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) := by
  have hk : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ioi 0) := by
    refine hk.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hc : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|)))
      (Set.Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hn.union hp

/-- Textbook integrability step for P0093 page 157: the weight one plus absolute t to the
fifth times exp of minus delta absolute t is integrable for delta positive. -/
theorem quintic_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))) := by
  have h0 := abs_pow_exp_integrable_b1122x δ hδ 0
  have h5 := abs_pow_exp_integrable_b1122x δ hδ 5
  refine Integrable.mono' ((h0.add h5).const_mul 32) ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))).aestronglyMeasurable
  · have hx : 0 ≤ |t| := abs_nonneg t
    have hpoly : (1 + |t|) ^ 5 ≤ 32 * (|t| ^ 0 + |t| ^ 5) := by
      rcases le_total |t| 1 with h | h
      · have h32 : (1 + |t|) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have h5 : 0 ≤ |t| ^ 5 := by positivity
        rw [pow_zero]
        linarith
      · have h32 : (1 + |t|) ^ 5 ≤ (2 * |t|) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        rw [mul_pow] at h32
        rw [pow_zero]
        linarith
    have he : 0 < Real.exp (-(δ * |t|)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith

open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

private theorem hurwitz_EM2_nonreal {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1)
    {s : ℂ} (hs : -1 < s.re) (hn : s.im ≠ 0) :
    hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + ((1 + α : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 + α : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 + α : ℝ) : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * ∫ u in Ioi (1 + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  let c : ℝ := if 0 < s.im then 1 else -1
  have hc₀ : c * c = 1 := by by_cases h : 0 < s.im <;> simp [c, h]
  let z₀ : ℂ := (2 : ℂ) + (c : ℂ) * I
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | 0 < c * z.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hUcv : Convex ℝ U := by
    apply (convex_halfSpace_re_gt (-1 : ℝ)).inter
    exact (convex_Ioi (0 : ℝ)).linear_preimage (c • Complex.imCLM.toLinearMap)
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change 0 < c * s.im
    by_cases hp : 0 < s.im
    · simp [c, hp]
    · have hm := lt_of_le_of_ne (le_of_not_gt hp) hn
      simpa [c, hp] using neg_pos.mpr hm
  have hz₀ : z₀ ∈ U := by
    refine ⟨by change (-1 : ℝ) < z₀.re; norm_num [z₀], ?_⟩
    change 0 < c * z₀.im
    simp [z₀, hc₀]
  have hnU (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro he
    have hh : 0 < c * z.im := hz.2
    rw [he, one_im, mul_zero] at hh
    exact (lt_irrefl 0) hh
  let f := fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z
  let g := fun z : ℂ =>
    (α : ℂ) ^ (-z) + ((1 + α : ℝ) : ℂ) ^ (1 - z) / (z - 1) +
      ((1 + α : ℝ) : ℂ) ^ (-z) / 2 + z * ((1 + α : ℝ) : ℂ) ^ (-z - 1) / 12 -
    z * (z + 1) / 2 * ∫ u in Ioi (1 + α),
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)
  have hF : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    exact (differentiableAt_hurwitzZeta _ (hnU z hz)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    have hzR : -1 < z.re := hz.1
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hnU z hz)
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hα1 : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hI := (EM2_shift_int_analyticOnNhd (α := α) (c := 1 + α) (by positivity) z hzR).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    dsimp [g]
    fun_prop (disch := first | exact Or.inl hα0 | exact Or.inl hα1 | assumption)
  have hev : f =ᶠ[𝓝 z₀] g := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by norm_num [z₀])
    filter_upwards [hmem] with z hz
    simpa only [f, g, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add,
      Complex.ofReal_add, Complex.ofReal_one] using hurwitzZeta_EM2_eq_of_one_lt_re ha ha₁ hz 1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hUcv.isPreconnected hz₀ hev hsU


private theorem hurwitz_strip_bound {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1) {s : ℂ}
    (hsl : -1 / 2 ≤ s.re) (hsu : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖hurwitzZeta (α : UnitAddCircle) s‖ ≤ (α ^ (-2 : ℝ) + 10) * (1 + |s.im|) ^ 2 := by
  have hn : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; norm_num at him
  rw [hurwitz_EM2_nonreal ha ha₁ (by linarith) hn]
  let c := 1 + α
  let u := 1 + |s.im|
  have hC : 1 ≤ c := by dsimp [c]; linarith
  have hC2 : c ≤ 2 := by dsimp [c]; linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hU2 : u ≤ u ^ 2 := by nlinarith
  have hU3 : 1 ≤ u ^ 2 := hu.trans hU2
  have hS : ‖s‖ ≤ 2 * u := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    have h := abs_le.2 (show -2 ≤ s.re ∧ s.re ≤ 2 from ⟨by linarith, hsu⟩)
    dsimp [u]
    linarith [abs_nonneg s.im]
  have hS1 : ‖s + 1‖ ≤ 3 * u := by
    calc
      _ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      _ ≤ _ := by linarith
  have hA : ‖(α : ℂ) ^ (-s)‖ ≤ α ^ (-2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, neg_re]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by linarith)
  have hpow (v : ℂ) (hv : v.re ≤ 2) : ‖(c : ℂ) ^ v‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hC)]
    calc
      _ ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hv
      _ = c ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2 - c by linarith) (show 0 ≤ c + 2 by linarith)]
  have hden : 1 ≤ ‖s - 1‖ := him.trans (by simpa using abs_im_le_norm (s - 1))
  have hB : ‖(c : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 4 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hpow _ (by simp; linarith))
  have hC₁ : ‖(c : ℂ) ^ (-s) / 2‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    norm_num
    exact hpow (-s) (by simp; linarith)
  have hD : ‖s * (c : ℂ) ^ (-s - 1) / 12‖ ≤ u := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    have hnorm := mul_le_mul hS (hpow (-s - 1) (by simp; linarith))
      (norm_nonneg _) (mul_nonneg (by norm_num) (by linarith))
    linarith
  let r := ∫ v in Ioi c,
    (((Int.fract (v - α)) ^ 2 - Int.fract (v - α) + 1 / 6 : ℝ) : ℂ) * (v : ℂ) ^ (-s - 2)
  have hr : ‖r‖ ≤ 1 / 3 := by
    refine (norm_EM2_shift_int_le (α := α) (zero_lt_one.trans_le hC) (by linarith : -1 < s.re)).trans ?_
    have hq : c ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < 6 * (s.re + 1))).mpr
    linarith
  have hE : ‖s * (s + 1) / 2 * r‖ ≤ u ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have h0 : 0 ≤ u := by linarith
    calc
      _ ≤ ((2 * u) * (3 * u) / 2) * (1 / 3) := by
        gcongr
      _ = _ := by ring
  change ‖(α : ℂ) ^ (-s) + (c : ℂ) ^ (1 - s) / (s - 1) +
    (c : ℂ) ^ (-s) / 2 + s * (c : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * r‖ ≤ (α ^ (-2 : ℝ) + 10) * u ^ 2
  calc
    _ ≤ α ^ (-2 : ℝ) + 4 + 2 + u + u ^ 2 := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC₁))
          hD)) hE)
    _ ≤ α ^ (-2 : ℝ) * u ^ 2 + 10 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hU3 (Real.rpow_nonneg ha.le (-2 : ℝ))]
    _ = _ := by ring


private theorem LFunction_strip_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  let H := fun a : ℕ => ((a : ℝ) / (m : ℝ)) ^ (-2 : ℝ) + 10
  let W := ∑ a ∈ Finset.Icc 1 m, H a
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by dsimp [H]; positivity
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  refine ⟨(m : ℝ) * W + 1, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  rw [LFunction_eq_sum_Icc_hurwitzZeta, norm_mul]
  have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne m)), neg_re]
    calc
      _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = _ := Real.rpow_one _
  have hSum : ‖∑ a ∈ Finset.Icc 1 m, χ a *
      hurwitzZeta (((a : ℝ) / m : ℝ) : UnitAddCircle) s‖ ≤ W * (1 + |s.im|) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [show W = ∑ a ∈ Finset.Icc 1 m, H a from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have hα1 : (a : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (hurwitz_strip_bound (div_pos hα0 hmpos) ((div_le_one hmpos).mpr hα1) hs₀ hs₁ ht)
  calc
    _ ≤ (m : ℝ) * (W * (1 + |s.im|) ^ 2) :=
      mul_le_mul hpow hSum (norm_nonneg _) hmpos.le
    _ = ((m : ℝ) * W) * (1 + |s.im|) ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith


private theorem knapowski_mellin_quintic_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|))) := by
  obtain ⟨CL, hCL, hL⟩ := LFunction_strip_bound χ
  obtain ⟨CZ, hCZ, hZ⟩ := LFunction_strip_bound (1 : DirichletCharacter ℂ 1)
  let CY := Y ^ (-2 : ℝ) + Y ^ (2 : ℝ)
  let G := 3 * Real.sqrt (2 * π)
  have hCY : 0 < CY := by dsimp [CY]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨CY * G * CZ * CL, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  have hYpow : ‖(Y : ℂ) ^ ((β : ℂ) - s)‖ ≤ CY := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, Complex.sub_re, Complex.ofReal_re]
    by_cases h : Y ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hY h (by linarith : -2 ≤ β - s.re)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith : β - s.re ≤ 2)).trans
        (le_add_of_nonneg_left (by positivity))
  have hΓ : ‖Gamma (s - (β : ℂ))‖ ≤ G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|)) := by
    have hg := gamma_strip_high_bound (s - (β : ℂ)) (by simp; linarith) (by simp; linarith)
      (by simpa using ht)
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hg
  have hZ' : ‖riemannZeta s‖ ≤ CZ * (1 + |s.im|) ^ 2 := by simpa using hZ s hs₀ hs₁ ht
  rw [knapMellin1129, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ CY * (G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|))) *
        (CZ * (1 + |s.im|) ^ 2) * (CL * (1 + |s.im|) ^ 2) := by
      gcongr
      exact hL s hs₀ hs₁ ht
    _ = _ := by ring



end Port752HurwitzEM1129

section Port752ContourShiftWiring1129

open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

/-- Display (8.1), the contour shift, from the residues and the growth bound. -/
private theorem contourShiftAux1129 : ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  intro m _ χ β Y hχ _ hβ₀ hβ hzero hY
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))) :=
    quintic_exp_integrable_b1122x (π / 2) (by positivity)
  exact knapowski_contour_of_growth χ β Y hχ hβ₀ hβ hY hzero hI
    (knapowski_mellin_quintic_bound χ β Y hβ₀ hβ hY)

end Port752ContourShiftWiring1129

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
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := contourShiftAux1129

section Port752ShiftedBound1129

open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A
  LFunction_eq_integral)
open scoped Real ComplexConjugate

/-! Lifted from `LeanLab/ExceptionalSet/KnapowskiShiftBound752.lean`, another chat's
uncommitted working-tree proof of this LEAF (unit Task752). Statements unchanged. -/

private theorem norm_primitive_rootNumber {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  classical
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hp, Real.sqrt_sq (norm_nonneg _)]
  have hq : ‖((q : ℂ)) ^ ((1 / 2 : ℂ))‖ = Real.sqrt q := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Real.sqrt_eq_rpow]
    norm_num
  have hI : ‖(Complex.I) ^ (if χ.Even then 0 else 1)‖ = 1 := by
    split_ifs <;> simp
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hτ, hq, hI, div_one]
  exact div_self (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))).ne'

private theorem norm_gammaReal_left_ratio (s : ℂ) (hs : s.re = -1 / 2) (a : ℕ)
    (ha : a = 0 ∨ a = 1) :
    ‖Gammaℝ (1 - s + a) / Gammaℝ (s + a)‖ ≤ 1 + |s.im| := by
  let z := s + (a : ℂ)
  have hzre : z.re = -1 / 2 + (a : ℝ) := by simp [z, hs]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_re] at hzre
    rcases ha with rfl | rfl <;> norm_num at hzre
  have hΓ0 : Gammaℝ z ≠ 0 := by
    intro hzero
    obtain ⟨n, hz⟩ := Gammaℝ_eq_zero_iff.mp hzero
    have hre := congrArg Complex.re hz
    simp [hzre] at hre
    rcases ha with rfl | rfl <;> push_cast at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ (n : ℝ) by
        rcases n.eq_zero_or_pos with rfl | hn
        · norm_num at hre
        · exact_mod_cast hn]
  have hrel : 1 - s + (a : ℂ) = conj z + 2 := by
    apply Complex.ext
    · simp [z, hs]
      ring
    · simp [z]
  rw [hrel, Gammaℝ_add_two ((map_ne_zero _).2 hz0), norm_div, norm_div, norm_div, norm_mul,
    Gammaℝ_conj, norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hnorm : ‖z‖ ≤ 1 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rcases ha with rfl | rfl <;> norm_num [z, hs]
  change ‖Gammaℝ z‖ * ‖conj z‖ / 2 / π / ‖Gammaℝ z‖ ≤ _
  rw [norm_conj, show ‖Gammaℝ z‖ * ‖z‖ / 2 / π / ‖Gammaℝ z‖ = ‖z‖ / (2 * π) by
    field_simp [norm_ne_zero_iff.mpr hΓ0, Real.pi_ne_zero]]
  exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hnorm

private theorem quadratic_LFunction_fe {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hds : 0 < (1 - s).re) (hs : s ≠ 0 ∨ q ≠ 1)
    (a : ℕ) (hpar : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) :
    χ.LFunction s =
      (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber * χ.LFunction (1 - s) *
        (Gammaℝ (1 - s + a) / Gammaℝ (s + a)) := by
  have hInv : χ⁻¹ = χ := (eq_inv_of_mul_eq_one_left hχ).symm
  have hF (w : ℂ) : χ.gammaFactor w = Gammaℝ (w + a) := by
    rcases hpar with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · simp [he.gammaFactor_def]
    · simp [ho.gammaFactor_def]
  have ha0 : 0 < (1 - s + (a : ℂ)).re := by
    rw [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hds (Nat.cast_nonneg _)
  have hdual : χ.completedLFunction (1 - s) = χ.LFunction (1 - s) * Gammaℝ (1 - s + a) := by
    have hd0 : 1 - s ≠ 0 := by intro hz; rw [hz, zero_re] at hds; exact (lt_irrefl 0) hds
    have h := χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl hd0)
    rw [hF, eq_div_iff (Gammaℝ_ne_zero_of_re_pos ha0)] at h
    exact h.symm
  have hfe := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hInv, hdual] at hfe
  rw [χ.LFunction_eq_completed_div_gammaFactor s hs, hF, hfe]
  simp only [div_eq_mul_inv]
  ring

private theorem primitive_quadratic_LFunction_left_bound {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * Z * (1 + |s.im|) := by
  have hds : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hs0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; norm_num at hs
  have hq : ‖(q : ℂ) ^ (1 - s - 1 / 2)‖ = (q : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    simp [hs]
    norm_num
  have hdLine : 1 - s = (3 : ℂ) / 2 + I * (-(s.im) : ℝ) := by
    apply Complex.ext <;> norm_num [hs]
  have hd : ‖χ.LFunction (1 - s)‖ ≤ Z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hds]; norm_num), hdLine]
    exact norm_LSeries_le_Z (fun n => χ.norm_le_one _) (-s.im)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  rw [quadratic_LFunction_fe hp hχ s (by rw [hds]; norm_num) (.inl hs0) a hp',
    norm_mul, norm_mul, norm_mul, hq, norm_primitive_rootNumber hp, mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (norm_gammaReal_left_ratio s hs a (hp'.imp And.right And.right))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Z_pos.le)

private theorem changeLevel_euler_bound {q m : ℕ} [NeZero q] [NeZero m]
    (hqm : q ∣ m) (ψ : DirichletCharacter ℂ q) (s : ℂ) (hs : -1 / 2 ≤ s.re) :
    ‖∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖ ≤ 2 * (m / q : ℕ) := by
  classical
  let P := m.primeFactors.filter (fun p => ¬ p ∣ q)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬ p ∣ q :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hdiv : ∏ p ∈ P, p ∣ m / q := by
    refine (Finset.prod_dvd_prod_of_subset _ _ id (show P ⊆ (m / q).primeFactors from ?_)).trans
      (Nat.prod_primeFactors_dvd _)
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hm : q * (m / q) = m := Nat.mul_div_cancel' hqm
    rw [← hm] at hpm
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1, ((hP p hp).1.dvd_mul.mp hpm).resolve_left
      (hP p hp).2, by
      intro hz
      rw [hz, mul_zero] at hm
      exact NeZero.ne m hm.symm⟩
  have hnorm (p : ℕ) (hp : p ∈ P) :
      ‖1 - ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 + Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_le
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ψ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (hP p hp).1.pos, neg_re, Real.sqrt_eq_rpow]
        exact add_le_add_right ((mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))) 1
  have heuler : (∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) =
      ∏ p ∈ P, (1 - ψ p * (p : ℂ) ^ (-s)) := by
    rw [show P = m.primeFactors.filter (fun p => ¬ p ∣ q) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : p ∣ q
    · have hn : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
        exact not_not_intro h
      simp [h, MulChar.map_nonunit _ hn]
    · simp [h]
  have hfac (p : ℕ) (hp : p ∈ P) : 1 + Real.sqrt (p : ℝ) ≤ (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
    by_cases he : p = 2
    · subst p
      have : Real.sqrt 2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
      norm_num
      linarith
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by
        have := (hP p hp).1.two_le
        omega)
      have hr : Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 :=
        Real.sqrt_le_iff.2 ⟨by linarith, by
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith) (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]⟩
      simp [he]
      linarith
  rw [heuler, norm_prod]
  calc
    _ ≤ ∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact fun p hp => (hnorm p hp).trans (hfac p hp)
    _ = (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ P, (p : ℝ)) :=
      Finset.prod_mul_distrib
    _ ≤ 2 * (m / q : ℕ) := by
      have hconst : (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) ≤ 2 := by
        rw [← Finset.prod_filter]
        by_cases hmem : 2 ∈ P
        · have he : P.filter (fun p => p = 2) = {2} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · exact And.right
            · rintro rfl
              exact ⟨hmem, rfl⟩
          simp [he]
        · have he : P.filter (fun p => p = 2) = ∅ := Finset.filter_eq_empty_iff.mpr (by
            intro p hp h
            exact hmem (h ▸ hp))
          rw [he]
          norm_num
      have hp : (∏ p ∈ P, p) ≤ m / q := by
        apply Nat.le_of_dvd _ hdiv
        exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hqm)
          (Nat.pos_of_ne_zero (NeZero.ne q))
      gcongr
      rw [← Nat.cast_prod]
      exact_mod_cast hp


private theorem quadratic_primitiveCharacter_sq {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1) :
    χ.primitiveCharacter * χ.primitiveCharacter = 1 := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_mul, map_one, DirichletCharacter.changeLevel_primitiveCharacter, hχ]

private theorem quadratic_LFunction_left_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖χ.LFunction s‖ ≤ 2 * (m : ℝ) * Z * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro he; rw [he, one_re] at hs; norm_num at hs
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have he : (q : ℝ) * (m / q : ℕ) = m := by
    exact_mod_cast Nat.mul_div_cancel' hq
  have hψ := primitive_quadratic_LFunction_left_bound χ.primitiveCharacter_isPrimitive
    (quadratic_primitiveCharacter_sq χ hχ) s hs
  have hf := changeLevel_euler_bound hq ψ s (le_of_eq hs.symm)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hs1), norm_mul]
  calc
    _ ≤ ((q : ℝ) * Z * (1 + |s.im|)) * (2 * ↑(m / q)) :=
      mul_le_mul hψ hf (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z_pos.le) (by positivity))
    _ = _ := by
      rw [show (q : ℝ) * Z * (1 + |s.im|) * (2 * ↑(m / q)) =
        2 * ((q : ℝ) * ↑(m / q)) * Z * (1 + |s.im|) by ring, he]

private theorem zeta_left_bound (s : ℂ) (hs : s.re = -1 / 2) :
    ‖riemannZeta s‖ ≤ Z * (1 + |s.im|) := by
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  have h := primitive_quadratic_LFunction_left_bound hp (one_mul _) s hs
  simpa using h

private theorem gammaReal_ratio_bounded_on_real (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  let f := fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)
  have hc : ContinuousOn (fun u => ‖f u‖) K := by
    intro u hu
    have hz : 0 < (1 - (u : ℂ) + (a : ℂ)).re := by
      have hu' : u ≤ 0 := hu.2
      simp
      linarith [Nat.cast_nonneg (α := ℝ) a]
    have hInv : Continuous (fun w : ℂ => (Gammaℝ w)⁻¹) :=
      differentiable_Gammaℝ_inv.continuous
    have hdu : ContinuousAt (fun u : ℝ => (Gammaℝ (1 - (u : ℂ) + a))⁻¹) u :=
      (hInv.comp (by fun_prop)).continuousAt
    have hn : ContinuousAt (fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a)) u := by
      have h := hdu.inv₀ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
      change ContinuousAt (fun y : ℝ => ((Gammaℝ (1 - (y : ℂ) + a))⁻¹)⁻¹) u at h
      simpa only [inv_inv] using h
    have hd : Continuous (fun u : ℝ => (Gammaℝ ((u : ℂ) + a))⁻¹) :=
      hInv.comp (by fun_prop)
    exact (hn.mul hd.continuousAt).norm.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖f u₀‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩

private theorem zeta_real_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖riemannZeta (u : ℂ)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  have hc : ContinuousOn (fun u : ℝ => ‖riemannZeta (u : ℂ)‖) K := by
    intro u hu
    have hneq : (u : ℂ) ≠ 1 := by
      exact_mod_cast (show u ≠ 1 from ne_of_lt ((show u ≤ 0 from hu.2).trans_lt zero_lt_one))
    exact (((differentiableAt_riemannZeta hneq).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm).continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖riemannZeta (u₀ : ℂ)‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩

private theorem norm_LFunction_real_ge_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (u : ℝ) (hu : 1 ≤ u) :
    ‖χ.LFunction (u : ℂ)‖ ≤ u * (Real.log q + 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hu0 : 0 < u := one_pos.trans_le hu
  have hA (t : ℝ) (ht : 0 ≤ t) : ‖A χ t‖ ≤ t := by
    unfold A
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
      _ ≤ t := by simpa using Nat.floor_le ht
  let f : ℝ → ℂ := fun t => A χ t * (t : ℂ) ^ (-((u : ℂ) + 1))
  have hfn (t : ℝ) (ht : 1 < t) : ‖f t‖ ≤ ‖A χ t‖ * t ^ (-2 : ℝ) := by
    rw [show f t = A χ t * (t : ℂ) ^ (-((u : ℂ) + 1)) from rfl,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp only [neg_re, add_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
      (norm_nonneg _)
  have hfmeas : Measurable f := (measurable_A χ).mul (by fun_prop)
  have hshort (t : ℝ) (ht : t ∈ Ioc 1 (q : ℝ)) : ‖f t‖ ≤ t⁻¹ := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have htiden : t * t ^ (-2 : ℝ) = t⁻¹ := by
      calc
        _ = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = t⁻¹ := by rw [← Real.rpow_add ht0]; norm_num [Real.rpow_neg_one]
    exact (hfn t ht.1).trans ((mul_le_mul_of_nonneg_right (hA t ht0.le) (by positivity)).trans_eq htiden)
  have htail (t : ℝ) (ht : t ∈ Ioi (q : ℝ)) : ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (hfn t (hq1.trans_lt ht)).trans (mul_le_mul_of_nonneg_right (norm_A_le hχ _) (by
      have ht0 : 0 ≤ t := hq0.le.trans ht.le
      positivity))
  have hshortI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 (q : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hq1] at ht
    exact (continuousAt_inv₀ (ne_of_gt (zero_lt_one.trans_le ht.1))).continuousWithinAt
  have htailI : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-2 : ℝ)) (Ioi (q : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hq0).const_mul _
  have hmS : ∀ᵐ t ∂volume.restrict (Ioc 1 (q : ℝ)), ‖f t‖ ≤ t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono hshort
  have hmT : ∀ᵐ t ∂volume.restrict (Ioi (q : ℝ)), ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono htail
  have hs1 : IntegrableOn f (Ioc 1 (q : ℝ)) := hshortI.mono' hfmeas.aestronglyMeasurable hmS
  have ht1 : IntegrableOn f (Ioi (q : ℝ)) := htailI.mono' hfmeas.aestronglyMeasurable hmT
  have hfirst : ‖∫ t in Ioc 1 (q : ℝ), f t‖ ≤ Real.log q := by
    have h := norm_integral_le_of_norm_le hshortI hmS
    have he : (∫ t in Ioc 1 (q : ℝ), t⁻¹) = Real.log q := by
      rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one hq0, div_one]
    rwa [he] at h
  have hsecond : ‖∫ t in Ioi (q : ℝ), f t‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le htailI hmT
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq0] at h
    norm_num [Real.rpow_neg_one, hq0.ne'] at h
    exact h
  rw [LFunction_eq_integral hχ (by simpa using hu0), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0.le]
  change u * ‖∫ t in Ioi (1 : ℝ), f t‖ ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hq1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs1 ht1]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hu0.le


private theorem quadratic_LFunction_real_left_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ ≠ 1 → χ * χ = 1 → ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖χ.LFunction (u : ℂ)‖ ≤ C * m := by
  obtain ⟨B₀, hB₀, h₀⟩ := gammaReal_ratio_bounded_on_real 0
  obtain ⟨B₁, hB₁, h₁⟩ := gammaReal_ratio_bounded_on_real 1
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨2 * (25 / 4 * B), by positivity, ?_⟩
  intro m _ χ hχ hχ2 u hu₀ hu₁
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have hψ : ψ ≠ 1 := by
    intro hh
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, show χ.primitiveCharacter = 1 from hh, map_one]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hqne : q ≠ 1 := hψ ∘ DirichletCharacter.level_one' ψ
  have he : (q : ℝ) * (m / q : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hq
  have h2 := quadratic_primitiveCharacter_sq χ hχ2
  have him : (1 - (u : ℂ)).re = 1 - u := by simp
  have hlog : Real.log q + 1 ≤ 5 * (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ))
    rw [Real.log_rpow hq0] at hlog'
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    linarith
  have hdual : ‖ψ.LFunction (1 - (u : ℂ))‖ ≤ (25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring]
    refine (norm_LFunction_real_ge_one hψ (1 - u) (by linarith)).trans ?_
    have hlog0 : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hq1]
    calc
      _ ≤ (5 / 4) * (5 * (q : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by linarith) hlog hlog0 (by norm_num)
      _ = _ := by ring
  have hpow : ‖(q : ℂ) ^ (1 - (u : ℂ) - 1 / 2)‖ ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (ψ.Even ∧ a = 0) ∨ (ψ.Odd ∧ a = 1) := by
    rcases ψ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  have hG : ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
    rcases hp' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (h₀ u hu₀ hu₁).trans (le_max_left _ _)
    · exact (h₁ u hu₀ hu₁).trans (le_max_right _ _)
  have hP : ‖ψ.LFunction (u : ℂ)‖ ≤ (25 / 4 * B) * q := by
    rw [quadratic_LFunction_fe χ.primitiveCharacter_isPrimitive h2 (u : ℂ)
      (by rw [him]; linarith) (.inr hqne) a hp', norm_mul, norm_mul, norm_mul,
      norm_primitive_rootNumber χ.primitiveCharacter_isPrimitive, mul_one]
    calc
      _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) * ((25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ)) * B := by
        gcongr
      _ = (25 / 4 * B) * q := by
        calc
          _ = (25 / 4 * B) * ((q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; norm_num
  have hE := changeLevel_euler_bound hq ψ (u : ℂ) (by simpa using (show -1 / 2 ≤ u by linarith))
  have hu1 : (u : ℂ) ≠ 1 := by exact_mod_cast (show u ≠ 1 by linarith)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hu1), norm_mul]
  calc
    _ ≤ (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) :=
      mul_le_mul hP hE (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) =
        2 * (25 / 4 * B) * ((q : ℝ) * ↑(m / q)) by ring, he]

private theorem norm_gamma_shifted_negative (β t : ℝ) (hlo : 3 / 4 ≤ β) (hhi : β < 1) :
    ‖Gamma ((-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ))‖ ≤
      8 * Real.sqrt (2 * π) * (1 + |t|) * Real.exp (-(π * |t| / 2)) := by
  let z : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ)
  have hre : z.re = -1 / 2 - β := by norm_num [z]
  have him : z.im = t := by norm_num [z]
  have h1re : 0 < -(z.re) := by rw [hre]; linarith
  have h2re : 0 < -((z + 1).re) := by simp only [add_re, hre, one_re]; linarith
  have h1 : (5 / 4 : ℝ) ≤ ‖z‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h1re), hre]; linarith) (abs_re_le_norm z)
  have h2 : (1 / 4 : ℝ) ≤ ‖z + 1‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h2re), add_re, hre, one_re]; linarith) (abs_re_le_norm (z + 1))
  have h1n : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2n : z + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  let w := z + 1 + 1
  have hwre : w.re = 3 / 2 - β := by simp only [w, add_re, hre, one_re]; ring
  have hwim : w.im = t := by simp [w, him]
  have hb : ‖Gamma w‖ ≤ Real.sqrt (2 * π) * ‖w + 1‖ * Real.exp (-(π * |t| / 2)) := by
    have h := LeanLab.Linnik1951.gamma_absolute_decay442 w
      (by rw [hwre]; linarith) (by rw [hwre]; linarith)
    simpa only [hwim] using h
  have hwb : ‖w + 1‖ ≤ 2 * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im (w + 1)).trans ?_
    simp only [add_re, hwre, one_re, add_im, hwim, one_im, add_zero,
      abs_of_pos (by linarith : 0 < 3 / 2 - β + 1)]
    linarith [abs_nonneg t]
  have hΓeq : ‖Gamma w‖ = ‖z + 1‖ * ‖z‖ * ‖Gamma z‖ := by
    dsimp [w]
    rw [Gamma_add_one (z + 1) h2n, Gamma_add_one z h1n, norm_mul, norm_mul]
    ring
  have hmul : (1 / 4 : ℝ) ≤ ‖z + 1‖ * ‖z‖ := by
    have ht := mul_le_mul h2 h1 (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (z + 1))
    linarith
  have hΓ : (1 / 4 : ℝ) * ‖Gamma z‖ ≤ Real.sqrt (2 * π) * (2 * (1 + |t|)) *
      Real.exp (-(π * |t| / 2)) :=
    (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans
      (hΓeq ▸ hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwb (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
  change ‖Gamma z‖ ≤ _
  linarith


/-- Display (8.1), the `O((kU)^(-1/2))` error: the residue at `β₁ - 1` and the
integral on `σ = -1/2`. -/
private theorem shiftedBoundAux1129 : ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  have hgI := LeanLab.Linnik1951.exp_decay_cubic_integrable473 (Real.pi / 2) (by positivity)
  obtain ⟨CL, hCL, hL⟩ := quadratic_LFunction_real_left_bound
  obtain ⟨CZ, hCZ, hZ⟩ := zeta_real_bounded
  let g := fun t : ℝ => Real.exp (-((Real.pi / 2) * |t|)) * (1 + |t|) ^ 3
  let G := 8 * Real.sqrt (2 * Real.pi)
  let A := 2 * G * Z ^ 2
  let J := ∫ t : ℝ, g t
  have hGpos : 0 < G := by dsimp [G]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity [Z_pos]
  have hJ0 : 0 ≤ J := integral_nonneg (fun t => by dsimp [g]; positivity)
  refine ⟨CZ * CL + A * J, 1, by positivity, ?_⟩
  intro m _ χ β hm hχ hχ2 hβ0 hβ1 X hX
  have hX1 : 1 ≤ X := hm.trans hX
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  let Y := X ^ (-3 / 2 : ℝ)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  let s := fun t : ℝ => (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs (t : ℝ) : (s t).re = -1 / 2 := by norm_num [s]
  have hsIm (t : ℝ) : (s t).im = t := by norm_num [s]
  have hy (t : ℝ) : ‖(Y : ℂ) ^ ((β : ℂ) - s t)‖ ≤ X ^ (-15 / 8 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, sub_re, ofReal_re, hs]
    calc
      _ ≤ Y ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith)
      _ = _ := by dsimp [Y]; rw [← Real.rpow_mul hX0.le]; norm_num
  have hgn (t : ℝ) : ‖Gamma (s t - (β : ℂ))‖ ≤
      G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    norm_gamma_shifted_negative β t hβ0 hβ1
  have hintegrand (t : ℝ) : ‖knapMellin1129 χ β Y (s t)‖ ≤
      (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t := by
    have hζ := zeta_left_bound (s t) (hs t)
    have hχL := quadratic_LFunction_left_bound χ hχ2 (s t) (hs t)
    rw [hsIm] at hζ hχL
    rw [knapMellin1129, norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ X ^ (-15 / 8 : ℝ) * (G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) *
          (Z * (1 + |t|)) * (2 * (m : ℝ) * Z * (1 + |t|)) := by
        have hZpos := Z_pos
        gcongr <;> first | exact hy t | exact hgn t
      _ = _ := by
        dsimp [A, g]
        rw [show -(Real.pi * |t| / 2) = -((Real.pi / 2) * |t|) by ring]
        ring
  have hInt : ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := by
    have hi : Integrable (fun t : ℝ => (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t) :=
      hgI.const_mul _
    have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hintegrand)
    rwa [integral_const_mul] at h
  have hscale : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hPow : (m : ℝ) * X ^ (-15 / 8 : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ X * X ^ (-15 / 8 : ℝ) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (-7 / 8 : ℝ) := by
        calc
          _ = X ^ (1 : ℝ) * X ^ (-15 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hInt' : ‖1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      (A * J) * X ^ (-1 / 2 : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hscale
      _ ≤ A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := hInt
      _ = (A * J) * ((m : ℝ) * X ^ (-15 / 8 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hβx : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hR : ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)‖ ≤
      (CZ * CL) * X ^ (-1 / 2 : ℝ) := by
    rw [hβx, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    have hZr := hZ (β - 1) (by linarith) (by linarith)
    have hLr := hL m χ hχ hχ2 (β - 1) (by linarith) (by linarith)
    have hYm : Y * (m : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hX hY0.le).trans_eq ?_
      dsimp [Y]
      calc
        _ = X ^ (-3 / 2 : ℝ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num
    calc
      _ ≤ Y * CZ * (CL * (m : ℝ)) := by gcongr
      _ = (CZ * CL) * (Y * (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYm (by positivity)
  change ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1) +
      1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hR hInt').trans_eq (by ring))

end Port752ShiftedBound1129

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
          C * X ^ (-1 / 2 : ℝ) := shiftedBoundAux1129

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
open Filter DirichletCharacter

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
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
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
end LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150

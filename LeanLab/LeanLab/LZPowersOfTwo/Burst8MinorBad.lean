/-
ROUTE BURST session 8, part 2 of the LZPowersOfTwo split: the leaf `minor_bad353`,
P0079 pages 10 to 12, displays (38) to (40) and (43).
Paper: P0079 A. Languasco and A. Zaccagnini, arXiv 0811.3663v2, 2 Apr 2009.
AI wrote this Lean code. Binary Goldbach is OPEN; this file says nothing about it.

`minor_bad_p2` has the exact statement of `minor_bad353` and is proved here with no open step
of its own from cited inputs; the transcendental case `minor_bad_tr_p2`, the one the main
theorem uses, needs only two of them:
* `lemma5_tr_p2`, `lemma5_alg_p2`: Lemma 5 of the paper (Pintz and Ruzsa) on `(0, 1)` with
  (30) and (29), page 8.
* `cook_harman_tr_p2`: the display after (42), page 11, after Cook and Harman section 8 and
  Harman pages 221 to 223.
* `bcp39_alg_p2`: display (39), page 11, after Bruedern, Cook and Perelli section 4.
PROVED here: the passage from Lemma 5 on `(0, 1)` to `|m2| ≪ s L^2 X^{-c}` of page 10,
by periodicity, scaling and a covering by unit intervals; the Cauchy Schwarz step (38), in
the weighted arithmetic geometric mean form; and the choice of exponents leading to (40)
and (43).
-/
import LeanLab.LZPowersOfTwo.Decomp353c
import LeanLab.LZPowersOfTwo.ArcGeometry353
import LeanLab.LZPowersOfTwo.PrimeMoment353
import LeanLab.Linnik.Decomp1536c

open Real Finset MeasureTheory Filter Asymptotics
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo
open LeanLab.Linnik.Decomp1536a LeanLab.Linnik.Decomp1536b LeanLab.Linnik.Decomp1536c

/-- P0079 page 11, the integrand of (38) and (39): `|S(λ1α) S(λ2α)|^2 K(α, η)`. -/
def twoPrimeMoment (l1 l2 η ε X α : ℝ) : ℝ :=
  ‖primeSum293 ε X (l1 * α) * primeSum293 ε X (l2 * α)‖ ^ 2 * kernel293 η α

/-- The minor arc piece `m2 = m ∩ {|G(μ_i α)| > νL for some i}` of page 10. -/
abbrev m2set (s : ℕ) (ν : ℝ) (μ : ℕ → ℝ) (ε X : ℝ) : Set ℝ :=
  minor293 X (cutoff293 s μ ε X) ∩ badPower353 s ν μ ε X

/-! ### The cited inputs -/

/-- The set where `|G(β)| > νL`, for the powers of two sum `G` of page 4. -/
def badG (L ν : ℝ) : Set ℝ := {β : ℝ | ν * L < ‖powerSum293 L β‖}


/-! ### Helpers for the exponential-moment proof of Lemma 5 -/

private theorem log_two_le_k7q2 : Real.log 2 ≤ (346573590279973 / 500000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 16
  have harg : (1 + (1/3 : ℝ)) / (1 - (1/3 : ℝ)) = 2 := by norm_num
  rw [harg] at h
  have hs : (∑ i ∈ Finset.range 16, (1/3 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
      (1/3 : ℝ) ^ (2 * 16 + 1) / (1 - (1/3 : ℝ) ^ 2) ≤
      (346573590279973 / 1000000000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem log_rho_tr_bound_k7q2 :
    Real.log (463881925201 / 250000000000 : ℝ) ≤
      (618169130431063 / 1000000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := ((213881925201 / 713881925201 : ℝ))) (by norm_num) (by norm_num) 14
  have harg : (1 + (213881925201 / 713881925201 : ℝ)) /
      (1 - (213881925201 / 713881925201 : ℝ)) =
      (463881925201 / 250000000000 : ℝ) := by norm_num
  rw [harg] at h
  have hs : (∑ i ∈ Finset.range 14,
        (213881925201 / 713881925201 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
      (213881925201 / 713881925201 : ℝ) ^ (2 * 14 + 1) /
        (1 - (213881925201 / 713881925201 : ℝ) ^ 2) ≤
      (618169130431063 / 2000000000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith


private theorem log_rho_alg_bound_k7q2 :
    Real.log (194341164181 / 125000000000 : ℝ) ≤
      (22065072776267 / 50000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := ((69341164181 / 319341164181 : ℝ))) (by norm_num) (by norm_num) 14
  have harg : (1 + (69341164181 / 319341164181 : ℝ)) /
      (1 - (69341164181 / 319341164181 : ℝ)) =
      (194341164181 / 125000000000 : ℝ) := by norm_num
  rw [harg] at h
  have hs : (∑ i ∈ Finset.range 14,
        (69341164181 / 319341164181 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
      (69341164181 / 319341164181 : ℝ) ^ (2 * 14 + 1) /
        (1 - (69341164181 / 319341164181 : ℝ) ^ 2) ≤
      (22065072776267 / 100000000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem cos_int_natAbs_k7q2 (k : ℤ) (θ : ℝ) :
    Real.cos ((k : ℝ) * θ) = Real.cos ((k.natAbs : ℝ) * θ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases hk : 0 ≤ (k : ℝ)
  · rw [abs_of_nonneg hk]
  · have hk' : (k : ℝ) < 0 := lt_of_not_ge hk
    rw [abs_of_neg hk', neg_mul, Real.cos_neg]

private theorem cos_pow_complex_k7q2 (n : ℕ) (θ : ℝ) :
    (Real.cos θ : ℂ) ^ n =
      ((2 : ℂ) ^ n)⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) *
            Complex.exp (((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (-((θ : ℂ) * Complex.I)) + Complex.exp ((θ : ℂ) * Complex.I)) / 2 := by
    have h1 := Complex.exp_ofReal_mul_I θ
    have h2 := Complex.exp_ofReal_mul_I (-θ)
    rw [Real.cos_neg, Real.sin_neg] at h2
    have hneg : -((θ : ℂ) * Complex.I) = ((((-θ : ℝ)) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hneg, h2, h1]
    push_cast
    ring
  rw [hcos, div_eq_mul_inv, mul_pow, inv_pow]
  rw [add_pow, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  have hexp : (Complex.exp (-((θ : ℂ) * Complex.I))) ^ j *
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ (n - j) =
      Complex.exp (((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    rw [Nat.cast_sub hjle]
    ring
  rw [hexp]
  ring

private theorem cos_pow_unfold_k7q2 (n : ℕ) (θ : ℝ) :
    Real.cos θ ^ n =
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * Real.cos (((n : ℝ) - 2 * (j : ℝ)) * θ)) /
          (2 : ℝ) ^ n := by
  have hC := cos_pow_complex_k7q2 n θ
  have hr := congrArg Complex.re hC
  have hL : Complex.re ((Real.cos θ : ℂ) ^ n) = Real.cos θ ^ n := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  rw [hL] at hr
  have hR : Complex.re (((2 : ℂ) ^ n)⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) *
            Complex.exp (((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) : ℂ) * Complex.I)) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * Real.cos (((n : ℝ) - 2 * (j : ℝ)) * θ) := by
    have hn2 : ((2 : ℂ) ^ n) = Complex.ofReal ((2 : ℝ) ^ n) :=
      (Complex.ofReal_pow (2 : ℝ) n).symm
    have h2 : ((2 : ℂ) ^ n)⁻¹ = Complex.ofReal (((2 : ℝ) ^ n)⁻¹) := by
      rw [hn2]
      exact (Complex.ofReal_inv ((2 : ℝ) ^ n)).symm
    rw [h2, Complex.re_ofReal_mul]
    congr 1
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hterm : (Nat.choose n j : ℂ) *
        Complex.exp (((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) : ℂ) * Complex.I) =
        ((Nat.choose n j : ℝ) : ℂ) *
        Complex.exp ((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) * Complex.I) := by
      norm_cast
    rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hR] at hr
  rw [hr, div_eq_inv_mul]

private theorem cos_pow_dual_k7q2 (K n : ℕ) (hn : n ≤ K) (θ : ℝ) :
    Real.cos θ ^ n =
      ∑ m ∈ Finset.range (K + 1),
        (∑ j ∈ Finset.range (n + 1),
          if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
            (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0) *
          Real.cos ((m : ℝ) * θ) := by
  rw [cos_pow_unfold_k7q2]
  rw [div_eq_mul_inv, Finset.sum_mul]
  have hsingle (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (Nat.choose n j : ℝ) * Real.cos (((n : ℝ) - 2 * (j : ℝ)) * θ) *
          ((2 : ℝ) ^ n)⁻¹ =
        ∑ m ∈ Finset.range (K + 1),
          (if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
            ((Nat.choose n j : ℝ) * ((2 : ℝ) ^ n)⁻¹) *
              Real.cos ((m : ℝ) * θ) else 0) := by
    set k : ℤ := (n : ℤ) - 2 * (j : ℤ)
    have hcos : Real.cos (((n : ℝ) - 2 * (j : ℝ)) * θ) =
        Real.cos ((k.natAbs : ℝ) * θ) := by
      rw [← cos_int_natAbs_k7q2 k θ]
      congr 1
      simp [k]
    have hjle : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    have hmem : k.natAbs ∈ Finset.range (K + 1) := by
      rw [Finset.mem_range]
      have hk1 : k ≤ (n : ℤ) := by
        have hj' : (j : ℤ) ≤ (n : ℤ) := by exact_mod_cast hjle
        simp only [k]
        omega
      have hk2 : -((n : ℤ)) ≤ k := by
        have hj' : (j : ℤ) ≤ (n : ℤ) := by exact_mod_cast hjle
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le j
        simp only [k]
        omega
      have hk1R : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk1
      have hk2R : -((n : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hreal : (k.natAbs : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hkabs : (k.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hreal
      have hnK : n ≤ K := by omega
      have hkabsK : (k.natAbs : ℤ) ≤ (K : ℤ) :=
        hkabs.trans (by exact_mod_cast hnK)
      have hkabsNat : k.natAbs ≤ K := by exact_mod_cast hkabsK
      omega
    rw [hcos]
    rw [Finset.sum_eq_single (k.natAbs)]
    · simp
      ring
    · intro m hm hmne
      have : ¬(k.natAbs = m) := fun h => hmne h.symm
      simp [this]
    · intro hnot
      exact absurd hmem hnot
  calc
    ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * Real.cos (((n : ℝ) - 2 * (j : ℝ)) * θ) *
            ((2 : ℝ) ^ n)⁻¹
      = ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (K + 1),
          (if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
            ((Nat.choose n j : ℝ) * ((2 : ℝ) ^ n)⁻¹) *
              Real.cos ((m : ℝ) * θ) else 0) := by
          apply Finset.sum_congr rfl; intro j hj; exact hsingle j hj
    _ = ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (n + 1),
          (if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
            ((Nat.choose n j : ℝ) * ((2 : ℝ) ^ n)⁻¹) *
              Real.cos ((m : ℝ) * θ) else 0) := by rw [Finset.sum_comm]
    _ = ∑ m ∈ Finset.range (K + 1),
          (∑ j ∈ Finset.range (n + 1),
            if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
              (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0) *
            Real.cos ((m : ℝ) * θ) := by
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          split_ifs <;> ring

private theorem cosPoly_linear_dual_k7q2 (K : ℕ) (c : ℕ → ℝ) (y : ℝ) :
    cosPoly K
      (fun m : ℕ =>
        ∑ n ∈ Finset.range (K + 1),
          c n * (∑ j ∈ Finset.range (n + 1),
            if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
              (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0)) y
    = ∑ n ∈ Finset.range (K + 1), c n * (Real.cos (2 * Real.pi * y)) ^ n := by
  set θ : ℝ := 2 * Real.pi * y with hθ
  have harg : ∀ m : ℕ, 2 * Real.pi * ((m : ℝ) * y) = (m : ℝ) * θ := by
    intro m; rw [hθ]; ring
  unfold cosPoly
  simp_rw [harg]
  calc
    ∑ m ∈ Finset.range (K + 1),
        (∑ n ∈ Finset.range (K + 1),
          c n * (∑ j ∈ Finset.range (n + 1),
            if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
              (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0)) *
          Real.cos ((m : ℝ) * θ)
      = ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
          (c n * (∑ j ∈ Finset.range (n + 1),
            if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
              (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0)) *
            Real.cos ((m : ℝ) * θ) := by
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.sum_mul]
    _ = ∑ n ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          (c n * (∑ j ∈ Finset.range (n + 1),
            if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
              (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0)) *
            Real.cos ((m : ℝ) * θ) := Finset.sum_comm
    _ = ∑ n ∈ Finset.range (K + 1),
          c n * (∑ m ∈ Finset.range (K + 1),
            (∑ j ∈ Finset.range (n + 1),
              if ((n : ℤ) - 2 * (j : ℤ)).natAbs = m then
                (Nat.choose n j : ℝ) / (2 : ℝ) ^ n else 0) *
              Real.cos ((m : ℝ) * θ)) := by
          apply Finset.sum_congr rfl; intro n hn
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m hm
          ring
    _ = ∑ n ∈ Finset.range (K + 1),
          c n * (Real.cos θ) ^ n := by
          apply Finset.sum_congr rfl; intro n hn
          have hnK : n ≤ K := by
            have := Finset.mem_range.mp hn; omega
          congr 1
          exact (cos_pow_dual_k7q2 K n hnK θ).symm
    _ = ∑ n ∈ Finset.range (K + 1), c n * (Real.cos (2 * Real.pi * y)) ^ n := by
          apply Finset.sum_congr rfl; intro n hn
          rw [hθ]

private theorem taylor_le_rounded_k7q2 (c : ℕ → ℝ) (lam R t : ℝ)
    (hR : 2 * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ) ≤ R)
    (hc0 : 16 / 10 ^ 15 ≤ c 0 - (1 + R))
    (hcle : ∀ n ∈ Finset.Icc 1 16,
      lam ^ n / ((n.factorial : ℕ) : ℝ) ≤ c n)
    (hcin : ∀ n ∈ Finset.Icc 1 16,
      c n - lam ^ n / ((n.factorial : ℕ) : ℝ) ≤ 1 / 10 ^ 15)
    (ht : |t| ≤ 1) :
    (∑ n ∈ Finset.range 17, (lam * t) ^ n / ((n.factorial : ℕ) : ℝ)) +
        2 * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.range 17, c n * t ^ n := by
  have hsplit : ∀ f : ℕ → ℝ,
      (∑ n ∈ Finset.range 17, f n) = f 0 + ∑ n ∈ Finset.Icc 1 16, f n := by
    intro f
    rw [show Finset.range 17 = insert 0 (Finset.Icc 1 16) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
  have hterm (n : ℕ) : (lam * t) ^ n / ((n.factorial : ℕ) : ℝ) =
      (lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n := by
    rw [mul_pow]; ring
  have hsum1 : (∑ n ∈ Finset.range 17, (lam * t) ^ n / ((n.factorial : ℕ) : ℝ)) =
      1 + ∑ n ∈ Finset.Icc 1 16, (lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n := by
    rw [hsplit]
    simp_rw [hterm]
    norm_num
  have hsum2 : (∑ n ∈ Finset.range 17, c n * t ^ n) =
      c 0 + ∑ n ∈ Finset.Icc 1 16, c n * t ^ n := by
    rw [hsplit]
    simp
  have hdiff : (∑ n ∈ Finset.Icc 1 16, (lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n) ≤
      (∑ n ∈ Finset.Icc 1 16, c n * t ^ n) + ∑ n ∈ Finset.Icc 1 16,
        (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) := by
    have hrew : ∀ n, (lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n =
        c n * t ^ n - (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n := by
      intro n; ring
    rw [Finset.sum_congr rfl (fun n _ => hrew n), Finset.sum_sub_distrib]
    have hneg : - (∑ n ∈ Finset.Icc 1 16,
          (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n) ≤
        ∑ n ∈ Finset.Icc 1 16, (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) := by
      have hstep : ∀ n ∈ Finset.Icc 1 16,
          -((c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n) ≤
            (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) := by
        intro n hn
        have hce : 0 ≤ c n - lam ^ n / ((n.factorial : ℕ) : ℝ) :=
          sub_nonneg.mpr (hcle n hn)
        have htn : -(t ^ n) ≤ 1 := by
          have h2 : |t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
          have h2' : |t ^ n| ≤ 1 := by rwa [abs_pow]
          have hlow : -1 ≤ t ^ n := (abs_le.mp h2').1
          linarith
        calc -((c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n)
            = (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * (-(t ^ n)) := by ring
          _ ≤ (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left htn hce
          _ = _ := mul_one _
      calc -(∑ n ∈ Finset.Icc 1 16,
            (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n)
          = ∑ n ∈ Finset.Icc 1 16,
              -((c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) * t ^ n) := by
            rw [Finset.sum_neg_distrib]
        _ ≤ ∑ n ∈ Finset.Icc 1 16,
              (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) := Finset.sum_le_sum hstep
    linarith
  have hsum_diff : ∑ n ∈ Finset.Icc 1 16,
      (c n - lam ^ n / ((n.factorial : ℕ) : ℝ)) ≤ 16 / 10 ^ 15 := by
    calc ∑ n ∈ Finset.Icc 1 16,
            (c n - lam ^ n / ((n.factorial : ℕ) : ℝ))
          ≤ ∑ _n ∈ Finset.Icc 1 16, (1 / 10 ^ 15 : ℝ) := Finset.sum_le_sum hcin
      _ = 16 / 10 ^ 15 := by
            have hcard : (Finset.Icc (1:ℕ) 16).card = 16 := by
              rw [Nat.card_Icc]
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            norm_num
  rw [hsum1, hsum2]
  have hRtot : 1 + 2 * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ) ≤ 1 + R := by linarith
  have hc0' : 1 + R ≤ c 0 - 16 / 10 ^ 15 := by linarith
  linarith [hRtot, hc0', hdiff, hsum_diff]


private theorem exp_le_taylor17_k7q2 (lam t : ℝ) (hlam0 : 0 ≤ lam) (hlam9 : lam ≤ 9)
    (ht : |t| ≤ 1) :
    Real.exp (lam * t) ≤
      (∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)) +
        2 * lam ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) := by
  let x : ℂ := ((lam * t : ℝ) : ℂ)
  have hxnorm : ‖x‖ = |lam * t| := by
    simp [x, Complex.norm_real, Real.norm_eq_abs]
  have hcond : ‖x‖ / (17 : ℕ).succ ≤ (1 / 2 : ℝ) := by
    rw [hxnorm]
    have h1 : |lam * t| = lam * |t| := by rw [abs_mul, abs_of_nonneg hlam0]
    have h2 : lam * |t| ≤ 9 := by
      have := mul_le_mul hlam9 ht (abs_nonneg t) (by norm_num)
      simpa using this
    have hsucc : ((17 : ℕ).succ : ℝ) = 18 := by norm_num
    rw [h1, hsucc, div_le_iff₀ (by norm_num)]
    linarith
  have h := Complex.exp_bound' (x := x) (n := 17) hcond
  have hxexp : Complex.exp x = (Real.exp (lam * t) : ℂ) := by
    simp [x, Complex.ofReal_exp]
  have htermcast : ∀ m : ℕ, x ^ m / ((m.factorial : ℕ) : ℂ) =
      Complex.ofReal ((lam * t) ^ m / ((m.factorial : ℕ) : ℝ)) := by
    intro m
    simp only [x]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hsumcast : (∑ m ∈ Finset.range 17, x ^ m / ((m.factorial : ℕ) : ℂ)) =
      Complex.ofReal (∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun m _ => htermcast m)
  have hreal : |Real.exp (lam * t) -
        ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)| ≤
      |lam * t| ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) * 2 := by
    have hdiff : Complex.exp x - ∑ m ∈ Finset.range 17, x ^ m / ((m.factorial : ℕ) : ℂ) =
        Complex.ofReal (Real.exp (lam * t) -
          ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)) := by
      rw [hxexp, hsumcast, ← Complex.ofReal_sub]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at h
    simpa [hxnorm] using h
  have hreal : |Real.exp (lam * t) -
        ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)| ≤
      |lam * t| ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) * 2 := by
    have hdiff : Complex.exp x - ∑ m ∈ Finset.range 17, x ^ m / ((m.factorial : ℕ) : ℂ) =
        (↑(Real.exp (lam * t) -
          ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)) : ℂ) := by
      rw [hxexp, hsumcast, ← Complex.ofReal_sub]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at h
    simpa [hxnorm] using h
  have hreal : |Real.exp (lam * t) -
        ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)| ≤
      |lam * t| ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) * 2 := by
    have hdiff : Complex.exp x - ∑ m ∈ Finset.range 17, x ^ m / ((m.factorial : ℕ) : ℂ) =
        (↑(Real.exp (lam * t) -
          ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)) : ℂ) := by
      rw [hxexp, Complex.ofReal_sub, hsumcast]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at h
    simpa [hxnorm] using h
  have habs : |lam * t| ≤ lam := by
    rw [abs_mul, abs_of_nonneg hlam0]
    nlinarith [abs_nonneg t]
  have hpow : |lam * t| ^ 17 ≤ lam ^ 17 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 17
  have hfac : (0 : ℝ) < (((17 : ℕ).factorial : ℕ) : ℝ) := by positivity
  have hrem : |lam * t| ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) * 2 ≤
      2 * lam ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) := by
    have h1 : |lam * t| ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) ≤
        lam ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right hpow hfac.le
    calc |lam * t| ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) * 2
        ≤ (lam ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = 2 * lam ^ 17 / ((((17 : ℕ).factorial : ℕ) : ℝ)) := by ring
  have hsub : Real.exp (lam * t) -
        ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ) ≤
      |Real.exp (lam * t) -
        ∑ m ∈ Finset.range 17, (lam * t) ^ m / ((m.factorial : ℕ) : ℝ)| :=
    le_abs_self _
  linarith

set_option maxHeartbeats 8000000 in
private theorem EL_cert_tr_k7q2 :
    ∀ L : ℕ,
      LeanLab.Linnik.Decomp1536a.EL L (321327 / 250000 : ℝ) ≤
        (463881925201 / 250000000000 : ℝ) ^ L := by
  intro L
  let lam : ℝ := 321327 / 250000
  let R : ℝ := (362 / 100 : ℝ) * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ)
  let c : ℕ → ℝ := fun m : ℕ =>
    if m = 0 then (500000000000373 : ℝ) / 500000000000000
    else if m = 1 then (321327 : ℝ) / 250000
    else if m = 2 then (103251040929 : ℝ) / 125000000000
    else if m = 3 then (353891703771657 : ℝ) / 1000000000000000
    else if m = 4 then (28428739874459 : ℝ) / 250000000000000
    else if m = 5 then (29231749432449 : ℝ) / 1000000000000000
    else if m = 6 then (6261966899921 : ℝ) / 1000000000000000
    else if m = 7 then (1149793736029 : ℝ) / 1000000000000000
    else if m = 8 then (184729885909 : ℝ) / 1000000000000000
    else if m = 9 then (26381644467 : ℝ) / 1000000000000000
    else if m = 10 then (3390853869 : ℝ) / 1000000000000000
    else if m = 11 then (49526041 : ℝ) / 125000000000000
    else if m = 12 then (21218739 : ℝ) / 500000000000000
    else if m = 13 then (4195787 : ℝ) / 1000000000000000
    else if m = 14 then (192603 : ℝ) / 500000000000000
    else if m = 15 then (2063 : ℝ) / 62500000000000
    else if m = 16 then (663 : ℝ) / 250000000000000
    else 0
  let b : ℕ → ℝ := fun m : ℕ =>
    if m = 0 then (11941113810004308493 : ℝ) / 8192000000000000000
    else if m = 1 then (401827476458975777 : ℝ) / 256000000000000000
    else if m = 2 then (1936913068473345617 : ℝ) / 4096000000000000000
    else if m = 3 then (401383052083370201 : ℝ) / 4096000000000000000
    else if m = 4 then (31600032720434571 : ℝ) / 2048000000000000000
    else if m = 5 then (8013895797925869 : ℝ) / 4096000000000000000
    else if m = 6 then (850062188109347 : ℝ) / 4096000000000000000
    else if m = 7 then (38737066500163 : ℝ) / 2048000000000000000
    else if m = 8 then (3094148558263 : ℝ) / 2048000000000000000
    else if m = 9 then (8797410079 : ℝ) / 81920000000000000
    else if m = 10 then (28163042937 : ℝ) / 4096000000000000000
    else if m = 11 then (1640245003 : ℝ) / 4096000000000000000
    else if m = 12 then (43805589 : ℝ) / 2048000000000000000
    else if m = 13 then (4319567 : ℝ) / 4096000000000000000
    else if m = 14 then (197907 : ℝ) / 4096000000000000000
    else if m = 15 then (2063 : ℝ) / 1024000000000000000
    else if m = 16 then (663 : ℝ) / 8192000000000000000
    else 0
  let w : Fin 16 → ℝ :=
  ![(1 : ℝ) / 1,
    (81217136119897 : ℝ) / 100000000000000,
    (88485760624201 : ℝ) / 100000000000000,
    (38265402129403 : ℝ) / 50000000000000,
    (90413581855433 : ℝ) / 100000000000000,
    (74420749223287 : ℝ) / 100000000000000,
    (83574243669597 : ℝ) / 100000000000000,
    (15000150124773 : ℝ) / 20000000000000,
    (18197146749753 : ℝ) / 20000000000000,
    (18508399584357 : ℝ) / 25000000000000,
    (40636743825347 : ℝ) / 50000000000000,
    (71283083995167 : ℝ) / 100000000000000,
    (42728231398097 : ℝ) / 50000000000000,
    (71526553451439 : ℝ) / 100000000000000,
    (81788795491573 : ℝ) / 100000000000000,
    (14890162644521 : ℝ) / 20000000000000]
  have hlam0 : 0 ≤ lam := by norm_num [lam]
  have hlam9 : lam ≤ 9 := by norm_num [lam]
  have hb_eq : ∀ j ∈ Finset.range 17,
      (∑ n ∈ Finset.range 17, c n * (∑ k ∈ Finset.range (n + 1),
        if ((n : ℤ) - 2 * (k : ℤ)).natAbs = j then
          (Nat.choose n k : ℝ) / (2 : ℝ) ^ n else 0)) = b j := by
    intro j hj
    have hj' : j < 17 := Finset.mem_range.mp hj
    interval_cases j <;> norm_num [Finset.sum_range_succ, c, b, Nat.choose]
  have hb_nonneg : ∀ j, 0 ≤ b j := by
    intro j
    rcases lt_or_ge j 17 with hj | hj
    · interval_cases j <;> norm_num [b]
    · dsimp only [b]
      repeat rw [if_neg (by omega)]
  have hR : 2 * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ) ≤ R := by
    have hlam17 : 0 ≤ lam ^ 17 := pow_nonneg hlam0 17
    have hfac : (0 : ℝ) < (((17 : ℕ).factorial : ℕ) : ℝ) := by positivity
    dsimp only [R]
    apply div_le_div_of_nonneg_right _ hfac.le
    nlinarith
  have hc0 : 16 / 10 ^ 15 ≤ c 0 - (1 + R) := by
    norm_num [c, R, lam, Nat.factorial]
  have hcle : ∀ n ∈ Finset.Icc 1 16,
      lam ^ n / ((n.factorial : ℕ) : ℝ) ≤ c n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num [c, lam, Nat.factorial]
  have hcin : ∀ n ∈ Finset.Icc 1 16,
      c n - lam ^ n / ((n.factorial : ℕ) : ℝ) ≤ 1 / 10 ^ 15 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num [c, lam, Nat.factorial]
  have hup : ∀ y : ℝ,
      Real.exp (lam * Real.cos (2 * Real.pi * y)) ≤
        LeanLab.Linnik.Decomp1536b.cosPoly 16 b y := by
    intro y
    set t : ℝ := Real.cos (2 * Real.pi * y) with htdef
    have ht : |t| ≤ 1 := by
      rw [htdef]
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hcp : LeanLab.Linnik.Decomp1536b.cosPoly 16 b y =
        ∑ n ∈ Finset.range 17, c n * t ^ n := by
      have hdual : LeanLab.Linnik.Decomp1536b.cosPoly 16 b y =
          LeanLab.Linnik.Decomp1536b.cosPoly 16
            (fun m : ℕ => ∑ n ∈ Finset.range 17, c n *
              (∑ k ∈ Finset.range (n + 1),
                if ((n : ℤ) - 2 * (k : ℤ)).natAbs = m then
                  (Nat.choose n k : ℝ) / (2 : ℝ) ^ n else 0)) y := by
        unfold LeanLab.Linnik.Decomp1536b.cosPoly
        apply Finset.sum_congr rfl
        intro m hm
        rw [← hb_eq m hm]
      rw [hdual, cosPoly_linear_dual_k7q2 16 c y]
    rw [hcp]
    exact (exp_le_taylor17_k7q2 lam t hlam0 hlam9 ht).trans
      (taylor_le_rounded_k7q2 c lam R t hR hc0 hcle hcin ht)
  have hw_pos : ∀ i : Fin 16, 0 < w i := by
    intro i
    fin_cases i <;> norm_num [w]
  have hcert : ∀ i : Fin 16,
      (Matrix.mulVec (LeanLab.Linnik.Decomp1536b.Umat 16 b) w) i ≤
        (463881925201 / 250000000000 : ℝ) * w i := by
    intro i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        LeanLab.Linnik.Decomp1536b.Umat, LeanLab.Linnik.Decomp1536b.bz, b, w]
  have hk : 1 ≤ 16 := by norm_num
  calc
    LeanLab.Linnik.Decomp1536a.EL L (321327 / 250000 : ℝ)
        ≤ LeanLab.Linnik.Decomp1536b.vcoef 16 b 0 L :=
          LeanLab.Linnik.Decomp1536b.EL_le_vcoef hup L
    _ = (LeanLab.Linnik.Decomp1536b.Umat 16 b ^ L) ⟨0, hk⟩ ⟨0, hk⟩ :=
          LeanLab.Linnik.Decomp1536b.lemma7 hk b L
    _ ≤ (463881925201 / 250000000000 : ℝ) ^ L :=
          LeanLab.Linnik.Decomp1536b.perron (LeanLab.Linnik.Decomp1536b.Umat 16 b)
            (LeanLab.Linnik.Decomp1536b.Umat_nonneg hb_nonneg) w hw_pos
            (463881925201 / 250000000000 : ℝ) hcert L ⟨0, hk⟩

set_option maxHeartbeats 8000000 in
private theorem EL_cert_alg_k7q2 :
    ∀ L : ℕ,
      LeanLab.Linnik.Decomp1536a.EL L (43343 / 40000 : ℝ) ≤
        (194341164181 / 125000000000 : ℝ) ^ L := by
  intro L
  let lam : ℝ := 43343 / 40000
  let R : ℝ := (362 / 100 : ℝ) * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ)
  let c : ℕ → ℝ := fun m : ℕ =>
    if m = 0 then (50000000000003 : ℝ) / 50000000000000
    else if m = 1 then (43343 : ℝ) / 40000
    else if m = 2 then (1878615649 : ℝ) / 3200000000
    else if m = 3 then (212043849152623 : ℝ) / 1000000000000000
    else if m = 4 then (57441353461389 : ℝ) / 1000000000000000
    else if m = 5 then (2489680583077 : ℝ) / 200000000000000
    else if m = 6 then (1124064849087 : ℝ) / 500000000000000
    else if m = 7 then (348002448243 : ℝ) / 1000000000000000
    else if m = 8 then (47135844107 : ℝ) / 1000000000000000
    else if m = 9 then (2837512349 : ℝ) / 500000000000000
    else if m = 10 then (614931489 : ℝ) / 1000000000000000
    else if m = 11 then (12114989 : ℝ) / 200000000000000
    else if m = 12 then (170931 : ℝ) / 31250000000000
    else if m = 13 then (227959 : ℝ) / 500000000000000
    else if m = 14 then (4411 : ℝ) / 125000000000000
    else if m = 15 then (51 : ℝ) / 20000000000000
    else if m = 16 then (173 : ℝ) / 1000000000000000
    else 0
  let b : ℕ → ℝ := fun m : ℕ =>
    if m = 0 then (43115799658971574439 : ℝ) / 32768000000000000000
    else if m = 1 then (10244761790246109809 : ℝ) / 8192000000000000000
    else if m = 2 then (662177912752171433 : ℝ) / 2048000000000000000
    else if m = 3 then (467084560672992019 : ℝ) / 8192000000000000000
    else if m = 4 then (31179366081568653 : ℝ) / 4096000000000000000
    else if m = 5 then (6692010729473909 : ℝ) / 8192000000000000000
    else if m = 6 then (150025588629143 : ℝ) / 2048000000000000000
    else if m = 7 then (46205635989399 : ℝ) / 8192000000000000000
    else if m = 8 then (3116540009723 : ℝ) / 8192000000000000000
    else if m = 9 then (187003088829 : ℝ) / 8192000000000000000
    else if m = 10 then (2526172317 : ℝ) / 2048000000000000000
    else if m = 11 then (496587303 : ℝ) / 8192000000000000000
    else if m = 12 then (2237839 : ℝ) / 819200000000000000
    else if m = 13 then (930961 : ℝ) / 8192000000000000000
    else if m = 14 then (1799 : ℝ) / 409600000000000000
    else if m = 15 then (51 : ℝ) / 327680000000000000
    else if m = 16 then (173 : ℝ) / 32768000000000000000
    else 0
  let w : Fin 16 → ℝ :=
  ![(1 : ℝ) / 1,
    (2880078885229 : ℝ) / 4000000000000,
    (9998655576319 : ℝ) / 12500000000000,
    (64180079545379 : ℝ) / 100000000000000,
    (82306034018177 : ℝ) / 100000000000000,
    (7606865782791 : ℝ) / 12500000000000,
    (35760840529987 : ℝ) / 50000000000000,
    (61535304466001 : ℝ) / 100000000000000,
    (41516150427153 : ℝ) / 50000000000000,
    (60103142088859 : ℝ) / 100000000000000,
    (33904697439671 : ℝ) / 50000000000000,
    (55916544295207 : ℝ) / 100000000000000,
    (73663965705587 : ℝ) / 100000000000000,
    (1755929620501 : ℝ) / 3125000000000,
    (2139024249917 : ℝ) / 3125000000000,
    (60590708556149 : ℝ) / 100000000000000]
  have hlam0 : 0 ≤ lam := by norm_num [lam]
  have hlam9 : lam ≤ 9 := by norm_num [lam]
  have hb_eq : ∀ j ∈ Finset.range 17,
      (∑ n ∈ Finset.range 17, c n * (∑ k ∈ Finset.range (n + 1),
        if ((n : ℤ) - 2 * (k : ℤ)).natAbs = j then
          (Nat.choose n k : ℝ) / (2 : ℝ) ^ n else 0)) = b j := by
    intro j hj
    have hj' : j < 17 := Finset.mem_range.mp hj
    interval_cases j <;> norm_num [Finset.sum_range_succ, c, b, Nat.choose]
  have hb_nonneg : ∀ j, 0 ≤ b j := by
    intro j
    rcases lt_or_ge j 17 with hj | hj
    · interval_cases j <;> norm_num [b]
    · dsimp only [b]
      repeat rw [if_neg (by omega)]
  have hR : 2 * lam ^ 17 / (((17 : ℕ).factorial : ℕ) : ℝ) ≤ R := by
    have hlam17 : 0 ≤ lam ^ 17 := pow_nonneg hlam0 17
    have hfac : (0 : ℝ) < (((17 : ℕ).factorial : ℕ) : ℝ) := by positivity
    dsimp only [R]
    apply div_le_div_of_nonneg_right _ hfac.le
    nlinarith
  have hc0 : 16 / 10 ^ 15 ≤ c 0 - (1 + R) := by
    norm_num [c, R, lam, Nat.factorial]
  have hcle : ∀ n ∈ Finset.Icc 1 16,
      lam ^ n / ((n.factorial : ℕ) : ℝ) ≤ c n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num [c, lam, Nat.factorial]
  have hcin : ∀ n ∈ Finset.Icc 1 16,
      c n - lam ^ n / ((n.factorial : ℕ) : ℝ) ≤ 1 / 10 ^ 15 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num [c, lam, Nat.factorial]
  have hup : ∀ y : ℝ,
      Real.exp (lam * Real.cos (2 * Real.pi * y)) ≤
        LeanLab.Linnik.Decomp1536b.cosPoly 16 b y := by
    intro y
    set t : ℝ := Real.cos (2 * Real.pi * y) with htdef
    have ht : |t| ≤ 1 := by
      rw [htdef]
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hcp : LeanLab.Linnik.Decomp1536b.cosPoly 16 b y =
        ∑ n ∈ Finset.range 17, c n * t ^ n := by
      have hdual : LeanLab.Linnik.Decomp1536b.cosPoly 16 b y =
          LeanLab.Linnik.Decomp1536b.cosPoly 16
            (fun m : ℕ => ∑ n ∈ Finset.range 17, c n *
              (∑ k ∈ Finset.range (n + 1),
                if ((n : ℤ) - 2 * (k : ℤ)).natAbs = m then
                  (Nat.choose n k : ℝ) / (2 : ℝ) ^ n else 0)) y := by
        unfold LeanLab.Linnik.Decomp1536b.cosPoly
        apply Finset.sum_congr rfl
        intro m hm
        rw [← hb_eq m hm]
      rw [hdual, cosPoly_linear_dual_k7q2 16 c y]
    rw [hcp]
    exact (exp_le_taylor17_k7q2 lam t hlam0 hlam9 ht).trans
      (taylor_le_rounded_k7q2 c lam R t hR hc0 hcle hcin ht)
  have hw_pos : ∀ i : Fin 16, 0 < w i := by
    intro i
    fin_cases i <;> norm_num [w]
  have hcert : ∀ i : Fin 16,
      (Matrix.mulVec (LeanLab.Linnik.Decomp1536b.Umat 16 b) w) i ≤
        (194341164181 / 125000000000 : ℝ) * w i := by
    intro i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        LeanLab.Linnik.Decomp1536b.Umat, LeanLab.Linnik.Decomp1536b.bz, b, w]
  have hk : 1 ≤ 16 := by norm_num
  calc
    LeanLab.Linnik.Decomp1536a.EL L (43343 / 40000 : ℝ)
        ≤ LeanLab.Linnik.Decomp1536b.vcoef 16 b 0 L :=
          LeanLab.Linnik.Decomp1536b.EL_le_vcoef hup L
    _ = (LeanLab.Linnik.Decomp1536b.Umat 16 b ^ L) ⟨0, hk⟩ ⟨0, hk⟩ :=
          LeanLab.Linnik.Decomp1536b.lemma7 hk b L
    _ ≤ (194341164181 / 125000000000 : ℝ) ^ L :=
          LeanLab.Linnik.Decomp1536b.perron (LeanLab.Linnik.Decomp1536b.Umat 16 b)
            (LeanLab.Linnik.Decomp1536b.Umat_nonneg hb_nonneg) w hw_pos
            (194341164181 / 125000000000 : ℝ) hcert L ⟨0, hk⟩

private theorem powerSum_eq_Gpaper_k7q2 (n : ℕ) (β : ℝ) :
    powerSum293 (n : ℝ) β = Gpaper n β := by
  unfold powerSum293 Gpaper
  have hfloor : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hfloor]
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  unfold character293
  congr 1
  have hkexp : k + 1 = 1 + k := by omega
  rw [hkexp]
  push_cast
  ring

private theorem powerSum_floor_k7q2 (L : ℝ) (n : ℕ) (hfloor : ⌊L⌋₊ = n) (β : ℝ) :
    powerSum293 L β = powerSum293 (n : ℝ) β := by
  unfold powerSum293
  rw [hfloor, Nat.floor_natCast]

private theorem lemma5_from_EL_k7q2 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ) (hs : 2 ≤ s)
    (hμ : ∀ i, μ i ≠ 0) (hε : 0 < ε) (ν c lam rho : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hlam0 : 0 ≤ lam) (hrho0 : 0 < rho)
    (hEL : ∀ n : ℕ, EL n lam ≤ rho ^ n)
    (hgap : c * Real.log 2 < lam * ν - Real.log rho) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      volume.real (Set.Ioo (0 : ℝ) 1 ∩
        {β : ℝ | ν * cutoff293 s μ ε X < ‖powerSum293 (cutoff293 s μ ε X) β‖}) ≤
        C * X ^ (-c) := by
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply Finset.sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _, abs_pos.mpr (hμ 0)⟩
  have hcut := cutoff_tendsto353 s μ ε hM hε
  set rate : ℝ := lam * ν - Real.log rho with hrate
  set a : ℝ := c * Real.log 2 with ha
  have hc_log2_pos : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have ha_pos : 0 < a := hc_log2_pos
  have hrate_c : a < rate := hgap
  have hrate_pos : 0 < rate := lt_trans ha_pos hrate_c
  set delta : ℝ := rate - a with hdelta
  have hdelta_pos : 0 < delta := by rw [hdelta]; linarith
  have hCnonneg : 0 ≤ 11 * Real.exp rate * (1 + lam / delta) *
      ((2 * ∑ i : Fin s, |μ i|) / ε) ^ c := by positivity
  refine ⟨11 * Real.exp rate * (1 + lam / delta) *
      ((2 * ∑ i : Fin s, |μ i|) / ε) ^ c, hCnonneg, ?_⟩
  filter_upwards [hcut.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with X hL1 hX1
  set L := cutoff293 s μ ε X with hLdef
  set n := ⌊L⌋₊ with hndef
  have hLpos : 0 < L := by linarith
  have hn1 : 1 ≤ n := by
    have h1 : ((1 : ℕ) : ℝ) ≤ L := by simpa using hL1
    exact Nat.le_floor h1
  have hnpos : 0 < n := by omega
  have hnL : (n : ℝ) ≤ L := Nat.floor_le hLpos.le
  have hLlt : L < (n : ℝ) + 1 := Nat.lt_floor_add_one L
  have hXpos : 0 < X := by linarith
  set d : ℝ := ν * L / (n : ℝ) with hddef
  have hdn : d * (n : ℝ) = ν * L := by
    rw [hddef]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  set A : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩
    {β : ℝ | ν * cutoff293 s μ ε X < ‖powerSum293 (cutoff293 s μ ε X) β‖}
  set B : Set ℝ := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ d * (n : ℝ) < ‖Gpaper n α‖}
  have hAB : A ⊆ B := by
    rintro β ⟨hβ, hβbad⟩
    refine ⟨⟨le_of_lt hβ.1, hβ.2.le⟩, ?_⟩
    rw [hdn]
    have hp : powerSum293 L β = Gpaper n β := by
      rw [hLdef, powerSum_floor_k7q2 L n hndef β]
      exact powerSum_eq_Gpaper_k7q2 n β
    rwa [← hp]
  have hBfin : volume B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    exact measure_Icc_lt_top.ne
  have hmeas_le : volume.real A ≤ volume.real (devSet n d) := by
    calc volume.real A ≤ volume.real B := measureReal_mono hAB hBfin
      _ = volume.real (devSet n d) := by
        simp only [MeasureTheory.measureReal_def]
        rw [measure_transfer n d]
  have hdev := devSet_le n d hlam0
  have hELn := hEL n
  have hELnonneg : 0 ≤ EL n lam := (EL_pos n lam).le
  have hfactor0 : 0 ≤ 11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) := by positivity
  have hlin : 11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) * EL n lam ≤
      11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) * rho ^ n :=
    mul_le_mul_of_nonneg_left hELn hfactor0
  have hdev_ofReal : volume (devSet n d) ≤
      ENNReal.ofReal (11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) * rho ^ n) :=
    hdev.trans (ENNReal.ofReal_le_ofReal hlin)
  have hdev_real : volume.real (devSet n d) ≤
      11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) * rho ^ n := by
    have hto := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hdev_ofReal
    have hrhs : 0 ≤ 11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) * rho ^ n := by positivity
    rw [measureReal_def]
    refine hto.trans_eq ?_
    exact ENNReal.toReal_ofReal hrhs
  have hbd0 : volume.real A ≤
      11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * d * (n : ℝ))) * rho ^ n :=
    hmeas_le.trans hdev_real
  have hbd1 : volume.real A ≤ 11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * ν * L)) * rho ^ n := by
    simpa [hdn, mul_assoc] using hbd0
  -- exact power identity for rho^n
  have hlogrho_eq : Real.log rho = lam * ν - rate := by rw [hrate]; ring
  have hrho_eq : rho ^ n = Real.exp ((n : ℝ) * (lam * ν - rate)) := by
    rw [← Real.rpow_natCast rho n, Real.rpow_def_of_pos hrho0]
    congr 1
    rw [hlogrho_eq]
    ring
  have hexp_bound : Real.exp (-(lam * ν * L)) * rho ^ n ≤
      Real.exp rate * Real.exp (-(rate * L)) := by
    rw [hrho_eq, ← Real.exp_add]
    have hE : -(lam * ν * L) + (n : ℝ) * (lam * ν - rate) ≤ rate - rate * L := by
      have h1 : (n : ℝ) ≥ L - 1 := by linarith
      have hLmn : 0 ≤ lam * ν * (L - (n : ℝ)) :=
        mul_nonneg (by positivity) (by linarith)
      have h2 : rate * (L - 1) ≤ rate * (n : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hrate_pos.le
      nlinarith [hLmn, h2]
    calc Real.exp (-(lam * ν * L) + (n : ℝ) * (lam * ν - rate))
        ≤ Real.exp (rate - rate * L) := Real.exp_le_exp.mpr hE
      _ = Real.exp rate * Real.exp (-(rate * L)) := by
            rw [show rate - rate * L = rate + (-(rate * L)) by ring, Real.exp_add]
  have hbd2 : volume.real A ≤
      11 * (1 + lam * (n : ℝ)) * (Real.exp rate * Real.exp (-(rate * L))) := by
    calc volume.real A
        ≤ 11 * (1 + lam * (n : ℝ)) * Real.exp (-(lam * ν * L)) * rho ^ n := hbd1
      _ = 11 * (1 + lam * (n : ℝ)) *
            (Real.exp (-(lam * ν * L)) * rho ^ n) := by ring
      _ ≤ 11 * (1 + lam * (n : ℝ)) * (Real.exp rate * Real.exp (-(rate * L))) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
  have habsorb : (1 + lam * L) * Real.exp (-(delta * L)) ≤ 1 + lam / delta := by
    have haL : 0 ≤ delta * L := mul_nonneg hdelta_pos.le (by linarith [hL1])
    have hEge1 : 1 ≤ Real.exp (delta * L) := by
      linarith [Real.add_one_le_exp (delta * L), haL]
    have hq : 0 ≤ lam / delta := div_nonneg hlam0 hdelta_pos.le
    have h1 : lam * L ≤ (lam / delta) * (Real.exp (delta * L) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (delta * L)) hq
      have e : (lam / delta) * (delta * L) = lam * L := by
        field_simp [hdelta_pos.ne']
      nlinarith [hmul, e]
    have h2 : 1 + lam * L ≤ (1 + lam / delta) * Real.exp (delta * L) := by
      have hmain : 1 + (lam / delta) * (Real.exp (delta * L) - 1) ≤
          (1 + lam / delta) * Real.exp (delta * L) := by
        have hdiff : (1 + lam / delta) * Real.exp (delta * L) -
            (1 + (lam / delta) * (Real.exp (delta * L) - 1)) =
            (Real.exp (delta * L) - 1) + lam / delta := by ring
        linarith [hEge1, hq, hdiff]
      linarith [h1, hmain]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (delta * L))]
    exact h2
  have hbd3 : volume.real A ≤
      11 * (1 + lam * L) * (Real.exp rate * Real.exp (-(rate * L))) := by
    refine hbd2.trans ?_
    have h1 : (1 + lam * (n : ℝ)) ≤ 1 + lam * L := by gcongr
    have hfac0 : 0 ≤ Real.exp rate * Real.exp (-(rate * L)) := by positivity
    have h11 : 11 * (1 + lam * (n : ℝ)) ≤ 11 * (1 + lam * L) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    exact mul_le_mul_of_nonneg_right h11 hfac0
  have hexp_split : Real.exp (-(rate * L)) = Real.exp (-(delta * L)) * Real.exp (-(a * L)) := by
    rw [show -(rate * L) = -(delta * L) + -(a * L) by rw [hdelta]; ring, Real.exp_add]
  have hbd4 : volume.real A ≤
      11 * Real.exp rate * (1 + lam / delta) * Real.exp (-(a * L)) := by
    have hfac0 : 0 ≤ 11 * Real.exp rate := by positivity
    have h1 : 11 * Real.exp rate * ((1 + lam * L) * Real.exp (-(delta * L))) ≤
        11 * Real.exp rate * (1 + lam / delta) :=
      mul_le_mul_of_nonneg_left habsorb hfac0
    have h2 : 0 ≤ Real.exp (-(a * L)) := (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc volume.real A
        ≤ 11 * (1 + lam * L) * (Real.exp rate * Real.exp (-(rate * L))) := hbd3
      _ = (11 * Real.exp rate * ((1 + lam * L) * Real.exp (-(delta * L)))) *
            Real.exp (-(a * L)) := by rw [hexp_split]; ring
      _ ≤ (11 * Real.exp rate * (1 + lam / delta)) * Real.exp (-(a * L)) := h3
  -- relate exp(-a L) to X^{-c}
  have h2Lpos : 0 < (2 : ℝ) ^ L := Real.rpow_pos_of_pos (by norm_num) L
  have hexp_rpow : Real.exp (-(a * L)) = ((2 : ℝ) ^ L) ^ (-c) := by
    rw [Real.rpow_def_of_pos h2Lpos]
    congr 1
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [ha]
    ring
  have hargpos : 0 < ε * X / (2 * ∑ i : Fin s, |μ i|) := by positivity
  have hcutpow : (2 : ℝ) ^ L = ε * X / (2 * ∑ i : Fin s, |μ i|) := by
    rw [hLdef]
    unfold cutoff293
    exact Real.rpow_logb (b := 2) (x := ε * X / (2 * ∑ i : Fin s, |μ i|))
      (by norm_num) (by norm_num) hargpos
  have hsplit_rpow : (ε * X / (2 * ∑ i : Fin s, |μ i|) : ℝ) ^ (-c) =
      ((2 * ∑ i : Fin s, |μ i|) / ε) ^ c * X ^ (-c) := by
    have hrew : ε * X / (2 * ∑ i : Fin s, |μ i|) = (ε / (2 * ∑ i : Fin s, |μ i|)) * X := by ring
    rw [hrew, Real.mul_rpow (by positivity) hXpos.le, Real.rpow_neg_eq_inv_rpow]
    congr 1
    rw [inv_div]
  refine hbd4.trans_eq ?_
  rw [hexp_rpow, hcutpow, hsplit_rpow]
  ring


/-- LEAF: CITED. P0079 page 8, Lemma 5 (Pintz and Ruzsa [21], section 7), with the
authors' computation (30): for `ν = 0.91237810306`,
`|{α ∈ (0, 1) : |G(α)| > νL}| ≪_{M,ε} X^{-4/5-10^{-20}}`. -/
theorem lemma5_tr_p2 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ) (hs : 2 ≤ s) (hμ : ∀ i, μ i ≠ 0)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      volume.real (Set.Ioo (0 : ℝ) 1 ∩ badG (cutoff293 s μ ε X) nuTr) ≤
        C * X ^ (-(4 / 5 + 1 / 10 ^ 20 : ℝ)) := by
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply Finset.sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _, abs_pos.mpr (hμ 0)⟩
  have hgap : (4 / 5 + 1 / 10 ^ 20 : ℝ) * Real.log 2 <
      (321327 / 250000 : ℝ) * nuTr - Real.log (463881925201 / 250000000000 : ℝ) := by
    have hlog2 := log_two_le_k7q2
    have hlogrho := log_rho_tr_bound_k7q2
    have hcpos : 0 ≤ (4 / 5 + 1 / 10 ^ 20 : ℝ) := by norm_num
    have h1 : (4 / 5 + 1 / 10 ^ 20 : ℝ) * Real.log 2 ≤
        (4 / 5 + 1 / 10 ^ 20 : ℝ) * (346573590279973 / 500000000000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 hcpos
    have hnum : (4 / 5 + 1 / 10 ^ 20 : ℝ) * (346573590279973 / 500000000000000 : ℝ) +
        (618169130431063 / 1000000000000000 : ℝ) <
        (321327 / 250000 : ℝ) * nuTr := by
      rw [nuTr]; norm_num
    linarith
  obtain ⟨C, hC, hbound⟩ := lemma5_from_EL_k7q2 s μ ε hs hμ hε nuTr
    (4 / 5 + 1 / 10 ^ 20) (321327 / 250000) (463881925201 / 250000000000)
    (by norm_num [nuTr]) (by norm_num) (by norm_num) (by norm_num) EL_cert_tr_k7q2 hgap
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with X hX
  simpa [badG] using hX

/-- LEAF: CITED. P0079 page 8, Lemma 5 with (29): for `ν = 0.83372131685`,
`|{α ∈ (0, 1) : |G(α)| > νL}| ≪_{M,ε} X^{-2/3-10^{-20}}`. -/
theorem lemma5_alg_p2 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ) (hs : 2 ≤ s) (hμ : ∀ i, μ i ≠ 0)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      volume.real (Set.Ioo (0 : ℝ) 1 ∩ badG (cutoff293 s μ ε X) nuAlg) ≤
        C * X ^ (-(2 / 3 + 1 / 10 ^ 20 : ℝ)) := by
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply Finset.sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _, abs_pos.mpr (hμ 0)⟩
  have hgap : (2 / 3 + 1 / 10 ^ 20 : ℝ) * Real.log 2 <
      (43343 / 40000 : ℝ) * nuAlg - Real.log (194341164181 / 125000000000 : ℝ) := by
    have hlog2 := log_two_le_k7q2
    have hlogrho := log_rho_alg_bound_k7q2
    have hcpos : 0 ≤ (2 / 3 + 1 / 10 ^ 20 : ℝ) := by norm_num
    have h1 : (2 / 3 + 1 / 10 ^ 20 : ℝ) * Real.log 2 ≤
        (2 / 3 + 1 / 10 ^ 20 : ℝ) * (346573590279973 / 500000000000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 hcpos
    have hnum : (2 / 3 + 1 / 10 ^ 20 : ℝ) * (346573590279973 / 500000000000000 : ℝ) +
        (22065072776267 / 50000000000000 : ℝ) <
        (43343 / 40000 : ℝ) * nuAlg := by
      rw [nuAlg]; norm_num
    linarith
  obtain ⟨C, hC, hbound⟩ := lemma5_from_EL_k7q2 s μ ε hs hμ hε nuAlg
    (2 / 3 + 1 / 10 ^ 20) (43343 / 40000) (194341164181 / 125000000000)
    (by norm_num [nuAlg]) (by norm_num) (by norm_num) (by norm_num) EL_cert_alg_k7q2 hgap
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with X hX
  simpa [badG] using hX

/-! ### From Lemma 5 on `(0, 1)` to `|m2| ≪ s L^2 X^{-c}`, page 10, PROVED -/

/-- `G` has period one. -/
theorem powerSum_periodic_p2 (L β : ℝ) (k : ℤ) : powerSum293 L (β + k) = powerSum293 L β := by
  unfold powerSum293
  apply sum_congr rfl; intro m _
  rw [show (2 : ℝ) ^ m * (β + k) = 2 ^ m * β + ((2 ^ m * k : ℤ) : ℝ) by push_cast; ring,
    character_add293, character_int353, mul_one]

theorem badG_measurable_p2 (L ν : ℝ) : MeasurableSet (badG L ν) := by
  unfold badG
  apply measurableSet_lt measurable_const
  apply Continuous.measurable
  unfold powerSum293 character293
  fun_prop

/-- Each unit interval carries the same exceptional measure as `(0, 1)`. -/
theorem unit_shift_p2 (L ν : ℝ) (k : ℤ) :
    volume (Set.Ico (k : ℝ) (k + 1) ∩ badG L ν) ≤ volume (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) := by
  have hset : Set.Ico (k : ℝ) (k + 1) ∩ badG L ν =
      (fun β : ℝ => β + (-(k : ℝ))) ⁻¹' (Set.Ico (0 : ℝ) 1 ∩ badG L ν) := by
    ext β
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, badG, Set.mem_setOf_eq]
    have hp : powerSum293 L (β + -(k : ℝ)) = powerSum293 L β := by
      have := powerSum_periodic_p2 L (β + -(k : ℝ)) k
      rw [show β + -(k : ℝ) + k = β by ring] at this
      exact this.symm
    rw [hp]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨?_, ?_⟩, h3⟩ <;> linarith
  rw [hset, measure_preimage_add_right]
  have hsub : Set.Ico (0 : ℝ) 1 ∩ badG L ν ⊆ (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) ∪ {0} := by
    intro β ⟨⟨h1, h2⟩, h3⟩
    rcases eq_or_lt_of_le h1 with h | h
    · right; exact h.symm
    · left; exact ⟨⟨h, h2⟩, h3⟩
  calc volume (Set.Ico (0 : ℝ) 1 ∩ badG L ν)
      ≤ volume ((Set.Ioo (0 : ℝ) 1 ∩ badG L ν) ∪ {0}) := measure_mono hsub
    _ ≤ volume (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) + volume ({0} : Set ℝ) := measure_union_le _ _
    _ = _ := by rw [Real.volume_singleton, add_zero]

/-- A symmetric interval `[-R, R]` meets at most `2⌈R⌉ + 1` unit intervals. -/
theorem interval_cover_p2 (L ν R : ℝ) (hR : 0 ≤ R) :
    volume ({β : ℝ | |β| ≤ R} ∩ badG L ν) ≤
      ((2 * ⌈R⌉ + 1 : ℤ).toNat : ENNReal) * volume (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) := by
  set N := ⌈R⌉
  have hsub : {β : ℝ | |β| ≤ R} ∩ badG L ν ⊆
      ⋃ k ∈ Finset.Icc (-N) N, Set.Ico (k : ℝ) (k + 1) ∩ badG L ν := by
    intro β ⟨hβ, hb⟩
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico, Finset.mem_Icc]
    have hβ' := abs_le.mp (show |β| ≤ R from hβ)
    refine ⟨⌊β⌋, ⟨?_, ?_⟩, ⟨Int.floor_le β, Int.lt_floor_add_one β⟩, hb⟩
    · have : -(N : ℝ) ≤ β := by linarith [Int.le_ceil R]
      have h2 : ((-N : ℤ) : ℝ) ≤ β := by push_cast; exact this
      exact Int.le_floor.mpr h2
    · exact Int.floor_le_floor (hβ'.2.trans (Int.le_ceil R)) |>.trans (by simp [N])
  calc volume ({β : ℝ | |β| ≤ R} ∩ badG L ν)
      ≤ volume (⋃ k ∈ Finset.Icc (-N) N, Set.Ico (k : ℝ) (k + 1) ∩ badG L ν) :=
        measure_mono hsub
    _ ≤ ∑ k ∈ Finset.Icc (-N) N, volume (Set.Ico (k : ℝ) (k + 1) ∩ badG L ν) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-N) N, volume (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) :=
        Finset.sum_le_sum (fun k _ => unit_shift_p2 L ν k)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        congr 2
        omega

/-- P0079 page 10: `|m2| ≤ ∑_i (2 |μ_i| L^2 + 3) / |μ_i| · |E(ν)|`, from the scaling
`β = μ_i α` and the covering of `[-|μ_i| L^2, |μ_i| L^2]` by unit intervals. PROVED. -/
theorem m2_measure_le_p2 (s : ℕ) (ν : ℝ) (μ : ℕ → ℝ) (ε X : ℝ) (hμ : ∀ i, μ i ≠ 0) :
    volume.real (m2set s ν μ ε X) ≤
      (∑ i : Fin s, (2 * (cutoff293 s μ ε X) ^ 2 + 3 / |μ i|)) *
        volume.real (Set.Ioo (0 : ℝ) 1 ∩ badG (cutoff293 s μ ε X) ν) := by
  set L := cutoff293 s μ ε X
  set E0 := Set.Ioo (0 : ℝ) 1 ∩ badG L ν
  have hE0 : volume E0 < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_Ioo_lt_top
  let B : Fin s → Set ℝ := fun i => (fun α => μ i * α) ⁻¹' ({β : ℝ | |β| ≤ |μ i| * L ^ 2} ∩ badG L ν)
  have hsub : m2set s ν μ ε X ⊆ ⋃ i, B i := by
    intro α ⟨hmin, hbad⟩
    obtain ⟨i, hi⟩ := hbad
    simp only [Set.mem_iUnion]
    refine ⟨i, ?_, hi⟩
    simp only [Set.mem_setOf_eq, abs_mul]
    exact mul_le_mul_of_nonneg_left hmin.2 (abs_nonneg _)
  have hB : ∀ i, volume (B i) ≤ ENNReal.ofReal (2 * L ^ 2 + 3 / |μ i|) * volume E0 := by
    intro i
    have hμi : 0 < |μ i| := abs_pos.mpr (hμ i)
    have hR : 0 ≤ |μ i| * L ^ 2 := by positivity
    rw [Real.volume_preimage_mul_left (hμ i)]
    have hc := interval_cover_p2 L ν (|μ i| * L ^ 2) hR
    have hN : (((2 * ⌈|μ i| * L ^ 2⌉ + 1 : ℤ).toNat : ℕ) : ℝ) ≤ 2 * (|μ i| * L ^ 2) + 3 := by
      have h1 := Int.ceil_lt_add_one (|μ i| * L ^ 2)
      have h0 : (0 : ℤ) ≤ ⌈|μ i| * L ^ 2⌉ := Int.ceil_nonneg hR
      have : (((2 * ⌈|μ i| * L ^ 2⌉ + 1 : ℤ).toNat : ℕ) : ℝ) =
          ((2 * ⌈|μ i| * L ^ 2⌉ + 1 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; push_cast; linarith
    calc ENNReal.ofReal |(μ i)⁻¹| * volume ({β : ℝ | |β| ≤ |μ i| * L ^ 2} ∩ badG L ν)
        ≤ ENNReal.ofReal |(μ i)⁻¹| *
            (((2 * ⌈|μ i| * L ^ 2⌉ + 1 : ℤ).toNat : ENNReal) * volume E0) := by gcongr
      _ = ENNReal.ofReal (|(μ i)⁻¹| * (((2 * ⌈|μ i| * L ^ 2⌉ + 1 : ℤ).toNat : ℝ))) *
            volume E0 := by
          rw [← mul_assoc, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * L ^ 2 + 3 / |μ i|) * volume E0 := by
          gcongr
          rw [abs_inv]
          calc |μ i|⁻¹ * (((2 * ⌈|μ i| * L ^ 2⌉ + 1 : ℤ).toNat : ℕ) : ℝ)
              ≤ |μ i|⁻¹ * (2 * (|μ i| * L ^ 2) + 3) :=
                mul_le_mul_of_nonneg_left hN (by positivity)
            _ = 2 * L ^ 2 + 3 / |μ i| := by field_simp
  have htot : volume (m2set s ν μ ε X) ≤
      ENNReal.ofReal (∑ i : Fin s, (2 * L ^ 2 + 3 / |μ i|)) * volume E0 := by
    calc volume (m2set s ν μ ε X) ≤ volume (⋃ i, B i) := measure_mono hsub
      _ ≤ ∑ i, volume (B i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin s, ENNReal.ofReal (2 * L ^ 2 + 3 / |μ i|) * volume E0 :=
          Finset.sum_le_sum (fun i _ => hB i)
      _ = ENNReal.ofReal (∑ i : Fin s, (2 * L ^ 2 + 3 / |μ i|)) * volume E0 := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  have hfin : ENNReal.ofReal (∑ i : Fin s, (2 * L ^ 2 + 3 / |μ i|)) * volume E0 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE0.ne
  have := ENNReal.toReal_mono hfin htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  exact this

/-- P0079 page 10: `|m2| ≪ s L^2 X^{-c}` from Lemma 5 on `(0, 1)`, for `L ≥ 1`. PROVED from
the hypothesis on `(0, 1)`. -/
theorem m2_from_lemma5_p2 (s : ℕ) (ν : ℝ) (μ : ℕ → ℝ) (ε : ℝ) (c C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ i, μ i ≠ 0) (hM : 0 < ∑ i : Fin s, |μ i|) (hε : 0 < ε)
    (H : ∀ᶠ X : ℝ in atTop,
      volume.real (Set.Ioo (0 : ℝ) 1 ∩ badG (cutoff293 s μ ε X) ν) ≤ C * X ^ (-c)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ X : ℝ in atTop,
      volume.real (m2set s ν μ ε X) ≤ C' * s * (cutoff293 s μ ε X) ^ 2 * X ^ (-c) := by
  set K := 2 + 3 * ∑ j : Fin s, 1 / |μ j|
  have hK : 0 ≤ K := by positivity
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  filter_upwards [H, (cutoff_tendsto353 s μ ε hM hε).eventually (eventually_ge_atTop 1)]
    with X hX hL
  set L := cutoff293 s μ ε X
  have hm := m2_measure_le_p2 s ν μ ε X hμ
  have hterm : ∀ i : Fin s, 2 * L ^ 2 + 3 / |μ i| ≤ K * L ^ 2 := by
    intro i
    have h1 : 3 / |μ i| ≤ 3 * ∑ j : Fin s, 1 / |μ j| := by
      have := Finset.single_le_sum (f := fun j : Fin s => 1 / |μ j|)
        (fun j _ => by positivity) (Finset.mem_univ i)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have : 3 * ∑ j : Fin s, 1 / |μ j| ≤ 3 * (∑ j : Fin s, 1 / |μ j|) * L ^ 2 := by
      have h0 : 0 ≤ 3 * ∑ j : Fin s, 1 / |μ j| := by positivity
      nlinarith
    rw [show K * L ^ 2 = 2 * L ^ 2 + 3 * (∑ j : Fin s, 1 / |μ j|) * L ^ 2 by ring]
    linarith
  have hsum : (∑ i : Fin s, (2 * L ^ 2 + 3 / |μ i|)) ≤ s * (K * L ^ 2) := by
    calc (∑ i : Fin s, (2 * L ^ 2 + 3 / |μ i|)) ≤ ∑ _i : Fin s, K * L ^ 2 :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = s * (K * L ^ 2) := by simp
  have hv0 : 0 ≤ volume.real (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) := measureReal_nonneg
  have hs0 : 0 ≤ (s : ℝ) * (K * L ^ 2) := by positivity
  calc volume.real (m2set s ν μ ε X)
      ≤ (∑ i : Fin s, (2 * L ^ 2 + 3 / |μ i|)) *
          volume.real (Set.Ioo (0 : ℝ) 1 ∩ badG L ν) := hm
    _ ≤ (s * (K * L ^ 2)) * (C * X ^ (-c)) := mul_le_mul hsum hX hv0 hs0
    _ = C * K * s * L ^ 2 * X ^ (-c) := by ring

/-- P0079 page 10: "by Lemma 5, we know that `|m2| ≪_{M,ε} s L^2 X^{-c}`", with
`c = 4/5 + 10^{-20}` and `ν = 0.91237810306` from (30), page 8.
PROVED from `lemma5_tr_p2`, the cited Lemma 5 on `(0, 1)`. -/
theorem pintz_ruzsa_tr_p2 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ) (hs : 2 ≤ s) (hμ : ∀ i, μ i ≠ 0)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      volume.real (m2set s nuTr μ ε X) ≤
        C * s * (cutoff293 s μ ε X) ^ 2 * X ^ (-(4 / 5 + 1 / 10 ^ 20 : ℝ)) := by
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, mem_univ _, abs_pos.mpr (hμ 0)⟩
  obtain ⟨C, hC, H⟩ := lemma5_tr_p2 s μ ε hs hμ hε hε'
  exact m2_from_lemma5_p2 s nuTr μ ε _ C hC hμ hM hε H

/-- P0079 page 10, as `pintz_ruzsa_tr_p2`, with `c = 2/3 + 10^{-20}` and
`ν = 0.83372131685` from (29), page 8. PROVED from `lemma5_alg_p2`. -/
theorem pintz_ruzsa_alg_p2 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ) (hs : 2 ≤ s) (hμ : ∀ i, μ i ≠ 0)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      volume.real (m2set s nuAlg μ ε X) ≤
        C * s * (cutoff293 s μ ε X) ^ 2 * X ^ (-(2 / 3 + 1 / 10 ^ 20 : ℝ)) := by
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, mem_univ _, abs_pos.mpr (hμ 0)⟩
  obtain ⟨C, hC, H⟩ := lemma5_alg_p2 s μ ε hs hμ hε hε'
  exact m2_from_lemma5_p2 s nuAlg μ ε _ C hC hμ hM hε H

/-- LEAF: CITED. P0079 page 11, display (39), arguing as in section 4 of Bruedern, Cook and
Perelli [2]: `∫_{m2} |S(λ1α) S(λ2α)|^2 K(α, η) dα ≪_ε η X^{8/3+ε'}` for `λ1/λ2` algebraic. -/
theorem bcp39_alg_p2 (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ha : IsAlg (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in m2set s nuAlg μ ε X, twoPrimeMoment l1 l2 η ε X α) ≤
        C * η * X ^ (8 / 3 + ε') := by
  sorry

/-- LEAF: CITED. P0079 page 11, the display before (43), after section 8 of Cook and
Harman [4] and pages 221 to 223 of Harman [8]:
`∫_{m2} |S(λ1α) S(λ2α)|^2 K(α, η) dα ≪ η^2 X^{14/5+ε'} + η X^{13/5+ε'}` for `λ1/λ2`
transcendental. -/
theorem cook_harman_tr_p2 (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ht : IsTr (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in m2set s nuTr μ ε X, twoPrimeMoment l1 l2 η ε X α) ≤
        C * (η ^ 2 * X ^ (14 / 5 + ε') + η * X ^ (13 / 5 + ε')) := by
  sorry

/-! ### Display (38), PROVED -/

theorem twoPrimeMoment_integrable_p2 (l1 l2 η ε X : ℝ) :
    Integrable (twoPrimeMoment l1 l2 η ε X) := by
  let P := ∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)), |log p|
  have hP : 0 ≤ P := sum_nonneg (fun _ _ => abs_nonneg _)
  have hc : Continuous (fun α : ℝ =>
      ‖primeSum293 ε X (l1 * α) * primeSum293 ε X (l2 * α)‖ ^ 2) := by
    unfold primeSum293 character293
    fun_prop
  apply (kernel_integrable293 η).bdd_mul (c := (P * P) ^ 2) hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro α
  change |‖primeSum293 ε X (l1 * α) * primeSum293 ε X (l2 * α)‖ ^ 2| ≤ (P * P) ^ 2
  rw [abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul]
  exact mul_le_mul (primeSum_norm_le293 ε X (l1 * α))
    (primeSum_norm_le293 ε X (l2 * α)) (norm_nonneg _) hP

theorem m2set_measurable_p2 (s : ℕ) (ν : ℝ) (μ : ℕ → ℝ) (ε X : ℝ) :
    MeasurableSet (m2set s ν μ ε X) := by
  have hbad : MeasurableSet (badPower353 s ν μ ε X) := by
    unfold badPower353
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    apply measurableSet_lt measurable_const
    apply Continuous.measurable
    unfold powerSum293 character293
    fun_prop
  apply MeasurableSet.inter _ hbad
  unfold minor293
  measurability

theorem m2set_finite_p2 (s : ℕ) (ν : ℝ) (μ : ℕ → ℝ) (ε X : ℝ) :
    volume (m2set s ν μ ε X) < ⊤ := by
  set L := cutoff293 s μ ε X
  have hsub : m2set s ν μ ε X ⊆ Set.Icc (-(L ^ 2)) (L ^ 2) := by
    intro α hα
    have h := hα.1.2
    exact abs_le.mp h
  exact (measure_mono hsub).trans_lt measure_Icc_lt_top

/-- P0079 page 11, display (38), pointwise: with `|G| ≤ L` and `2uv ≤ λu^2 + v^2/λ`,
`|integrand| ≤ L^s / 2 (λ |S1 S2|^2 K + K / λ)`. PROVED. -/
theorem integrand_amgm_p2 (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε X α lam : ℝ)
    (hL : 0 ≤ cutoff293 s μ ε X) (hlam : 0 < lam) :
    ‖integrand293 s l1 l2 μ γ η ε X α‖ ≤
      (cutoff293 s μ ε X) ^ s / 2 *
        (lam * twoPrimeMoment l1 l2 η ε X α + kernel293 η α / lam) := by
  have hG : ‖∏ i : Fin s, powerSum293 (cutoff293 s μ ε X) (μ i * α)‖ ≤
      (cutoff293 s μ ε X) ^ s := by
    calc
      _ ≤ ∏ i : Fin s, ‖powerSum293 (cutoff293 s μ ε X) (μ i * α)‖ := norm_prod_le _ _
      _ ≤ ∏ _ : Fin s, cutoff293 s μ ε X := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        refine (powerSum_norm_le293 _ _).trans ?_
        simpa using Nat.floor_le hL
      _ = _ := by simp
  set u := ‖primeSum293 ε X (l1 * α) * primeSum293 ε X (l2 * α)‖
  set K := kernel293 η α
  have hK : 0 ≤ K := kernel_nonneg293 η α
  have hu : 0 ≤ u := norm_nonneg _
  have hamgm : u * K ≤ (lam * (u ^ 2 * K) + K / lam) / 2 := by
    have h : 0 ≤ K * (lam * u - 1) ^ 2 / lam := by positivity
    have e : (lam * (u ^ 2 * K) + K / lam) / 2 - u * K = K * (lam * u - 1) ^ 2 / lam / 2 := by
      field_simp; ring
    nlinarith
  have hnorm : ‖integrand293 s l1 l2 μ γ η ε X α‖ =
      u * ‖∏ i : Fin s, powerSum293 (cutoff293 s μ ε X) (μ i * α)‖ * K := by
    simp only [integrand293, norm_mul, character_norm293, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK, u, K]
  rw [hnorm]
  unfold twoPrimeMoment
  calc u * ‖∏ i : Fin s, powerSum293 (cutoff293 s μ ε X) (μ i * α)‖ * K
      ≤ u * (cutoff293 s μ ε X) ^ s * K := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hu) hK
    _ = (cutoff293 s μ ε X) ^ s * (u * K) := by ring
    _ ≤ (cutoff293 s μ ε X) ^ s * ((lam * (u ^ 2 * K) + K / lam) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (pow_nonneg hL _)
    _ = _ := by ring

/-- P0079 page 11, display (38), integrated: for every `λ > 0`,
`|I(X; m2)| ≤ L^s / 2 (λ ∫_{m2} |S1 S2|^2 K + η^2 |m2| / λ)`. PROVED. -/
theorem cauchy38_p2 (s : ℕ) (l1 l2 : ℝ) (ν : ℝ) (μ : ℕ → ℝ) (γ η ε X lam : ℝ)
    (hL : 0 ≤ cutoff293 s μ ε X) (hlam : 0 < lam) :
    ‖∫ α in m2set s ν μ ε X, integrand293 s l1 l2 μ γ η ε X α‖ ≤
      (cutoff293 s μ ε X) ^ s / 2 *
        (lam * (∫ α in m2set s ν μ ε X, twoPrimeMoment l1 l2 η ε X α) +
          η ^ 2 * volume.real (m2set s ν μ ε X) / lam) := by
  set E := m2set s ν μ ε X
  have hE := m2set_measurable_p2 s ν μ ε X
  have hEf := m2set_finite_p2 s ν μ ε X
  have hF := (integrand_integrable293 s l1 l2 μ γ η ε X).norm.integrableOn (s := E)
  have hT := (twoPrimeMoment_integrable_p2 l1 l2 η ε X).integrableOn (s := E)
  have hKi := (kernel_integrable293 η).integrableOn (s := E)
  have hR : IntegrableOn (fun α => (cutoff293 s μ ε X) ^ s / 2 *
      (lam * twoPrimeMoment l1 l2 η ε X α + kernel293 η α / lam)) E :=
    ((hT.const_mul lam).add (hKi.div_const lam)).const_mul _
  have hKE : (∫ α in E, kernel293 η α) ≤ η ^ 2 * volume.real E := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := kernel293 η)
      (C := η ^ 2) hEf (fun α _ => by
        rw [Real.norm_of_nonneg (kernel_nonneg293 η α)]; exact kernel_le293 η α)
    exact (le_abs_self _).trans (by simpa using this)
  calc ‖∫ α in E, integrand293 s l1 l2 μ γ η ε X α‖
      ≤ ∫ α in E, ‖integrand293 s l1 l2 μ γ η ε X α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in E, (cutoff293 s μ ε X) ^ s / 2 *
          (lam * twoPrimeMoment l1 l2 η ε X α + kernel293 η α / lam) :=
        setIntegral_mono_on hF hR hE (fun α _ => integrand_amgm_p2 s l1 l2 μ γ η ε X α lam hL hlam)
    _ = (cutoff293 s μ ε X) ^ s / 2 *
          (lam * (∫ α in E, twoPrimeMoment l1 l2 η ε X α) +
            (∫ α in E, kernel293 η α) / lam) := by
        rw [integral_const_mul, integral_add (hT.const_mul lam) (hKi.div_const lam),
          integral_const_mul, integral_div]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := div_le_div_of_nonneg_right hKE hlam.le
        linarith

/-! ### Displays (40) and (43): the exponent count, PROVED -/

/-- The cutoff is `L = (log X + log(ε/(2M))) / log 2`. -/
theorem cutoff_formula_p2 (s : ℕ) (μ : ℕ → ℝ) (ε X : ℝ) (hM : 0 < ∑ i : Fin s, |μ i|)
    (hε : 0 < ε) (hX : 0 < X) :
    cutoff293 s μ ε X = (log X + log (ε / (2 * ∑ i : Fin s, |μ i|))) / log 2 := by
  unfold cutoff293
  rw [Real.logb, show ε * X / (2 * ∑ i : Fin s, |μ i|) =
    X * (ε / (2 * ∑ i : Fin s, |μ i|)) by ring, Real.log_mul hX.ne' (by positivity)]

/-- P0079 pages 11 to 12, the passage from (38) to (40) and (43): if
`∫_{m2} |S1 S2|^2 K ≤ α0 X^ζ` and `|m2| ≤ β0 L^2 X^{-c}` with `ζ - c < 2`, then the choice
`λ = X^{1 - ζ - ρ}`, `ρ = (2 - ζ + c)/2`, in (38) gives `|I(X; m2)| ≤ δ η X L^s` for every
`δ > 0` and large `X`. PROVED. -/
theorem bad_from_bounds_p2 (s : ℕ) (μ : ℕ → ℝ) (ε η : ℝ) (hM : 0 < ∑ i : Fin s, |μ i|)
    (hε : 0 < ε) (hη : 0 < η) (ζ c : ℝ) (hgap : ζ - c < 2) (A V Inorm : ℝ → ℝ)
    (α0 β0 : ℝ) (hα0 : 0 ≤ α0) (hβ0 : 0 ≤ β0)
    (hA : ∀ᶠ X : ℝ in atTop, A X ≤ α0 * X ^ ζ)
    (hV : ∀ᶠ X : ℝ in atTop, V X ≤ β0 * (cutoff293 s μ ε X) ^ 2 * X ^ (-c))
    (hI : ∀ᶠ X : ℝ in atTop, ∀ lam : ℝ, 0 < lam →
      Inorm X ≤ (cutoff293 s μ ε X) ^ s / 2 * (lam * A X + η ^ 2 * V X / lam)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, Inorm X ≤ δ * η * X * (cutoff293 s μ ε X) ^ s := by
  intro δ hδ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 - ζ + c) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℝ, b0 = log (ε / (2 * ∑ i : Fin s, |μ i|)) := ⟨_, rfl⟩
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = η ^ 2 * β0 * 2 / (log 2) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hρ0).bound
    (c := δ * η / (D + 1)) (by positivity)
  have hT := (tendsto_rpow_atTop hρ0).eventually
    (eventually_ge_atTop ((α0 + D * b0 ^ 2) / (δ * η)))
  filter_upwards [hA, hV, hI, hlo, hT, eventually_ge_atTop (1 : ℝ),
    (cutoff_tendsto353 s μ ε hM hε).eventually (eventually_ge_atTop 0)]
    with X hAX hVX hIX hloX hTX hX1 hL0
  have hX0 : 0 < X := by linarith
  set L := cutoff293 s μ ε X with hLdef
  have hlogX : 0 ≤ log X := log_nonneg hX1
  -- the eventual size bound
  have hLsq : L ^ 2 ≤ 2 * ((log X) ^ 2 + b0 ^ 2) / (log 2) ^ 2 := by
    rw [hLdef, cutoff_formula_p2 s μ ε X hM hε hX0, ← hb0, div_pow,
      div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg (log X - b0)]
  have hlo' : (log X) ^ 2 ≤ δ * η / (D + 1) * X ^ ρ := by
    have := hloX
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_two] at this
  have hsize : α0 + η ^ 2 * β0 * L ^ 2 ≤ 2 * δ * η * X ^ ρ := by
    have h1 : η ^ 2 * β0 * L ^ 2 ≤ D * ((log X) ^ 2 + b0 ^ 2) := by
      calc η ^ 2 * β0 * L ^ 2 ≤ η ^ 2 * β0 * (2 * ((log X) ^ 2 + b0 ^ 2) / (log 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = D * ((log X) ^ 2 + b0 ^ 2) := by rw [hD]; ring
    have h2 : D * (log X) ^ 2 ≤ δ * η * X ^ ρ := by
      calc D * (log X) ^ 2 ≤ (D + 1) * (log X) ^ 2 := by nlinarith
        _ ≤ (D + 1) * (δ * η / (D + 1) * X ^ ρ) := mul_le_mul_of_nonneg_left hlo' (by positivity)
        _ = δ * η * X ^ ρ := by field_simp
    have h3 : α0 + D * b0 ^ 2 ≤ δ * η * X ^ ρ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ * η)).mp hTX
      linarith
    nlinarith
  -- the choice of `λ`
  have hlam : 0 < X ^ (1 - ζ - ρ) := Real.rpow_pos_of_pos hX0 _
  have hI1 := hIX (X ^ (1 - ζ - ρ)) hlam
  have e1 : X ^ (1 - ζ - ρ) * X ^ ζ = X ^ (1 - ρ) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have e2 : X ^ (-c) / X ^ (1 - ζ - ρ) = X ^ (1 - ρ) := by
    rw [← Real.rpow_sub hX0]; congr 1; rw [hρ]; ring
  have e3 : X ^ (1 - ρ) * X ^ ρ = X := by
    rw [← Real.rpow_add hX0]; simp
  have hb1 : X ^ (1 - ζ - ρ) * A X ≤ α0 * X ^ (1 - ρ) := by
    calc X ^ (1 - ζ - ρ) * A X ≤ X ^ (1 - ζ - ρ) * (α0 * X ^ ζ) :=
          mul_le_mul_of_nonneg_left hAX hlam.le
      _ = α0 * (X ^ (1 - ζ - ρ) * X ^ ζ) := by ring
      _ = α0 * X ^ (1 - ρ) := by rw [e1]
  have hb2 : η ^ 2 * V X / X ^ (1 - ζ - ρ) ≤ η ^ 2 * β0 * L ^ 2 * X ^ (1 - ρ) := by
    rw [div_le_iff₀ hlam]
    calc η ^ 2 * V X ≤ η ^ 2 * (β0 * L ^ 2 * X ^ (-c)) :=
          mul_le_mul_of_nonneg_left hVX (by positivity)
      _ = η ^ 2 * β0 * L ^ 2 * (X ^ (-c) / X ^ (1 - ζ - ρ)) * X ^ (1 - ζ - ρ) := by
          field_simp
      _ = _ := by rw [e2]
  have hLs : 0 ≤ L ^ s / 2 := by positivity
  have hX1ρ : 0 < X ^ (1 - ρ) := Real.rpow_pos_of_pos hX0 _
  calc Inorm X ≤ L ^ s / 2 * (X ^ (1 - ζ - ρ) * A X + η ^ 2 * V X / X ^ (1 - ζ - ρ)) := hI1
    _ ≤ L ^ s / 2 * (X ^ (1 - ρ) * (α0 + η ^ 2 * β0 * L ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hLs
        nlinarith
    _ ≤ L ^ s / 2 * (X ^ (1 - ρ) * (2 * δ * η * X ^ ρ)) := by
        apply mul_le_mul_of_nonneg_left _ hLs
        exact mul_le_mul_of_nonneg_left hsize hX1ρ.le
    _ = δ * η * (X ^ (1 - ρ) * X ^ ρ) * L ^ s := by ring
    _ = δ * η * X * L ^ s := by rw [e3]

/-! ### The leaf `minor_bad353` -/

/-- P0079 pages 11 to 12, displays (38) and (43), the transcendental case of section 7.
CONDITIONAL ON `pintz_ruzsa_tr_p2` and `cook_harman_tr_p2`, used with `ε' = 10^{-21}`;
this proof has no open step of its own. -/
theorem minor_bad_tr_p2 (ν : ℝ) (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2))
    (hc : ν = nuTr ∧ IsTr (l1 / l2))
    (hμ : ∀ i, μ i ≠ 0) (r1 r2 : ℚ)
    (hr1 : (r1 : ℝ) = l1 / μ 0) (hr2 : (r2 : ℝ) = l2 / μ 1)
    (hη : 0 < η) (hη1 : η < |l1 / r1.num|) (hη2 : η < |l2 / r2.num|)
    (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖∫ α in (minor293 X (cutoff293 s μ ε X) ∩ badPower353 s ν μ ε X),
        integrand293 s l1 l2 μ γ η ε X α‖ ≤
        δ * η * X * (cutoff293 s μ ε X) ^ s := by
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, mem_univ _, abs_pos.mpr (hμ 0)⟩
  have hε1 : ε < 1 := by
    have H := (lt_div_iff₀ (by positivity : 0 < 8 * l1)).mp hε'
    nlinarith [mul_pos hε (show 0 < l1 by linarith)]
  have hI : ∀ᶠ X : ℝ in atTop, ∀ lam : ℝ, 0 < lam →
      ‖∫ α in m2set s ν μ ε X, integrand293 s l1 l2 μ γ η ε X α‖ ≤
        (cutoff293 s μ ε X) ^ s / 2 *
          (lam * (∫ α in m2set s ν μ ε X, twoPrimeMoment l1 l2 η ε X α) +
            η ^ 2 * volume.real (m2set s ν μ ε X) / lam) := by
    filter_upwards [(cutoff_tendsto353 s μ ε hM hε).eventually (eventually_ge_atTop 0)]
      with X hL lam hlam
    exact cauchy38_p2 s l1 l2 ν μ γ η ε X lam hL hlam
  have he : (0 : ℝ) < 1 / 10 ^ 21 := by norm_num
  obtain ⟨hν, htr⟩ := hc
  subst hν
  obtain ⟨CA, hCA, HA⟩ := cook_harman_tr_p2 s l1 l2 μ η ε hs h1 h2 hr hi htr hμ hη hε hε'
    (1 / 10 ^ 21) he
  obtain ⟨CV, hCV, HV⟩ := pintz_ruzsa_tr_p2 s μ ε hs hμ hε hε1
  have hA' : ∀ᶠ X : ℝ in atTop,
      (∫ α in m2set s nuTr μ ε X, twoPrimeMoment l1 l2 η ε X α) ≤
        CA * (η ^ 2 + η) * X ^ (14 / 5 + 1 / 10 ^ 21 : ℝ) := by
    filter_upwards [HA, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hmono : X ^ (13 / 5 + 1 / 10 ^ 21 : ℝ) ≤ X ^ (14 / 5 + 1 / 10 ^ 21 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    refine hX.trans ?_
    have hp : 0 ≤ X ^ (14 / 5 + 1 / 10 ^ 21 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono hη.le]
  exact bad_from_bounds_p2 s μ ε η hM hε hη (14 / 5 + 1 / 10 ^ 21) (4 / 5 + 1 / 10 ^ 20)
    (by norm_num) _ _ _ (CA * (η ^ 2 + η)) (CV * s) (by positivity) (by positivity)
    hA' HV hI

/-- P0079 pages 11 to 12, displays (38) to (40) and (43): the exact statement of
`minor_bad353`, both cases. CONDITIONAL ON `pintz_ruzsa_tr_p2`, `pintz_ruzsa_alg_p2`,
`bcp39_alg_p2` and `cook_harman_tr_p2`, used with `ε' = 10^{-21}`; this proof has no open step
of its own. -/
theorem minor_bad_p2 (ν : ℝ) (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2))
    (hc : (ν = nuTr ∧ IsTr (l1 / l2)) ∨ (ν = nuAlg ∧ IsAlg (l1 / l2)))
    (hμ : ∀ i, μ i ≠ 0) (r1 r2 : ℚ)
    (hr1 : (r1 : ℝ) = l1 / μ 0) (hr2 : (r2 : ℝ) = l2 / μ 1)
    (hη : 0 < η) (hη1 : η < |l1 / r1.num|) (hη2 : η < |l2 / r2.num|)
    (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖∫ α in (minor293 X (cutoff293 s μ ε X) ∩ badPower353 s ν μ ε X),
        integrand293 s l1 l2 μ γ η ε X α‖ ≤
        δ * η * X * (cutoff293 s μ ε X) ^ s := by
  rcases hc with htr | ⟨hν, halg⟩
  · exact minor_bad_tr_p2 ν s l1 l2 μ γ η ε hs h1 h2 hr hi htr hμ r1 r2 hr1 hr2 hη hη1 hη2
      hε hε'
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    apply sum_pos' (fun i _ => abs_nonneg _)
    exact ⟨⟨0, by omega⟩, mem_univ _, abs_pos.mpr (hμ 0)⟩
  have hε1 : ε < 1 := by
    have H := (lt_div_iff₀ (by positivity : 0 < 8 * l1)).mp hε'
    nlinarith [mul_pos hε (show 0 < l1 by linarith)]
  have hI : ∀ᶠ X : ℝ in atTop, ∀ lam : ℝ, 0 < lam →
      ‖∫ α in m2set s ν μ ε X, integrand293 s l1 l2 μ γ η ε X α‖ ≤
        (cutoff293 s μ ε X) ^ s / 2 *
          (lam * (∫ α in m2set s ν μ ε X, twoPrimeMoment l1 l2 η ε X α) +
            η ^ 2 * volume.real (m2set s ν μ ε X) / lam) := by
    filter_upwards [(cutoff_tendsto353 s μ ε hM hε).eventually (eventually_ge_atTop 0)]
      with X hL lam hlam
    exact cauchy38_p2 s l1 l2 ν μ γ η ε X lam hL hlam
  have he : (0 : ℝ) < 1 / 10 ^ 21 := by norm_num
  subst hν
  obtain ⟨CA, hCA, HA⟩ := bcp39_alg_p2 s l1 l2 μ η ε hs h1 h2 hr hi halg hμ hη hε hε'
    (1 / 10 ^ 21) he
  obtain ⟨CV, hCV, HV⟩ := pintz_ruzsa_alg_p2 s μ ε hs hμ hε hε1
  have hA' : ∀ᶠ X : ℝ in atTop,
      (∫ α in m2set s nuAlg μ ε X, twoPrimeMoment l1 l2 η ε X α) ≤
        CA * η * X ^ (8 / 3 + 1 / 10 ^ 21 : ℝ) := HA
  exact bad_from_bounds_p2 s μ ε η hM hε hη (8 / 3 + 1 / 10 ^ 21) (2 / 3 + 1 / 10 ^ 20)
    (by norm_num) _ _ _ (CA * η) (CV * s) (by positivity) (by positivity)
    hA' HV hI

end LeanLab.LZPowersOfTwo.Burst8P2

/-
Split of the OPEN HARD leaf `upper_self_scaled_deleted_squarefree_centred_prefix_bound` of
SPLIT_upper_self_scaled_deleted_centred_prefix_bound by the shape of the cofactor n4.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The deleted part of k_m counts
m = p1 p2 p3 n4 with m^c1 ≤ p3 < p2 < p1 < m^c4, n4 free of primes below p3, and the exponent
triple in the deleted set E. The paper evaluates its mass "by the PNT and partial
summation". The Buchstab function ω(u) in the density is the sum over k of the densities of the
n4 with exactly k prime factors, and its first term, k = 1, is 1/u. This file cuts there.

Leaf P, HARD: the terms with n4 a prime. The density is the k = 1 part of the deleted integral,
the triple integral over E of 1 / (a b c (1 - a - b - c)), written inline. Only the prime number
theorem for four primes is needed; no Buchstab function and no conditional input appears.
Leaf C, HARD: the terms with n4 not a prime, centred at the rest of the deleted integral.
Assembly, PROVED here with no open goal: the deleted weight is the sum of the two parts term by term,
the centres add up to upperDeletedIntegral, and the triangle inequality adds the two bounds.

This file adds no definition and edits no existing file. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_centred_prefix_bound
import LeanLab.BHP1997.Upper312PrimeCofactorSquarefreeHelpers
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-! ### Proved helper lemmas for the prime cofactor prefix count -/
/-- Measurability of the deleted set E (copied from the sibling split). -/
private lemma s219f_region_measurable (ε : ℝ) :
    MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
  have hle : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | f q ≤ g q} := fun f g hf hg => (isClosed_le hf hg).measurableSet
  have hpair : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | upperPairRegion ε (f q) (g q)} := by
    intro f g hf hg
    unfold upperPairRegion
    refine (hle _ _ hg hf).inter ((hle _ _ hf continuous_const).inter
      ((hle _ _ continuous_const hg).inter ((hle _ _ hg continuous_const).inter ?_)))
    refine (((hle _ _ (by fun_prop) hf).inter (hle _ _ hf continuous_const)).union
      ((hle _ _ (by fun_prop) continuous_const).union (hle _ _ (by fun_prop) continuous_const)))
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => q.1 := continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  have hcov : MeasurableSet {q : ℝ × ℝ × ℝ | upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
    unfold upperPrimeCovered
    exact (hpair _ _ h1 h2).union ((hpair _ _ h2 h1).union ((hpair _ _ h1 h3).union
      ((hpair _ _ h3 h1).union ((hpair _ _ h2 h3).union ((hpair _ _ h3 h2).union
      ((hpair _ _ (h1.add h2) h3).union ((hpair _ _ h3 (h1.add h2)).union
      ((hpair _ _ (h1.add h3) h2).union ((hpair _ _ h2 (h1.add h3)).union
      ((hpair _ _ (h2.add h3) h1).union (hpair _ _ h1 (h2.add h3))))))))))))
  exact (hle _ _ continuous_const h3).inter ((hle _ _ h3 h2).inter ((hle _ _ h2 h1).inter
    ((hle _ _ h1 continuous_const).inter hcov.compl)))


set_option maxHeartbeats 4000000

/-- The product `m^a m^b m^c m^d` with `a + b + c + d = 1` is `m`, for `m > 0`. -/
private lemma s219f_rpow_prod {m a b c d : ℝ} (hm0 : 0 < m) (hs : a + b + c + d = 1) :
    m ^ a * m ^ b * m ^ c * m ^ d = m := by
  rw [← Real.rpow_add hm0 a b, ← Real.rpow_add hm0 (a + b) c,
    ← Real.rpow_add hm0 (a + b + c) d, hs, Real.rpow_one]

/-- The change of variables transports every condition of `(fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)` to the exponent triple. -/
private lemma s219f_adm_rpow {ε x t m a b c d : ℝ} (hm : 1 < m) (hs : a + b + c + d = 1) :
    (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (m ^ a) (m ^ b) (m ^ c) (m ^ d) ↔
      (x ^ (11 / 20 + ε) < m ∧ m ≤ t ∧ upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ c < d) := by
  have hm0 : 0 < m := by linarith
  have hσ : (0 : ℝ) < Real.log m := Real.log_pos hm
  have hprod := s219f_rpow_prod hm0 hs
  have hdiv : ∀ y : ℝ, Real.log (m ^ y) / Real.log m = y := by
    intro y
    rw [Real.log_rpow hm0 y, mul_div_cancel_right₀ _ hσ.ne']
  have key : ∀ {y z : ℝ}, m ^ y ≤ m ^ z ↔ y ≤ z := by
    intro y z
    constructor
    · intro h
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm0 y) h
      rw [Real.log_rpow hm0, Real.log_rpow hm0] at h1
      exact le_of_mul_le_mul_right h1 hσ
    · intro h
      exact Real.rpow_le_rpow_of_exponent_le hm.le h
  have key' : ∀ {y z : ℝ}, m ^ y < m ^ z ↔ y < z := by
    intro y z
    constructor
    · intro h
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hm0 y) h
      rw [Real.log_rpow hm0, Real.log_rpow hm0] at h1
      exact lt_of_mul_lt_mul_right h1 hσ.le
    · intro h
      exact Real.rpow_lt_rpow_of_exponent_lt hm h
  try dsimp only
  rw [hprod, hdiv a, hdiv b, hdiv c]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr key (and_congr key'
    (and_congr key' (and_congr key' (and_congr Iff.rfl key'))))))

/-- The Jacobian identity: the volume weight of the substitution
`(a, b, c, m) ↦ (m^a, m^b, m^c, m^(1-a-b-c))` turns the four logarithmic weights into
`1 / (a b c d log m)`. -/
private lemma s219f_jac {m a b c d : ℝ} (hm : 1 < m) (hs : a + b + c + d = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1 / (Real.log (m ^ a) * Real.log (m ^ b) * Real.log (m ^ c) * Real.log (m ^ d)) *
        Real.log m ^ 3 = 1 / (a * b * c * d) * (1 / Real.log m) := by
  have hm0 : 0 < m := by linarith
  have hσ : Real.log m ≠ 0 := (Real.log_pos hm).ne'
  have hσ4 : (Real.log m) ^ 4 ≠ 0 := pow_ne_zero 4 hσ
  have habcd : a * b * c * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne') hd.ne'
  have e1 : Real.log (m ^ a) = a * Real.log m := Real.log_rpow hm0 a
  have e2 : Real.log (m ^ b) = b * Real.log m := Real.log_rpow hm0 b
  have e3 : Real.log (m ^ c) = c * Real.log m := Real.log_rpow hm0 c
  have e4 : Real.log (m ^ d) = d * Real.log m := Real.log_rpow hm0 d
  rw [e1, e2, e3, e4, div_mul_eq_mul_div]
  field_simp

/-- Aggregation of the prime-counting input over `n` intervals: the total error in
counting primes in a finite family of intervals of `[2, T]` is at most `n` times the
single-interval error at the largest endpoint, provided every right endpoint is at least
`exp L`. This is the form in which the outer sums `s219f_outer_sum_p3/p2/p1` consume the
prime-counting hypothesis. -/
private lemma s219f_prime_count_intervals
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a b : ℕ → ℝ) (T L : ℝ), 2 ≤ T → 0 < L →
      (∀ i < n, 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T ∧ L ≤ Real.log (b i)) →
      |(∑ i ∈ Finset.range n,
          ((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ)) -
        ∑ i ∈ Finset.range n, ∫ w in (a i)..(b i), 1 / Real.log w| ≤
      C * (n : ℝ) * T * L ^ (-A) := by
  obtain ⟨CF, hCF⟩ := hpnt A hA
  refine ⟨|CF|, abs_nonneg CF, fun n a b T L hT hL h => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have habs : (0 : ℝ) ≤ |CF| := abs_nonneg CF
  have h1 : ∀ i ∈ Finset.range n,
      |((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
        ∫ w in (a i)..(b i), 1 / Real.log w| ≤ |CF| * T * L ^ (-A) := by
    intro i hi
    obtain ⟨h2, h3, h4, h5⟩ := h i (Finset.mem_range.mp hi)
    have h6 : Real.log (b i) ^ (-A) ≤ L ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hL h5 (by linarith)
    have h7 : (0 : ℝ) ≤ Real.log (b i) ^ (-A) :=
      Real.rpow_nonneg (le_trans hL.le h5) _
    have hb0 : (0 : ℝ) ≤ b i := by linarith
    have h8 : (0 : ℝ) ≤ (b i) * Real.log (b i) ^ (-A) := mul_nonneg hb0 h7
    have h9 : (b i) * Real.log (b i) ^ (-A) ≤ T * L ^ (-A) :=
      mul_le_mul h4 h6 h7 hT0
    have h10 : CF * (b i) * Real.log (b i) ^ (-A) ≤ |CF| * (b i) * Real.log (b i) ^ (-A) := by
      have h11 : CF * ((b i) * Real.log (b i) ^ (-A)) ≤
          |CF| * ((b i) * Real.log (b i) ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self CF) h8
      calc CF * (b i) * Real.log (b i) ^ (-A)
          = CF * ((b i) * Real.log (b i) ^ (-A)) := by ring
        _ ≤ |CF| * ((b i) * Real.log (b i) ^ (-A)) := h11
        _ = |CF| * (b i) * Real.log (b i) ^ (-A) := by ring
    have h12 : |CF| * (b i) * Real.log (b i) ^ (-A) ≤ |CF| * T * L ^ (-A) := by
      have := mul_le_mul_of_nonneg_left h9 habs
      calc |CF| * (b i) * Real.log (b i) ^ (-A)
          = |CF| * ((b i) * Real.log (b i) ^ (-A)) := by ring
        _ ≤ |CF| * (T * L ^ (-A)) := this
        _ = |CF| * T * L ^ (-A) := by ring
    exact le_trans (hCF (a i) (b i) h2 h3) (le_trans h10 h12)
  have hsum : (∑ i ∈ Finset.range n,
        ((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ)) -
      ∑ i ∈ Finset.range n, ∫ w in (a i)..(b i), 1 / Real.log w
      = ∑ i ∈ Finset.range n,
          (((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ w in (a i)..(b i), 1 / Real.log w) := (Finset.sum_sub_distrib _ _).symm
  rw [hsum]
  calc |∑ i ∈ Finset.range n,
        (((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
          ∫ w in (a i)..(b i), 1 / Real.log w)|
      ≤ ∑ i ∈ Finset.range n,
          |((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ w in (a i)..(b i), 1 / Real.log w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, |CF| * T * L ^ (-A) := Finset.sum_le_sum h1
    _ = |CF| * (n : ℝ) * T * L ^ (-A) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- Summation of termwise bounds over a triple sum. -/
private lemma s219f_triple_abs (P : Finset ℕ) (f g w : ℕ → ℕ → ℕ → ℝ) (K : ℝ)
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, |f a b c - g a b c| ≤ K * w a b c) :
    |(∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, f a b c) - ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, g a b c| ≤
      K * ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, w a b c := by
  calc _ = |∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, (f a b c - g a b c)| := by
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, |f a b c - g a b c| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
            Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, K * w a b c :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          Finset.sum_le_sum fun c hc => h a ha b hb c hc
    _ = _ := by simp only [Finset.mul_sum]


/-! ### Toolkit for `s219f_change_of_variables`

The change of variables `(m, a, b, c) ↦ (m^a, m^b, m^c, m^(1-a-b-c))` is not available here as a
four-dimensional Jacobian. Instead the four logarithmic coordinates `sᵢ = log uᵢ` are introduced
one at a time, through the one-dimensional substitution `u = exp s`; `Real.exp` is monotone, so
the substitution needs no regularity of the integrand. -/

/-- The substitution `u = exp s` on a positive interval, for an arbitrary integrand. -/
private lemma s219f_int_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (G : ℝ → ℝ) :
    (∫ u in a..b, G u) = ∫ s in Real.log a..Real.log b, Real.exp s * G (Real.exp s) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.log a) (b := Real.log b) (f := Real.exp) (f' := Real.exp) (g := G)
    Real.continuous_exp.continuousOn
    (fun y _ => Real.hasDerivAt_exp y)
    (fun y _ => (Real.exp_pos y).le)
  rw [Real.exp_log ha, Real.exp_log hb] at h
  rw [← h]
  exact intervalIntegral.integral_congr (fun y _ => by simp [Function.comp, mul_comm])

/-- Four nested logarithmic substitutions on a box. -/
private lemma s219f_four_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (F : ℝ → ℝ → ℝ → ℝ → ℝ) :
    (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b, ∫ v in a..b, F u1 u2 u3 v)
      = ∫ s1 in Real.log a..Real.log b, Real.exp s1 *
          ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
            ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
              ∫ s4 in Real.log a..Real.log b, Real.exp s4 *
                F (Real.exp s1) (Real.exp s2) (Real.exp s3) (Real.exp s4) := by
  have h1 : ∀ u1 u2 u3 : ℝ, (∫ v in a..b, F u1 u2 u3 v)
      = ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4) :=
    fun u1 u2 u3 => s219f_int_exp ha hab (fun v => F u1 u2 u3 v)
  have h2 : ∀ u1 u2 : ℝ,
      (∫ u3 in a..b, ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4))
        = ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
            (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)) :=
    fun u1 u2 => s219f_int_exp ha hab
      (fun u3 => ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4))
  have h3 : ∀ u1 : ℝ,
      (∫ u2 in a..b, ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
          (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)))
        = ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
            (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
              (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
                F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))) :=
    fun u1 => s219f_int_exp ha hab
      (fun u2 => ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
        (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)))
  have h4 :
      (∫ u1 in a..b, ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
          (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
            (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
              F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))))
        = ∫ s1 in Real.log a..Real.log b, Real.exp s1 *
            (∫ s2 in Real.log a..Real.log b, Real.exp s2 *
              (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
                (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
                  F (Real.exp s1) (Real.exp s2) (Real.exp s3) (Real.exp s4)))) :=
    s219f_int_exp ha hab
      (fun u1 => ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
        (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
          (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
            F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))))
  rw [show (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b, ∫ v in a..b, F u1 u2 u3 v)
      = ∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b,
          ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4) from by
    apply intervalIntegral.integral_congr
    intro u1 _
    apply intervalIntegral.integral_congr
    intro u2 _
    apply intervalIntegral.integral_congr
    intro u3 _
    exact h1 u1 u2 u3]
  rw [show (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b,
        ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4))
      = ∫ u1 in a..b, ∫ u2 in a..b, ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
          (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
            F u1 u2 (Real.exp s3) (Real.exp s4)) from by
    apply intervalIntegral.integral_congr
    intro u1 _
    apply intervalIntegral.integral_congr
    intro u2 _
    exact h2 u1 u2]
  rw [show (∫ u1 in a..b, ∫ u2 in a..b, ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
        (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)))
      = ∫ u1 in a..b, ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
          (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
            (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
              F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))) from by
    apply intervalIntegral.integral_congr
    intro u1 _
    exact h3 u1]
  exact h4

/-- The left side of the change of variables in the four logarithmic coordinates
`sᵢ = log uᵢ`. -/
private lemma s219f_lhs_log_form {ε x t : ℝ} (ht : 2 ≤ t) :
    (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        (fun (ε x t u1 u2 u3 : ℝ) => ∫ v in (2 : ℝ)..t, if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0) ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3))
      = ∫ s1 in Real.log 2..Real.log t, Real.exp s1 *
          ∫ s2 in Real.log 2..Real.log t, Real.exp s2 *
            ∫ s3 in Real.log 2..Real.log t, Real.exp s3 *
              ∫ s4 in Real.log 2..Real.log t, Real.exp s4 *
                ((if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (Real.exp s1) (Real.exp s2) (Real.exp s3) (Real.exp s4)
                    then 1 / s4 else 0) / (s1 * s2 * s3)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hkey : ∀ u1 u2 u3 : ℝ,
      (fun (ε x t u1 u2 u3 : ℝ) => ∫ v in (2 : ℝ)..t, if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0) ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)
        = ∫ v in (2 : ℝ)..t, (if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0)
            / (Real.log u1 * Real.log u2 * Real.log u3) := by
    intro u1 u2 u3
    simp only [div_eq_mul_inv]
    rw [← intervalIntegral.integral_mul_const]
  simp only [hkey]
  rw [s219f_four_exp h2 ht (fun u1 u2 u3 v =>
    (if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0)
      / (Real.log u1 * Real.log u2 * Real.log u3))]
  simp only [Real.log_exp]

/-! ### The certified grid and the region -/

/-- The left end of the certified grid is at most `upperC1 ε`. -/
private lemma s219f_grid_le_c1 {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperGridReal 0 ≤ upperC1 ε := by
  have h : (49996 : ℝ) / 400000 ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := by
    norm_num
  simp only [upperGridReal, upperGridPoint, upperC1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, add_zero]
  linarith

/-- `upperC4 ε` is at most the right end of the certified grid. -/
private lemma s219f_c4_le_grid {ε : ℝ} (hε : 0 ≤ ε) :
    upperC4 ε ≤ upperGridReal 64 := by
  have h : (1 : ℝ) / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - 0
      ≤ (49996 + 879 * 64 : ℝ) / 400000 := by
    norm_num
  simp only [upperGridReal, upperGridPoint, upperC4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- The right end of the certified grid is below `1/3`, so the fourth exponent is positive on
the grid box. -/
private lemma s219f_grid_lt_third : upperGridReal 64 < 1 / 3 := by
  have h : (49996 + 879 * 64 : ℝ) / 400000 < 1 / 3 := by norm_num
  simpa only [upperGridReal, upperGridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- The left end of the certified grid is positive. -/
private lemma s219f_grid_pos : 0 < upperGridReal 0 := by
  have h : (0 : ℝ) < (49996 : ℝ) / 400000 := by norm_num
  simpa only [upperGridReal, upperGridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, add_zero] using h

/-- On the grid box the fourth exponent `1 - a - b - c` is positive. -/
private lemma s219f_box_four_pos {a b c : ℝ} (ha : a ≤ upperGridReal 64)
    (hb : b ≤ upperGridReal 64) (hc : c ≤ upperGridReal 64) : 0 < 1 - a - b - c := by
  have h := s219f_grid_lt_third
  linarith

/-- Inside the deleted region the weight of the right side is the plain `1 / (a b c (1-a-b-c))`:
the inner test `(1-a-b-c)/c < 1` fails exactly on `c ≤ 1-a-b-c`. -/
private lemma s219f_region_weight {ε a b c : ℝ} (h1 : upperC1 ε ≤ c) (h2 : c ≤ b) (h3 : b ≤ a)
    (h4 : a ≤ upperC4 ε) (h5 : ¬ upperPrimeCovered ε a b c) (h6 : c ≤ 1 - a - b - c)
    (hc : 0 < c) :
    (if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c then
        if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
      else 0) = 1 / (a * b * c * (1 - a - b - c)) := by
  have hlt : ¬ ((1 - a - b - c) / c < 1) := by
    rw [div_lt_one hc]
    linarith
  rw [if_pos ⟨h1, h2, h3, h4, h5⟩, if_neg hlt]

/-- Every admissible quadruple already lies in the box `(2, t]` on which the left side of
`s219f_change_of_variables` integrates, once `Y ≥ 2` and `Y ^ upperC1 ε ≥ 3`. This is what allows
the outer limits `2` and `t` of the four integrals to be relaxed to any interval containing the
admissible range. -/
private lemma s219f_adm_box_mem {ε x t u1 u2 u3 v : ℝ}
    (hY2 : 2 ≤ x ^ (11 / 20 + ε)) (hY3 : 3 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε)
    (hc1pos : 0 < upperC1 ε) (hc4le1 : upperC4 ε ≤ 1)
    (hadm : (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v) :
    u1 ∈ Set.Ioc (2 : ℝ) t ∧ u2 ∈ Set.Ioc (2 : ℝ) t ∧ u3 ∈ Set.Ioc (2 : ℝ) t ∧
      v ∈ Set.Ioc (2 : ℝ) t := by
  try dsimp only at hadm
  obtain ⟨hmY, hmt, hc1, hu3u2, hu2u1, hu1c4, -, hu3v⟩ := hadm
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have hm3 : (3 : ℝ) ≤ (u1 * u2 * u3 * v) ^ upperC1 ε :=
    le_trans hY3 (Real.rpow_le_rpow hY0 hmY.le hc1pos.le)
  have hm1 : (1 : ℝ) < u1 * u2 * u3 * v := by linarith
  have hu3 : 2 < u3 := by linarith
  have hu2 : 2 < u2 := by linarith
  have hu1 : 2 < u1 := by linarith
  have hv : 2 < v := by linarith
  have hu1t : u1 ≤ t := by
    have hle : (u1 * u2 * u3 * v) ^ upperC4 ε ≤ (u1 * u2 * u3 * v) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le hc4le1
    rw [Real.rpow_one] at hle
    linarith
  have h12 : (4 : ℝ) < u1 * u2 := by nlinarith [hu1, hu2]
  have h123 : (8 : ℝ) < u1 * u2 * u3 := by nlinarith [h12, hu3]
  have hprod : (1 : ℝ) ≤ u1 * u2 * u3 := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hvle : v ≤ u1 * u2 * u3 * v := by
    have h := mul_le_mul_of_nonneg_right hprod hv0.le
    simpa using h
  exact ⟨⟨hu1, hu1t⟩, ⟨hu2, by linarith⟩, ⟨hu3, by linarith⟩, ⟨hv, by linarith⟩⟩

/-- The deleted region lies inside the certified grid box. -/
private lemma s219f_region_in_grid {ε a b c : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h1 : upperC1 ε ≤ c) (h2 : c ≤ b) (h3 : b ≤ a) (h4 : a ≤ upperC4 ε) :
    a ∈ Set.Icc (upperGridReal 0) (upperGridReal 64) ∧
      b ∈ Set.Icc (upperGridReal 0) (upperGridReal 64) ∧
      c ∈ Set.Icc (upperGridReal 0) (upperGridReal 64) := by
  have hc1 := s219f_grid_le_c1 hε8
  have hc4 := s219f_c4_le_grid hε
  have hpos := s219f_grid_pos.le
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The four logarithmic weights of the change of variables, multiplied out: after the
substitutions `uᵢ = m^{aᵢ}` the weight `exp s1 * (exp s2 * (exp s3 * (exp s4 * A/(s1 s2 s3))))`
is `exp (s1+s2+s3+s4) / (s1 s2 s3 s4)` times `A * s4`. -/
private lemma s219f_weight_eq {s1 s2 s3 s4 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (h3 : s3 ≠ 0)
    (h4 : s4 ≠ 0) (A : ℝ) :
    Real.exp s1 * (Real.exp s2 * (Real.exp s3 * (Real.exp s4 * (A / (s1 * s2 * s3)))))
      = 1 / (s1 * s2 * s3 * s4) * (A * s4) * Real.exp (s1 + s2 + s3 + s4) := by
  have hs : s1 * s2 * s3 * s4 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  field_simp



/-- Reduction of the prime-cofactor leaf to its exact unweighted four-prime prefix estimate.
The three elementary lemmas are the Abel, segment-card, and centred-norm steps. -/
private lemma deleted_prefix_log_weight_abel (f : ℕ → ℝ) (d E Y : ℝ) (hY : 2 ≤ Y)
    (h : ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t), f m -
        d * ∫ u in Y..t, 1 / Real.log u| ≤ E) :
    ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
          Real.log (m : ℝ) * f m - d * (t - Y)| ≤ E * (Real.log (2 * Y) + 1) := by
  intro t hYt ht
  have hY0 : 0 ≤ Y := by linarith
  have ht0 : 0 ≤ t := by linarith
  set c : ℕ → ℝ := fun k => if ⌊Y⌋₊ < k then f k else 0 with hc
  set li : ℝ → ℝ := fun u => ∫ w in Y..u, 1 / Real.log w with hli
  have hF : ∀ u : ℝ, Y ≤ u → u ≤ 2 * Y → ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ u), f m := by
    intro u hu1 hu2
    have hu0 : 0 ≤ u := by linarith
    rw [hc, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, le_trans h1 (Nat.floor_le_floor hu2)⟩, (Nat.le_floor_iff hu0).mp h1⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨Nat.le_floor h3, h1⟩
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (Nat.floor_le_floor ht)⟩, (Nat.le_floor_iff ht0).mp h2⟩
  have hcont : ∀ u : ℝ, 1 < u → ContinuousAt (fun w : ℝ => 1 / Real.log w) u := by
    intro u hu
    have hl : Real.log u ≠ 0 := (Real.log_pos hu).ne'
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) hl
  have hii : ∀ u : ℝ, Y ≤ u →
      IntervalIntegrable (fun w : ℝ => 1 / Real.log w) MeasureTheory.volume Y u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    intro w hw
    rw [Set.uIcc_of_le hu] at hw
    exact (hcont w (by linarith [hw.1])).continuousWithinAt
  have hmeas : Measurable (fun w : ℝ => 1 / Real.log w) := measurable_const.div Real.measurable_log
  have hdli : ∀ u : ℝ, Y ≤ u → HasDerivAt li (1 / Real.log u) u := fun u hu =>
    intervalIntegral.integral_hasDerivAt_right (hii u hu)
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hcont u (by linarith))
  have hG : ∀ u ∈ Set.uIcc Y t,
      HasDerivAt (fun u => Real.log u * li u - (u - Y)) (u⁻¹ * li u) u := by
    intro u hu
    rw [Set.uIcc_of_le hYt] at hu
    have hu1 : 1 < u := by linarith [hu.1]
    have hl : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have h1 := (Real.hasDerivAt_log (ne_of_gt (by linarith))).mul (hdli u hu.1)
    have h2 := h1.sub ((hasDerivAt_id u).sub_const Y)
    exact h2.congr_deriv (by rw [mul_one_div_cancel hl]; ring)
  have hint1 : IntervalIntegrable (fun u => u⁻¹ * li u) MeasureTheory.volume Y t := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu' := hu
    rw [Set.uIcc_of_le hYt] at hu'
    have h0 : u ≠ 0 := ne_of_gt (by linarith [hu'.1])
    exact ((continuousAt_inv₀ h0).mul (hdli u hu'.1).continuousAt).continuousWithinAt
  have hibp : ∫ u in Y..t, u⁻¹ * li u = Real.log t * li t - (t - Y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint1]
    simp [hli]
  have hdi : MeasureTheory.IntegrableOn (deriv Real.log) (Set.Icc Y t) := by
    rw [Real.deriv_log']
    exact (continuousOn_inv₀.mono
      (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))).integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := Real.log) hY0 hYt
    (fun u hu => Real.differentiableAt_log (ne_of_gt (by linarith [hu.1]))) hdi
  have hint2 : IntervalIntegrable (fun u => u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k)
      MeasureTheory.volume Y t := by
    have h2 := integrableOn_mul_sum_Icc c (m := 0) hY0 hdi
    rw [Real.deriv_log'] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hYt).mpr h2
  have hzero : ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, c k = 0 := Finset.sum_eq_zero (fun k hk => by
    have hk' : ¬ ⌊Y⌋₊ < k := not_lt.mpr (Finset.mem_Icc.mp hk).2
    simp [hc, hk'])
  rw [hzero, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hYt] at hab
  simp only [Real.deriv_log] at hab
  have hlhs : ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
      Real.log (m : ℝ) * f m = ∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊, Real.log (k : ℝ) * c k := by
    rw [hset]
    exact Finset.sum_congr rfl (fun k hk => by simp [hc, (Finset.mem_Ioc.mp hk).1])
  have hR : ∀ u, Y ≤ u → u ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ E :=
    fun u h1 h2 => by
      have h3 := h u h1 (le_trans h2 ht)
      rwa [← hF u h1 (le_trans h2 ht)] at h3
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hR Y le_rfl hYt)
  have hsplit : ∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u) =
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) -
        d * (Real.log t * li t - (t - Y)) := by
    rw [← hibp, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint2 (hint1.const_mul d)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  have hbd : |∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)| ≤ E := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y) (b := t) (C := E / Y)
      (f := fun u => u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) (fun u hu => by
        rw [Set.uIoc_of_le hYt] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu0)]
        have h1 : u⁻¹ ≤ Y⁻¹ := inv_anti₀ (by linarith) hu.1.le
        calc u⁻¹ * |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ Y⁻¹ * E :=
              mul_le_mul h1 (hR u hu.1.le hu.2) (abs_nonneg _) (by positivity)
          _ = E / Y := by ring)
    rw [Real.norm_eq_abs] at h5
    refine le_trans h5 ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ t - Y), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : t - Y ≤ Y) hE0]
  rw [hlhs, hab]
  have hfin : Real.log t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * (t - Y) =
      Real.log t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - d * li t) +
        -(∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) := by
    rw [hsplit]
    ring
  rw [hfin]
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlt2 : Real.log t ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) ht
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hlt]
  have h6 := mul_le_mul_of_nonneg_left (hR t hYt le_rfl) hlt
  have h7 := mul_le_mul_of_nonneg_right hlt2 hE0
  linarith

private lemma deleted_prefix_segment_card (Y t : ℝ) (hY : 0 ≤ Y) (hYt : Y ≤ t) (ht : t ≤ 2 * Y) :
    |(((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t)).card : ℝ) - (t - Y)| ≤ 1 := by
  have ht0 : 0 ≤ t := le_trans hY hYt
  have hfl : ⌊Y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hYt
  have hfl2 : ⌊t⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor ht
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 hfl2⟩, (Nat.le_floor_iff ht0).mp h2⟩
  rw [hset, Nat.card_Ioc, Nat.cast_sub hfl]
  have a1 := Nat.floor_le ht0
  have a2 := Nat.lt_floor_add_one t
  have a3 := Nat.floor_le hY
  have a4 := Nat.lt_floor_add_one Y
  rw [abs_le]
  constructor <;> linarith

private lemma deleted_prime_cofactor_core (S : Finset ℕ) (f : ℕ → ℝ) (d L t Y B : ℝ) (hL : 1 ≤ L)
    (hB : 0 ≤ B)
    (hW : |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ B * (L + 2))
    (hcard : |(S.card : ℝ) - (t - Y)| ≤ 1) :
    ‖∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ))‖ ≤
      3 * B + |d| := by
  have hL0 : 0 < L := by linarith
  have hcast : (∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ)))
      = ((∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsum : ∑ m ∈ S, Real.log (m : ℝ) / L * f m = (1 / L) * ∑ m ∈ S, Real.log (m : ℝ) * f m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have e : ∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) =
      (1 / L) * (∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)) +
        (d / L) * ((t - Y) - (S.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L), abs_div, abs_of_pos hL0]
  have h1 : 1 / L * |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ 3 * B := by
    calc _ ≤ 1 / L * (B * (L + 2)) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ 1 / L * (B * (3 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) (by positivity)
      _ = 3 * B := by field_simp
  have h2 : |d| / L * |(t - Y) - (S.card : ℝ)| ≤ |d| := by
    have hc : |(t - Y) - (S.card : ℝ)| ≤ 1 := by rw [abs_sub_comm]; exact hcard
    calc _ ≤ |d| / L * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ |d| := by rw [mul_one]; exact div_le_self (abs_nonneg d) hL
  linarith

set_option maxHeartbeats 800000 in
private lemma deleted_prime_bound_of_prefix
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hprefix :
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
            t ≤ 2 * x ^ (11 / 20 + ε) →
              |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
                    ((∑ p1 ∈ m.primeFactors.filter
                        (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                      ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                        ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                            (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                          if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                              (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                               (m / p1 / p2 / p3 : ℕ).Prime
                            then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                      (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                        then 1 else 0)) -
                  (∫ a in upperGridReal 0..upperGridReal 64,
                    ∫ b in upperGridReal 0..upperGridReal 64,
                      ∫ c in upperGridReal 0..upperGridReal 64,
                        if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                            ¬ upperPrimeCovered ε a b c then
                          if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                        else 0) *
                    ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u| ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := hprefix (A + 1) (by linarith)
  obtain ⟨C2, hC2⟩ := upper_self_scaled_power_saving hε hε8 A hA
    |∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0|
  refine ⟨max C2 (Real.exp 2) + 3 * |C1| + |C2|, fun x hx t htl htu => ?_⟩
  have hm0 : (0 : ℝ) ≤ max C2 (Real.exp 2) := le_trans (Real.exp_pos 2).le (le_max_right _ _)
  have hxC2 : C2 ≤ x := by
    linarith [le_max_left C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxe : Real.exp 2 ≤ x := by
    linarith [le_max_right C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlx : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hL : 1 ≤ Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_rpow hx0]
    nlinarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by
    have h1 := Real.add_one_le_exp (Real.log (x ^ (11 / 20 + ε)))
    rw [Real.exp_log hY0] at h1
    linarith
  have hlA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hlA1 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlA10 : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by positivity
  have hpre : ∀ s : ℝ, x ^ (11 / 20 + ε) ≤ s → s ≤ 2 * x ^ (11 / 20 + ε) → _ ≤
      |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := fun s hs1 hs2 =>
    le_trans (hC1 x hxC1 s hs1 hs2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0.le) hlA10)
  have hW := deleted_prefix_log_weight_abel _ _ _ _ hY2 hpre t htl htu
  have hlog2 : Real.log (2 * x ^ (11 / 20 + ε)) + 1 ≤ Real.log (x ^ (11 / 20 + ε)) + 2 := by
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith [Real.log_two_lt_d9]
  have hW' := le_trans hW (mul_le_mul_of_nonneg_left hlog2 hB0)
  have hcard := deleted_prefix_segment_card (x ^ (11 / 20 + ε)) t hY0.le htl htu
  refine le_trans (deleted_prime_cofactor_core _ _ _ _ t (x ^ (11 / 20 + ε)) _ hL hB0 hW' hcard) ?_
  have hc1 : upperC1 ε ≤ 1 := by unfold upperC1; norm_num; linarith
  have hYp : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hd := hC2 x hxC2
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0.le hlA0
  have h3 : |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) ≤
      |C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlA1 hY0.le) (abs_nonneg _)
  have h4 : ∀ D : ℝ, 0 ≤ D → D * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤
      C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) → D ≤ C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun D hD h => by nlinarith [mul_le_mul_of_nonneg_left hYp hD]
  have h5 := h4 _ (abs_nonneg _) hd
  have h6 : C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hYL
  have h7 : 0 ≤ max C2 (Real.exp 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_nonneg hm0 hYL
  calc _ ≤ 3 * (|C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by linarith
    _ ≤ (max C2 (Real.exp 2) + 3 * |C1| + |C2|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        linarith
    _ = _ := by ring

/-- Cast algebra for the assembly: a weight that is a sum of two parts, centred at `d`, is the sum
of the two parts centred at `d1` and at `d - d1`. -/
private lemma cofactor_split_alg (lm L k s dp dc d d1 : ℝ) (h : k = dp + dc) :
    (((lm / L * (k * s) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / (L : ℂ)) =
      ((((lm / L * (dp * s) : ℝ) : ℂ) - ((d1 : ℝ) : ℂ) / (L : ℂ)) +
        (((lm / L * (dc * s) : ℝ) : ℂ) - (((d - d1 : ℝ)) : ℂ) / (L : ℂ))) := by
  subst h
  push_cast
  ring

/-- The deleted weight at the self scale is its prime cofactor part plus its composite cofactor
part, term by term in the triple sum of P0069 page 53. -/
private lemma deleted_eq_prime_add_composite (ε : ℝ) (m : ℕ) :
    upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m =
      (∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) +
      (∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ¬ (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) := by
  unfold upperK upperKept
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p1 _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p2 _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p3 _ => ?_)
  by_cases hc : upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
      (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ))
  · simp [hc]
  · by_cases hp : (m / p1 / p2 / p3 : ℕ).Prime
    · simp [hc, hp]
    · simp [hc, hp]

/-- LEAF: the prime cofactor part of the deleted density, P0069 page 53, the k = 1 term of the
Buchstab sum. HARD, for Codex: the terms m = p1 p2 p3 p4 of k_m minus its kept part at the self
scale, p4 a prime, m with no repeated prime factor p ≥ m^c1, weighted by log m over log Y, have on
each segment from Y to t mass d1 over log Y per element up to C Y (log x)^(-A), where d1 is the
integral over the deleted set E of 1 / (a b c (1 - a - b - c)). The PNT with de
la Vallee Poussin error for the four primes and partial summation; no Buchstab function.
Easier than the parent: n4 is a prime and no hypothesis on ω is used.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_prime_cofactor_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact deleted_prime_bound_of_prefix hε hε8
    (upper_self_scaled_deleted_prime_cofactor_prefix_count_of_leaves
      prime_count_interval_log_saving_proved hε hε8 (s219f_region_measurable ε))

/-- LEAF: the composite cofactor part of the deleted density, P0069 page 53, the terms k ≥ 2 of
the Buchstab sum. HARD, for Codex: the terms m = p1 p2 p3 n4 of k_m minus its kept part at the
self scale with n4 not a prime, m with no repeated prime factor p ≥ m^c1, weighted by log m over
log Y, have on each segment from Y to t mass upperDeletedIntegral minus d1, over log Y, per
element up to C Y (log x)^(-A); d1 is the prime cofactor density of the first leaf. Induction on
the number of prime factors of n4 by Buchstab's identity, the PNT at each step.
Easier than the parent: the k = 1 term is removed.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_composite_cofactor_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ¬ (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε - (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨CP, hP⟩ := upper_self_scaled_deleted_squarefree_prime_cofactor_bound hε hε8 A hA
  obtain ⟨CD, hD⟩ := upper_self_scaled_deleted_squarefree_centred_prefix_bound h4 h9 hω hz hε hε8 A hA
  refine ⟨|CP| + |CD| + 1, fun x hx t ht1 ht2 => ?_⟩
  have hPrime := hP x (by linarith [le_abs_self CP, abs_nonneg CD]) t ht1 ht2
  have hDeleted := hD x (by linarith [le_abs_self CD, abs_nonneg CP]) t ht1 ht2
  rw [Finset.sum_congr rfl (fun m _ => cofactor_split_alg _ _ _ _ _ _ (upperDeletedIntegral ω ε)
    (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0)
    (deleted_eq_prime_add_composite ε m)), Finset.sum_add_distrib] at hDeleted
  have hnorm (p c : ℂ) : ‖c‖ ≤ ‖p + c‖ + ‖p‖ := by
    calc
      ‖c‖ = ‖(p + c) - p‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  refine (hnorm _ _).trans ((add_le_add hDeleted hPrime).trans ?_)
  have hx1 : 1 ≤ x := by linarith [abs_nonneg CP, abs_nonneg CD]
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  calc
    _ = (CD + CP) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self CD, le_abs_self CP]) hY) hlog


set_option maxHeartbeats 800000 in
/-- The statement of `upper_self_scaled_deleted_squarefree_centred_prefix_bound` of the imported
file, verbatim, assembled from the prime cofactor leaf and the composite cofactor leaf with no
open goal of its own: the weight splits term by term, the centres add, the triangle inequality adds
the bounds. -/
theorem upper_self_scaled_deleted_squarefree_centred_prefix_bound_of_leaves
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := upper_self_scaled_deleted_squarefree_prime_cofactor_bound hε hε8 A hA
  obtain ⟨C2, hC2⟩ :=
    upper_self_scaled_deleted_squarefree_composite_cofactor_bound h4 h9 hω hz hε hε8 A hA
  refine ⟨max (max C1 C2) 1 + |C1| + |C2|, fun x hx t htl htu => ?_⟩
  have hab : 0 ≤ |C1| + |C2| := by positivity
  have hmx : max (max C1 C2) 1 ≤ x := by linarith
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left C1 C2) (le_max_left _ 1)) hmx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right C1 C2) (le_max_left _ 1)) hmx
  have hxo : (1 : ℝ) ≤ x := le_trans (le_max_right _ 1) hmx
  have e1 := hC1 x hx1 t htl htu
  have e2 := hC2 x hx2 t htl htu
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hxo) _)
  have hc : C1 + C2 ≤ max (max C1 C2) 1 + |C1| + |C2| := by
    have : (0:ℝ) ≤ max (max C1 C2) 1 := le_trans (by norm_num) (le_max_right _ 1)
    linarith [le_abs_self C1, le_abs_self C2]
  rw [Finset.sum_congr rfl (fun m _ => cofactor_split_alg _ _ _ _ _ _ (upperDeletedIntegral ω ε)
    (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0)
    (deleted_eq_prime_add_composite ε m)), Finset.sum_add_distrib]
  refine le_trans (norm_add_le _ _) ?_
  calc _ ≤ C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
        C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add e1 e2
    _ = (C1 + C2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ (max (max C1 C2) 1 + |C1| + |C2|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hc hYL
    _ = _ := by ring

/-- Statement check: the assembly has exactly the type of the unit declaration. -/
example : type_of% @upper_self_scaled_deleted_squarefree_centred_prefix_bound :=
  @upper_self_scaled_deleted_squarefree_centred_prefix_bound_of_leaves


end LeanLab.BHP1997.Upper312Route

/-
Hu 2019 page 195 and Rieger 1968 pages 94 to 96, Satz 3.
DOI https://doi.org/10.1515/crll.1968.231.89
Finite Fourier reduction of the prime square fourth moment.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp577b

open Finset Real MeasureTheory Filter Topology
open LeanLab.Hathi2021.Decomp319a LeanLab.Hathi2021.Decomp570b

namespace LeanLab.Hathi2021.Decomp577d

/-- Helper for Hu page 195 and Rieger page 94. The second moment of a
finite real weighted Fourier sum is its equal frequency energy. -/
theorem finite_fourier_second_moment {ι : Type*} (P : Finset ι)
    (w : ι → ℝ) (m : ι → ℤ) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖∑ i ∈ P, (w i : ℂ) * e ((m i : ℝ) * x)‖ ^ 2) =
      ∑ i ∈ P, ∑ j ∈ P, if m i = m j then w i * w j else 0 := by
  classical
  let F : ℝ → ℂ := fun x => ∑ i ∈ P, (w i : ℂ) * e ((m i : ℝ) * x)
  have hFc : Continuous F := by dsimp [F]; unfold e; fun_prop
  have hprod : IntegrableOn (fun x => F x * (starRingEnd ℂ) (F x)) (Set.Icc (0 : ℝ) 1) :=
    (hFc.mul (continuous_star.comp hFc)).continuousOn.integrableOn_compact isCompact_Icc
  have hexpand (x : ℝ) : F x * (starRingEnd ℂ) (F x) =
      ∑ i ∈ P, ∑ j ∈ P, ((w i * w j : ℝ) : ℂ) * e (((m i - m j : ℤ) : ℝ) * x) := by
    dsimp [F]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have heconj (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
      unfold e
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [map_mul, Complex.conj_ofReal, heconj]
    calc
      (w i : ℂ) * e ((m i : ℝ) * x) * ((w j : ℂ) * e (-((m j : ℝ) * x))) =
          ((w i * w j : ℝ) : ℂ) * (e ((m i : ℝ) * x) * e (-((m j : ℝ) * x))) := by
        push_cast; ring
      _ = _ := by rw [← e_add]; congr 2; push_cast; ring
  have hint : (∫ x in Set.Icc (0 : ℝ) 1, F x * (starRingEnd ℂ) (F x)) =
      ((∑ i ∈ P, ∑ j ∈ P, if m i = m j then w i * w j else 0 : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [integral_finsetSum]
    · rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum, Complex.ofReal_sum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [integral_const_mul, setIntegral_e_int]
        by_cases hm : m i = m j <;> simp [hm, sub_eq_zero]
      · intro j hj
        have hc : Continuous (fun x : ℝ => ((w i * w j : ℝ) : ℂ) *
            e (((m i - m j : ℤ) : ℝ) * x)) := by unfold e; fun_prop
        exact hc.continuousOn.integrableOn_compact isCompact_Icc
    · intro i hi
      have hc : Continuous (fun x : ℝ => ∑ j ∈ P, ((w i * w j : ℝ) : ℂ) *
          e (((m i - m j : ℤ) : ℝ) * x)) := by unfold e; fun_prop
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hpoint (x : ℝ) : (F x * (starRingEnd ℂ) (F x)).re = ‖F x‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre2 : (∫ x in Set.Icc (0 : ℝ) 1, (F x * (starRingEnd ℂ) (F x)).re) =
      (∫ x in Set.Icc (0 : ℝ) 1, F x * (starRingEnd ℂ) (F x)).re := by
    simpa using integral_re hprod
  have hre : (∫ x in Set.Icc (0 : ℝ) 1, ‖F x‖ ^ 2) =
      (∫ x in Set.Icc (0 : ℝ) 1, F x * (starRingEnd ℂ) (F x)).re := by
    rw [← hre2]
    exact setIntegral_congr_fun measurableSet_Icc (fun x hx => (hpoint x).symm)
  rw [hint, Complex.ofReal_re] at hre
  exact hre

/-- Hu page 192. The exact finite prime range used by T. -/
noncomputable def squarePrimes (n₁ n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p : ℕ =>
    p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)

/-- Helper for Hu page 195. The log weight of an ordered pair. -/
noncomputable def pairWeight (p : ℕ × ℕ) : ℝ := Real.log p.1 * Real.log p.2

/-- Helper for Hu page 195. The integer frequency of a prime square pair. -/
def pairFrequency (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2

/-- Rieger page 94, the collisions C x before the parameterization in
 display 15, with four log weights and the Hu lower cutoff.
Both orders of each pair are retained. The two trivial pair matches are excluded. -/
noncomputable def offDiagonalEnergy (n₁ n : ℕ) : ℝ :=
  let Q := (squarePrimes n₁ n).product (squarePrimes n₁ n)
  ∑ i ∈ Q, ∑ j ∈ Q,
    if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
    then pairWeight i * pairWeight j else 0

/-- Helper for Hu page 195. Squaring T gives the finite Fourier sum on
ordered prime pairs, with their exact square frequencies and log weights. -/
theorem T_sq_eq_pair_sum (n₁ n : ℕ) (x : ℝ) :
    T n₁ n x ^ 2 =
      ∑ p ∈ (squarePrimes n₁ n).product (squarePrimes n₁ n),
        (pairWeight p : ℂ) * e ((pairFrequency p : ℝ) * x) := by
  unfold T squarePrimes
  simp only [Finset.product_eq_sprod]
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  dsimp [pairWeight, pairFrequency]
  calc
    (Real.log p : ℂ) * e ((p : ℝ) ^ 2 * x) *
        ((Real.log q : ℂ) * e ((q : ℝ) ^ 2 * x)) =
      ((Real.log p * Real.log q : ℝ) : ℂ) *
        (e ((p : ℝ) ^ 2 * x) * e ((q : ℝ) ^ 2 * x)) := by push_cast; ring
    _ = _ := by rw [← e_add]; congr 2; push_cast; ring

/-- Helper for Hu page 195 and Rieger page 94. The prime square fourth
moment is the full equal frequency energy of the ordered prime pairs. -/
theorem fourth_moment_eq_pair_energy (n₁ n : ℕ) :
    primeSquareFourthMoment n₁ n =
      ∑ i ∈ (squarePrimes n₁ n).product (squarePrimes n₁ n),
        ∑ j ∈ (squarePrimes n₁ n).product (squarePrimes n₁ n),
          if pairFrequency i = pairFrequency j then pairWeight i * pairWeight j else 0 := by
  rw [← finite_fourier_second_moment]
  unfold primeSquareFourthMoment
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change ‖T n₁ n x‖ ^ 4 = ‖∑ p ∈ (squarePrimes n₁ n).product (squarePrimes n₁ n),
    (pairWeight p : ℂ) * e ((pairFrequency p : ℝ) * x)‖ ^ 2
  rw [← T_sq_eq_pair_sum, norm_pow, ← pow_mul]

/-- Helper for Hu page 195 and Rieger page 94. The two trivial ordered
pair matches contribute at most twice the square of the second prime weight sum.
All nontrivial collisions stay in offDiagonalEnergy. -/
theorem fourth_moment_le_diagonal_offDiagonal (n₁ n : ℕ) :
    primeSquareFourthMoment n₁ n ≤
      2 * (∑ p ∈ squarePrimes n₁ n, (Real.log p) ^ 2) ^ 2 + offDiagonalEnergy n₁ n := by
  classical
  let P := squarePrimes n₁ n
  let Q := P.product P
  have hswap (i : ℕ × ℕ) (hi : i ∈ Q) : i.swap ∈ Q := by
    apply Finset.mem_product.mpr
    have hi' := Finset.mem_product.mp hi
    exact ⟨hi'.2, hi'.1⟩
  have hterm (i j : ℕ × ℕ) :
      (if pairFrequency i = pairFrequency j then pairWeight i * pairWeight j else 0) ≤
        (if j = i then pairWeight i ^ 2 else 0) +
        (if j = i.swap then pairWeight i ^ 2 else 0) +
        (if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
          then pairWeight i * pairWeight j else 0) := by
    by_cases hji : j = i
    · subst j
      simp only [eq_self, ite_true, ne_eq, not_true_eq_false, and_false, false_and, true_and, ite_false]
      by_cases hs : i = i.swap
      · rw [if_pos hs]; nlinarith [sq_nonneg (pairWeight i)]
      · rw [if_neg hs]; nlinarith [sq_nonneg (pairWeight i)]
    · by_cases hjs : j = i.swap
      · subst j
        have hw : pairWeight i.swap = pairWeight i := by simp [pairWeight, mul_comm]
        have hf : pairFrequency i = pairFrequency i.swap := by simp [pairFrequency, add_comm]
        simp [hji, hw, hf, pow_two]
      · by_cases hfreq : pairFrequency i = pairFrequency j <;> simp [hji, hjs, hfreq]
  have hinner (i : ℕ × ℕ) (hi : i ∈ Q) :
      (∑ j ∈ Q, ((if j = i then pairWeight i ^ 2 else 0) +
        (if j = i.swap then pairWeight i ^ 2 else 0) +
        (if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
          then pairWeight i * pairWeight j else 0))) =
        2 * pairWeight i ^ 2 + ∑ j ∈ Q,
          if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
          then pairWeight i * pairWeight j else 0 := by
    have h₁ : (∑ j ∈ Q, if j = i then pairWeight i ^ 2 else 0) = pairWeight i ^ 2 := by simp [hi]
    have h₂ : (∑ j ∈ Q, if j = i.swap then pairWeight i ^ 2 else 0) = pairWeight i ^ 2 := by
      simp [hswap i hi]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h₁, h₂]
    ring
  have hdiag : (∑ i ∈ Q, pairWeight i ^ 2) = (∑ p ∈ P, (Real.log p) ^ 2) ^ 2 := by
    dsimp [Q]
    simp only [Finset.product_eq_sprod, Finset.sum_product, pairWeight, mul_pow]
    rw [← Finset.sum_mul_sum, ← pow_two]
  rw [fourth_moment_eq_pair_energy]
  change (∑ i ∈ Q, ∑ j ∈ Q, if pairFrequency i = pairFrequency j
    then pairWeight i * pairWeight j else 0) ≤ _
  calc
    _ ≤ ∑ i ∈ Q, ∑ j ∈ Q, ((if j = i then pairWeight i ^ 2 else 0) +
        (if j = i.swap then pairWeight i ^ 2 else 0) +
        (if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
          then pairWeight i * pairWeight j else 0)) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hterm i j))
    _ = ∑ i ∈ Q, (2 * pairWeight i ^ 2 + ∑ j ∈ Q,
        if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
        then pairWeight i * pairWeight j else 0) := Finset.sum_congr rfl hinner
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiag]
      rfl

/-- Helper for Hu page 195. Chebyshev theta bounds the diagonal fourth
moment contribution uniformly in the common logarithmic cutoff. -/
theorem diagonal_weight_bound (n₁ n : ℕ) (hn : 16 ≤ n) :
    2 * (∑ p ∈ squarePrimes n₁ n, (Real.log p) ^ 2) ^ 2 ≤
      (2 * Real.log 4 ^ 2) * (n : ℝ) * Real.log n ^ 2 := by
  classical
  let P := squarePrimes n₁ n
  let Q := (range (Nat.sqrt n + 1)).filter (fun p : ℕ => p.Prime)
  have hPmem (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ^ 2 ≤ n := by
    have h := Finset.mem_filter.mp hp
    exact ⟨h.2.1, h.2.2.2⟩
  have hsub : P ⊆ Q := by
    intro p hp
    have h := hPmem p hp
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr (Nat.le_sqrt'.2 h.2), h.1⟩
  have hp0 (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log p := by
    exact Real.log_nonneg (by exact_mod_cast (hPmem p hp).1.one_le)
  have hpUpper (p : ℕ) (hp : p ∈ P) : Real.log p ≤ Real.log n := by
    have h := hPmem p hp
    apply Real.log_le_log (by exact_mod_cast h.1.pos)
    exact_mod_cast (le_trans (Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) p) h.2)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsumlog : (∑ p ∈ P, Real.log p) ≤ Chebyshev.theta (Nat.sqrt n : ℝ) := by
    calc
      _ ≤ ∑ p ∈ Q, Real.log p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hnot
        have hprime := (Finset.mem_filter.mp hp).2
        exact Real.log_nonneg (by exact_mod_cast hprime.one_le)
      _ = _ := by rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range]
  have hwt : (∑ p ∈ P, (Real.log p) ^ 2) ≤
      Real.log 4 * (Nat.sqrt n : ℝ) * Real.log n := by
    calc
      _ = ∑ p ∈ P, Real.log p * Real.log p := by simp only [pow_two]
      _ ≤ ∑ p ∈ P, Real.log n * Real.log p :=
        Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hpUpper p hp) (hp0 p hp))
      _ = Real.log n * ∑ p ∈ P, Real.log p := by rw [Finset.mul_sum]
      _ ≤ Real.log n * Chebyshev.theta (Nat.sqrt n : ℝ) := mul_le_mul_of_nonneg_left hsumlog hlogn
      _ ≤ Real.log n * (Real.log 4 * (Nat.sqrt n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) hlogn
      _ = _ := by ring
  have hs0 : 0 ≤ ∑ p ∈ P, (Real.log p) ^ 2 := Finset.sum_nonneg (fun p hp => sq_nonneg _)
  have hsqrt : (Nat.sqrt n : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  calc
    _ ≤ 2 * (Real.log 4 * (Nat.sqrt n : ℝ) * Real.log n) ^ 2 := by gcongr
    _ = (2 * Real.log 4 ^ 2) * (Nat.sqrt n : ℝ) ^ 2 * Real.log n ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Rieger page 94. Count the nontrivial ordered prime square collisions.
The real valued sum is the cardinality of those collisions. -/
noncomputable def collisionCount (n₁ n : ℕ) : ℝ :=
  let Q := (squarePrimes n₁ n).product (squarePrimes n₁ n)
  ∑ i ∈ Q, ∑ j ∈ Q,
    if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0

/-- Helper for Hu page 195 and Rieger page 94. Four logarithmic weights
cost at most log n to power four on the allowed prime range. -/
theorem offDiagonalEnergy_le_count (n₁ n : ℕ) (hn : 16 ≤ n) :
    offDiagonalEnergy n₁ n ≤ Real.log n ^ 4 * collisionCount n₁ n := by
  classical
  let P := squarePrimes n₁ n
  let Q := P.product P
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log p ∧ Real.log p ≤ Real.log n := by
    have hm := Finset.mem_filter.mp hp
    have hpprime := hm.2.1
    have hple : p ≤ n := (Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) p).trans hm.2.2.2
    exact ⟨Real.log_nonneg (by exact_mod_cast hpprime.one_le),
      Real.log_le_log (by exact_mod_cast hpprime.pos) (by exact_mod_cast hple)⟩
  have hw (i : ℕ × ℕ) (hi : i ∈ Q) : 0 ≤ pairWeight i ∧ pairWeight i ≤ Real.log n ^ 2 := by
    have hp := Finset.mem_product.mp hi
    have h₁ := hlog i.1 hp.1
    have h₂ := hlog i.2 hp.2
    dsimp [pairWeight]
    constructor
    · exact mul_nonneg h₁.1 h₂.1
    · simpa only [pow_two] using mul_le_mul h₁.2 h₂.2 h₂.1 hlogn
  have hpw (i j : ℕ × ℕ) (hi : i ∈ Q) (hj : j ∈ Q) :
      pairWeight i * pairWeight j ≤ Real.log n ^ 4 := by
    have h := mul_le_mul (hw i hi).2 (hw j hj).2 (hw j hj).1 (sq_nonneg (Real.log n))
    nlinarith
  unfold offDiagonalEnergy collisionCount
  change (∑ i ∈ Q, ∑ j ∈ Q,
    if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap
    then pairWeight i * pairWeight j else 0) ≤
      Real.log n ^ 4 * (∑ i ∈ Q, ∑ j ∈ Q,
        if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0)
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs <;> simp only [mul_one, mul_zero]
  · exact hpw i j hi hj
  · exact le_rfl

/-- Helper for Rieger page 94. Every prime in `squarePrimes n₁ n` is at most
the integer square root of `n`. -/
theorem squarePrimes_le_sqrt (n₁ n : ℕ) {p : ℕ} (hp : p ∈ squarePrimes n₁ n) :
    p ≤ Nat.sqrt n := by
  have hm := Finset.mem_filter.mp hp
  exact Nat.le_sqrt'.mpr hm.2.2.2

/-- Helper for Rieger page 94. The set of allowed primes is contained in the
range of primes up to `Nat.sqrt n`. -/
theorem squarePrimes_card_le (n₁ n : ℕ) :
    (squarePrimes n₁ n).card ≤ Nat.sqrt n + 1 := by
  classical
  have hsub : squarePrimes n₁ n ⊆ range (Nat.sqrt n + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (squarePrimes_le_sqrt n₁ n hp))
  exact (Finset.card_le_card hsub).trans (by simp [Finset.card_range])

/-- Helper attempt for Rieger Satz 3: a trivial fourth-power bound on the
collision count. Too weak for the `n / log n ^ 3` target, since it is
`O(n ^ 2)`. Kept as a proved comparison for the sieve gap below. -/
theorem collisionCount_le_fourth_power (n₁ n : ℕ) :
    collisionCount n₁ n ≤ ((squarePrimes n₁ n).card : ℝ) ^ 4 := by
  classical
  let P := squarePrimes n₁ n
  let Q := P.product P
  unfold collisionCount
  change (∑ i ∈ Q, ∑ j ∈ Q,
      if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤ _
  have hterm (i j : ℕ × ℕ) :
      (if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  calc
    (∑ i ∈ Q, ∑ j ∈ Q,
        if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0)
        ≤ ∑ i ∈ Q, ∑ j ∈ Q, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (Q.card : ℝ) * (Q.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (P.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
        simp [Q, Finset.card_product, pow_two]
    _ = (P.card : ℝ) ^ 4 := by ring

/-- Helper for Rieger page 94, display 15. Ordered quadruples of odd primes up to `X`
with `p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2`, excluding the two trivial matches.
This is the set counted by `C x` before display 15, rebuilt locally because the
leaf file that defines it imports this module. -/
def oddCollisions_t11939 (X : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((range (X + 1)) ×ˢ (range (X + 1)) ×ˢ (range (X + 1)) ×ˢ (range (X + 1))).filter
    (fun q => q.1.Prime ∧ q.1 ≠ 2 ∧ q.2.1.Prime ∧ q.2.1 ≠ 2 ∧ q.2.2.1.Prime ∧ q.2.2.1 ≠ 2 ∧
      q.2.2.2.Prime ∧ q.2.2.2 ≠ 2 ∧
      q.1 ^ 2 + q.2.1 ^ 2 = q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ∧
      (q.2.2.1, q.2.2.2) ≠ (q.1, q.2.1) ∧ (q.2.2.1, q.2.2.2) ≠ (q.2.1, q.1))

/-- Helper for Rieger page 94, display 15. Tuples `g, u, v, h` with `u, v` coprime and
distinct, such that `g * u + v * h`, `v * h - g * u`, `g * v + u * h`, `u * h - g * v`
are each twice an odd prime at most `X`, with the strict inequalities of display 15.
The odd prime condition is inlined, so no new instance or `Prop` definition is added. -/
def paramQuads_t11939 (X : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((range (2 * X + 1)) ×ˢ (range (2 * X + 1)) ×ˢ (range (2 * X + 1)) ×ˢ
      (range (2 * X + 1))).filter
    (fun t => 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧
      Nat.Coprime t.2.1 t.2.2.1 ∧
      t.1 * t.2.1 < t.2.2.1 * t.2.2.2 ∧ t.1 * t.2.2.1 < t.2.1 * t.2.2.2 ∧
      2 ∣ t.1 * t.2.1 + t.2.2.1 * t.2.2.2 ∧ 2 ∣ t.1 * t.2.2.1 + t.2.1 * t.2.2.2 ∧
      ((t.1 * t.2.1 + t.2.2.1 * t.2.2.2) / 2).Prime ∧
      (t.1 * t.2.1 + t.2.2.1 * t.2.2.2) / 2 ≠ 2 ∧
      (t.1 * t.2.1 + t.2.2.1 * t.2.2.2) / 2 ≤ X ∧
      ((t.2.2.1 * t.2.2.2 - t.1 * t.2.1) / 2).Prime ∧
      (t.2.2.1 * t.2.2.2 - t.1 * t.2.1) / 2 ≠ 2 ∧
      (t.2.2.1 * t.2.2.2 - t.1 * t.2.1) / 2 ≤ X ∧
      ((t.1 * t.2.2.1 + t.2.1 * t.2.2.2) / 2).Prime ∧
      (t.1 * t.2.2.1 + t.2.1 * t.2.2.2) / 2 ≠ 2 ∧
      (t.1 * t.2.2.1 + t.2.1 * t.2.2.2) / 2 ≤ X ∧
      ((t.2.1 * t.2.2.2 - t.1 * t.2.2.1) / 2).Prime ∧
      (t.2.1 * t.2.2.2 - t.1 * t.2.2.1) / 2 ≠ 2 ∧
      (t.2.1 * t.2.2.2 - t.1 * t.2.2.1) / 2 ≤ X)

/-- Helper for Rieger page 94, S124: a collision with the prime 2 on the left is trivial,
by parity. -/
theorem two_collision_t11939 {b c d : ℕ} (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : 2 ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) : (c, d) = (2, b) ∨ (c, d) = (b, 2) := by
  have hc2 := hc.two_le
  have hd2 := hd.two_le
  rcases hb.eq_two_or_odd' with rfl | hbo
  · have hc3 : c < 3 := by nlinarith
    have hd3 : d < 3 := by nlinarith
    left
    have : c = 2 := by omega
    have : d = 2 := by omega
    subst c; subst d; rfl
  · rcases hc.eq_two_or_odd' with rfl | hco
    · left
      have : b ^ 2 = d ^ 2 := by omega
      have := Nat.pow_left_injective (n := 2) (by norm_num) this
      rw [this]
    · rcases hd.eq_two_or_odd' with rfl | hdo
      · right
        have : b ^ 2 = c ^ 2 := by omega
        have := Nat.pow_left_injective (n := 2) (by norm_num) this
        rw [this]
      · exfalso
        have he : Even (c ^ 2 + d ^ 2) := Odd.add_odd (hco.pow) (hdo.pow)
        have ho : Odd (2 ^ 2 + b ^ 2) := Even.add_odd (by decide) hbo.pow
        rw [h] at ho
        exact (Nat.not_even_iff_odd.mpr ho) he

/-- Helper for Rieger page 94, S124: a nontrivial prime square collision has no prime 2. -/
theorem no_two_t11939 {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (h1 : (c, d) ≠ (a, b)) (h2 : (c, d) ≠ (b, a)) :
    a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    rcases two_collision_t11939 hb hc hd h with h' | h' <;> simp_all
  · rintro rfl
    rcases two_collision_t11939 ha hc hd (by omega) with h' | h' <;> simp_all
  · rintro rfl
    rcases two_collision_t11939 hd ha hb (by omega) with h' | h' <;>
      simp only [Prod.mk.injEq] at h' <;> obtain ⟨rfl, rfl⟩ := h' <;> simp_all
  · rintro rfl
    rcases two_collision_t11939 hc ha hb (by omega) with h' | h' <;>
      simp only [Prod.mk.injEq] at h' <;> obtain ⟨rfl, rfl⟩ := h' <;> simp_all

/-- Helper for Rieger page 94, display 15, S124: the arithmetic of the parameterization. -/
theorem param_key_t11939 (p1 p2 p3 p4 : ℕ) (h2 : 0 < p2) (h3 : 0 < p3) (hlt : p3 < p1)
    (heq : p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2) (hnt : (p3, p4) ≠ (p2, p1)) (g u v h : ℕ)
    (hg : g = Nat.gcd (p1 - p3) (p4 - p2)) (hu : u = (p1 - p3) / g)
    (hv : v = (p4 - p2) / g) (hh : h = (p1 + p3) / v) :
    0 < g ∧ 0 < u ∧ 0 < v ∧ u ≠ v ∧ Nat.Coprime u v ∧ g * u < v * h ∧ g * v < u * h ∧
      g * u + v * h = 2 * p1 ∧ v * h - g * u = 2 * p3 ∧ g * v + u * h = 2 * p4 ∧
      u * h - g * v = 2 * p2 ∧ g ≤ p1 ∧ u ≤ p1 ∧ v ≤ p4 ∧ h ≤ p1 + p3 := by
  have hcop : Nat.Coprime u v := by
    rw [hu, hv, hg]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  obtain ⟨a, rfl⟩ : ∃ a, p1 = p3 + a := ⟨p1 - p3, by omega⟩
  have ha : 0 < a := by omega
  have hp4 : p2 < p4 := by nlinarith
  obtain ⟨b, rfl⟩ : ∃ b, p4 = p2 + b := ⟨p4 - p2, by omega⟩
  have hb : 0 < b := by omega
  have hab : a * (2 * p3 + a) = b * (2 * p2 + b) := by
    have h' : ((p3 : ℤ) + a) ^ 2 + (p2 : ℤ) ^ 2 = (p3 : ℤ) ^ 2 + ((p2 : ℤ) + b) ^ 2 := by
      exact_mod_cast heq
    have : (a : ℤ) * (2 * p3 + a) = b * (2 * p2 + b) := by linear_combination h'
    exact_mod_cast this
  simp only [Nat.add_sub_cancel_left] at hg hu hv
  have hg0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ ha
  have hga : g ≤ a := by rw [hg]; exact Nat.gcd_le_left b ha
  obtain ⟨u', hu'⟩ : g ∣ a := by rw [hg]; exact Nat.gcd_dvd_left a b
  obtain ⟨v', hv'⟩ : g ∣ b := by rw [hg]; exact Nat.gcd_dvd_right a b
  have huu : u = u' := by rw [hu, hu', Nat.mul_div_cancel_left _ hg0]
  have hvv : v = v' := by rw [hv, hv', Nat.mul_div_cancel_left _ hg0]
  subst huu hvv
  subst hu' hv'
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have huv : u * (2 * p3 + g * u) = v * (2 * p2 + g * v) := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    calc g * (u * (2 * p3 + g * u)) = g * u * (2 * p3 + g * u) := by ring
      _ = g * v * (2 * p2 + g * v) := hab
      _ = g * (v * (2 * p2 + g * v)) := by ring
  have hvd : v ∣ (2 * p3 + g * u) * u := ⟨2 * p2 + g * v, by rw [mul_comm]; exact huv⟩
  obtain ⟨h', hh'⟩ := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hvd
  have hhh : h = h' := by
    rw [hh, show p3 + g * u + p3 = 2 * p3 + g * u by ring, hh', Nat.mul_div_cancel_left _ hv0]
  subst hhh
  have hd : 2 * p2 + g * v = u * h := by
    apply Nat.eq_of_mul_eq_mul_left hv0
    rw [← huv, hh']; ring
  have hc : 2 * p3 + g * u = v * h := hh'
  have hule : u ≤ g * u := Nat.le_mul_of_pos_left u hg0
  have hvle : v ≤ g * v := Nat.le_mul_of_pos_left v hg0
  have hhle : h ≤ v * h := Nat.le_mul_of_pos_left h hv0
  have hne : u ≠ v := by
    rintro rfl
    apply hnt
    have : p3 = p2 := by omega
    subst this
    simp only [Prod.mk.injEq, true_and] <;> omega
  refine ⟨hg0, hu0, hv0, hne, hcop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Helper for Rieger page 94, display 15, S124: the parameter tuple lies in
`paramQuads_t11939` and determines the four primes. -/
theorem param_mem_t11939 (X p1 p2 p3 p4 : ℕ)
    (hp1 : p1.Prime ∧ p1 ≠ 2 ∧ p1 ≤ X) (hp2 : p2.Prime ∧ p2 ≠ 2 ∧ p2 ≤ X)
    (hp3 : p3.Prime ∧ p3 ≠ 2 ∧ p3 ≤ X) (hp4 : p4.Prime ∧ p4 ≠ 2 ∧ p4 ≤ X)
    (hlt : p3 < p1)
    (heq : p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2) (hnt : (p3, p4) ≠ (p2, p1)) (g u v h : ℕ)
    (hg : g = Nat.gcd (p1 - p3) (p4 - p2)) (hu : u = (p1 - p3) / g)
    (hv : v = (p4 - p2) / g) (hh : h = (p1 + p3) / v) :
    (g, u, v, h) ∈ paramQuads_t11939 X ∧ (g * u + v * h) / 2 = p1 ∧
      (g * v + u * h) / 2 = p4 ∧ (v * h - g * u) / 2 = p3 ∧ (u * h - g * v) / 2 = p2 := by
  obtain ⟨hq1, hn1, hl1⟩ := hp1
  obtain ⟨hq2, hn2, hl2⟩ := hp2
  obtain ⟨hq3, hn3, hl3⟩ := hp3
  obtain ⟨hq4, hn4, hl4⟩ := hp4
  obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14⟩ :=
    param_key_t11939 p1 p2 p3 p4 hq2.pos hq3.pos hlt heq hnt g u v h hg hu hv hh
  have e1 : (g * u + v * h) / 2 = p1 := by rw [hk7]; omega
  have e2 : (g * v + u * h) / 2 = p4 := by rw [hk9]; omega
  have e3 : (v * h - g * u) / 2 = p3 := by rw [hk8]; omega
  have e4 : (u * h - g * v) / 2 = p2 := by rw [hk10]; omega
  refine ⟨?_, e1, e2, e3, e4⟩
  refine Finset.mem_filter.mpr ⟨?_, hk0, hk1, hk2, hk3, hk4, hk5, hk6,
    ⟨p1, by omega⟩, ⟨p4, by omega⟩, ?_, ?_, ?_, ?_⟩
  · simp only [mem_product, mem_range]
    have hk7' : g * u + v * h = 2 * p1 := hk7
    have hk9' : g * v + u * h = 2 * p4 := hk9
    omega
  · rw [e1]; exact ⟨hq1, hn1, hl1⟩
  · rw [e3]; exact ⟨hq3, hn3, hl3⟩
  · rw [e2]; exact ⟨hq4, hn4, hl4⟩
  · rw [e4]; exact ⟨hq2, hn2, hl2⟩

/-- Helper for Rieger page 94 and Satz 3, reduction of the weighted range to odd primes.
The ordered nontrivial collision count with the Hu lower cutoff is at most the number of
odd prime collisions up to `√n`: the cutoff only removes pairs, and a collision containing
the prime 2 is trivial by parity. -/
theorem collisionCount_le_oddCollisions_t11939 (n₁ n : ℕ) :
    collisionCount n₁ n ≤ ((oddCollisions_t11939 (Nat.sqrt n)).card : ℝ) := by
  classical
  unfold collisionCount
  simp only
  rw [← Finset.sum_product' (f := fun i j => if pairFrequency i = pairFrequency j ∧ j ≠ i ∧
    j ≠ i.swap then (1 : ℝ) else 0)]
  rw [Finset.sum_boole]
  have key : ((((squarePrimes n₁ n) ×ˢ (squarePrimes n₁ n)) ×ˢ
      ((squarePrimes n₁ n) ×ˢ (squarePrimes n₁ n))).filter
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => pairFrequency x.1 = pairFrequency x.2 ∧ x.2 ≠ x.1 ∧
        x.2 ≠ x.1.swap)).card ≤ (oddCollisions_t11939 (Nat.sqrt n)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x.1.1, x.1.2, x.2.1, x.2.2))
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
      simp only [coe_filter, Set.mem_setOf_eq, mem_product] at hx
      obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, hf, h1, h2⟩ := hx
      have hmem : ∀ p ∈ squarePrimes n₁ n, p.Prime ∧ p < Nat.sqrt n + 1 := by
        intro p hp
        have hm := Finset.mem_filter.mp hp
        exact ⟨hm.2.1, Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hm.2.2.2)⟩
      obtain ⟨pa, la⟩ := hmem a ha
      obtain ⟨pb, lb⟩ := hmem b hb
      obtain ⟨pc, lc⟩ := hmem c hc
      obtain ⟨pd, ld⟩ := hmem d hd
      have heq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
        unfold pairFrequency at hf; exact_mod_cast hf
      have h2' : (c, d) ≠ (b, a) := h2
      obtain ⟨n1, n2, n3, n4⟩ := no_two_t11939 pa pb pc pd heq h1 h2'
      simp only [oddCollisions_t11939, coe_filter, Set.mem_setOf_eq, mem_product, mem_range]
      exact ⟨⟨la, lb, lc, ld⟩, pa, n1, pb, n2, pc, n3, pd, n4, heq, h1, h2'⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hxy
      rfl
  exact_mod_cast key

/-- Helper for Rieger page 94, display 15, the parameterization. Each odd prime collision
with `p1 > p3` gives one tuple of `paramQuads_t11939`, with `g = gcd`; the case `p1 < p3`
is the same after exchanging the two sides, giving the factor 2. -/
theorem oddCollisions_le_paramQuads_t11939 (X : ℕ) :
    (oddCollisions_t11939 X).card ≤ 2 * (paramQuads_t11939 X).card := by
  classical
  let F : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q =>
    (Nat.gcd (q.1 - q.2.2.1) (q.2.2.2 - q.2.1),
      (q.1 - q.2.2.1) / Nat.gcd (q.1 - q.2.2.1) (q.2.2.2 - q.2.1),
      (q.2.2.2 - q.2.1) / Nat.gcd (q.1 - q.2.2.1) (q.2.2.2 - q.2.1),
      (q.1 + q.2.2.1) / ((q.2.2.2 - q.2.1) / Nat.gcd (q.1 - q.2.2.1) (q.2.2.2 - q.2.1)))
  have hunpack : ∀ q ∈ oddCollisions_t11939 X, q.1.Prime ∧ q.1 ≠ 2 ∧ q.1 ≤ X ∧
      q.2.1.Prime ∧ q.2.1 ≠ 2 ∧ q.2.1 ≤ X ∧
      q.2.2.1.Prime ∧ q.2.2.1 ≠ 2 ∧ q.2.2.1 ≤ X ∧
      q.2.2.2.Prime ∧ q.2.2.2 ≠ 2 ∧ q.2.2.2 ≤ X ∧
      q.1 ^ 2 + q.2.1 ^ 2 = q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ∧
      (q.2.2.1, q.2.2.2) ≠ (q.1, q.2.1) ∧ (q.2.2.1, q.2.2.2) ≠ (q.2.1, q.1) := by
    intro q hq
    obtain ⟨hr, pa, na, pb, nb, pc, nc, pd, nd, heq, h1, h2⟩ := Finset.mem_filter.mp hq
    simp only [mem_product, mem_range] at hr
    obtain ⟨la, lb, lc, ld⟩ := hr
    exact ⟨⟨pa, na, by omega⟩, ⟨pb, nb, by omega⟩, ⟨pc, nc, by omega⟩, ⟨pd, nd, by omega⟩,
      heq, h1, h2⟩
  have hA : ((oddCollisions_t11939 X).filter (fun q => q.2.2.1 < q.1)).card ≤
      (paramQuads_t11939 X).card := by
    apply Finset.card_le_card_of_injOn F
    · intro q hq
      have hq := Finset.mem_filter.mp hq
      obtain ⟨h1, h2, h3, h4, heq, -, hnt⟩ := hunpack _ hq.1
      exact (param_mem_t11939 X q.1 q.2.1 q.2.2.1 q.2.2.2 h1 h2 h3 h4 hq.2 heq hnt
        (F q).1 (F q).2.1 (F q).2.2.1 (F q).2.2.2 rfl rfl rfl rfl).1
    · intro q hq q' hq' hF
      have hq := Finset.mem_filter.mp hq
      have hq' := Finset.mem_filter.mp hq'
      obtain ⟨h1, h2, h3, h4, heq, -, hnt⟩ := hunpack _ hq.1
      obtain ⟨h1', h2', h3', h4', heq', -, hnt'⟩ := hunpack _ hq'.1
      obtain ⟨-, e1, e2, e3, e4⟩ := param_mem_t11939 X q.1 q.2.1 q.2.2.1 q.2.2.2 h1 h2 h3 h4
        hq.2 heq hnt (F q).1 (F q).2.1 (F q).2.2.1 (F q).2.2.2 rfl rfl rfl rfl
      obtain ⟨-, e1', e2', e3', e4'⟩ := param_mem_t11939 X q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 h1'
        h2' h3' h4' hq'.2 heq' hnt' (F q').1 (F q').2.1 (F q').2.2.1 (F q').2.2.2 rfl rfl rfl rfl
      have hF' : F q = F q' := hF
      rw [hF'] at e1 e2 e3 e4
      obtain ⟨a, b, c, d⟩ := q
      obtain ⟨a', b', c', d'⟩ := q'
      simp only at e1 e2 e3 e4 e1' e2' e3' e4'
      rw [← e1, ← e2, ← e3, ← e4, e1', e2', e3', e4']
  have hB : ((oddCollisions_t11939 X).filter (fun q => ¬ q.2.2.1 < q.1)).card ≤
      ((oddCollisions_t11939 X).filter (fun q => q.2.2.1 < q.1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1))
    · rintro ⟨a, b, c, d⟩ hq
      have hq := Finset.mem_filter.mp hq
      obtain ⟨h1, h2, h3, h4, heq, hnt1, hnt⟩ := hunpack _ hq.1
      simp only at h1 h2 h3 h4 heq hnt1 hnt
      have hlt : a < c := by
        rcases Nat.lt_or_ge a c with h | h
        · exact h
        · exfalso
          have hac : a = c := by have := hq.2; simp only at this; omega
          subst hac
          have : b ^ 2 = d ^ 2 := by omega
          have := Nat.pow_left_injective (n := 2) (by norm_num) this
          subst this
          exact hnt1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, h3.1, h3.2.1, h4.1, h4.2.1,
        h1.1, h1.2.1, h2.1, h2.2.1, heq.symm, ?_, ?_⟩, hlt⟩
      · have := h1.2.2; have := h2.2.2; have := h3.2.2; have := h4.2.2
        simp only [mem_product, mem_range]
        omega
      · intro h; apply hnt1; simp only [Prod.mk.injEq] at h ⊢; omega
      · intro h; apply hnt; simp only [Prod.mk.injEq] at h ⊢; omega
    · rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := oddCollisions_t11939 X) (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 < q.1)
  omega

/-- Helper for Rieger page 95: for `n ≥ 16`, `Real.log n ≤ 4 * Real.log (Nat.sqrt n)`. -/
theorem log_le_four_mul_log_sqrt_t11939 {n : ℕ} (hn : 16 ≤ n) :
    Real.log (n : ℝ) ≤ 4 * Real.log (Nat.sqrt n : ℝ) := by
  set X := Nat.sqrt n
  have hX4 : 4 ≤ X := by
    rw [show 4 = Nat.sqrt 16 by norm_num]
    exact Nat.sqrt_le_sqrt hn
  have hlt : n < (X + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hle : n ≤ (X ^ 2) ^ 2 := by
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    exact hlt.le.trans (Nat.pow_le_pow_left h2 2)
  have hle' : (n : ℝ) ≤ ((X : ℝ) ^ 2) ^ 2 := by exact_mod_cast hle
  have hlog : Real.log (n : ℝ) ≤ Real.log (((X : ℝ) ^ 2) ^ 2) :=
    Real.log_le_log (by positivity) hle'
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Helper for Rieger pages 95 and 96, displays 18 to 20: reducing the `X = Nat.sqrt n`
bound in the sieve estimate for `paramQuads_t11939` to the natural scale
`K * n / log n ^ 3`. -/
theorem paramQuads_sqrt_to_n_t11939
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((paramQuads_t11939 X).card : ℝ) ≤ C * (X : ℝ) ^ 2 / Real.log X ^ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((paramQuads_t11939 (Nat.sqrt n)).card : ℝ) ≤ K * (n : ℝ) / Real.log n ^ 3 := by
  obtain ⟨C, hC, X₀, hX₀⟩ := h
  refine ⟨64 * C, by positivity, max 16 (X₀ ^ 2), fun n hn => ?_⟩
  set X := Nat.sqrt n
  have hn16 : 16 ≤ n := le_of_max_le_left hn
  have hnX0 : X₀ ^ 2 ≤ n := le_of_max_le_right hn
  have hXX0 : X₀ ≤ X := Nat.le_sqrt.mpr (by ring_nf at hnX0 ⊢; exact hnX0)
  have hX4 : 4 ≤ X := by
    rw [show 4 = Nat.sqrt 16 by norm_num]
    exact Nat.sqrt_le_sqrt hn16
  have hX4R : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ 4 * Real.log (X : ℝ) := log_le_four_mul_log_sqrt_t11939 hn16
  have hX2_le : (X : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hcard : ((paramQuads_t11939 X).card : ℝ) ≤ C * (X : ℝ) ^ 2 / Real.log (X : ℝ) ^ 3 :=
    hX₀ X hXX0
  have hpow3 : Real.log (n : ℝ) ^ 3 ≤ (4 * Real.log (X : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlogn_pos.le hlog_le 3
  calc ((paramQuads_t11939 X).card : ℝ)
      ≤ C * (X : ℝ) ^ 2 / Real.log (X : ℝ) ^ 3 := hcard
    _ ≤ C * (n : ℝ) / Real.log (X : ℝ) ^ 3 := by gcongr
    _ = 64 * C * (n : ℝ) / (4 * Real.log (X : ℝ)) ^ 3 := by ring
    _ ≤ 64 * C * (n : ℝ) / Real.log (n : ℝ) ^ 3 := by gcongr

/-- LEAF. Rieger 1968 page 94, Satz 3 and display 15, proved on pages 95
and 96 by displays 18 to 20. The ordered nontrivial collision count is
bounded by n divided by log n cubed. The Hu lower cutoff only removes
collisions. This leaf contains no Fourier sum, integral or logarithmic weight. -/
theorem rieger_nontrivial_collision_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ → collisionCount n₁ n ≤ K * (n : ℝ) / Real.log n ^ 3 := by
  -- The reduction of display 15 is fully proved above: the collision count is at
  -- most twice the cardinality of paramQuads_t11939 at X = Nat.sqrt n. The only
  -- open point is the sieve estimate for that cardinality, Rieger displays 18 to
  -- 20. Route: dimension-2 upper-bound sieve for the two linear forms u*g + v*h
  -- and v*h - u*g over each coprime pair u, v with max(u, v) = m, giving a box
  -- count of order (2X/m) ^ 2 / log(2X/m) ^ 2 with singular series bounded by
  -- prod over p not dividing 2*u*v of 1 + 1/(p-1) ^ 2, then sum over m against the
  -- totient weight sum 2*phi(m) * (2X/m) ^ 2, which is O(X ^ 2 / log X ^ 3). The
  -- needed sieve asymptotics, the Mertens-type lower bound for the Selberg sum S
  -- with singular factor, and the totient weight sum are absent from Mathlib and
  -- from LeanLab/PNTSieve; searches recorded in PROGRESS.md 2026-12-23.
  have hsieve : ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((paramQuads_t11939 X).card : ℝ) ≤ C * (X : ℝ) ^ 2 / Real.log X ^ 3 := by
    sorry
  obtain ⟨K₁, hK₁, N₁, hN₁⟩ := paramQuads_sqrt_to_n_t11939 hsieve
  refine ⟨2 * K₁, by positivity, max 16 N₁, fun n₁ n hn _ => ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  have hnN : N₁ ≤ n := (le_max_right _ _).trans hn
  have h1 := collisionCount_le_oddCollisions_t11939 n₁ n
  have h2 : ((oddCollisions_t11939 (Nat.sqrt n)).card : ℝ) ≤
      2 * ((paramQuads_t11939 (Nat.sqrt n)).card : ℝ) := by
    exact_mod_cast oddCollisions_le_paramQuads_t11939 (Nat.sqrt n)
  calc collisionCount n₁ n
      ≤ 2 * ((paramQuads_t11939 (Nat.sqrt n)).card : ℝ) := h1.trans h2
    _ ≤ 2 * (K₁ * (n : ℝ) / Real.log n ^ 3) := by
        exact mul_le_mul_of_nonneg_left (hN₁ n hnN) (by positivity)
    _ = 2 * K₁ * (n : ℝ) / Real.log n ^ 3 := by ring

/-- Hu page 195. CONDITIONAL ON the unweighted nontrivial collision bound.
All Fourier and logarithmic weight steps are proved in this file. -/
theorem rieger_fourth_moment_bound_of_count
    (hcount : ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ → collisionCount n₁ n ≤ K * (n : ℝ) / Real.log n ^ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ →
      primeSquareFourthMoment n₁ n ≤ K * (n : ℝ) * Real.log n ^ 2 := by
  obtain ⟨K, hK, N, hN⟩ := hcount
  refine ⟨2 * Real.log 4 ^ 2 + K, by positivity, max 16 N, ?_⟩
  intro n₁ n hn hle
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogone : 1 ≤ Real.log n := by
    have hlog16 := Real.log_le_log (by norm_num : (0 : ℝ) < 16)
      (show (16 : ℝ) ≤ n by exact_mod_cast hn16)
    have heq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [heq] at hlog16
    linarith [Real.log_two_gt_d9]
  have hoff : offDiagonalEnergy n₁ n ≤ K * (n : ℝ) * Real.log n := by
    calc
      _ ≤ Real.log n ^ 4 * collisionCount n₁ n := offDiagonalEnergy_le_count n₁ n hn16
      _ ≤ Real.log n ^ 4 * (K * (n : ℝ) / Real.log n ^ 3) := mul_le_mul_of_nonneg_left (hN n₁ n hnN hle) (by positivity)
      _ = _ := by field_simp [ne_of_gt hlogpos]
  calc
    _ ≤ 2 * (∑ p ∈ squarePrimes n₁ n, (Real.log p) ^ 2) ^ 2 + offDiagonalEnergy n₁ n :=
      fourth_moment_le_diagonal_offDiagonal n₁ n
    _ ≤ (2 * Real.log 4 ^ 2) * (n : ℝ) * Real.log n ^ 2 + K * (n : ℝ) * Real.log n :=
      add_le_add (diagonal_weight_bound n₁ n hn16) hoff
    _ ≤ (2 * Real.log 4 ^ 2) * (n : ℝ) * Real.log n ^ 2 + K * (n : ℝ) * Real.log n ^ 2 := by
      gcongr
      nlinarith
    _ = _ := by ring

/-- Hu page 195. CONDITIONAL ON Rieger's nontrivial collision count.
This supplies the exact sealed fourth moment statement with no sorry of its own. -/
theorem rieger_fourth_moment_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ →
      primeSquareFourthMoment n₁ n ≤ K * (n : ℝ) * Real.log n ^ 2 := by
  exact rieger_fourth_moment_bound_of_count rieger_nontrivial_collision_bound

end LeanLab.Hathi2021.Decomp577d

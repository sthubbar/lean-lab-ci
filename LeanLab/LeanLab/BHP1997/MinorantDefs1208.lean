/-
P0069, Baker Harman Pintz 1997, pages 32 and 33, displays 4.24 and 4.25.
Design queue Q5, run 20261208T1124Z-21231. ARCHITECT definition unit for the lower
Buchstab minorant a0 of Section 4. Definitions and elementary pilot lemmas only.
No sorry. The cut of Decomp312a.lower_mean_value_supply is NOT made here: the
discarded regions Gamma and Delta j of Diagram 1 are fixed in the paper only through
the lemma by lemma classification of pages 33 to 41, so the discard family stays a
parameter of lowerMinorant until that classification is written down.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.Rough308

namespace LeanLab.BHP1997.MinorantDefs1208
open Classical
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- P0069 page 32, display 4.24, the top cutoff x to the power 1/2 of rho. The natural
reading is p at most x to the power 1/2, so that rho is exactly the prime indicator
on 2 at most k at most x, see lowerRho_le_primeWeight.
AI wrote this Lean code. Goldbach is open. -/
noncomputable def topCut (x : ℝ) : ℕ := ⌊Real.sqrt x⌋₊ + 1

/-- P0069 page 32, display 4.24, the cutoff x to the power 11/90 of the first two
applications of 4.14, as a natural ceiling so that p at least the real cutoff holds
exactly for natural p. AI wrote this Lean code. Goldbach is open. -/
noncomputable def lowCut (x : ℝ) : ℕ := ⌈x ^ (11 / 90 : ℝ)⌉₊

/-- P0069 page 32, display 4.24, rho of k equals psi of k and x to the power 1/2.
AI wrote this Lean code. Goldbach is open. -/
noncomputable def lowerRho (x : ℝ) (k : ℕ) : ℝ := roughIndicator k (topCut x)

/-- P0069 page 32, display 4.24, the term c k of 1, psi of k and x to the power 11/90.
AI wrote this Lean code. Goldbach is open. -/
noncomputable def lowerC1 (x : ℝ) (k : ℕ) : ℝ := roughIndicator k (lowCut x)

/-- P0069 page 32, display 4.24, the term c k of 2, minus the sum over primes p1 with
x to the power 11/90 at most p1 below the top cutoff and p1 n2 equal to k of
psi of n2 and z1, where z1 is x to the power 11/90.
AI wrote this Lean code. Goldbach is open. -/
noncomputable def lowerC2 (x : ℝ) (k : ℕ) : ℝ :=
  -∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
    roughIndicator (k / p) (lowCut x)

/-- P0069 page 32, display 4.24, the term c k of 3, the sum over primes p2 below p1
with z1 at most p2, x to the power 11/90 at most p1 below the top cutoff and
p1 p2 n3 equal to k of psi of n3 and p2.
AI wrote this Lean code. Goldbach is open. -/
noncomputable def lowerC3 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
    ∑ q ∈ p.primesBelow.filter (fun q => lowCut x ≤ q ∧ q ∣ k / p),
      roughIndicator (k / p / q) q

/-- P0069 page 32, display 4.24, the identity rho equals c1 plus c2 plus c3, by two
applications of 4.14, Rough308.rough_buchstab_finite. PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem lower_display_424 (x : ℝ) (k : ℕ) (h : lowCut x ≤ topCut x) :
    lowerRho x k = lowerC1 x k + lowerC2 x k + lowerC3 x k := by
  rw [lowerRho, rough_buchstab_finite k (lowCut x) (topCut x) h]
  have hs : (∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
      roughIndicator (k / p) p) =
      ∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
        (roughIndicator (k / p) (lowCut x) -
          ∑ q ∈ p.primesBelow.filter (fun q => lowCut x ≤ q ∧ q ∣ k / p),
            roughIndicator (k / p / q) q) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact rough_buchstab_finite (k / p) (lowCut x) p (Finset.mem_filter.mp hp).2.1
  rw [hs, Finset.sum_sub_distrib]
  unfold lowerC1 lowerC2 lowerC3
  ring

/-- P0069 page 32, display 4.25, the general signed Buchstab sum of depth j. It is
minus one to the power j times the sum over tuples n1 to n j+1 with product k and
exponent vector of n1 to n j in the region R of the product of psi of n i and z i.
The exponent of n is log n over log x. The cutoff z i is given by the data z, which in
the paper depends on the n t with t different from i. The Jordan measurability of R
and the condition n j at least x to the power 0.1 are region data, not encoded.
AI wrote this Lean code. Goldbach is open. -/
noncomputable def buchstabSum (j : ℕ) (R : (Fin j → ℝ) → Prop)
    (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        R (fun i : Fin j => Real.log (n i.castSucc : ℝ) / Real.log x)),
    (-1 : ℝ) ^ j * ∏ i, roughIndicator (n i) ⌈z n i⌉₊

/-- P0069 pages 32 and 33, the lower minorant a0 of k: rho minus the discarded sums
4.25 over the discarded regions C4 and C6, which carry the sign plus, so that rho is at
least a0. The discard data D4 with cutoffs z4 and D6 with cutoffs z6 are parameters
here; in the paper they are the regions Gamma and Delta j of Diagram 1 and the C6 for
which 4.2 cannot be shown to hold. AI wrote this Lean code. Goldbach is open. -/
noncomputable def lowerMinorant (D4 : (Fin 4 → ℝ) → Prop) (z4 : (Fin 5 → ℕ) → Fin 5 → ℝ)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  lowerRho x k - buchstabSum 4 D4 z4 x k - buchstabSum 6 D6 z6 x k

/-- P0069 page 32, the indicator psi lies between 0 and 1. PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem roughIndicator_mem (n z : ℕ) : 0 ≤ roughIndicator n z ∧ roughIndicator n z ≤ 1 := by
  unfold roughIndicator
  split_ifs <;> norm_num

/-- P0069 page 32, display 4.25, a sum of even depth is a sum of products of psi values,
so it is nonnegative and may be discarded in a lower bound. PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem buchstabSum_nonneg_of_even {j : ℕ} (hj : Even j) (R : (Fin j → ℝ) → Prop)
    (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) :
    0 ≤ buchstabSum j R z x k := by
  unfold buchstabSum
  apply Finset.sum_nonneg
  intro n _
  rw [hj.neg_one_pow, one_mul]
  exact Finset.prod_nonneg (fun i _ => (roughIndicator_mem _ _).1)

/-- P0069 page 33, rho at least a0 for every choice of discard data. PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem lowerMinorant_le_rho (D4 : (Fin 4 → ℝ) → Prop) (z4 : (Fin 5 → ℕ) → Fin 5 → ℝ)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) :
    lowerMinorant D4 z4 D6 z6 x k ≤ lowerRho x k := by
  have h4 := buchstabSum_nonneg_of_even (⟨2, rfl⟩ : Even 4) D4 z4 x k
  have h6 := buchstabSum_nonneg_of_even (⟨3, rfl⟩ : Even 6) D6 z6 x k
  unfold lowerMinorant
  linarith

/-- P0069 page 32, rho is at most the prime indicator for 2 at most k at most x,
since a composite k at most x has a prime factor at most x to the power 1/2. PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem lowerRho_le_primeWeight {x : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    lowerRho x k ≤ Decomp132.primeWeight k := by
  have hkey : (k = 1 ∨ ⌊Real.sqrt x⌋₊ + 1 ≤ k.minFac) → k.Prime := by
    intro h
    by_contra hp
    rcases h with h | hle
    · omega
    · have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hp
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hfl := Nat.lt_floor_add_one (Real.sqrt x)
      have hle' : ((⌊Real.sqrt x⌋₊ + 1 : ℕ) : ℝ) ≤ (k.minFac : ℝ) := by exact_mod_cast hle
      push_cast at hle'
      have h1 : Real.sqrt x < (k.minFac : ℝ) := by linarith
      have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have h5 := mul_self_lt_mul_self hs0 h1
      rw [Real.mul_self_sqrt hx0] at h5
      have h4 : ((k.minFac ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsq
      push_cast at h4
      nlinarith
  unfold lowerRho topCut roughIndicator Decomp132.primeWeight
  by_cases hA : k = 1 ∨ ⌊Real.sqrt x⌋₊ + 1 ≤ k.minFac
  · have hp := hkey hA
    simp only [hA, hp, if_true, ↓reduceIte] <;> norm_num
  · by_cases hp : k.Prime
    · simp only [hA, hp, if_true, if_false, ↓reduceIte] <;> norm_num
    · simp only [hA, hp, if_false, ↓reduceIte] <;> norm_num

/-- P0069 pages 32 and 33, a0 at most the prime indicator on 2 at most k at most x,
for every choice of discard data. Pilot leaf, PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem lowerMinorant_le_primeWeight (D4 : (Fin 4 → ℝ) → Prop)
    (z4 : (Fin 5 → ℕ) → Fin 5 → ℝ) (D6 : (Fin 6 → ℝ) → Prop)
    (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) {x : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    lowerMinorant D4 z4 D6 z6 x k ≤ Decomp132.primeWeight k :=
  (lowerMinorant_le_rho D4 z4 D6 z6 x k).trans (lowerRho_le_primeWeight hk2 hkx)

/-- P0069 page 32, display 4.25, divisor bound: a sum of depth j has absolute value at
most the divisor count of k to the power j plus 1. Pilot, PROVED.
AI wrote this Lean code. Goldbach is open. -/
theorem buchstabSum_abs_le (j : ℕ) (R : (Fin j → ℝ) → Prop)
    (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) :
    |buchstabSum j R z x k| ≤ (k.divisors.card : ℝ) ^ (j + 1) := by
  have hterm : ∀ n : Fin (j + 1) → ℕ,
      |(-1 : ℝ) ^ j * ∏ i, roughIndicator (n i) ⌈z n i⌉₊| ≤ 1 := by
    intro n
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro i _
      exact abs_nonneg _
    · intro i _
      rw [abs_of_nonneg (roughIndicator_mem _ _).1]
      exact (roughIndicator_mem _ _).2
  have hcard : ∀ (P : (Fin (j + 1) → ℕ) → Prop) [DecidablePred P],
      ((((Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter P).card : ℕ) : ℝ) ≤
        (k.divisors.card : ℝ) ^ (j + 1) := by
    intro P _
    have h := Finset.card_filter_le (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors) P
    rw [Fintype.card_piFinset_const] at h
    exact_mod_cast h
  unfold buchstabSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun n _ => hterm n)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact hcard _

/-- P0069 pages 32 and 33, divisor bound for a0, uniform in the discard data and in x.
Pilot, PROVED. AI wrote this Lean code. Goldbach is open. -/
theorem lowerMinorant_abs_le (D4 : (Fin 4 → ℝ) → Prop) (z4 : (Fin 5 → ℕ) → Fin 5 → ℝ)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) :
    |lowerMinorant D4 z4 D6 z6 x k| ≤
      1 + (k.divisors.card : ℝ) ^ (4 + 1) + (k.divisors.card : ℝ) ^ (6 + 1) := by
  have h1 := roughIndicator_mem k (topCut x)
  have h4 := abs_le.mp (buchstabSum_abs_le 4 D4 z4 x k)
  have h6 := abs_le.mp (buchstabSum_abs_le 6 D6 z6 x k)
  unfold lowerMinorant lowerRho
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h6.1, h6.2]

end LeanLab.BHP1997.MinorantDefs1208

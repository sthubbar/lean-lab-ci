/-
Split of the leaf `leaf_full51_D_sieve` of `LeanLab.BHP1997.Fable1129EM0Families`.
The sealed statement is unchanged; the sealed declaration is neither imported nor used.

The target is display 5.1 of page 43 for the D part of the two-prime sieve coefficient.
A single Buchstab step at the cutoff Z^c1 writes that coefficient as its main term with
the logarithmic cutoff w = exp((log x)^(9/10)) minus two remainder sums, according as the
new prime is at least Y^epsilon or below Y^epsilon.

* Leaf 1 is the main term with the logarithmic cutoff w.
* Leaf 2 is the large-prime remainder sum, with the new prime at least Y^epsilon.
* Leaf 3 is the small-prime remainder sum, with the new prime below Y^epsilon.

The assembly combines the three Full51 bounds with `full51_add`, `full51_neg` and
`full51_congr` along the proved one-step Buchstab identity. No step uses the sealed leaf.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- The logarithmic sieve cutoff is eventually below the final level. -/
private theorem D_sieve_cutoff_eventually {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤
        scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
  refine ⟨Real.exp (10 ^ 20), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (10 ^ 20 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (10 ^ 20)) hx
    rwa [Real.log_exp] at h
  have hL0 : 0 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have h32pow : ((32 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  have hbase : (32 : ℝ) ^ (10 : ℕ) ≤ Real.log x := by
    have hc : (32 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
    exact hc.trans hL
  have h32root : 32 ≤ Real.log x ^ (1 / 10 : ℝ) := by
    rw [← h32pow]
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hfactor : Real.log x =
      Real.log x ^ (1 / 10 : ℝ) * Real.log x ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsmall : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x / 32 := by
    have hm := mul_le_mul_of_nonneg_right h32root
      (Real.rpow_nonneg hL0 (9 / 10 : ℝ))
    rw [← hfactor] at hm
    nlinarith
  have hc1 : 1 / 16 ≤ (1+7*(2*(1/16-1/10^5)))/15-ε := by
    norm_num
    linarith
  have hc1pos : 0 < (1+7*(2*(1/16-1/10^5)))/15-ε :=
    lt_of_lt_of_le (by norm_num) hc1
  have ha : 1 / 2 ≤ 11 / 20 + ε := by linarith
  have haL : Real.log x / 2 ≤ (11 / 20 + ε) * Real.log x := by
    have hm := mul_nonneg (sub_nonneg.mpr ha) hL0
    nlinarith
  have hprod : Real.log x / 32 ≤
      ((11 / 20 + ε) * Real.log x) * ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
    have hm := mul_le_mul haL hc1 (by norm_num)
      (by positivity : (0 : ℝ) ≤ (11 / 20 + ε) * Real.log x)
    nlinarith
  have hlog4 : 0 ≤ Real.log 4 * ((1+7*(2*(1/16-1/10^5)))/15-ε) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) hc1pos.le
  have hlogZ : Real.log (scaleZ ε x) = Real.log 4 + (11 / 20 + ε) * Real.log x := by
    unfold scaleZ shortY
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
  have hzpos : 0 < scaleZ ε x := by
    unfold scaleZ shortY
    positivity
  have hmain : Real.log x ^ (9 / 10 : ℝ) ≤
      Real.log (scaleZ ε x) * ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
    rw [hlogZ]
    nlinarith
  rw [Real.rpow_def_of_pos hzpos]
  exact Real.exp_le_exp.mpr hmain

/-- Buchstab's identity for an arbitrary pair predicate, with the remainder split at `y`. -/
private theorem D_twoSieve_buchstab_terms (P : ℝ → ℝ → Prop) {ε x w y : ℝ}
    (hw : w ≤ scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) (m : ℕ) :
    twoSieve P ε x m =
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
            P (expo ε x p1) (expo ε x p2)
        then upperRough (m / (p1 * p2)) w else 0) -
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
            P (expo ε x p1) (expo ε x p2)
        then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ y ≤ (p : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) -
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
            P (expo ε x p1) (expo ε x p2)
        then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (p : ℝ) < y),
          upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  unfold twoSieve
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)
  · simp only [if_pos hc]
    have hsplit :
        (∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ y ≤ (p : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ)) +
        (∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (p : ℝ) < y),
          upperRough (m / (p1 * p2) / p) (p : ℝ)) =
        ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          w ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)),
          upperRough (m / (p1 * p2) / p) (p : ℝ) := by
      simpa only [Finset.filter_filter, and_assoc, not_le] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))
          (p := fun p : ℕ => y ≤ (p : ℝ))
          (f := fun p : ℕ => upperRough (m / (p1 * p2) / p) (p : ℝ)))
    rw [upper_rough_buchstab_step _ hw, ← hsplit]
    ring
  · simp [hc]

/-- Pair count of D region prime pairs whose product is `n`. Local to this file. -/
private noncomputable def D_pairCount_t13699 (ε x : ℝ) (n : ℕ) : ℝ :=
  ∑ p1 ∈ n.divisors, ∑ p2 ∈ n.divisors,
    if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧
        (pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2)) then 1 else 0

/-- The D pair count is at most the square of the divisor count. -/
private theorem D_pairCount_abs_le_t13699 (ε x : ℝ) (n : ℕ) :
    |D_pairCount_t13699 ε x n| ≤ ((n.divisors.card : ℕ) : ℝ) ^ 2 := by
  unfold D_pairCount_t13699
  have h1 : ∀ p1 ∈ n.divisors, |∑ p2 ∈ n.divisors,
      (if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then (1 : ℝ) else 0)| ≤ (n.divisors.card : ℝ) := by
    intro p1 _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ p2 ∈ n.divisors, |(if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧
        (pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2)) then (1 : ℝ) else 0)| ≤ 1 := by
      intro p2 _
      split_ifs <;> simp
    simpa using Finset.sum_le_sum this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, sq]

/-- Reindex the D two-prime sum as a convolution with the pair count. -/
private theorem D_two_sum_eq_convolution_t13699 (P : ℝ → ℝ → Prop) {ε x : ℝ}
    (f : ℕ → ℕ → ℝ) (m : ℕ) (hm : m ≠ 0) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P (expo ε x p1) (expo ε x p2)
      then f (p1 * p2) (m / (p1 * p2)) else 0) =
    ∑ n ∈ m.divisors,
      (∑ p1 ∈ n.divisors, ∑ p2 ∈ n.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧ P (expo ε x p1) (expo ε x p2)
        then (1 : ℝ) else 0) * f n (m / n) := by
  have hext : ∀ n ∈ m.divisors,
      (∑ p1 ∈ n.divisors, ∑ p2 ∈ n.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧ P (expo ε x p1) (expo ε x p2)
        then (1 : ℝ) else 0) =
      ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧ P (expo ε x p1) (expo ε x p2)
        then (1 : ℝ) else 0 := by
    intro n hn
    have hnm : n ∣ m := Nat.dvd_of_mem_divisors hn
    have hn0 : n ≠ 0 := fun h => hm (by simpa [h] using hnm)
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_subset (Finset.product_subset_product
      (Nat.divisors_subset_of_dvd hm hnm) (Nat.divisors_subset_of_dvd hm hnm)) ?_
    rintro ⟨p1, p2⟩ _ hnot
    simp only
    rw [if_neg]
    rintro ⟨-, -, -, hprod, -⟩
    apply hnot
    rw [Finset.mem_product]
    exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro _ hprod, hn0⟩,
      Nat.mem_divisors.mpr ⟨Dvd.intro_left _ hprod, hn0⟩⟩
  rw [Finset.sum_congr rfl fun n hn => by rw [hext n hn]]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hd : p1 * p2 ∣ m
  · rw [Finset.sum_eq_single_of_mem (p1 * p2) (Nat.mem_divisors.mpr ⟨hd, hm⟩)]
    · by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ P (expo ε x p1) (expo ε x p2)
      · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hd, hc.2.2.2⟩,
          if_pos ⟨hc.1, hc.2.1, hc.2.2.1, rfl, hc.2.2.2⟩, one_mul]
      · rw [if_neg (by rintro ⟨h1, h2, h3, -, h5⟩; exact hc ⟨h1, h2, h3, h5⟩),
          if_neg (by rintro ⟨h1, h2, h3, -, h5⟩; exact hc ⟨h1, h2, h3, h5⟩), zero_mul]
    · intro n _ hne
      rw [if_neg (by rintro ⟨-, -, -, h, -⟩; exact hne h.symm), zero_mul]
  · rw [if_neg (by rintro ⟨-, -, -, h, -⟩; exact hd h)]
    refine (Finset.sum_eq_zero fun n hn => ?_).symm
    rw [if_neg (by rintro ⟨-, -, -, h, -⟩; exact hd (h ▸ Nat.dvd_of_mem_divisors hn)), zero_mul]

/-- Convolution form of the logarithmic-cutoff main term. -/
private theorem D_sieve_main_eq_convolution_t13699 {ε x : ℝ} (m : ℕ) (hm : m ≠ 0) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then upperRough (m / (p1 * p2)) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) =
    ∑ n ∈ m.divisors, D_pairCount_t13699 ε x n *
      upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) := by
  simpa [D_pairCount_t13699] using
    D_two_sum_eq_convolution_t13699
      (fun a b => pairBase ε a b ∧ regionD ε a b)
      (fun _ k => upperRough k (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) m hm

/-- Convolution form of the large-prime remainder. -/
private theorem D_sieve_large_eq_convolution_t13699 {ε x : ℝ} (m : ℕ) (hm : m ≠ 0) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) =
    ∑ n ∈ m.divisors, D_pairCount_t13699 ε x n *
      ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / n / p) (p : ℝ) := by
  simpa [D_pairCount_t13699] using
    D_two_sum_eq_convolution_t13699
      (fun a b => pairBase ε a b ∧ regionD ε a b)
      (fun _ k => ∑ p ∈ k.primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (k / p) (p : ℝ)) m hm

/-- Convolution form of the small-prime remainder. -/
private theorem D_sieve_small_eq_convolution_t13699 {ε x : ℝ} (m : ℕ) (hm : m ≠ 0) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) =
    ∑ n ∈ m.divisors, D_pairCount_t13699 ε x n *
      ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / n / p) (p : ℝ) := by
  simpa [D_pairCount_t13699] using
    D_two_sum_eq_convolution_t13699
      (fun a b => pairBase ε a b ∧ regionD ε a b)
      (fun _ k => ∑ p ∈ k.primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (k / p) (p : ℝ)) m hm

/-- Full51 holds for the zero family. -/
private theorem full51_zero_t13699 {ε : ℝ} : Full51 ε (fun _ _ => (0 : ℝ)) := by
  intro A' hA'
  refine ⟨1, fun x hx q hq1 hq2 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := hx
  have hL : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
      ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            (((fun _ _ => (0 : ℝ)) x m) : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun χ _ => ?_
    have hzero : (fun t : ℝ => ‖∑ m ∈ rightInterval ε x,
            ((((fun _ _ => (0 : ℝ)) x m) : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) = fun _ => 0 := by
      funext t
      simp
    rw [hzero]
    simp
  rw [hL]
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hR : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') := by positivity
  simpa using mul_nonneg zero_le_one hR

/-- Every integer in the right interval is nonzero. -/
private theorem rightInterval_ne_zero_t13699 {ε x : ℝ} {m : ℕ}
    (hm : m ∈ rightInterval ε x) : m ≠ 0 := by
  have h := (Finset.mem_Ioc.mp hm).1
  exact (lt_of_le_of_lt (Nat.zero_le _) h).ne'

/-- LEAF: 1 of 3, the main term of the one-step Buchstab decomposition of the D two-prime
sieve coefficient. With w = exp((log x)^(9/10)) eventually below Z^c1, this bounds the
coefficient that uses upperRough at w. Non-vacuous: at q = 1 the sum over nonprincipal
characters is empty, and at m = 0 the divisor sum is empty. -/
theorem leaf_full51_D_sieve_main (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then upperRough (m / (p1 * p2)) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) := by
  refine full51_congr (b := fun x m => ∑ n ∈ m.divisors, D_pairCount_t13699 ε x n *
      upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ?_ ?_
  · -- Display 5.1 for the Lemma 30 convolution at the logarithmic cutoff.
    sorry
  · refine ⟨2, fun x hx m hm => ?_⟩
    exact (D_sieve_main_eq_convolution_t13699 (ε := ε) (x := x) m
      (rightInterval_ne_zero_t13699 hm)).symm

/-- LEAF: 2 of 3, the large-prime remainder of the one-step Buchstab decomposition of the D
two-prime sieve coefficient. The new prime in the remainder is at least Y^epsilon. -/
theorem leaf_full51_D_sieve_large_prime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  refine full51_congr (b := fun x m => ∑ n ∈ m.divisors, D_pairCount_t13699 ε x n *
      ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / n / p) (p : ℝ)) ?_ ?_
  · -- Display 5.1 for the large-prime Buchstab remainder of Lemma 34.
    sorry
  · refine ⟨2, fun x hx m hm => ?_⟩
    exact (D_sieve_large_eq_convolution_t13699 (ε := ε) (x := x) m
      (rightInterval_ne_zero_t13699 hm)).symm

/-- LEAF: 3 of 3, the small-prime remainder of the one-step Buchstab decomposition of the D
two-prime sieve coefficient. The new prime in the remainder is below Y^epsilon. -/
theorem leaf_full51_D_sieve_small_prime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  refine full51_congr (b := fun x m => ∑ n ∈ m.divisors, D_pairCount_t13699 ε x n *
      ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / n / p) (p : ℝ)) ?_ ?_
  · -- Display 5.1 for the small-prime Buchstab remainder of Lemma 34.
    sorry
  · refine ⟨2, fun x hx m hm => ?_⟩
    exact (D_sieve_small_eq_convolution_t13699 (ε := ε) (x := x) m
      (rightInterval_ne_zero_t13699 hm)).symm

/-- The three Full51 estimates assemble along the proved one-step Buchstab identity. -/
theorem leaf_full51_D_sieve_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) := by
  have hf := leaf_full51_D_sieve_main h4 h9 hε hε8
  have hg := leaf_full51_D_sieve_large_prime h4 h9 hε hε8
  have hk := leaf_full51_D_sieve_small_prime h4 h9 hε hε8
  have hsum := full51_add hf (full51_neg (full51_add hg hk))
  obtain ⟨X, hX⟩ := D_sieve_cutoff_eventually hε hε8
  refine full51_congr hsum ⟨X, fun x hx m _ => ?_⟩
  have hxb := hX x hx
  have hid := D_twoSieve_buchstab_terms
    (fun a b => pairBase ε a b ∧ regionD ε a b) (w := Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (y := (x ^ (11 / 20 + ε)) ^ ε) hxb m
  rw [hid]
  ring

end LeanLab.BHP1997.Fable1129EM0Families

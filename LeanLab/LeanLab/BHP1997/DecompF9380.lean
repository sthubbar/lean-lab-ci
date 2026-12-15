/-
SPLIT of `s208_leaf_block_lemma32` for FREE-nv-15 task9380.

The proof route is the long-factor form of Lemma 32 on pages 46 and 47, followed by the
subblock decoupling on pages 49 and 50 of P0069. Display 5.11 applies the pointwise bound to
the long rough factor. Display 5.12 gives the weaker fourth-moment input for the short prime
factor. The coupled sifting level is then removed by cutting the prime block into short
subblocks and bounding the error with Lemma 1.

The three LEAF lemmas isolate these steps. The assembly has the exact target statement and
uses no occurrence of the target theorem. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.S208UpD52BlockSplit

namespace LeanLab.BHP1997.DecompF9380
open Classical Complex Decomp132 DecompC165b

/-- The block coefficient with its prime restricted to a short subblock and its sifting level
fixed at the left endpoint of that subblock. -/
noncomputable def s208DecoupledF9380 (ε : ℝ) (a : ℝ → ℕ → ℝ) (A1 x : ℝ) (P : ℕ) (w : ℝ)
    (k : ℕ) : ℝ :=
  ∑ n ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
    a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
        (((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)) ∧
        (w ≤ (p : ℝ) ∧ (p : ℝ) < w * (1 + Real.log x ^ (-A1)))),
      upperRough (k / n / p) w

/-- LEAF: the long-factor step is the pointwise estimate for the Dirichlet polynomial over
z-rough integers in a dyadic interval. Its norm is at most a constant times the square root of
the interval length times every prescribed negative power of the logarithm. This supplies the
bound used for the long factor in display 5.11. -/
theorem LEAF_f9380_rough_long {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: the decoupled subblock estimate applies Lemma 32 with the pointwise bound on the long
rough factor and the weaker fourth-moment bound on the short prime factor. The conclusion is
the well-spaced mean-square estimate for one subblock, uniformly in its left endpoint. -/
theorem LEAF_f9380_decoupled_mean_square (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (HL : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A1 : ℝ, 0 < A1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ w : ℝ, (P : ℝ) ≤ w → w ≤ 2 * (P : ℝ) → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (s208DecoupledF9380 ε a A1 x P w m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the decoupling step partitions the prime block into short subblocks, replaces each
variable sifting level by the fixed left endpoint, and bounds the resulting error by the mean
value estimate. Summing the subblock estimates gives the well-spaced mean-square bound for the
original coupled coefficient. -/
theorem LEAF_f9380_decouple (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (HD : ∀ A1 : ℝ, 0 < A1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ w : ℝ, (P : ℝ) ≤ w → w ≤ 2 * (P : ℝ) → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (s208DecoupledF9380 ε a A1 x P w m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- If the sifting level exceeds every integer in the interval, the rough sum vanishes. -/
theorem s208_f9380_rough_sum_eq_zero {z u v : ℝ} (hu : 1 ≤ u) (hz : v < z) (f : ℕ → ℂ) :
    ∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
      (upperRough m z : ℂ) * f m = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨hum, hmv⟩ := (Finset.mem_filter.mp hm).2
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hu hum
  have hm3 : 1 < m := by exact_mod_cast hm1
  have hm2 : m ≠ 1 := by omega
  have hR : upperRough m z = 0 := by
    unfold upperRough
    split_ifs with h
    swap
    · rfl
    exfalso
    have h1 := h m.minFac (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hm2, Nat.minFac_dvd m, by omega⟩)
    have h2 : (m.minFac : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.minFac_le (by omega)
    linarith
  rw [hR]
  simp

/-- The long-factor estimate extends to every large sifting level because the polynomial is
empty beyond the trivial range. -/
theorem s208_f9380_rough_all_z {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K, C, h⟩ := LEAF_f9380_rough_long hε hε8 A' hA'
  refine ⟨max K 0, max C 1, fun x hx q hq1 hqQ z M u v hz hM hMY hMu huv hvM t ht1 ht2 => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right C 1).trans hx
  have hL0 : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hE1 : (1 : ℝ) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hM0 : 0 ≤ M ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_trans zero_le_one (hE1.trans hM)) _
  by_cases hzM : z ≤ 2 * M + 1
  · refine (h x hxC q hq1 hqQ z M u v hz hzM hM hMY hMu huv hvM t ht1 ht2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) hM0) hL0
  · have hvz : v < z := by linarith [not_le.mp hzM]
    have h0 := s208_f9380_rough_sum_eq_zero (hE1.trans (hM.trans hMu)) hvz
      (fun m : ℕ => (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    have h1 : ∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
      rw [← h0]
      exact Finset.sum_congr rfl fun m _ => mul_div_assoc _ _ _
    rw [h1, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right K 0) hM0) hL0

/-- Assembly of the exact target statement from the three LEAF lemmas. -/
theorem s208_leaf_block_lemma32_F9380 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) (c : ℝ → ℕ → ℕ → ℝ) (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)), a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ => ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)), upperRough (k / n / p) (p : ℝ)) (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → P ≤ u → u ≤ v → v ≤ 2 * P → ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) → ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v), (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ, (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) → (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) → ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨ (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) → ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) → ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact LEAF_f9380_decouple h4 h9 hε hε8 a ha c hc
    (LEAF_f9380_decoupled_mean_square h4 h9 hε hε8 a ha (s208_f9380_rough_all_z hε hε8))

end LeanLab.BHP1997.DecompF9380

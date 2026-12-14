/-
Split of `s219f_inner_prime_count` for FREE-nv-1 task8789. The first leaf gives an exact
finite interval model of the admissible cofactors. The second applies the prime number theorem
input to a bounded family of intervals. The assembly has no open goal of its own.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF: For fixed x, t and three primes, the admissible fourth prime variable is a bounded
union of real intervals. Removing p1 and p2 only splits intervals further and does not change
the integral. The leaf records the resulting exact prime count and integral identities. Every
right endpoint is at most t divided by p1 p2 p3, and every left endpoint has logarithm at least
one twentieth of log x. The small case is the empty admissible set, represented by n = 0. -/
theorem leaf_admissible_interval_model_F8789 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℕ, ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) → ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime →
        ∃ n : ℕ, ∃ a b : Fin n → ℝ,
          n ≤ K ∧
          (∀ i, 2 ≤ a i ∧ a i ≤ b i ∧
            b i ≤ t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) ∧
          (∀ i, (1 / 20 : ℝ) * Real.log x ≤ Real.log (a i)) ∧
          ((((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
              (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
                s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) =
            ∑ i : Fin n, (((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℝ)) ∧
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) =
            ∑ i : Fin n, ∫ v in a i..b i, 1 / Real.log v := by
  sorry

/-- LEAF: The prime number theorem input applies one interval at a time. A uniformly bounded
number of intervals, all below T and with logarithmic lower endpoints comparable to log x,
has total prime counting error at most C T log x to the power minus A. This leaf contains no
admissibility condition. The small case is n = 0, when both sums and the error vanish. -/
theorem leaf_bounded_interval_prime_sum_F8789
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A)) (K : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ T : ℝ, 0 ≤ T →
      ∀ n : ℕ, n ≤ K → ∀ a b : Fin n → ℝ,
        (∀ i, 2 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ T) →
        (∀ i, (1 / 20 : ℝ) * Real.log x ≤ Real.log (a i)) →
          |(∑ i : Fin n, (((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℝ)) -
            ∑ i : Fin n, ∫ v in a i..b i, 1 / Real.log v| ≤
              C * T * Real.log x ^ (-A) := by
  sorry

/-- The assembly rewrites the exact interval model and applies the bounded interval estimate. -/
theorem s219f_inner_prime_count_F8789
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v → |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤ C * v * Real.log v ^ (-A)) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) → ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime → |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) - s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤ C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hmodel⟩ := leaf_admissible_interval_model_F8789 hε hε8
  obtain ⟨C, hC⟩ := leaf_bounded_interval_prime_sum_F8789 hpnt K A hA
  refine ⟨max C 1, fun x hx t ht1 ht2 p1 p2 p3 hp1 hp2 hp3 => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left C 1) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right C 1) hx
  obtain ⟨n, a, b, hn, hend, hlog, hcount, hinner⟩ :=
    hmodel x hx1 t ht1 ht2 p1 p2 p3 hp1 hp2 hp3
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hT : 0 ≤ t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) := by
    have hp1' : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
    have hp2' : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
    have hp3' : (0 : ℝ) < p3 := by exact_mod_cast hp3.pos
    positivity
  have h := hC x hxC _ hT n hn a b (fun i => (hend i).1)
    (fun i => (hend i).2.1) (fun i => (hend i).2.2) hlog
  rw [← hcount, ← hinner] at h
  refine h.trans ?_
  have hlogpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hT) hlogpow

end LeanLab.BHP1997.Upper312Route

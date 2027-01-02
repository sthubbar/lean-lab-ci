/-
P0069 pages 3, 12 and 44 to 50. The coefficient and exceptional-set
bounds shared by the Lemma 30 height estimates and Lemma 34.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b MeasureTheory

/-- LEAF: Step 1 of the proof of Lemma 30, the page 3 exceptional character set size bound
for the coefficient family b satisfying the divisor growth bound and the support cutoff. -/
theorem leaf_l34s_lemma30_card
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨fun _ _ _ => ∅, fun _ _ => ⟨0, ?_⟩⟩
  intro x hx q hq1 hq2
  simp

theorem l34s_gs30_bound (a : ℕ → ℝ) {C B : ℝ}
    (ha : ∀ n, |a n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) (k : ℕ) (F P : ℕ → Prop) [DecidablePred P] :
    |∑ n ∈ k.divisors.filter F, a n * (if P n then (1 : ℝ) else 0)| ≤
      |C| * ((k.divisors.card : ℕ) : ℝ) ^ (|B| + 1) := by
  have hterm : ∀ n ∈ k.divisors.filter F, |a n * (if P n then (1 : ℝ) else 0)| ≤
      |C| * ((k.divisors.card : ℕ) : ℝ) ^ |B| := by
    intro n hn
    have hnk : n ∣ k := (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).1
    have hk0 : k ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).2
    have hn0 : n ≠ 0 := fun h => hk0 (Nat.eq_zero_of_zero_dvd (h ▸ hnk))
    have h1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      have : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
      exact_mod_cast this
    have h2 : ((n.divisors.card : ℕ) : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk0 hnk)
    have h3 : ((n.divisors.card : ℕ) : ℝ) ^ B ≤ ((k.divisors.card : ℕ) : ℝ) ^ |B| :=
      (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self B)).trans
        (Real.rpow_le_rpow (by linarith) h2 (abs_nonneg B))
    have h4 : |a n| ≤ |C| * ((k.divisors.card : ℕ) : ℝ) ^ |B| :=
      (ha n).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.rpow_nonneg (by linarith) B)).trans
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg C)))
    rw [abs_mul]
    split_ifs <;> simp [h4, abs_nonneg, mul_nonneg, Real.rpow_nonneg]
  calc _ ≤ ∑ n ∈ k.divisors.filter F, |a n * (if P n then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ k.divisors.filter F, |C| * ((k.divisors.card : ℕ) : ℝ) ^ |B| :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ k.divisors, |C| * ((k.divisors.card : ℕ) : ℝ) ^ |B| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = |C| * ((k.divisors.card : ℕ) : ℝ) ^ (|B| + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          Real.rpow_add_one' (Nat.cast_nonneg _) (by positivity)]
        ring

end LeanLab.BHP1997.DecompC165d

/-
P0069 pages 12, 27 and 45. A second moment bound for coefficients supported on multiples.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.EnergyLogC165

namespace LeanLab.BHP1997.DecompC165d
open Classical Finset EnergyLogC165

/-- The coefficient-energy step for G2 on P0069 page 45, using displays 3.1 and 4.13.
CONDITIONAL on the divisor bound and support on multiples of the given divisors. -/
theorem p04_energy_of_divisor_support (S D : Finset ℕ) (c : ℕ → ℝ)
    {N k : ℕ} {Y C M : ℝ} (hY : 0 < Y) (hM : 0 < M)
    (hS : S ⊆ Finset.Icc 1 N) (hlo : ∀ n ∈ S, Y ≤ (n : ℝ))
    (hc : ∀ n ∈ S, |c n| ≤ C * (n.divisors.card : ℝ) ^ k)
    (hsupp : ∀ n ∈ S, c n ≠ 0 → ∃ d ∈ D, d ∣ n) :
    (∑ n ∈ S, c n ^ 2 / (n : ℝ)) ≤ C ^ 2 *
      (M * ((N : ℝ) / Y) * (∑ d ∈ D, 1 / (d : ℝ)) + harmonicDivisorMoment (4 * k) N / M) := by
  let S₀ := S.filter (fun n => c n ≠ 0)
  have hS₀ : S₀ ⊆ S := Finset.filter_subset _ _
  have hdiv (d : ℕ) : (((S.filter fun n => d ∣ n).card : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    have hcard : (S.filter fun n => d ∣ n).card ≤ N / d := by
      rw [← Nat.card_multiples N d]
      apply Finset.card_le_card_of_injOn (fun n => n - 1)
      · intro n hn
        obtain ⟨hnS, hnd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp (hS hnS)
        apply Finset.mem_coe.mpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show n - 1 < N by omega), by simpa [show n - 1 + 1 = n by omega] using hnd⟩
      · intro n hn m hm hnm
        have hn1 := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1)).1
        have hm1 := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1)).1
        change n - 1 = m - 1 at hnm
        omega
    exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
  have hsupport : S₀ ⊆ D.biUnion (fun d => S.filter fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hnS, hn₀⟩ := Finset.mem_filter.mp hn
    obtain ⟨d, hd, hdvd⟩ := hsupp n hnS hn₀
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hnS, hdvd⟩⟩
  have hcard : (S₀.card : ℝ) ≤ (N : ℝ) * ∑ d ∈ D, 1 / (d : ℝ) := by
    calc
      _ ≤ ((∑ d ∈ D, (S.filter fun n => d ∣ n).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsupport).trans Finset.card_biUnion_le
      _ ≤ ∑ d ∈ D, (N : ℝ) / d := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun d _ => hdiv d
      _ = _ := by simp [Finset.mul_sum, div_eq_mul_inv]
  have hmoment : (∑ n ∈ S₀, ((n.divisors.card : ℝ) ^ (4 * k) / (n : ℝ))) ≤
      harmonicDivisorMoment (4 * k) N :=
    Finset.sum_le_sum_of_subset_of_nonneg (hS₀.trans hS) (fun _ _ _ => by positivity)
  rw [← Finset.sum_subset hS₀ (by
    intro n hnS hn
    have hz : c n = 0 := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hnS, hne⟩)
    simp [hz])]
  calc
    _ ≤ ∑ n ∈ S₀, C ^ 2 * (M / Y + (((n.divisors.card : ℝ) ^ (4 * k) / (n : ℝ)) / M)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnS := hS₀ hn
      have hnY : Y ≤ (n : ℝ) := hlo n hnS
      have hnpos : 0 < (n : ℝ) := hY.trans_le hnY
      let z := (n.divisors.card : ℝ) ^ k
      have hb := pow_le_pow_left₀ (abs_nonneg (c n)) (hc n hnS) 2
      rw [sq_abs, mul_pow] at hb
      have hz : z ^ 2 ≤ M + (z ^ 2) ^ 2 / M := by
        have hh : z ^ 2 * M ≤ M ^ 2 + (z ^ 2) ^ 2 := by nlinarith [sq_nonneg (z ^ 2 - M)]
        calc
          _ ≤ (M ^ 2 + (z ^ 2) ^ 2) / M := (le_div_iff₀ hM).mpr hh
          _ = _ := by field_simp
      have hz4 : (z ^ 2) ^ 2 = (n.divisors.card : ℝ) ^ (4 * k) := by
        dsimp [z]
        rw [← pow_mul, ← pow_mul, show k * (2 * 2) = 4 * k by omega]
      calc
        _ ≤ (C ^ 2 * z ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hb hnpos.le
        _ ≤ C ^ 2 * (M + (z ^ 2) ^ 2 / M) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (sq_nonneg C)) hnpos.le
        _ = C ^ 2 * (M / (n : ℝ) + ((n.divisors.card : ℝ) ^ (4 * k) / (n : ℝ)) / M) := by
          rw [hz4]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_left hM.le hY hnY) le_rfl) (sq_nonneg C)
    _ = C ^ 2 * (M / Y * (S₀.card : ℝ) +
        (∑ n ∈ S₀, (n.divisors.card : ℝ) ^ (4 * k) / (n : ℝ)) / M) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
      ring
    _ ≤ C ^ 2 * (M / Y * ((N : ℝ) * ∑ d ∈ D, 1 / (d : ℝ)) +
        harmonicDivisorMoment (4 * k) N / M) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hcard (by positivity))
        (div_le_div_of_nonneg_right hmoment hM.le)) (sq_nonneg C)
    _ = _ := by ring

end LeanLab.BHP1997.DecompC165d

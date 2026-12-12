/-
Kumchev and Liu 2007, arXiv 0801.0130, page 10 Lemma 3.1 and display 41.
Liu and Zhan 1997, page 381 display 10.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneEndpoint787
import LeanLab.KumchevLiu2007.TypeTwoDivisorWeights787

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Page 10 Lemma 3.1 on the corrected length range. The grouped Type I
estimate allows every fixed positive divisor power in the coefficients.
The discarded terms use the same divisor moment as in Lemma 3.2. -/
theorem lemma31_grouped_corrected (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 4 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x * Real.log x ^ B ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am : ℕ → ℂ, (∀ m ≠ 0, ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), am m) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  let j := ⌈c⌉₊
  let r := 4 * j + 3
  let d := 2 ^ r - 1
  let J : ℝ := A + (d : ℝ)
  let A' : ℝ := A + (J * j) * 2
  have hA' : 0 < A' := by dsimp [A', J]; positivity
  obtain ⟨B0, hB0, hTypeI⟩ := upper_half_type_one_corrected_clean A' hA'
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, _, hTypeI⟩ := hTypeI B hB
  refine ⟨2 * C + 8 * (2 : ℝ) ^ d, max x0 4, by positivity, le_max_right _ _, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am ham M hM hMU
  let L := Real.log x
  let z := L ^ J
  let s := L ^ (J * j)
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let T (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let cap (n : ℕ) := if n ≠ 0 ∧ (n.divisors.card : ℝ) ≤ z then am n else 0
  let tail (n : ℕ) := if (n.divisors.card : ℝ) ≤ z then 0 else am n
  let u (m : ℕ) := cap m / (s : ℂ)
  let full (n : ℕ) := ∑ m ∈ T n, am m
  let small (n : ℕ) := ∑ m ∈ T n, cap m
  let rest (n : ℕ) := ∑ m ∈ T n, tail m
  let normalized (n : ℕ) := ∑ m ∈ T n, u m
  let win (t : ℝ) := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have hLpos : 0 < L := by linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hLpos _
  have hs : 0 < s := Real.rpow_pos_of_pos hLpos _
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hncard {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ n.divisors.card := by
    have h := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.2 ⟨one_dvd n, hn⟩⟩
    exact_mod_cast h
  have hnat (n : ℕ) (hn : n ≠ 0) : ‖am n‖ ≤ (n.divisors.card : ℝ) ^ j := by
    rw [← Real.rpow_natCast]
    exact (ham n hn).trans (Real.rpow_le_rpow_of_exponent_le (hncard hn) (Nat.le_ceil c))
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_one hs]
    by_cases hn : n ≠ 0 ∧ (n.divisors.card : ℝ) ≤ z
    · rw [show cap n = am n from ite_eq_left hn]
      refine ((hnat n hn.1).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hn.2 j)).trans_eq ?_
      dsimp only [z, s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    · rw [show cap n = 0 from ite_eq_right hn, norm_zero]
      exact hs.le
  have hnormal :
      (∫ t in x..2 * x, ‖∑ n ∈ win t, normalized n * phase n‖ ^ 2) ≤ C * y ^ 2 / L ^ A' :=
    hTypeI x y ((le_max_left _ _).trans hx) hxy hyx α q a hcop hqL hqU hα u hu M hM hMU
  have hsmall (n : ℕ) : small n * phase n = (s : ℂ) * (normalized n * phase n) := by
    dsimp only [small, normalized]
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [u]
    field_simp
  have hsmallEnergy : (∫ t in x..2 * x, ‖∑ n ∈ win t, small n * phase n‖ ^ 2) ≤
      C * y ^ 2 / L ^ A := by
    simp_rw [hsmall, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hnormal (sq_nonneg _)).trans_eq ?_
    have hpow : s ^ (2 : ℕ) = L ^ ((J * j) * 2) := by
      dsimp only [s]
      rw [← Real.rpow_mul_natCast hLpos.le]
      norm_num
    rw [hpow, show A' = A + (J * j) * 2 from rfl, Real.rpow_add hLpos]
    field_simp
  have htail (n : ℕ) (hn : n ≠ 0) : ‖tail n‖ ≤ (n.divisors.card : ℝ) ^ j := by
    dsimp only [tail]
    split_ifs
    · simp
    · exact hnat n hn
  have hrest (n : ℕ) : ‖rest n * phase n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ r / z := by
    have hphase : ‖phase n‖ = 1 := by dsimp only [phase]; rw [fourier_apply, Circle.norm_coe]
    rw [norm_mul, hphase, mul_one]
    have hb (k : ℕ) (hk : k ≠ 0) : ‖(1 : ℂ)‖ ≤ (k.divisors.card : ℝ) ^ j := by
      rw [norm_one]
      exact one_le_pow₀ (hncard hk)
    have hsum : rest n = ∑ m ∈ T n,
        if (m.divisors.card : ℝ) ≤ z ∧ ((n / m).divisors.card : ℝ) ≤ z then 0
        else tail m * (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : (m.divisors.card : ℝ) ≤ z <;> simp [tail, hm]
    rw [hsum]
    exact type_two_discarded_coeff_le n j z hz (T n) (Finset.filter_subset _ _) tail (fun _ => 1) htail hb
  have hshort : Real.sqrt x ≤ y := (le_mul_of_one_le_right (Real.sqrt_nonneg x)
    (Real.one_le_rpow hL (hB0.trans_le hB).le)).trans hxy
  have hrestEnergy := short_square_divisor_tail_le x y A r (by dsimp [r]; omega) hx4 hshort
    (fun n => rest n * phase n) hrest
  have hneg : (∫ t in x..2 * x, ‖∑ n ∈ win t, -rest n * phase n‖ ^ 2) ≤
      4 * (2 : ℝ) ^ d * y ^ 2 / L ^ A := by
    simpa only [neg_mul, Finset.sum_neg_distrib, norm_neg] using hrestEnergy
  have hadd (n : ℕ) (_hn : n ∈ S) : full n = small n - -rest n := by
    dsimp only [full, small, rest]
    rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne'
    by_cases hcut : (m.divisors.card : ℝ) ≤ z <;> simp [cap, tail, hm0, hcut]
  have h := Eq33RouteD.short_sum_sub_mean_square_le S full small (fun n => -rest n) phase
    y x (2 * x) _ _ (by linarith) hadd hsmallEnergy hneg
  refine h.trans_eq ?_
  ring

/-- Page 10 Lemma 3.1 in the corrected length range. Rewrite the grouped
estimate in the original two summation variables. -/
theorem lemma31_divisor_weighted_corrected (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x * Real.log x ^ B ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am : ℕ → ℂ, (∀ m ≠ 0, ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
              (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
            am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B0, hB0, h⟩ := lemma31_grouped_corrected A c hA hc
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am ham M hM hMU
  have heq := type_two_energy_eq_grouped x y M α (by linarith) hyx (by linarith) am (fun _ => 1)
  simp only [mul_one] at heq
  exact heq.trans_le (h x y hx hxy hyx α q a hcop hqL hqU hα am ham M hM hMU)

end LeanLab.KumchevLiu2007.BlockSplit628

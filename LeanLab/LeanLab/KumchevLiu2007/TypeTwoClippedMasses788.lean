/-
Liu and Zhan 1997 pages 381 and 382 with the support of P0088 page 2 display 5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoDivisorMoments788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 382 after display 14. The first coefficient
mass and the sum of the fixed-factor diagonal masses are controlled by
the divisor moment of order twice the coefficient exponent. -/
theorem cofactor_typeII_clipped_diagonal_masses (p N : ℕ) (X x R : ℝ)
    (hX : 0 < X) (hlog : 1 ≤ Real.log X) (hcap : 4 * Real.sqrt x ≤ 3 * X)
    (hN : (N : ℝ) ≤ 2 * Real.sqrt x) (hR : 1 ≤ R) (hRx : R ≤ 2 * Real.sqrt x) (c d : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ p)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) :
    (∑ m ∈ cofactorTypeIIBlock R, ‖c m‖ ^ 2) ≤ 2 * R * (4 * Real.log X) ^ (2 ^ (p * 2) - 1 : ℕ) ∧
    (∑ m ∈ cofactorTypeIIBlock R, ∑ n ∈ Finset.range (N + 1),
      ‖cofactorTypeIIFactor m d n‖ ^ 2) ≤ 6 * Real.sqrt x * (4 * Real.log X) ^ (2 ^ (p * 2) - 1 : ℕ) := by
  let M := cofactorTypeIIBlock R
  let L : ℝ := (4 * Real.log X) ^ (2 ^ (p * 2) - 1 : ℕ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hsmall (m : ℕ) (hm : m ∈ M) : R ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hmpos (m : ℕ) (hm : m ∈ M) : 0 < m := by
    exact_mod_cast hRp.trans_le (hsmall m hm)
  have hNcap : (N : ℝ) ≤ 3 * X := by linarith [Real.sqrt_nonneg x]
  have hs (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ p) (n : ℕ) :
      ‖f n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ (p * 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf n) 2
  refine ⟨?_, ?_⟩
  · let T := ⌊2 * R⌋₊
    have hT : (T : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
    have hsubset : M ⊆ Finset.Icc 1 T := by
      intro m hm
      exact Finset.mem_Icc.mpr ⟨hmpos m hm,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)⟩
    change (∑ m ∈ M, ‖c m‖ ^ 2) ≤ 2 * R * L
    calc
      _ ≤ ∑ m ∈ M, (m.divisors.card : ℝ) ^ (p * 2) := Finset.sum_le_sum (fun m _ => hs c hc m)
      _ ≤ ∑ m ∈ Finset.Icc 1 T, (m.divisors.card : ℝ) ^ (p * 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
      _ ≤ (T : ℝ) * L := cofactor_divisor_moment_at_scale (p * 2) X T hX hlog (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hT hL
  · have hcard : (M.card : ℝ) ≤ 3 * R := by
      have hc' : M.card ≤ ⌊2 * R⌋₊ + 1 := by
        simpa [M, cofactorTypeIIBlock] using
          (Finset.card_filter_le (Finset.range (⌊2 * R⌋₊ + 1))
            (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R))
      have hc'' : (M.card : ℝ) ≤ (⌊2 * R⌋₊ : ℕ) + 1 := by exact_mod_cast hc'
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)]
    have hset : (Finset.range (N + 1)).erase 0 = Finset.Icc 1 N := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    have hfixed (m : ℕ) (hm : m ∈ M) :
        (∑ n ∈ Finset.range (N + 1), ‖cofactorTypeIIFactor m d n‖ ^ 2) ≤ (N : ℝ) / R * L := by
      have hm0 := hmpos m hm
      calc
        _ = ∑ n ∈ (Finset.Icc 1 N).filter (m ∣ ·), ‖d (n / m)‖ ^ 2 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)), hset,
            show cofactorTypeIIFactor m d 0 = 0 by simp [cofactorTypeIIFactor], norm_zero,
            zero_pow (by decide : 2 ≠ 0), add_zero, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n hn => ?_)
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
          by_cases hmn : m ∣ n <;> simp [cofactorTypeIIFactor, hn0, hmn]
        _ ≤ ∑ k ∈ Finset.Icc 1 (N / m), ‖d ((m * k) / m)‖ ^ 2 :=
          LeanLab.Tolev2009.DivisorMoment.sum_multiples_le N m hm0 _ (fun _ => sq_nonneg _)
        _ ≤ ∑ k ∈ Finset.Icc 1 (N / m), (k.divisors.card : ℝ) ^ (p * 2) := by
          apply Finset.sum_le_sum
          intro k _
          rw [Nat.mul_div_cancel_left k hm0]
          exact hs d hd k
        _ ≤ ((N / m : ℕ) : ℝ) * L := cofactor_divisor_moment_at_scale (p * 2) X (N / m) hX hlog
          ((by exact_mod_cast Nat.div_le_self N m : ((N / m : ℕ) : ℝ) ≤ N).trans hNcap)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hRp (hsmall m hm))) hL
    change (∑ m ∈ M, ∑ n ∈ Finset.range (N + 1), ‖cofactorTypeIIFactor m d n‖ ^ 2) ≤ _
    calc
      _ ≤ ∑ _ ∈ M, (N : ℝ) / R * L := Finset.sum_le_sum hfixed
      _ ≤ (3 * R) * ((N : ℝ) / R * L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * (N : ℝ) * L := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL

/-- Liu and Zhan 1997 page 381 display 10 and page 382. The mass of the
second-factor coefficient products is at most H over R squared times
a logarithmic power determined by the coefficient exponent. -/
theorem cofactor_typeII_clipped_second_mass (p : ℕ) (X x H R : ℝ)
    (hX : 0 < X) (hlog : 1 ≤ Real.log X) (hcap : 4 * Real.sqrt x ≤ 3 * X)
    (hx : 0 < x) (hH : 0 ≤ H) (hR : 1 ≤ R) (d : ℕ → ℂ)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) :
    (∑ r ∈ Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊,
        ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) ≤
      2 * H / R ^ 2 * (4 * Real.log X) ^ (2 ^ (p * 2 * 2) - 1 : ℕ) := by
  let D := ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  let U := ⌊2 * Real.sqrt x / R⌋₊
  let T := U + D
  let L := (4 * Real.log X) ^ (2 ^ (p * 2 * 2) - 1 : ℕ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := Real.sqrt_pos.2 hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hDmin : (D : ℝ) ≤ min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R) :=
    Nat.floor_le (le_min (by positivity) (by positivity))
  have hD := hDmin.trans (min_le_left _ _)
  have hU : (U : ℝ) ≤ 2 * Real.sqrt x / R := Nat.floor_le (by positivity)
  have hT : (T : ℝ) ≤ 4 * Real.sqrt x / R := by
    dsimp only [T]
    push_cast
    exact (add_le_add hU (hDmin.trans (min_le_right _ _))).trans_eq (by ring)
  have hTcap : (T : ℝ) ≤ 3 * X := hT.trans ((div_le_self (by positivity) hR).trans hcap)
  have hmass : (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ (p * 2 * 2)) ≤
      (T : ℝ) * L :=
    cofactor_divisor_moment_at_scale (p * 2 * 2) X T hX hlog hTcap
  have hpow (n : ℕ) : ‖d n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ (p * 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd n) 2
  have hshift (r : ℕ) (hr : r ≤ D) :
      (∑ n ∈ Finset.Icc 1 U, ((n + r).divisors.card : ℝ) ^ (p * 2 * 2)) ≤ (T : ℝ) * L := by
    have hsub : (Finset.Icc 1 U).image (fun n => n + r) ⊆ Finset.Icc 1 T := by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hn0, hnU⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add hnU hr⟩
    have hid : Set.InjOn (fun n : ℕ => n + r) ↑(Finset.Icc 1 U) := fun _ _ _ _ h => Nat.add_right_cancel h
    calc
      _ = ∑ j ∈ (Finset.Icc 1 U).image (fun n => n + r), (j.divisors.card : ℝ) ^ (p * 2 * 2) :=
        (Finset.sum_image (f := fun j : ℕ => (j.divisors.card : ℝ) ^ (p * 2 * 2)) hid).symm
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hmass
  have hlocal (r : ℕ) (hr : r ∈ Finset.Icc 1 D) :
      (∑ n ∈ Finset.Icc 1 U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) ≤ (T : ℝ) * L := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 U, (((n + r).divisors.card : ℝ) ^ (p * 2 * 2) + (n.divisors.card : ℝ) ^ (p * 2 * 2)) / 2 := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_conj, mul_pow]
        refine (mul_le_mul (hpow _) (hpow _) (sq_nonneg _) (by positivity)).trans ?_
        rw [pow_mul _ (p * 2) 2, pow_mul _ (p * 2) 2]
        nlinarith [sq_nonneg (((n + r).divisors.card : ℝ) ^ (p * 2) - (n.divisors.card : ℝ) ^ (p * 2))]
      _ ≤ _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        have h1 := hshift r (Finset.mem_Icc.mp hr).2
        have h2 := hshift 0 (Nat.zero_le _)
        simp only [Nat.add_zero] at h2
        linarith
  change (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 U, _) ≤ 2 * H / R ^ 2 * L
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 D, (T : ℝ) * L := Finset.sum_le_sum hlocal
    _ = (D : ℝ) * ((T : ℝ) * L) := by simp [nsmul_eq_mul, Nat.card_Icc]
    _ ≤ (H / (2 * Real.sqrt x * R)) * (4 * Real.sqrt x / R * L) :=
      mul_le_mul hD (mul_le_mul_of_nonneg_right hT hL) (by positivity) (by positivity)
    _ = _ := by field_simp; ring

end LeanLab.KumchevLiu2007.BlockSplit628

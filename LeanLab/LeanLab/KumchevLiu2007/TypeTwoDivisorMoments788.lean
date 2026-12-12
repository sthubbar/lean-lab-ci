/-
P0088 page 10 Lemma 3.2 and Liu and Zhan 1997 pages 381 to 383.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeII628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.HeathBrown1985
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 381 display 10. An arbitrary natural divisor moment
up to the square product cap with the common logarithm of x. -/
theorem cofactor_divisor_moment_at_scale (p : ℕ) (x : ℝ) (N : ℕ) (hx : 0 < x)
    (hlog : 1 ≤ Real.log x) (hN : (N : ℝ) ≤ 3 * x) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ p) ≤
      (N : ℝ) * (4 * Real.log x) ^ (2 ^ p - 1 : ℕ) := by
  have hX1 : 1 ≤ x := by
    by_contra! hbad
    linarith [Real.log_neg hx hbad]
  have hL : LeanLab.HeathBrown1985.Hn N ≤ 4 * Real.log x := by
    apply (LeanLab.HeathBrown1985.Hn_le N).trans
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlogNx : Real.log (N : ℝ) ≤ Real.log (3 * x) := by
      by_cases hN0 : N = 0
      · simp only [hN0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) hN
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx.ne'] at hlogNx
    linarith
  exact (cofactor_divisor_moments p N).1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (LeanLab.HeathBrown1985.Hn_nonneg _) hL (2 ^ p - 1)) (by positivity))

/-- Liu and Zhan 1997 page 382 after display 14. The first coefficient
mass and the sum of the fixed-factor diagonal masses are controlled by
the divisor moment of order twice the coefficient exponent. -/
theorem cofactor_typeII_diagonal_divisor_masses (p : ℕ) (x R : ℝ) (hx : 0 < x) (hlog : 1 ≤ Real.log x)
    (hR : 1 ≤ R) (hRx : R ≤ Real.sqrt x) (c d : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ p)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) :
    (∑ m ∈ cofactorTypeIIBlock R, ‖c m‖ ^ 2) ≤ 2 * R * (4 * Real.log x) ^ (2 ^ (p * 2) - 1 : ℕ) ∧
    (∑ m ∈ cofactorTypeIIBlock R, ∑ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      ‖cofactorTypeIIFactor m d n‖ ^ 2) ≤ 6 * Real.sqrt x * (4 * Real.log x) ^ (2 ^ (p * 2) - 1 : ℕ) := by
  let M := cofactorTypeIIBlock R
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let L : ℝ := (4 * Real.log x) ^ (2 ^ (p * 2) - 1 : ℕ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hsmall (m : ℕ) (hm : m ∈ M) : R ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hmpos (m : ℕ) (hm : m ∈ M) : 0 < m := by
    exact_mod_cast hRp.trans_le (hsmall m hm)
  have hN : (N : ℝ) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (3 * x) := Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hX1 : 1 ≤ x := by
    by_contra! hbad
    linarith [Real.log_neg hx hbad]
  have hsx : Real.sqrt x ≤ x := (Real.sqrt_le_left hx.le).2
    (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hX1)])
  have hNcap : (N : ℝ) ≤ 3 * x := by linarith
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
      _ ≤ (T : ℝ) * L := cofactor_divisor_moment_at_scale (p * 2) x T hx hlog (by linarith)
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
        _ ≤ ((N / m : ℕ) : ℝ) * L := cofactor_divisor_moment_at_scale (p * 2) x (N / m) hx hlog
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
theorem cofactor_typeII_second_divisor_mass (p : ℕ) (x H R : ℝ) (hx : 0 < x) (hlog : 1 ≤ Real.log x)
    (hH : 0 ≤ H) (hHx : H ≤ x) (hR : 1 ≤ R) (d : ℕ → ℂ)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) :
    (∑ r ∈ Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊,
        ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) ≤
      2 * H / R ^ 2 * (4 * Real.log x) ^ (2 ^ (p * 2 * 2) - 1 : ℕ) := by
  let D := ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := ⌊Real.sqrt (3 * x) / R⌋₊
  let T := U + D
  let L := (4 * Real.log x) ^ (2 ^ (p * 2 * 2) - 1 : ℕ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := Real.sqrt_pos.2 hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hD : (D : ℝ) ≤ H / (2 * Real.sqrt x * R) := Nat.floor_le (by positivity)
  have hU : (U : ℝ) ≤ Real.sqrt (3 * x) / R := Nat.floor_le (by positivity)
  have ht : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hD' : (D : ℝ) ≤ Real.sqrt x / (2 * R) := by
    refine hD.trans ((div_le_div_of_nonneg_right hHx (by positivity)).trans_eq ?_)
    have hxx := Real.sq_sqrt hx.le
    calc
      _ = (Real.sqrt x) ^ 2 / (2 * Real.sqrt x * R) := by rw [hxx]
      _ = _ := by field_simp
  have hT : (T : ℝ) ≤ 3 * Real.sqrt x / R := by
    dsimp only [T]
    push_cast
    apply (le_div_iff₀ hR0).2
    have hDu := (le_div_iff₀ (show 0 < 2 * R by positivity)).1 hD'
    have hUu := (le_div_iff₀ hR0).1 hU
    nlinarith
  have hX1 : 1 ≤ x := by
    by_contra! hbad
    linarith [Real.log_neg hx hbad]
  have hsx : Real.sqrt x ≤ x := (Real.sqrt_le_left hx.le).2
    (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hX1)])
  have hTcap : (T : ℝ) ≤ 3 * x := hT.trans ((div_le_self (by positivity) hR).trans (by linarith))
  have hmass : (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ (p * 2 * 2)) ≤
      (T : ℝ) * L :=
    cofactor_divisor_moment_at_scale (p * 2 * 2) x T hx hlog hTcap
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
    _ ≤ (H / (2 * Real.sqrt x * R)) * (3 * Real.sqrt x / R * L) :=
      mul_le_mul hD (mul_le_mul_of_nonneg_right hT hL) (by positivity) (by positivity)
    _ ≤ _ := by
      have he : H / (2 * Real.sqrt x * R) * (3 * Real.sqrt x / R * L) =
          (3 / 2) * (H / R ^ 2 * L) := by field_simp
      rw [he]
      calc
        _ ≤ 2 * (H / R ^ 2 * L) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

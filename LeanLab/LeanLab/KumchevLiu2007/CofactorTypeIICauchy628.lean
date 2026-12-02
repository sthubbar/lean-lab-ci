/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIDiagonal628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 382 after display 14. Cauchy Schwarz in the
first factor bounds the energy by its squared coefficient mass times the
sum of the single-factor energies. -/
theorem cofactor_typeII_cauchy (S M : Finset ℕ) (H α a b : ℝ) (hab : a ≤ b)
    (c : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    quadraticEnergy S H α a b (fun n => ∑ m ∈ M, c m * F m n) ≤
      (∑ m ∈ M, ‖c m‖ ^ 2) * ∑ m ∈ M, quadraticEnergy S H α a b (F m) := by
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let I (t : ℝ) := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H)
  let f (m : ℕ) (t : ℝ) : ℂ := ∑ n ∈ I t, F m n * phase n
  let U : ℝ := ∑ m ∈ M, ‖c m‖ ^ 2
  have hlinear (t : ℝ) : (∑ n ∈ I t, (∑ m ∈ M, c m * F m n) * phase n) =
      ∑ m ∈ M, c m * f m t := by
    simp only [Finset.sum_mul, mul_assoc, f, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hpoint (t : ℝ) : ‖∑ m ∈ M, c m * f m t‖ ^ 2 ≤ U * ∑ m ∈ M, ‖f m t‖ ^ 2 := by
    have hnorm := norm_sum_le M (fun m => c m * f m t)
    simp only [norm_mul] at hnorm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq M (fun m => ‖c m‖) (fun m => ‖f m t‖))
  have hf (m : ℕ) : IntervalIntegrable (fun t => ‖f m t‖ ^ 2) volume a b :=
    short_sum_sq_intervalIntegrable _ _ _ _ _
  have hi : IntervalIntegrable (fun t => ‖∑ m ∈ M, c m * f m t‖ ^ 2) volume a b := by
    simp_rw [← hlinear]
    exact short_sum_sq_intervalIntegrable _ _ _ _ _
  have hs : IntervalIntegrable (fun t => U * ∑ m ∈ M, ‖f m t‖ ^ 2) volume a b := by
    apply IntervalIntegrable.const_mul
    have hs' := IntervalIntegrable.sum M (fun m _ => hf m)
    convert hs' using 1
    ext t
    rw [Finset.sum_apply]
  unfold quadraticEnergy
  change (∫ t in a..b, ‖∑ n ∈ I t, (∑ m ∈ M, c m * F m n) * phase n‖ ^ 2) ≤
    U * ∑ m ∈ M, ∫ t in a..b, ‖f m t‖ ^ 2
  simp_rw [hlinear]
  refine (intervalIntegral.integral_mono_on hab hi hs (fun t _ => hpoint t)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun m _ => hf m)]

/-- Liu and Zhan 1997 page 382 after display 14. The finite dyadic
range for the first factor in the type II sum. -/
noncomputable def cofactorTypeIIBlock (R : ℝ) : Finset ℕ :=
  (Finset.range (⌊2 * R⌋₊ + 1)).filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R)

/-- Liu and Zhan 1997 page 382 after display 14. For a fixed first
factor m, put the second coefficient at the product and zero elsewhere. -/
noncomputable def cofactorTypeIIFactor (m : ℕ) (d : ℕ → ℂ) (n : ℕ) : ℂ :=
  if m ∣ n ∧ n ≠ 0 then d (n / m) else 0

/-- Liu and Zhan 1997 page 382 after display 14. Expanding the dyadic
factorization either by divisors of n or over the dyadic first factor
gives the same coefficient. -/
theorem cofactor_typeII_reindex (R : ℝ) (c d : ℕ → ℂ) (n : ℕ) :
    (∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m * d (n / m)) =
      ∑ m ∈ cofactorTypeIIBlock R, c m * cofactorTypeIIFactor m d n := by
  have heq : n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R) =
      (cofactorTypeIIBlock R).filter (fun m => m ∣ n ∧ n ≠ 0) := by
    ext m
    simp only [cofactorTypeIIBlock, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, hn⟩, hm⟩
      have hR : 0 ≤ 2 * R := (Nat.cast_nonneg m).trans hm.2.le
      exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hR).2 hm.2.le), hm⟩, hd, hn⟩
    · rintro ⟨⟨_, hm⟩, hd, hn⟩
      exact ⟨⟨hd, hn⟩, hm⟩
  rw [heq, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hm : m ∣ n ∧ n ≠ 0 <;> simp [cofactorTypeIIFactor, hm]

/-- Liu and Zhan 1997 page 382 after display 14. The first coefficient
mass and the sum of the fixed-factor diagonal masses are controlled by
the fourth divisor moment. -/
theorem cofactor_typeII_diagonal_masses (x R : ℝ) (hx : 0 < x) (hlog : 1 ≤ Real.log x)
    (hR : 1 ≤ R) (hRx : R ≤ Real.sqrt x) (c d : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
    (∑ m ∈ cofactorTypeIIBlock R, ‖c m‖ ^ 2) ≤ 2 * R * (4 * Real.log x) ^ 15 ∧
    (∑ m ∈ cofactorTypeIIBlock R, ∑ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      ‖cofactorTypeIIFactor m d n‖ ^ 2) ≤ 6 * Real.sqrt x * (4 * Real.log x) ^ 15 := by
  let M := cofactorTypeIIBlock R
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let L : ℝ := (4 * Real.log x) ^ 15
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
  have hs (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ 2) (n : ℕ) :
      ‖f n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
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
      _ ≤ ∑ m ∈ M, (m.divisors.card : ℝ) ^ 4 := Finset.sum_le_sum (fun m _ => hs c hc m)
      _ ≤ ∑ m ∈ Finset.Icc 1 T, (m.divisors.card : ℝ) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
      _ ≤ (T : ℝ) * L := cofactor_fourth_moment_scale x T hx hlog (by linarith)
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
        _ ≤ ∑ k ∈ Finset.Icc 1 (N / m), (k.divisors.card : ℝ) ^ 4 := by
          apply Finset.sum_le_sum
          intro k _
          rw [Nat.mul_div_cancel_left k hm0]
          exact hs d hd k
        _ ≤ ((N / m : ℕ) : ℝ) * L := cofactor_fourth_moment_scale x (N / m) hx hlog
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

end LeanLab.KumchevLiu2007.BlockSplit628

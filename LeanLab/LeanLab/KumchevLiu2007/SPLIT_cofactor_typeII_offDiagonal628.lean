/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIISecondCauchy628
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeII_rows_square628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- P0088 page 10 Lemma 3.2 and display 41. Group the distinct products
into phase rows and apply the second Cauchy Schwarz step and the
row bound of Liu and Zhan 1997 pages 382 and 383. -/
theorem cofactor_typeII_offDiagonal628 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        ∀ d : ℕ → ℂ, (∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) →
        (∑ m ∈ cofactorTypeIIBlock R,
          quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
            (cofactorTypeIIFactor m d)) ≤ C * H ^ 2 / (R * Real.log x ^ A) := by
  have hA' : 0 < 2 * A + 255 := by linarith
  obtain ⟨B0, hB0, hrow⟩ := cofactor_typeII_rows_square628 (2 * A + 255) hA'
  refine ⟨B0, hB0, ?_⟩
  intro B hB
  obtain ⟨C, x0, hC, hx0, hrow⟩ := hrow B hB
  let K : ℝ := 8 * (4 : ℝ) ^ (255 : ℕ) * C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, max x0 (Real.exp 1), Real.sqrt_pos.2 hK, hx0.trans (le_max_left _ _), ?_⟩
  intro x H hx hsH hHx α q a hcop hqlo hqhi hα R hRlo hRhi d hd
  have hx1 : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx1
  let L := Real.log x
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).2 hx1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hH : 0 ≤ H := (Real.sqrt_nonneg _).trans hsH
  have hR : 1 ≤ R := (Real.one_le_rpow hL (hB0.trans_le hB).le).trans hRlo
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let D := Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊
  let S := ∑ m ∈ cofactorTypeIIBlock R,
    quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)
  let M := ∑ r ∈ D, ∑ n ∈ U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2
  let V := ∑ r ∈ D, ∑ n ∈ U, ‖cofactorTypeIIRow N x H α R r n‖ ^ 2
  have hM : M ≤ 2 * H / R ^ 2 * (4 * L) ^ (255 : ℕ) :=
    cofactor_typeII_second_mass x H R hxpos hL hH hHx hR d hd
  have hV : V ≤ C * H ^ 3 / L ^ (2 * A + 255) :=
    hrow x H ((le_max_left _ _).trans hx) hsH hHx α q a hcop hqlo hqhi hα R hRlo hRhi
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hS : S ^ 2 ≤ K * (H ^ 2 / (R * L ^ A)) ^ 2 := by
    calc
      _ ≤ 4 * M * V := cofactor_typeII_rows_cauchy x H α R hxpos hH hR d
      _ ≤ 4 * (2 * H / R ^ 2 * (4 * L) ^ (255 : ℕ)) * (C * H ^ 3 / L ^ (2 * A + 255)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hV hV0
        positivity
      _ = _ := by
        have he : L ^ (2 * A + 255) = (L ^ A) ^ 2 * L ^ (255 : ℕ) := by
          rw [Real.rpow_add hL0, show (255 : ℝ) = ((255 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show 2 * A = A * ((2 : ℕ) : ℝ) by norm_num; ring, Real.rpow_mul_natCast hL0.le]
        rw [he, mul_pow (4 : ℝ), div_pow, mul_pow]
        unfold K
        field_simp
        ring
  change S ≤ Real.sqrt K * H ^ 2 / (R * L ^ A)
  rw [mul_div_assoc]
  refine (le_abs_self S).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_)
  rw [sq_abs, mul_pow, Real.sq_sqrt hK.le]
  exact hS

end LeanLab.KumchevLiu2007.BlockSplit628

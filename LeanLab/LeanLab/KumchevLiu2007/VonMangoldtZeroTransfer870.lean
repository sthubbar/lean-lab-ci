import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.KumchevLiu2007.SquareZeroWeighted870
import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_vonMangoldt_energy

/-!
Liu and Zhan 1997, Lemma 5.1, pages 388 and 389.
Transfer a truncated explicit formula to the dyadic square energy.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped Classical

theorem dyadicSquareEnergy_le_zero_moment_and_remainder {y u T B R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y) (hB : 0 ≤ B)
    (c : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B)
    (happrox : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 2 * y * R ^ 2 +
      256 * u ^ 2 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1) := by
  let A (t : ℝ) := ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n
  let D (t : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) *
    ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)
  let C := 128 * u ^ 2 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
    ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)
  have hyy : y ≤ 2 * y := by linarith
  have hlo : (2 * y) / 4 ≤ y := by linarith
  have haa : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume y (2 * y) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable _ c u y (2 * y)
  have hD : ContinuousOn (fun t => ‖D t‖ ^ 2) (Set.uIcc ((2 * y) / 4) (2 * y)) := by
    rw [Set.uIcc_of_le (hlo.trans hyy)]
    have hpow (z : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.Ioi 0) :=
      fun t ht => (Complex.continuousAt_ofReal_cpow_const t z (Or.inr ht.ne')).continuousWithinAt
    have hpos : Set.Icc ((2 * y) / 4) (2 * y) ⊆ Set.Ioi 0 :=
      fun t ht => lt_of_lt_of_le (by positivity) ht.1
    have hshift : Set.MapsTo (fun t => t + u) (Set.Icc ((2 * y) / 4) (2 * y)) (Set.Ioi 0) :=
      fun t ht => add_pos_of_pos_of_nonneg (hpos ht) hu
    refine (continuousOn_finsetSum Z fun ρ _ => ?_).norm.pow 2
    exact continuousOn_const.mul
      ((((hpow _).comp (continuousOn_id.add continuousOn_const) hshift).sub
        ((hpow _).mono hpos)).div_const _)
  have hdi : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume ((2 * y) / 4) (2 * y) :=
    hD.intervalIntegrable
  have hshort : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume y (2 * y) :=
    hdi.mono_set (by
      rw [Set.uIcc_of_le hyy, Set.uIcc_of_le (hlo.trans hyy)]
      exact Set.Icc_subset_Icc_left hlo)
  have hz : (∫ t in y..2 * y, ‖D t‖ ^ 2) ≤ C := by
    refine (intervalIntegral.integral_mono_interval hlo hyy le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdi).trans ?_
    exact square_zero_increment_energy_of_unit_count (by positivity) hu (by linarith)
      hB Z m hZ hunit
  have hpt (t : ℝ) (ht : t ∈ Set.Icc y (2 * y)) : ‖A t‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 := by
    have h := (norm_sub_le (A t + D t) (D t)).trans (add_le_add (happrox t ht) le_rfl)
    rw [add_sub_cancel_right] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (R - ‖D t‖)])
  change (∫ t in y..2 * y, ‖A t‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in y..2 * y, 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hyy haa (intervalIntegrable_const.add (hshort.const_mul 2)) hpt
    _ = 2 * y * R ^ 2 + 2 * (∫ t in y..2 * y, ‖D t‖ ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hshort.const_mul 2),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    _ ≤ 2 * y * R ^ 2 + 2 * C := by gcongr
    _ = _ := by dsimp [C]; ring

/-- CONDITIONAL ON the pointwise explicit-formula remainder and the
weighted zero-count budget in the Liu and Zhan range. -/
theorem block_square_vonMangoldt_primitive_energy_of_zero_bounds
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hZero : ∃ R M y0 : ℝ, 0 < R ∧ 0 ≤ M ∧ ∀ y : ℝ, y0 ≤ y →
      ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
          ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
            let c := squareCharacterCoefficient χ
              (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (fun _ => 1)
            ∃ (T K : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ), 0 ≤ K ∧
              (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) ∧
              (∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ K) ∧
              K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
                (∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) ≤ M / Real.log y ^ (4 * B) ∧
              (∀ t ∈ Set.Icc y (2 * y),
                ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
                    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
                  ∑ ρ ∈ Z, (m ρ : ℂ) *
                    ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤
                  R * u / (Real.sqrt y * Real.log y ^ (2 * B)))) :
    type_of% (leaf_block_square_vonMangoldt_primitive_energy B ε hB hε hε') := by
  apply block_square_vonMangoldt_primitive_energy_of_liu_zhan B ε hB hε hε'
  obtain ⟨R, M, y0, hR, hM, hZero⟩ := hZero
  refine ⟨2 * R ^ 2 + 256 * M, max y0 2, by positivity, ?_⟩
  intro y hy u hu huy q hq hqY χ hprim
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hy0.le _).trans hu.le
  obtain ⟨T, K, Z, m, hK, hZ, hunit, hmass, happ⟩ :=
    hZero y ((le_max_left _ _).trans hy) u hu huy q hq hqY χ hprim
  let L := Real.log y
  have hL : 0 < L := Real.log_pos (by linarith)
  have hscale : 2 * y * (R * u / (Real.sqrt y * L ^ (2 * B))) ^ 2 =
      2 * R ^ 2 * u ^ 2 / L ^ (4 * B) := by
    have hp : (L ^ (2 * B)) ^ 2 = L ^ (4 * B) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
      congr 1
      ring
    simp only [div_pow, mul_pow, Real.sq_sqrt hy0.le, hp]
    field_simp [hy0.ne', (Real.rpow_pos_of_pos hL (4 * B)).ne']
  refine (dyadicSquareEnergy_le_zero_moment_and_remainder hy0 hu0 huy hK _ Z m hZ hunit happ).trans ?_
  rw [hscale]
  calc
    _ = 2 * R ^ 2 * u ^ 2 / L ^ (4 * B) + (256 * u ^ 2) *
        (K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
          ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) := by dsimp [L]; ring
    _ ≤ 2 * R ^ 2 * u ^ 2 / L ^ (4 * B) + (256 * u ^ 2) * (M / L ^ (4 * B)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = _ := by dsimp [L]; ring

end LeanLab.KumchevLiu2007.BlockSplit628

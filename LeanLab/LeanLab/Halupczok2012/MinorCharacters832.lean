import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.BhowmikGrimmelt2026.Decomp443a
import LeanLab.PNTPort.Vinogradov.MajorArc
import LeanLab.PNTPort.Vinogradov.MinorArcs

/-!
The character expansion of the second major arc remainder in
Perelli Pintz 1993 page 47 before display 16.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory
open LeanLab.BhowmikGrimmelt2026 (cChi)
open LeanLab.PNTPort
open LeanLab.Halupczok2012.Decomp398a (phase secondPoly)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- Additive evaluation on units is recovered by finite character
orthogonality with the twisted Gauss coefficients. -/
theorem character_additive_expansion {q : ℕ} [NeZero q] (a n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, cChi χ⁻¹ (a : ℤ) * χ (n : ZMod q)) =
      if n.Coprime q then (q.totient : ℂ) * phase ((n : ℝ) * a / q) else 0 := by
  have hunit (m : ℕ) : IsUnit (m : ZMod q) ↔ m.Coprime q :=
    (ZMod.isUnit_iff_coprime _ _)
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    unfold cChi
    simp_rw [sum_mul]
    rw [sum_comm]
    have hrow (r : ZMod q) :
        (∑ χ : DirichletCharacter ℂ q,
          χ⁻¹ r * LeanLab.BhowmikGrimmelt2026.ee ((r.val : ℝ) * a / q) * χ (n : ZMod q)) =
          if r = (n : ZMod q) then
            (q.totient : ℂ) * LeanLab.BhowmikGrimmelt2026.ee ((r.val : ℝ) * a / q) else 0 := by
      by_cases hr : IsUnit r
      · have he (χ : DirichletCharacter ℂ q) :
            χ⁻¹ r * LeanLab.BhowmikGrimmelt2026.ee ((r.val : ℝ) * a / q) * χ (n : ZMod q) =
              LeanLab.BhowmikGrimmelt2026.ee ((r.val : ℝ) * a / q) * (χ⁻¹ r * χ (n : ZMod q)) := by ring
        simp_rw [he]
        rw [← mul_sum]
        have hinv : Ring.inverse r = r⁻¹ := by rw [← hr.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]
        simp_rw [MulChar.inv_apply, hinv]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
        by_cases heq : r = (n : ZMod q) <;> simp [heq, mul_comm]
      · have hne : r ≠ (n : ZMod q) := fun he => hr (he ▸ (hunit n).mpr hn)
        simp [MulChar.map_nonunit _ hr, hne]
    simp only [Int.cast_natCast, hrow, sum_ite_eq', mem_univ, ite_true]
    congr 1
    have hchar := ZMod.stdAddChar_coe (N := q) (n * a : ℤ)
    have hchar' := ZMod.stdAddChar_coe (N := q) (((n : ZMod q).val : ℤ) * a)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val] at hchar'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hchar
    unfold LeanLab.BhowmikGrimmelt2026.ee phase LeanLab.PNTPort.LargeSieve.e
    push_cast at hchar hchar'
    calc
      _ = Complex.exp (2 * ↑Real.pi * Complex.I * (↑(↑n : ZMod q).val * ↑a) / ↑q) := by
        congr 1
        push_cast
        ring
      _ = Complex.exp (2 * ↑Real.pi * Complex.I * (↑n * ↑a) / ↑q) := hchar'.symm.trans hchar
      _ = _ := by congr 1; push_cast; ring
  · rw [ite_eq_right hn]
    apply sum_eq_zero
    intro χ _
    rw [MulChar.map_nonunit χ (fun hu => hn ((hunit n).mp hu)), mul_zero]

/-- At a reduced frequency the principal Gauss coefficient is the Möbius value. -/
theorem character_principal_coefficient {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) :
    cChi (1 : DirichletCharacter ℂ q) (a : ℤ) = (μ q : ℂ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcop : IsCoprime (a : ℤ) (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
    (by simpa only [Int.gcd_natCast_natCast] using ha.gcd_eq_one)
  unfold cChi
  simp_rw [Int.cast_natCast]
  have heq : (∑ r : ZMod q, (1 : DirichletCharacter ℂ q) r *
      LeanLab.BhowmikGrimmelt2026.ee ((r.val : ℝ) * a / q)) =
      ∑ r ∈ range q, (1 : DirichletCharacter ℂ q) (r : ZMod q) * LeanLab.BhowmikGrimmelt2026.ee ((r : ℝ) * a / q) := by
    simpa only [ZMod.natCast_zmod_val] using Vinogradov.sum_zmod_eq_range (M := q)
      (fun r => (1 : DirichletCharacter ℂ q) (r : ZMod q) * LeanLab.BhowmikGrimmelt2026.ee ((r : ℝ) * a / q))
  rw [heq]
  · rw [← Vinogradov.ramanujan_coprime hq hcop, sum_filter]
    apply sum_congr rfl
    intro r _
    have he : LeanLab.BhowmikGrimmelt2026.ee ((r : ℝ) * a / q) = phase ((a : ℝ) * r / q) := by
      unfold LeanLab.BhowmikGrimmelt2026.ee phase LeanLab.PNTPort.LargeSieve.e
      congr 1
      push_cast
      ring
    rw [he, Int.cast_natCast]
    by_cases hr : r.Coprime q
    · have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hr
      rw [ite_eq_left hr, MulChar.one_apply hu, one_mul]
      rfl
    · rw [ite_eq_right hr, MulChar.map_nonunit _ (fun hu => hr ((ZMod.isUnit_iff_coprime _ _).mp hu)), zero_mul]

/-- The twisted Gauss coefficient at a reduced residue has norm at most
the square root of the modulus. -/
theorem character_gauss_bound {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (χ : DirichletCharacter ℂ q) : ‖cChi χ (a : ℤ)‖ ≤ Real.sqrt q := by
  rw [LeanLab.BhowmikGrimmelt2026.cChi_unit_norm443 χ _ (by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr ha)]
  simpa using LeanLab.BhowmikGrimmelt2026.twisted_lift_bound443 χ (dvd_refl q) 1 (by norm_num)

set_option maxHeartbeats 800000 in
/-- The character expansion before display 16 with an explicit nonunit
Mangoldt error. The principal coefficient supplies the full main polynomial. -/
theorem second_remainder_character_expansion {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (Y η : ℝ) (hY : 0 ≤ Y) :
    ‖R2 Y q a η -
      (∑ χ : DirichletCharacter ℂ q, cChi χ⁻¹ (a : ℤ) * W2 Y χ η) / q.totient‖ ≤ BV.psiBad Y q := by
  let D := kRange 0 Y
  let d (χ : DirichletCharacter ℂ q) := cChi χ⁻¹ (a : ℤ)
  let p (n : ℕ) := phase ((n : ℝ) * η)
  let F (n : ℕ) := (Λ n : ℂ) * phase ((n : ℝ) * a / q) * p n
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hc : (∑ χ : DirichletCharacter ℂ q, d χ * deltaChi χ) = (μ q : ℂ) := by
    unfold deltaChi
    simp [mul_ite, d, character_principal_coefficient ha]
  have hexp : (∑ χ : DirichletCharacter ℂ q, d χ * W2 Y χ η) / q.totient =
      (∑ n ∈ D.filter (fun n => n.Coprime q), F n) -
        (μ q : ℂ) / q.totient * T2 Y η := by
    unfold W2 T2
    simp_rw [mul_sum]
    rw [sum_comm]
    have he (n : ℕ) :
        (∑ χ : DirichletCharacter ℂ q, d χ * (((Λ n : ℂ) * χ n - deltaChi χ) * p n)) =
          (if n.Coprime q then F n * q.totient else 0) - (μ q : ℂ) * p n := by
      have ht (χ : DirichletCharacter ℂ q) :
          d χ * (((Λ n : ℂ) * χ n - deltaChi χ) * p n) =
          ((Λ n : ℂ) * p n) * (d χ * χ n) - (d χ * deltaChi χ) * p n := by ring
      simp_rw [ht]
      rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hc, character_additive_expansion a n]
      by_cases hn : n.Coprime q
      · simp only [ite_eq_left hn, F]
        ring
      · simp [hn]
    change (∑ n ∈ D, ∑ χ : DirichletCharacter ℂ q,
      d χ * (((Λ n : ℂ) * χ n - deltaChi χ) * p n)) / q.totient = _
    simp_rw [he]
    rw [sum_sub_distrib, ← sum_filter, ← sum_mul, ← mul_sum]
    rw [← mul_sum (s := kRange 0 Y)]
    change (((∑ n ∈ D.filter (fun n => n.Coprime q), F n) * (q.totient : ℂ)) -
      (μ q : ℂ) * ∑ n ∈ D, p n) / q.totient =
      (∑ n ∈ D.filter (fun n => n.Coprime q), F n) -
        (μ q : ℂ) / q.totient * ∑ n ∈ D, p n
    field_simp
  have hpoly : secondPoly Y ((a : ℝ) / q + η) = ∑ n ∈ D, F n := by
    apply sum_congr rfl
    intro n _
    unfold F p
    rw [mul_add, phase_add]
    ring
  have hnonunit : R2 Y q a η - (∑ χ : DirichletCharacter ℂ q, d χ * W2 Y χ η) / q.totient =
      ∑ n ∈ D.filter (fun n => ¬ n.Coprime q), F n := by
    unfold R2
    rw [hexp, hpoly, ← sum_filter_add_sum_filter_not D (fun n => n.Coprime q)]
    ring
  change ‖R2 Y q a η - (∑ χ : DirichletCharacter ℂ q, d χ * W2 Y χ η) / q.totient‖ ≤ _
  rw [hnonunit]
  have hD : D = Icc 1 ⌊Y⌋₊ := by
    ext n
    rw [Fourier398.window_mem, zero_add, mem_Icc, Nat.le_floor_iff hY]
    exact and_congr_left' (by exact_mod_cast (Nat.succ_le_iff : 1 ≤ n ↔ 0 < n).symm)
  refine (norm_sum_le _ _).trans ?_
  rw [BV.psiBad, hD]
  apply sum_le_sum
  intro n _
  unfold F p
  simp only [norm_mul, Complex.norm_real, LargeSieve.norm_e, phase, mul_one,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, le_refl]

/-- Parseval for the second character polynomial on the unit interval. -/
theorem second_character_parseval {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Y : ℝ) (hY : 1 ≤ Y) :
    (∫ η in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖W2 Y χ η‖ ^ 2) ≤
      Y * (Real.log Y + 1) ^ 2 := by
  let n := ⌊Y⌋₊
  let b (m : ℕ) : ℂ := if 1 ≤ m then (Λ m : ℂ) * χ m - deltaChi χ else 0
  have hpt (η : ℝ) : W2 Y χ η =
      ∑ m ∈ range (n + 1), b m * LargeSieve.e ((m : ℝ) * η) := by
    unfold W2
    rw [kRange_zero Y (by linarith)]
    simp_rw [b, ite_mul, zero_mul, ← sum_filter]
    have hset : (range (n + 1)).filter (fun m => 1 ≤ m) = Icc 1 n := by
      ext m
      simp only [mem_filter, mem_range, mem_Icc]
      omega
    rw [hset]
    rfl
  simp_rw [hpt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2),
    Gallagher.parseval]
  calc
    _ ≤ ∑ m ∈ range (n + 1), if 1 ≤ m then (Real.log Y + 1) ^ 2 else 0 := by
      refine sum_le_sum fun m hm => ?_
      by_cases hm₁ : 1 ≤ m
      · simp only [b, ite_eq_left hm₁]
        apply pow_le_pow_left₀ (norm_nonneg _)
        have hmY : (m : ℝ) ≤ Y :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hm))).trans (Nat.floor_le (by linarith))
        have hδ : ‖deltaChi χ‖ ≤ 1 := by
          unfold deltaChi
          split_ifs <;> simp
        calc
          _ ≤ ‖(Λ m : ℂ) * χ m‖ + ‖deltaChi χ‖ := norm_sub_le _ _
          _ ≤ Real.log Y + 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            apply add_le_add _ hδ
            exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
              (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm₁) hmY))
      · simp [b, hm₁]
    _ = (n : ℝ) * (Real.log Y + 1) ^ 2 := by
      rw [← sum_filter]
      have hset : (range (n + 1)).filter (fun m => 1 ≤ m) = Icc 1 n := by
        ext m
        simp only [mem_filter, mem_range, mem_Icc]
        omega
      rw [hset, sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (sq_nonneg _)

/-- The square of a sum of Gauss-weighted character polynomials is bounded
by the number of its characters times their quadratic energy. -/
theorem character_polynomial_cauchy {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (S : Finset (DirichletCharacter ℂ q)) (Y η : ℝ) :
    ‖(∑ χ ∈ S, cChi χ⁻¹ (a : ℤ) * W2 Y χ η) / q.totient‖ ^ 2 ≤
      ((q : ℝ) / (q.totient : ℝ) ^ 2) *
        (S.card * ∑ χ ∈ S, ‖W2 Y χ η‖ ^ 2) := by
  rw [norm_div, div_pow, Complex.norm_natCast, div_le_iff₀
    (by exact pow_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))) 2)]
  have hsum : ‖∑ χ ∈ S, cChi χ⁻¹ (a : ℤ) * W2 Y χ η‖ ≤
      (Real.sqrt q) * ∑ χ ∈ S, ‖W2 Y χ η‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun χ _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (character_gauss_bound ha χ⁻¹) (norm_nonneg _)
  calc
    _ ≤ ((Real.sqrt q) * ∑ χ ∈ S, ‖W2 Y χ η‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ = (q : ℝ) * (∑ χ ∈ S, ‖W2 Y χ η‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ (q : ℝ) * (S.card * ∑ χ ∈ S, ‖W2 Y χ η‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq : _) (Nat.cast_nonneg _)
    _ = _ := by
      have hφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
      field_simp

end LeanLab.Halupczok2012.Split398aMinor

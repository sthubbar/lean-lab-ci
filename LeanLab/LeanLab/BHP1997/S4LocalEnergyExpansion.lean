/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: the analogue of display 2.4 for S2 at a rational point, page 9.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp512a
import LeanLab.BHP1997.Decomp561d
import LeanLab.BHP1997.Route512MajorSq

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Complex Thm2 MeasureTheory Set
open LeanLab.BHP1997.Section2MS

/-- P0069 page 9, "By the analogue of (2.4) for S2": for b supported on units modulo q
and r a unit modulo q, S2 at r/q + η is the principal model S2' of page 7, with the Gauss sum
of the principal character equal to μ(q) by display 2.1, plus the Gauss sum weighted sum over
all characters of the centred polynomials W(χ, η) of page 9. Class EASY. PROVED fable-20261129 S4. -/
theorem s4_arc_expansion (Y v : ℝ) (b : ℕ → ℂ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : IsUnit (r : ZMod q)) (η : ℝ)
    (hsupp : ∀ m ∈ Decomp561d.support561 Y, b m ≠ 0 → IsUnit (m : ZMod q)) :
    polynomial512 (Decomp561d.support561 Y) b ((r : ℝ) / q + η) =
      (q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) *
          ((v : ℂ) / (Real.log Y : ℂ)) *
          polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η) +
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) *
          polynomial512 (Decomp561d.support561 Y) (Decomp561d.centered561 Y b v χ) η := by
  have hsplit : ∀ χ : DirichletCharacter ℂ q,
      polynomial512 (Decomp561d.support561 Y) (fun k => b k * χ (k : ZMod q)) η =
        polynomial512 (Decomp561d.support561 Y) (Decomp561d.centered561 Y b v χ) η +
          delta χ * ((v : ℂ) / (Real.log Y : ℂ)) *
            polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η := by
    intro χ
    simp only [polynomial512, Decomp561d.centered561, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdelta : ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) *
        (delta χ * ((v : ℂ) / (Real.log Y : ℂ)) *
          polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η) =
      (ArithmeticFunction.moebius q : ℂ) * ((v : ℂ) / (Real.log Y : ℂ)) *
        polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · have h1 : (1 : DirichletCharacter ℂ q) (r : ZMod q) = 1 := by
        rw [← hr.unit_spec]
        exact MulChar.one_apply_coe hr.unit
      rw [inv_one, LeanLab.BHP1997.Route512Major.gauss_principal512j, h1]
      simp [delta, mul_assoc]
    · intro χ _ hχ
      simp [delta, hχ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [shifted_character_expansion512 _ b r hr η hsupp, ← mul_add, ← hdelta,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [hsplit χ]
  ring

/-- P0069 page 9 displays 2.12 and 2.13 and page 10 before 2.15, pointwise form: by the
analogue of 2.4, the Gauss sum bound 2.1 and Cauchy's inequality applied to the subsums over
E and its complement, the square of S2 at r/q + η is at most twice the square of the
principal model plus the two weighted character energies. Class MEDIUM. PROVED fable-20261129 S4. -/
theorem s4_arc_pointwise (Y v : ℝ) (b : ℕ → ℂ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : IsUnit (r : ZMod q)) (η : ℝ)
    (hsupp : ∀ m ∈ Decomp561d.support561 Y, b m ≠ 0 → IsUnit (m : ZMod q))
    (E : Finset (DirichletCharacter ℂ q)) :
    ‖polynomial512 (Decomp561d.support561 Y) b ((r : ℝ) / q + η)‖ ^ 2 ≤
      2 * (‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2 +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) *
          ((E.card : ℝ) * ∑ χ ∈ E,
              ‖polynomial512 (Decomp561d.support561 Y) (Decomp561d.centered561 Y b v χ) η‖ ^ 2 +
            ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E,
              ‖polynomial512 (Decomp561d.support561 Y)
                (Decomp561d.centered561 Y b v χ) η‖ ^ 2) := by
  rw [s4_arc_expansion Y v b r hr η hsupp]
  set c : ℂ := (v : ℂ) / (Real.log Y : ℂ) with hc
  set P1 : ℂ := polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η with hP1
  set W : DirichletCharacter ℂ q → ℂ := fun χ =>
    polynomial512 (Decomp561d.support561 Y) (Decomp561d.centered561 Y b v χ) η with hW
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  -- the principal term
  have hA : ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1)‖ ≤
      (q.totient : ℝ)⁻¹ * (‖c‖ * ‖P1‖) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hφ.le)
    calc ‖(ArithmeticFunction.moebius q : ℂ)‖ * ‖c‖ * ‖P1‖
        ≤ 1 * ‖c‖ * ‖P1‖ := by gcongr
      _ = ‖c‖ * ‖P1‖ := by ring
  -- the character sum
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      ‖gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ≤ Real.sqrt q * ‖W χ‖ := by
    intro χ
    rw [norm_mul, norm_mul]
    have h1 : ‖χ (r : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 := gauss_norm512 χ⁻¹
    calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ (r : ZMod q)‖ * ‖W χ‖
        ≤ Real.sqrt q * 1 * ‖W χ‖ := by gcongr
      _ = Real.sqrt q * ‖W χ‖ := by ring
  have hB : ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ≤
      (q.totient : ℝ)⁻¹ * (Real.sqrt q * ∑ χ : DirichletCharacter ℂ q, ‖W χ‖) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hφ.le)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hterm χ)
  have hcau := exceptional_cauchy512 E W
  set SE : ℝ := ∑ χ ∈ E, ‖W χ‖ ^ 2 with hSE
  set SC : ℝ := ∑ χ ∈ Finset.univ \ E, ‖W χ‖ ^ 2 with hSC
  set T1 : ℝ := ∑ χ : DirichletCharacter ℂ q, ‖W χ‖ with hT1
  have hcau' : T1 ^ 2 ≤
      2 * (E.card : ℝ) * SE + 2 * ((Finset.univ \ E).card : ℝ) * SC := by
    convert hcau
  have hA2 : ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1)‖ ^ 2 ≤
      ‖c‖ ^ 2 / (q.totient : ℝ) ^ 2 * ‖P1‖ ^ 2 := by
    calc _ ≤ ((q.totient : ℝ)⁻¹ * (‖c‖ * ‖P1‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hA 2
      _ = _ := by field_simp
  have hB2 : ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ^ 2 ≤
      (q : ℝ) / (q.totient : ℝ) ^ 2 *
        (2 * (E.card : ℝ) * SE + 2 * ((Finset.univ \ E).card : ℝ) * SC) := by
    calc _ ≤ ((q.totient : ℝ)⁻¹ * (Real.sqrt q * T1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hB 2
      _ = (q : ℝ) / (q.totient : ℝ) ^ 2 * T1 ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hcau' (div_nonneg hq (sq_nonneg _))
  have hadd := norm_add_le ((q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1))
    ((q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ)
  set a := ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1)‖
  set d := ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖
  have hsq : ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1) +
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ^ 2 ≤ 2 * a ^ 2 + 2 * d ^ 2 := by
    calc _ ≤ (a + d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hadd 2
      _ ≤ _ := by nlinarith [sq_nonneg (a - d)]
  calc _ ≤ 2 * a ^ 2 + 2 * d ^ 2 := hsq
    _ ≤ 2 * (‖c‖ ^ 2 / (q.totient : ℝ) ^ 2 * ‖P1‖ ^ 2) +
        2 * ((q : ℝ) / (q.totient : ℝ) ^ 2 *
          (2 * (E.card : ℝ) * SE + 2 * ((Finset.univ \ E).card : ℝ) * SC)) := by linarith
    _ = _ := by ring

end LeanLab.BHP1997.S4LocalEnergy

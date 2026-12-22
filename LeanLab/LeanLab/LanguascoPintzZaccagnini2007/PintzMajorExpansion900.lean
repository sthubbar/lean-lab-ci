import LeanLab.LanguascoPintzZaccagnini2007.PintzArcCells900
import LeanLab.LanguascoPintzZaccagnini2007.PintzModelPair900
import LeanLab.LanguascoPintzZaccagnini2007.PintzGauss758

/-!
P0045 journal page 773 and Pintz 2018 pages 16 and 28, displays 6.1 and 9.2.
The native major arc integral uses a centered integration interval at each reduced fraction.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory

/-- Writing each reduced arc in its centered coordinate gives the denominator-by-denominator
integral used on Pintz page 28. -/
theorem pintz_centered_major_cells900 {X : ℕ} {P : ℝ}
    (hX : 0 < (X : ℝ)) (hP : 0 < P) (hsep : 2 * P ^ 2 < X)
    (f : ℝ → ℂ) (hf : Continuous f) :
    let δ (q : ℕ) := 1 / ((q : ℝ) * arcQ131 X P)
    (∫ α in majorArcs131 X P, f α) =
      ∑ q ∈ Icc 1 ⌊P⌋₊, ∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q),
        ∫ η in -δ q..δ q, f ((a : ℝ) / q + η) := by
  intro δ
  rw [pintz_integral_major_cells900 hX hP hsep f hf]
  rw [Finset.sum_filter, Finset.sum_product]
  refine sum_congr rfl fun q hq => ?_
  have hq₁ := (mem_Icc.mp hq).1
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq₁
  rw [Finset.sum_filter]
  refine (Finset.sum_subset (Icc_subset_Icc_right (mem_Icc.mp hq).2) ?_).symm.trans ?_
  · intro a ha hanot
    have hqa : ¬ a ≤ q := fun h => hanot (mem_Icc.mpr ⟨(mem_Icc.mp ha).1, h⟩)
    simp [hqa]
  · refine sum_congr rfl fun a ha => ?_
    simp only [(mem_Icc.mp ha).2, true_and]
    by_cases hcop : a.Coprime q
    · simp only [ite_eq_left hcop]
      have hδ : 0 ≤ δ q := by dsimp [δ, arcQ131]; positivity
      have hwidth : δ q = P / (X * (q : ℝ)) := by
        dsimp [δ, arcQ131]
        field_simp [hX.ne', hP.ne', hq₀.ne']
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le]
      · simp only [add_comm ((a : ℝ) / q)]
        rw [intervalIntegral.integral_comp_add_right]
        have hl : ((a : ℝ) - P / X) / q = -δ q + (a : ℝ) / q := by
          rw [hwidth]
          field_simp [hX.ne', hq₀.ne']
          ring
        have hu : ((a : ℝ) + P / X) / q = δ q + (a : ℝ) / q := by
          rw [hwidth]
          field_simp [hX.ne', hq₀.ne']
          ring
        rw [hl, hu]
      · apply div_le_div_of_nonneg_right _ hq₀.le
        linarith [div_nonneg hP.le hX.le]
    · simp [hcop]

/-- Pintz page 28, display 9.2. At a fixed denominator the actual prime-polynomial
integral expands in pairs of inducing primitive characters with native coefficients. -/
theorem pintz_prime_character_pairs900 {X q : ℕ} [NeZero q]
    (ε δ : ℝ) (n : ℕ) (hq : (q : ℝ) ≤ (X : ℝ) ^ (1 - ε)) :
    let F (χ : DirichletCharacter ℂ q) (η : ℝ) :=
      ∑ m ∈ Icc 1 X, (elazCoeff1762 X ε m : ℂ) *
        χ.primitiveCharacter (m : ZMod χ.conductor) * phase131 (m * η)
    (∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q), ∫ η in -δ..δ,
      elazPrimeSum1762 X ε ((a : ℝ) / q + η) ^ 2 * phase131 (-(n * ((a : ℝ) / q + η)))) =
      ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        pintzCterm1129 χ.primitiveCharacter ψ.primitiveCharacter q (n : ℤ) *
          ∫ η in -δ..δ, F χ η * F ψ η * phase131 (-(n * η)) := by
  classical
  intro F
  let b (χ : DirichletCharacter ℂ q) (a : ℕ) :=
    pintzCsum1129 χ⁻¹ 1 * χ (a : ZMod q) / (q.totient : ℂ)
  have hprime (a : ℕ) (ha : a.Coprime q) (η : ℝ) :
      elazPrimeSum1762 X ε ((a : ℝ) / q + η) = ∑ χ, b χ a * F χ η := by
    rw [pintz_prime_arc_expand900 q a X ε η hq]
    let g (χ : DirichletCharacter ℂ q) :=
      (gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) * F χ⁻¹ η
    change (∑ χ, g χ) = _
    rw [← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) g]
    refine sum_congr rfl fun χ _ => ?_
    obtain ⟨aunit, haunit⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    have hc : pintzCsum1129 χ⁻¹ 1 = gaussSum χ⁻¹ ZMod.stdAddChar := by
      rw [pintzCsum_eq_gaussSum758, Int.cast_one, AddChar.mulShift_one]
    change (gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) *
      F (χ⁻¹)⁻¹ η = b χ a * F χ η
    rw [inv_inv, ← haunit, gaussSum_mulShift_eq, inv_inv]
    unfold b
    rw [hc, ← haunit, mul_comm (χ (aunit : ZMod q))]
  let K := Fintype.card (DirichletCharacter ℂ q) - 1
  have hK : K + 1 = Fintype.card (DirichletCharacter ℂ q) := by
    have := Fintype.card_pos (α := DirichletCharacter ℂ q)
    dsimp [K]
    omega
  let e : Fin (K + 1) ≃ DirichletCharacter ℂ q :=
    (finCongr hK).trans (Fintype.equivFin (DirichletCharacter ℂ q)).symm
  let z (i : Fin (K + 1)) : Σ r : ℕ, DirichletCharacter ℂ r × ℂ :=
    ⟨(e i).conductor, (e i).primitiveCharacter, 0⟩
  let u (i : Fin (K + 1)) (η : ℝ) := elazSign1762 i * F (e i) η
  have hu (i : Fin (K + 1)) : Continuous (u i) := by
    dsimp [u, F, phase131]
    fun_prop
  have hs (i : Fin (K + 1)) : elazSign1762 i * elazSign1762 i = 1 := by
    by_cases hi : i = 0 <;> simp [elazSign1762, hi]
  have hb (i : Fin (K + 1)) (a : ℕ) :
      (if h : (z i).1 ∣ q then
        pintzCsum1129 (DirichletCharacter.changeLevel h (z i).2.1⁻¹) 1 *
          DirichletCharacter.changeLevel h (z i).2.1 (a : ZMod q) / (q.totient : ℂ) else 0) =
        b (e i) a := by
    simp only [z, dite_eq_left (e i).conductor_dvd_level, map_inv,
      DirichletCharacter.changeLevel_primitiveCharacter, b]
  have hmode (a : ℕ) (ha : a.Coprime q) (η : ℝ) :
      elazPrimeSum1762 X ε ((a : ℝ) / q + η) =
        ∑ i, elazSign1762 i * b (e i) a * u i η := by
    rw [hprime a ha, ← e.sum_comp (fun χ => b χ a * F χ η)]
    refine sum_congr rfl fun i _ => ?_
    dsimp [u]
    rw [show elazSign1762 i * b (e i) a * (elazSign1762 i * F (e i) η) =
       (elazSign1762 i * elazSign1762 i) * (b (e i) a * F (e i) η) by ring, hs, one_mul]
  have hfixed := pintz_fixed_modulus_model900 (q := q) z u hu (n : ℤ) δ
  simp only [hb, Int.cast_natCast] at hfixed
  calc
    _ = ∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q), ∫ η in -δ..δ,
        (∑ i, elazSign1762 i * b (e i) a * u i η) ^ 2 *
          phase131 (-(n * ((a : ℝ) / q + η))) := by
        refine sum_congr rfl fun a ha => ?_
        simp only [hmode a (mem_filter.mp ha).2]
    _ = ∑ i, ∑ j, elazSign1762 i * elazSign1762 j *
          pintzCterm1129 (z i).2.1 (z j).2.1 q (n : ℤ) *
            ∫ η in -δ..δ, u i η * u j η * phase131 (-(n * η)) := hfixed
    _ = _ := by
      rw [← e.sum_comp (fun χ => ∑ ψ : DirichletCharacter ℂ q,
        pintzCterm1129 χ.primitiveCharacter ψ.primitiveCharacter q (n : ℤ) *
          ∫ η in -δ..δ, F χ η * F ψ η * phase131 (-(n * η)))]
      refine sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp (fun ψ => pintzCterm1129 (e i).primitiveCharacter ψ.primitiveCharacter q (n : ℤ) *
        ∫ η in -δ..δ, F (e i) η * F ψ η * phase131 (-(n * η)))]
      refine sum_congr rfl fun j _ => ?_
      have hpt (η : ℝ) : u i η * u j η * phase131 (-(n * η)) =
          (elazSign1762 i * elazSign1762 j) * (F (e i) η * F (e j) η * phase131 (-(n * η))) := by
        dsimp only [u]
        ring
      simp only [hpt, intervalIntegral.integral_const_mul, z]
      have hone : (elazSign1762 i * elazSign1762 j) * (elazSign1762 i * elazSign1762 j) = 1 := by
        rw [show (elazSign1762 i * elazSign1762 j) * (elazSign1762 i * elazSign1762 j) =
          (elazSign1762 i * elazSign1762 i) * (elazSign1762 j * elazSign1762 j) by ring]
        rw [hs, hs, one_mul]
      rw [mul_right_comm (elazSign1762 i * elazSign1762 j),
        ← mul_assoc (elazSign1762 i * elazSign1762 j) (elazSign1762 i * elazSign1762 j),
        hone, one_mul, mul_comm]

/-- The full native major arc contribution is the sum of the exact
character-pair contributions at the admissible denominators. Pintz display 9.2. -/
theorem pintz_major_prime_pairs900 {X n : ℕ} {P ε : ℝ}
    (hX : 0 < (X : ℝ)) (hP : 0 < P) (hsep : 2 * P ^ 2 < X)
    (hcut : P ≤ (X : ℝ) ^ (1 - ε)) :
    let D := Icc 1 ⌊P⌋₊
    let δ (q : ℕ) := 1 / ((q : ℝ) * arcQ131 X P)
    let F {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℝ) :=
      ∑ m ∈ Icc 1 X, (elazCoeff1762 X ε m : ℂ) *
        χ.primitiveCharacter (m : ZMod χ.conductor) * phase131 (m * η)
    elazMajor1762 X n P ε =
      ∑ q ∈ D.attach,
        letI : NeZero q.1 := ⟨by have := (mem_Icc.mp q.2).1; omega⟩
        ∑ χ : DirichletCharacter ℂ q.1, ∑ ψ : DirichletCharacter ℂ q.1,
          pintzCterm1129 χ.primitiveCharacter ψ.primitiveCharacter q.1 (n : ℤ) *
            ∫ η in -δ q.1..δ q.1, F χ η * F ψ η * phase131 (-(n * η)) := by
  intro D δ F
  unfold elazMajor1762
  simp only [neg_mul]
  have hf : Continuous (fun α => elazPrimeSum1762 X ε α ^ 2 * phase131 (-(n * α))) := by
    unfold elazPrimeSum1762 phase131
    fun_prop
  rw [pintz_centered_major_cells900 hX hP hsep _ hf]
  rw [← Finset.sum_attach D]
  refine sum_congr rfl fun q _ => ?_
  have hq : (q.1 : ℝ) ≤ (X : ℝ) ^ (1 - ε) := by
    have hqP : (q.1 : ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast (mem_Icc.mp q.2).2
    exact (hqP.trans (Nat.floor_le hP.le)).trans hcut
  exact @pintz_prime_character_pairs900 X q.1 ⟨by have := (mem_Icc.mp q.2).1; omega⟩
    ε (δ q.1) n hq

#print axioms pintz_centered_major_cells900
#print axioms pintz_prime_character_pairs900
#print axioms pintz_major_prime_pairs900

end LeanLab.LPZ2007

import LeanLab.ExceptionalSet.Lu2010Formula63
import LeanLab.HardyLittlewood1923.U1482ZeroCount

/-! Davenport chapter 16 and the zero count used on Lu page 2369.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset DirichletCharacter Lu2010Formula63
open LeanLab.HardyLittlewood1923.U1479 LeanLab.HardyLittlewood1923.U1482

/-- The count at fixed modulus includes all primitive characters and analytic multiplicities. -/
theorem zero_count_modulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 ≤ T → ∀ s : Finset Exponent,
      (∀ x ∈ s, x.modulus = q ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ T ∧
        ((x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction x.character) x.rho)) →
      (s.card : ℝ) ≤ C * q * (T + 1) * Real.log (q * (T + 2)) := by
  classical
  obtain ⟨C, hC, H⟩ := zeroCountUnit
  refine ⟨C, hC, ?_⟩
  intro q hq T hT s hs
  letI : NeZero q := ⟨by omega⟩
  have hL : 0 ≤ Real.log ((q : ℝ) * (T + 2)) := Real.log_nonneg <|
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by linarith)
  have hdata (x : Exponent) (hx : x ∈ s) (χ : DirichletCharacter ℂ q)
      (he : lift x q = χ) : χ.IsPrimitive ∧ IsNTZero χ x.rho ∧
        x.label < analyticOrderNatAt χ.LFunction x.rho := by
    obtain ⟨hm, hlo, hhi, _, hl⟩ := hs x hx
    subst q
    have hχ : x.character = χ := by simpa [lift] using he
    clear he
    subst χ
    have hne : x.rho ≠ 1 := by intro e; simp [e] at hhi
    have hpr : x.modulus = 1 ∨ x.character ≠ 1 := by
      by_cases h : x.character = 1
      · left
        have hp := x.primitive
        rw [isPrimitive_def, h, conductor_one] at hp
        exact hp.symm
      · exact Or.inr h
    have hfin := L_ord_ne_top x.character hpr hne
    have hz : x.character.LFunction x.rho = 0 :=
      (L_analyticAt x.character hne).analyticOrderAt_ne_zero.mp
        (ne_of_gt ((show (0 : ℕ∞) ≤ x.label from bot_le).trans_lt hl))
    refine ⟨x.primitive, ⟨hz, hlo, hhi⟩, ?_⟩
    rw [← ENat.natCast_toNat hfin] at hl
    exact_mod_cast hl
  have hinj (x y : Exponent) (hx : x.modulus = q) (hy : y.modulus = q)
      (hc : lift x q = lift y q) (hz : x.rho = y.rho) (hl : x.label = y.label) : x = y := by
    cases x with | mk lx mx hmx cx hcx zx hzx hzx' =>
      cases y with | mk ly my hmy cy hcy zy hzy hzy' =>
        dsimp at hx hy hz hl
        subst mx; subst my; subst zy; subst ly
        simp [lift] at hc
        subst cy
        rfl
  let J := ⌊T⌋₊ + 1
  let jof (x : Exponent) := ⌊|x.rho.im|⌋₊
  let F (χ : DirichletCharacter ℂ q) := s.filter (fun x => lift x q = χ)
  have hchar (χ : DirichletCharacter ℂ q) :
      ((F χ).card : ℝ) ≤ (T + 1) * (C * Real.log (q * (T + 2))) := by
    have hmaps : ∀ x ∈ F χ, jof x ∈ range J := by
      intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hs x (mem_filter.mp hx).1).2.2.2.1))
    rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    have hband (j : ℕ) (hj : j ∈ range J) :
        (((F χ).filter (fun x => jof x = j)).card : ℝ) ≤ C * Real.log (q * (T + 2)) := by
      let B := (F χ).filter (fun x => jof x = j)
      change (B.card : ℝ) ≤ _
      by_cases hb : B.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hb
        have hm (x : Exponent) (hx : x ∈ B) := mem_filter.mp (mem_filter.mp hx).1
        have hχ := (hdata x₀ (hm x₀ hx₀).1 χ (hm x₀ hx₀).2).1
        let Z := B.image Exponent.rho
        have hZ : ∀ ρ ∈ Z, IsNTZero χ ρ ∧ (j : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ j + 1 := by
          intro ρ hρ
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hρ
          have hjx := (mem_filter.mp hx).2
          have hw := (hdata x (hm x hx).1 χ (hm x hx).2).2.1
          rw [← hjx]
          exact ⟨hw, Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
        have hh := (H q χ hχ j (Nat.cast_nonneg _)).2 Z hZ
        have hcard : B.card ≤ ∑ ρ ∈ Z, analyticOrderNatAt χ.LFunction ρ := by
          rw [card_eq_sum_card_image Exponent.rho B]
          apply sum_le_sum
          intro ρ _
          let P := B.filter (fun x => x.rho = ρ)
          change P.card ≤ _
          rw [← card_range (analyticOrderNatAt χ.LFunction ρ)]
          apply card_le_card_of_injOn Exponent.label
          · intro x hx
            obtain ⟨hxB, hxρ⟩ := mem_filter.mp hx
            exact mem_range.mpr (hxρ ▸ (hdata x (hm x hxB).1 χ (hm x hxB).2).2.2)
          · intro x hx y hy hxy
            obtain ⟨hxB, hxρ⟩ := mem_filter.mp hx
            obtain ⟨hyB, hyρ⟩ := mem_filter.mp hy
            exact hinj x y (hs x (hm x hxB).1).1 (hs y (hm y hyB).1).1
              ((hm x hxB).2.trans (hm y hyB).2.symm) (hxρ.trans hyρ.symm) hxy
        have hjT : (j : ℝ) ≤ T :=
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj) : (j : ℝ) ≤ ⌊T⌋₊).trans
            (Nat.floor_le hT)
        calc (B.card : ℝ) ≤ ∑ ρ ∈ Z, mult χ ρ := by unfold mult; exact_mod_cast hcard
             _ ≤ _ := hh
             _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
               (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q))) hC
      · simp [not_nonempty_iff_eq_empty.mp hb, mul_nonneg hC hL]
    apply (sum_le_sum hband).trans
    simp only [sum_const, card_range, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC hL)
    simp only [J, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hT]
  have hmaps : ∀ x ∈ s, lift x q ∈ (univ : Finset (DirichletCharacter ℂ q)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  apply (sum_le_sum (fun χ _ => hchar χ)).trans
  have hnum : Fintype.card (DirichletCharacter ℂ q) ≤ q := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact Nat.totient_le q
  simp only [sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ (q : ℝ) * ((T + 1) * (C * Real.log (q * (T + 2)))) :=
         mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
       _ = _ := by ring

end LeanLab.ExceptionalSet.Task737

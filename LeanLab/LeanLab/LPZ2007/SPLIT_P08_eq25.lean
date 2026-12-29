import LeanLab.LPZ2007.Statements
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import LeanLab.Linnik.ExplicitFormula.DensityLayer

/-!
Job P08. A split of eq25_average_primitive_truncation836, which is
P0045 page 5, Lemma 4.1 in the averaged primitive form of Pintz 2018
sections 6 to 10.

The target has three clauses. Each clause has its own lemma here.
1. p08_zero_order_count. OPEN, sorry. The low zeros of primitive
   characters of conductor at most X ^ 0.41, counted with order, are
   bounded independently of X. This is the log free density estimate.
2. p08_gap_pigeonhole. PROVED here. A parameter P in the allowed range
   leaves a gap of a fixed power of X above every member of a set of
   bounded size.
3. p08_truncation_estimate. OPEN, sorry. Pintz 2018 display 8.28 for
   every P in the range, with the zero count and the gap as hypotheses.

The five definitions below were moved here unchanged from
SPLIT_Eq25_major_to_R3_836.lean, which now imports this file, so that
the open leaves can name them. Their names and bodies are the same.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory Real

open scoped ArithmeticFunction.vonMangoldt in
/-- Pintz 2018 page 16, display 6.1. The prime sum at a rational center
in primitive character coordinates. The outer Gauss sum uses modulus q.
The inner character has its primitive conductor. -/
noncomputable def eq25PrimitivePrimeArc (q : ℕ) [NeZero q] (a X : ℕ) (Y η : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) *
      ∑ m ∈ range (X+1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) * e (m * η)

/-- P0045 page 3, display 4. Reduced numerators a and positive denominators
q up to P, indexed by the pair consisting of q minus one and a. -/
noncomputable def eq25ArcIndices (P : ℝ) : Finset (ℕ × ℕ) :=
  ((range ⌊P⌋₊) ×ˢ (Icc 1 ⌊P⌋₊)).filter fun t => t.2 ≤ t.1+1 ∧ t.2.Coprime (t.1+1)

/-- P0045 page 3, display 4. The closed arc at a reduced rational center.
The first index is the denominator minus one. -/
def eq25ArcCell (X P : ℝ) (t : ℕ × ℕ) : Set ℝ :=
  Set.Icc (((t.2 : ℝ) - P/X) / (t.1+1)) (((t.2 : ℝ) + P/X) / (t.1+1))

/-- Pintz 2018 page 8, display 2.7 and page 16, display 6.4.
The finite additive mode for a pole or a zero uses the same prime cutoff. -/
noncomputable def eq25ZeroMode836 (X : ℕ) (ε : ℝ) (ρ : ℂ) (η : ℝ) : ℂ :=
  ∑ m ∈ Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1), (m : ℂ) ^ (ρ - 1) * e (m * η)

/-- Pintz 2018 page 16, display 6.1. At a reduced center the coefficient
of a primitive mode is the lifted Gauss factor divided by the totient.
It is zero when the conductor does not divide the denominator. -/
noncomputable def eq25CellCoefficient836 (t : ℕ × ℕ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) : ℂ :=
  if h : r ∣ t.1 + 1 then
    gaussSum (DirichletCharacter.changeLevel h χ)⁻¹
      (ZMod.stdAddChar.mulShift (t.2 : ZMod (t.1 + 1))) / ((t.1 + 1).totient : ℂ)
  else 0



/-- The finite zero family raised to the tall parameter is counted by
Gallagher's log free density at height sqrt X. -/
private theorem EZero_finite_k7q2 (X H T P : ℝ) (hX0 : 0 < X)
    (hlog : 0 < Real.log X) (hα : 0 < 1 - H / Real.log X) (hT : 0 ≤ T) :
    (EZero X H T P).Finite := by
  classical
  let F (r : ℕ) : Set (DirichletCharacter ℂ r × ℂ) :=
    {w | w.1.IsPrimitive ∧ Lfun w.1 w.2 = 0 ∧
      1 - H / Real.log X ≤ w.2.re ∧ |w.2.im| ≤ T}
  have hF : ∀ r ∈ Set.Icc 1 ⌊P⌋₊, (F r).Finite := by
    intro r hr
    have hr1 : 1 ≤ r := hr.1
    have hr0 : r ≠ 0 := by omega
    haveI : NeZero r := ⟨hr0⟩
    have hfinχ (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
        {ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log X ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite := by
      have hfinL : {ρ : ℂ | χ.LFunction ρ = 0 ∧
          1 - H / Real.log X ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite :=
        LeanLab.Linnik.ExplicitFormula.zeros_finite χ hχ hα hT
      refine hfinL.subset ?_
      intro ρ hρ
      exact ⟨by simpa [Lfun, hr0] using hρ.1, hρ.2.1, hρ.2.2⟩
    have hfinite := (Set.toFinite {χ : DirichletCharacter ℂ r | χ.IsPrimitive}).biUnion
      (fun χ hχ => (hfinχ χ hχ).image (fun ρ => (χ, ρ)))
    refine hfinite.subset ?_
    intro w hw
    exact Set.mem_iUnion.2 ⟨w.1, Set.mem_iUnion.2 ⟨hw.1, w.2, hw.2, rfl⟩⟩
  refine ((Set.finite_Icc 1 ⌊P⌋₊).sigma hF).subset ?_
  intro z hz
  exact ⟨⟨hz.1, Nat.le_floor hz.2.1⟩, hz.2.2.1, hz.2.2.2.1,
    hz.2.2.2.2.1, hz.2.2.2.2.2⟩

/-- The zero family count as a sum over primitive characters. -/
private theorem EZero_ncard_eq_sum_k7q2 (X H T P : ℝ) (hX0 : 0 < X)
    (hlog : 0 < Real.log X) (hα : 0 < 1 - H / Real.log X) (hT : 0 ≤ T) :
    (EZero X H T P).ncard =
      ∑ r ∈ Finset.Icc 1 ⌊P⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          {ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log X ≤ ρ.re ∧ |ρ.im| ≤ T}.ncard := by
  classical
  let s := Finset.Icc 1 ⌊P⌋₊
  let Z (r : ℕ) (χ : DirichletCharacter ℂ r) : Set ℂ :=
    {ρ | Lfun χ ρ = 0 ∧ 1 - H / Real.log X ≤ ρ.re ∧ |ρ.im| ≤ T}
  have hZfin : ∀ r ∈ s, ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → (Z r χ).Finite := by
    intro r hr χ hχ
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr0 : r ≠ 0 := by omega
    haveI : NeZero r := ⟨hr0⟩
    have hfinL : {ρ : ℂ | χ.LFunction ρ = 0 ∧
        1 - H / Real.log X ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite :=
      LeanLab.Linnik.ExplicitFormula.zeros_finite χ hχ hα hT
    refine hfinL.subset ?_
    intro ρ hρ
    exact ⟨by simpa [Lfun, hr0] using hρ.1, hρ.2.1, hρ.2.2⟩
  letI (r : s) (χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}) : Finite (Z r χ) :=
    (hZfin r.1 r.2 χ.1 χ.2).to_subtype
  let B := Σ r : s, Σ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, Z r χ
  let e : (EZero X H T P) ≃ B :=
    { toFun := fun z => ⟨⟨z.1.1, Finset.mem_Icc.mpr ⟨z.2.1, Nat.le_floor z.2.2.1⟩⟩,
        ⟨⟨z.1.2.1, z.2.2.2.1⟩, ⟨z.1.2.2, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2⟩⟩⟩
      invFun := fun b => ⟨⟨b.1.1, b.2.1.1, b.2.2.1⟩,
        (Finset.mem_Icc.mp b.1.2).1,
        (Nat.le_floor_iff' (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp b.1.2).1))).1
          (Finset.mem_Icc.mp b.1.2).2,
        b.2.1.2, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2⟩
      left_inv := by rintro ⟨⟨r, χ, ρ⟩, hz⟩; rfl
      right_inv := by rintro ⟨⟨r, hr⟩, ⟨⟨χ, hχ⟩, ⟨ρ, hρ⟩⟩⟩; rfl }
  calc
    (EZero X H T P).ncard = Nat.card B := Nat.card_congr e
    _ = ∑ r : s, ∑ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, (Z r χ).ncard := by
      simp only [B, Nat.card_sigma]
      rfl
    _ = _ := by
      let F (r : ℕ) : ℕ := ∑ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, (Z r χ).ncard
      change (∑ r : s, F r) = _
      refine (Finset.sum_coe_sort s F).trans ?_
      apply Finset.sum_congr rfl
      intro r hr
      symm
      exact Finset.sum_subtype _ (by simp) (fun χ : DirichletCharacter ℂ r => (Z r χ).ncard)

/-- Gallagher's log free density at height sqrt X bounds the tall zero family. -/
private theorem tall_zero_count_k7q2 (H : ℝ) (hH : 1 ≤ H) :
    ∃ M X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ))).ncard ≤ M := by
  classical
  obtain ⟨c3, C3, hc3, hC3, hcount⟩ :=
    LeanLab.Linnik.ExplicitFormula.distinct_count
  refine ⟨⌈C3 * Real.exp (c3 * H)⌉₊,
    max 4 ⌈Real.exp (8 * H)⌉₊, ?_⟩
  intro X hX
  have hX4 : (4 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (le_max_left 4 ⌈Real.exp (8 * H)⌉₊).trans hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hXexp : Real.exp (8 * H) ≤ (X : ℝ) :=
    (Nat.le_ceil (Real.exp (8 * H))).trans
      (by exact_mod_cast (le_max_right 4 ⌈Real.exp (8 * H)⌉₊).trans hX)
  have hlog8 : 8 * H ≤ Real.log (X : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlog : 0 < Real.log (X : ℝ) := by linarith
  have hα : 0 < 1 - H / Real.log (X : ℝ) := by
    have : H / Real.log (X : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hlog]; linarith
    linarith
  have hα78 : (7 / 8 : ℝ) ≤ 1 - H / Real.log (X : ℝ) := by
    have : H / Real.log (X : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hlog]; linarith
    linarith
  let P : ℝ := (X : ℝ) ^ (0.41 : ℝ)
  have hPsqrt : P ≤ √(X : ℝ) := by
    dsimp [P]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hT2 : (2 : ℝ) ≤ √(X : ℝ) := by
    have hroot : √(4 : ℝ) = 2 := by norm_num
    rw [← hroot]
    exact Real.sqrt_le_sqrt hX4
  have hT0 : (0 : ℝ) ≤ √(X : ℝ) := Real.sqrt_nonneg _
  let SfunMod : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ := fun r χ =>
    if h : r ≠ 0 ∧ χ.IsPrimitive then
      letI : NeZero r := ⟨h.1⟩
      (LeanLab.Linnik.ExplicitFormula.zeros_finite (q := r) χ h.2
        (σ := 1 / 2) (by norm_num) (Real.sqrt_nonneg (X : ℝ))).toFinset
    else ∅
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k χ => SfunMod (k + 1) χ
  have hS : ∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ |ρ.im| ≤ √(X : ℝ) := by
    intro k χ ρ hρ
    by_cases hχ : χ.IsPrimitive
    · have hpos : (k + 1) ≠ 0 ∧ χ.IsPrimitive := ⟨Nat.succ_ne_zero k, hχ⟩
      simp [S, SfunMod, hpos] at hρ
      exact ⟨hρ.1, hρ.2.2⟩
    · simpa [S, SfunMod, hχ] using hρ
  have hv : 0 ≤ 2 * H / Real.log (X : ℝ) := by positivity
  have hmain := hcount (√(X : ℝ)) hT2 S hS (2 * H / Real.log (X : ℝ)) hv
  have hlogsqrt : Real.log (√(X : ℝ)) = (1 / 2) * Real.log (X : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hX0]
  have hveq : (2 * H / Real.log (X : ℝ)) * Real.log (√(X : ℝ)) = H := by
    rw [hlogsqrt]
    field_simp [hlog.ne']
  have hmain' : (∑ k ∈ Finset.range ⌊√(X : ℝ)⌋₊,
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        (((S k χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
          1 - ρ.re < 2 * H / Real.log (X : ℝ))).card : ℝ)) ≤
      C3 * Real.exp (c3 * H) := by
    refine hmain.trans_eq ?_
    rw [hveq]
  have hleft := EZero_ncard_eq_sum_k7q2 X H (√(X : ℝ)) P hX0 hlog hα hT0
  have hleftR : ((EZero X H (√(X : ℝ)) P).ncard : ℝ) =
      ∑ r ∈ Finset.Icc 1 ⌊P⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ({ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log (X : ℝ) ≤ ρ.re ∧
            |ρ.im| ≤ √(X : ℝ)}.ncard : ℝ) := by
    rw [hleft]
    push_cast
    rfl
  have hsub : Finset.Icc 1 ⌊P⌋₊ ⊆ Finset.Icc 1 ⌊√(X : ℝ)⌋₊ := by
    intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have hPr : (r : ℝ) ≤ P := (Nat.cast_le.mpr hr.2).trans (Nat.floor_le (by positivity))
    exact Nat.le_floor (hPr.trans hPsqrt)
  have hstep1 : (∑ r ∈ Finset.Icc 1 ⌊P⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ({ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log (X : ℝ) ≤ ρ.re ∧
            |ρ.im| ≤ √(X : ℝ)}.ncard : ℝ)) ≤
      ∑ r ∈ Finset.Icc 1 ⌊√(X : ℝ)⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ({ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log (X : ℝ) ≤ ρ.re ∧
            |ρ.im| ≤ √(X : ℝ)}.ncard : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => Finset.sum_nonneg fun χ _ => Nat.cast_nonneg _)
  have hinner (r : ℕ) (hr : r ∈ Finset.Icc 1 ⌊√(X : ℝ)⌋₊)
      (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
      ({ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log (X : ℝ) ≤ ρ.re ∧
          |ρ.im| ≤ √(X : ℝ)}.ncard : ℝ) ≤
        (((SfunMod r χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
          1 - ρ.re < 2 * H / Real.log (X : ℝ))).card : ℝ) := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr0 : r ≠ 0 := by omega
    haveI : NeZero r := ⟨hr0⟩
    have hfinL : {ρ : ℂ | χ.LFunction ρ = 0 ∧
        1 - H / Real.log (X : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ √(X : ℝ)}.Finite :=
      LeanLab.Linnik.ExplicitFormula.zeros_finite χ hχ hα hT0
    have hfin : {ρ : ℂ | Lfun χ ρ = 0 ∧
        1 - H / Real.log (X : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ √(X : ℝ)}.Finite := by
      refine hfinL.subset ?_
      intro ρ hρ
      exact ⟨by simpa [Lfun, hr0] using hρ.1, hρ.2.1, hρ.2.2⟩
    have hle : {ρ : ℂ | Lfun χ ρ = 0 ∧
        1 - H / Real.log (X : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ √(X : ℝ)}.ncard ≤
        ((SfunMod r χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
          1 - ρ.re < 2 * H / Real.log (X : ℝ))).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      intro ρ hρ
      simp only [Finset.mem_coe, Finset.mem_filter]
      have hρL : χ.LFunction ρ = 0 := by simpa [Lfun, hr0] using hρ.1
      have hRe : 1 - H / Real.log (X : ℝ) ≤ ρ.re := hρ.2.1
      have him : |ρ.im| ≤ √(X : ℝ) := hρ.2.2
      have hposcond : r ≠ 0 ∧ χ.IsPrimitive := ⟨hr0, hχ⟩
      have hmemS : ρ ∈ SfunMod r χ := by
        simp [SfunMod, hposcond, Set.Finite.mem_toFinset]
        exact ⟨hρL, by linarith, him⟩
      exact ⟨hmemS, by linarith, by
        have hpos : 0 < H / Real.log (X : ℝ) := by positivity
        have htwo : 2 * H / Real.log (X : ℝ) =
            H / Real.log (X : ℝ) + H / Real.log (X : ℝ) := by ring
        linarith⟩
    exact_mod_cast hle
  have hstep2 : (∑ r ∈ Finset.Icc 1 ⌊√(X : ℝ)⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ({ρ : ℂ | Lfun χ ρ = 0 ∧ 1 - H / Real.log (X : ℝ) ≤ ρ.re ∧
            |ρ.im| ≤ √(X : ℝ)}.ncard : ℝ)) ≤
      ∑ r ∈ Finset.Icc 1 ⌊√(X : ℝ)⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          (((SfunMod r χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
            1 - ρ.re < 2 * H / Real.log (X : ℝ))).card : ℝ) := by
    apply Finset.sum_le_sum
    intro r hr
    apply Finset.sum_le_sum
    intro χ hχ
    exact hinner r hr χ (Finset.mem_filter.mp hχ).2
  have hIcc : Finset.Icc 1 ⌊√(X : ℝ)⌋₊ = Finset.Ico 1 (⌊√(X : ℝ)⌋₊ + 1) := by
    ext q; simp
  have hstep3 : (∑ r ∈ Finset.Icc 1 ⌊√(X : ℝ)⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          (((SfunMod r χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
            1 - ρ.re < 2 * H / Real.log (X : ℝ))).card : ℝ)) =
      ∑ k ∈ Finset.range ⌊√(X : ℝ)⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (k + 1))).filter
          (fun χ => χ.IsPrimitive),
          (((S k χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
            1 - ρ.re < 2 * H / Real.log (X : ℝ))).card : ℝ) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hval : 1 + k = k + 1 := Nat.add_comm 1 k
    -- rewrite index and S
    simp only [S]
    rw [hval]
  have hcast : (∑ k ∈ Finset.range ⌊√(X : ℝ)⌋₊,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (k + 1))).filter
          (fun χ => χ.IsPrimitive),
          (((S k χ).filter (fun ρ => (7 / 8 : ℝ) ≤ ρ.re ∧
            1 - ρ.re < 2 * H / Real.log (X : ℝ))).card : ℝ)) ≤
      C3 * Real.exp (c3 * H) := hmain'
  have hreal : ((EZero X H (√(X : ℝ)) P).ncard : ℝ) ≤ C3 * Real.exp (c3 * H) := by
    calc _ = _ := hleftR
      _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ = _ := hstep3
      _ ≤ _ := hcast
  have hnat : (EZero X H (√(X : ℝ)) P).ncard ≤ ⌈C3 * Real.exp (c3 * H)⌉₊ := by
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  simpa [P] using hnat

open Classical in
/-- P0045 page 5: fixed H and T, the low primitive zeros of conductor
at most X ^ 0.41 have bounded cardinality and bounded total analytic order. -/
private theorem zero_order_bound_k7q2 (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ M X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∃ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (S : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) =
          EZero X H T ((X : ℝ) ^ (0.41 : ℝ)) ∧
        S.card ≤ M ∧ ∑ w ∈ S, analyticOrderNatAt (Lfun w.2.1) w.2.2 ≤ M := by
  classical
  obtain ⟨Mt, Xt, htall⟩ := tall_zero_count_k7q2 H hH
  obtain ⟨C1, hC1, hmult⟩ := LeanLab.Linnik.ExplicitFormula.mult_local
  let N0 : ℕ := max 1 ⌈C1 * (H + 1)⌉₊
  refine ⟨Mt * N0, max (max Xt ⌈T * T⌉₊) ⌈Real.exp (16 * H)⌉₊, ?_⟩
  intro X hX
  have hXt : Xt ≤ X :=
    (le_max_left Xt ⌈T * T⌉₊).trans ((le_max_left (max Xt ⌈T * T⌉₊) ⌈Real.exp (16 * H)⌉₊).trans hX)
  have hXT2 : T * T ≤ (X : ℝ) := by
    have hceil : (⌈T * T⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (le_max_right Xt ⌈T * T⌉₊).trans
        ((le_max_left (max Xt ⌈T * T⌉₊) ⌈Real.exp (16 * H)⌉₊).trans hX)
    exact (Nat.le_ceil (T * T)).trans hceil
  have hX16 : Real.exp (16 * H) ≤ (X : ℝ) := by
    have hceil : (⌈Real.exp (16 * H)⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (le_max_right (max Xt ⌈T * T⌉₊) ⌈Real.exp (16 * H)⌉₊).trans hX
    exact (Nat.le_ceil (Real.exp (16 * H))).trans hceil
  have hX4 : (4 : ℝ) ≤ (X : ℝ) := by
    have h := Real.add_one_le_exp (16 * H)
    have hH0 : (16 : ℝ) ≤ 16 * H := by linarith
    have : (4 : ℝ) ≤ Real.exp (16 * H) := by linarith
    linarith
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogH : 16 * H ≤ Real.log (X : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX16
  have hlog16 : 16 ≤ Real.log (X : ℝ) := by linarith
  have hlog : 0 < Real.log (X : ℝ) := by linarith
  have hα : 0 < 1 - H / Real.log (X : ℝ) := by
    have : H / Real.log (X : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hlog]; linarith
    linarith
  have hα78 : (7 / 8 : ℝ) ≤ 1 - H / Real.log (X : ℝ) := by
    have : H / Real.log (X : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hlog]; linarith
    linarith
  let P : ℝ := (X : ℝ) ^ (0.41 : ℝ)
  have hPsqrt : P ≤ √(X : ℝ) := by
    dsimp [P]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hTs : T ≤ √(X : ℝ) := by
    have hT2 : T ^ 2 = T * T := by ring
    rw [← Real.sqrt_sq (zero_le_one.trans hT)]
    rw [hT2]
    exact Real.sqrt_le_sqrt hXT2
  have hsqrt2 : (2 : ℝ) ≤ √(X : ℝ) := by
    have hroot : √(4 : ℝ) = 2 := by norm_num
    rw [← hroot]
    exact Real.sqrt_le_sqrt hX4
  have hsqrtexp : Real.exp 8 ≤ √(X : ℝ) := by
    rw [← Real.exp_log (Real.sqrt_pos.mpr hX0)]
    apply Real.exp_le_exp.mpr
    have hsqrt_pos : 0 < √(X : ℝ) := Real.sqrt_pos.mpr hX0
    have hlogsqrt : Real.log (√(X : ℝ)) = (1 / 2) * Real.log (X : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hX0]
    rw [hlogsqrt]
    linarith
  have hfin : (EZero X H T P).Finite := EZero_finite_k7q2 X H T P hX0 hlog hα (zero_le_one.trans hT)
  let S := hfin.toFinset
  refine ⟨S, hfin.coe_toFinset, ?_, ?_⟩
  · have hsub : (S : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) ⊆
        EZero X H (√(X : ℝ)) P := by
      intro z hz
      rw [hfin.coe_toFinset] at hz
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.trans hTs⟩
    have hcard_le := Set.ncard_le_ncard hsub (EZero_finite_k7q2 X H (√(X : ℝ)) P hX0 hlog hα (Real.sqrt_nonneg _))
    have hcardS : S.card = (EZero X H T P).ncard := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    have hcardE : (EZero X H T P).ncard ≤ (EZero X H (√(X : ℝ)) P).ncard := by
      rw [← hcardS, ← Set.ncard_coe_finset S]
      exact hcard_le
    have ht := htall X hXt
    have hN1 : 1 ≤ N0 := le_max_left _ _
    calc S.card = (EZero X H T P).ncard := hcardS
      _ ≤ (EZero X H (√(X : ℝ)) P).ncard := hcardE
      _ ≤ Mt := ht
      _ ≤ Mt * N0 := Nat.le_mul_of_pos_right _ (by omega)
  · have hord (w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hw : w ∈ S) :
        analyticOrderNatAt (Lfun w.2.1) w.2.2 ≤ N0 := by
      have hwE : w ∈ EZero X H T P := by
        have hw' : w ∈ hfin.toFinset := by simpa [S] using hw
        exact hfin.mem_toFinset.mp hw' 
      obtain ⟨hr1, hrP, hprim, hzeroL, hnear, himT⟩ := hwE
      have hr0 : w.1 ≠ 0 := by omega
      haveI : NeZero w.1 := ⟨hr0⟩
      have hzero : w.2.1.LFunction w.2.2 = 0 := by
        simpa [Lfun, hr0] using hzeroL
      have h78 : (7 / 8 : ℝ) ≤ w.2.2.re := by linarith
      have hlt : w.2.2.re < 1 :=
        LeanLab.Linnik.ExplicitFormula.dl_re_lt_one_of_zero w.2.1 hprim hzero
      have him : |w.2.2.im| ≤ √(X : ℝ) := himT.trans hTs
      have hqT : (w.1 : ℝ) ≤ √(X : ℝ) := hrP.trans hPsqrt
      have hmb := hmult (√(X : ℝ)) hsqrtexp w.1 hqT w.2.1 hprim w.2.2 hzero h78 hlt him
      have hqcast : (LeanLab.Linnik.ExplicitFormula.mult w.2.1 w.2.2 : ℝ) ≤ C1 * (H + 1) := by
        have hlogsqrt : Real.log (√(X : ℝ)) = (1 / 2) * Real.log (X : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hX0]
        have hre : 1 - w.2.2.re ≤ H / Real.log (X : ℝ) := by linarith
        have hprod : (1 - w.2.2.re) * Real.log (√(X : ℝ)) ≤ H := by
          rw [hlogsqrt]
          have hpos : 0 ≤ H / Real.log (X : ℝ) := by positivity
          calc (1 - w.2.2.re) * ((1 / 2) * Real.log (X : ℝ))
              ≤ (H / Real.log (X : ℝ)) * ((1 / 2) * Real.log (X : ℝ)) :=
                mul_le_mul_of_nonneg_right hre (by positivity)
            _ = (1 / 2) * H := by field_simp [hlog.ne']
            _ ≤ H := by linarith
        have h1 : (1 - w.2.2.re) * Real.log (√(X : ℝ)) + 1 ≤ H + 1 := by linarith
        have h2 : C1 * ((1 - w.2.2.re) * Real.log (√(X : ℝ)) + 1) ≤ C1 * (H + 1) :=
          mul_le_mul_of_nonneg_left h1 hC1
        exact hmb.trans h2
      have hfun : Lfun w.2.1 = w.2.1.LFunction := by
        funext z; simp [Lfun, hr0]
      have hπ : analyticOrderNatAt (Lfun w.2.1) w.2.2 ≤ ⌈C1 * (H + 1)⌉₊ := by
        rw [hfun]
        have hmultdef : LeanLab.Linnik.ExplicitFormula.mult w.2.1 w.2.2 =
            analyticOrderNatAt w.2.1.LFunction w.2.2 := rfl
        rw [hmultdef] at hqcast
        exact_mod_cast hqcast.trans (Nat.le_ceil _)
      exact hπ.trans (le_max_right _ _)
    calc ∑ w ∈ S, analyticOrderNatAt (Lfun w.2.1) w.2.2
        ≤ ∑ _w ∈ S, N0 := Finset.sum_le_sum hord
      _ = S.card * N0 := by simp
      _ ≤ Mt * N0 := Nat.mul_le_mul_right N0 (by
          have hsub : (S : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) ⊆
              EZero X H (√(X : ℝ)) P := by
            intro z hz; rw [hfin.coe_toFinset] at hz
            exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1,
              hz.2.2.2.2.2.trans hTs⟩
          have hcard_le := Set.ncard_le_ncard hsub
            (EZero_finite_k7q2 X H (√(X : ℝ)) P hX0 hlog hα (Real.sqrt_nonneg _))
          have hcardS : S.card = (EZero X H T P).ncard := by
            rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
          have hcardE : (EZero X H T P).ncard ≤ (EZero X H (√(X : ℝ)) P).ncard := by
            rw [← hcardS, ← Set.ncard_coe_finset S]
            exact hcard_le
          exact hcardS.le.trans (hcardE.trans (htall X hXt)))


/-- LEAF. Class HARD. OPEN. P0045 page 5, the count quoted from Jutila 1977
before Lemma 4.1. Pintz 2018 page 10, the log free density estimate.
For fixed H and T the zeros of primitive characters of conductor at most
X ^ 0.41 in the region of display 8 are a finite set whose size, and
whose total analytic order, stay bounded as X grows. The classical bound
is a constant times (P ^ 2 * T) ^ (c * H / log X), which is bounded for
P at most X ^ 0.41 and X large. Finiteness alone is
ZeroFamily373.EZero_finite, which is proved. -/
theorem p08_zero_order_count (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ M X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∃ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (S : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) =
          EZero X H T ((X : ℝ) ^ (0.41 : ℝ)) ∧
        S.card ≤ M ∧ ∑ w ∈ S, analyticOrderNatAt (Lfun w.2.1) w.2.2 ≤ M := by
  exact zero_order_bound_k7q2 H T hH hT

/-- LEAF. Class EASY. PROVED. Pintz 2018 page 33, display 10.6.
Among N + 1 adjacent multiplicative windows below X ^ 0.41, each of
ratio X ^ κ, one contains no member of a set of at most N naturals.
Its upper end is the parameter. With κ equal to 0.005 / (N + 1) all the
windows lie above X ^ 0.405, which exceeds (X + 1) ^ 0.4 from 2 ^ 80 on. -/
theorem p08_gap_pigeonhole (N : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → ∀ L : Finset ℕ, L.card ≤ N →
      ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧
        ∀ l ∈ L, (l : ℝ) ≤ P → (l : ℝ) ≤ P * (X : ℝ) ^ (-κ) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨0.005 / ((N : ℝ) + 1), by positivity, 2 ^ 80, ?_⟩
  intro X hX L hL
  have hκ : (0 : ℝ) < 0.005 / ((N : ℝ) + 1) := by positivity
  generalize hκdef : (0.005 : ℝ) / ((N : ℝ) + 1) = κ at hκ ⊢
  have hx80 : (2 : ℝ) ^ (80 : ℕ) ≤ (X : ℝ) := by
    have h : ((2 ^ 80 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hx80
  have hx0 : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hx1
  have h2 : (2 : ℝ) ^ (0.4 : ℝ) ≤ (X : ℝ) ^ (0.005 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hx80 (by norm_num : (0 : ℝ) ≤ 0.005)
    have e1 : ((2 : ℝ) ^ (80 : ℕ)) ^ (0.005 : ℝ) = (2 : ℝ) ^ (0.4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [e1] at h
  clear hx80 hX
  let Pj : ℕ → ℝ := fun j => (X : ℝ) ^ ((0.41 : ℝ) - j * κ)
  have hstep : ∀ j : ℕ, Pj j * (X : ℝ) ^ (-κ) = Pj (j + 1) := by
    intro j
    simp only [Pj]
    rw [← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have hanti : ∀ j j' : ℕ, j ≤ j' → Pj j' ≤ Pj j := by
    intro j j' h
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have h' : (j : ℝ) ≤ j' := by exact_mod_cast h
    nlinarith
  have hex : ∃ j ∈ range (N + 1),
      ∀ l ∈ L, (l : ℝ) ≤ Pj j → (l : ℝ) ≤ Pj j * (X : ℝ) ^ (-κ) := by
    by_contra hcon
    push Not at hcon
    choose! f hf using hcon
    have hmaps : ∀ j ∈ range (N + 1), f j ∈ L := fun j hj => (hf j hj).1
    have hcard : L.card < (range (N + 1)).card := by
      rw [card_range]
      omega
    obtain ⟨j, hj, j', hj', hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have key : ∀ a b : ℕ, a ∈ range (N + 1) → b ∈ range (N + 1) → a < b →
        f a = f b → False := by
      intro a b ha hb hab hfab
      have h1 := (hf a ha).2.2
      have h2 := (hf b hb).2.1
      rw [hstep, hfab] at h1
      have h3 := hanti (a + 1) b hab
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j j' hj hj' h heq
    · exact key j' j hj' hj h heq.symm
  obtain ⟨j, hj, hjP⟩ := hex
  have hjκ0 : 0 ≤ (j : ℝ) * κ := by positivity
  have hjκ : (j : ℝ) * κ ≤ 0.005 := by
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← hκdef, mul_div_assoc', div_le_iff₀ hN]
    nlinarith
  refine ⟨Pj j, ?_, ?_, hjP⟩
  · have h401 : (X : ℝ) ^ (0.405 : ℝ) ≤ Pj j :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hA : (0 : ℝ) ≤ (X : ℝ) + 1 := by positivity
    have hB : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith
    calc ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ (2 * (X : ℝ)) ^ (0.4 : ℝ) :=
          Real.rpow_le_rpow hA hB (by norm_num)
      _ = (2 : ℝ) ^ (0.4 : ℝ) * (X : ℝ) ^ (0.4 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ (X : ℝ) ^ (0.005 : ℝ) * (X : ℝ) ^ (0.4 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = (X : ℝ) ^ (0.405 : ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
      _ ≤ Pj j := h401
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)


/-- The phase has unit norm. -/
private theorem norm_e_k7q2 (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- The primitive prime arc sum is continuous in the displacement. -/
private theorem prime_arc_cont_k7q2 (q : ℕ) [NeZero q] (a X : ℕ) (Y : ℝ) :
    Continuous (fun η : ℝ => eq25PrimitivePrimeArc q a X Y η) := by
  classical
  unfold eq25PrimitivePrimeArc e
  fun_prop

/-- The finite zero mode is continuous in the displacement. -/
private theorem zero_mode_cont_k7q2 (X : ℕ) (ε : ℝ) (ρ : ℂ) :
    Continuous (fun η : ℝ => eq25ZeroMode836 X ε ρ η) := by
  unfold eq25ZeroMode836 e
  fun_prop

/-- On the arc cells, the squared difference of two continuous mode functions
is controlled by their difference and sum energies. -/
private theorem cell_difference_energy_k7q2 (X P : ℝ) (n : ℕ)
    (f g : ℕ × ℕ → ℝ → ℂ) (hf : ∀ a, Continuous (f a)) (hg : ∀ a, Continuous (g a))
    {t : ℝ} (ht : 0 < t) :
    ‖(∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, f a α ^ 2 * e (-(n * α))) -
      ∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, g a α ^ 2 * e (-(n * α))‖ ≤
      (t * (∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, ‖f a α - g a α‖ ^ 2) +
        t⁻¹ * (∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, ‖f a α + g a α‖ ^ 2)) / 2 := by
  classical
  have he (α : ℝ) : ‖e (-(n * α))‖ = 1 := norm_e_k7q2 _
  have hphase : Continuous (fun α : ℝ => e (-(n * α))) := by
    unfold e
    fun_prop
  let d (a : ℕ × ℕ) (α : ℝ) := ‖f a α - g a α‖ ^ 2
  let u (a : ℕ × ℕ) (α : ℝ) := ‖f a α + g a α‖ ^ 2
  have hd (a : ℕ × ℕ) : Continuous (d a) := ((hf a).sub (hg a)).norm.pow 2
  have hu (a : ℕ × ℕ) : Continuous (u a) := ((hf a).add (hg a)).norm.pow 2
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ eq25ArcIndices P,
        (t * (∫ α in eq25ArcCell X P a, d a α) +
          t⁻¹ * (∫ α in eq25ArcCell X P a, u a α)) / 2 := by
      apply sum_le_sum
      intro a _
      have hfi : IntegrableOn (fun α => f a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hf a).pow 2).mul hphase).integrableOn_Icc
      have hgi : IntegrableOn (fun α => g a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hg a).pow 2).mul hphase).integrableOn_Icc
      have hpoint (α : ℝ) :
          f a α ^ 2 * e (-(n * α)) - g a α ^ 2 * e (-(n * α)) =
            (f a α - g a α) * (f a α + g a α) * e (-(n * α)) := by ring
      rw [← integral_sub hfi hgi]
      simp_rw [hpoint]
      calc
        _ ≤ ∫ α in eq25ArcCell X P a, ‖(f a α - g a α) * (f a α + g a α) * e (-(n * α))‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ α in eq25ArcCell X P a, ‖f a α - g a α‖ * ‖f a α + g a α‖ := by
          simp only [norm_mul, he, mul_one]
        _ ≤ ∫ α in eq25ArcCell X P a, (t * d a α + t⁻¹ * u a α) / 2 := by
          apply setIntegral_mono_on
            (((hf a).sub (hg a)).norm.mul ((hf a).add (hg a)).norm).integrableOn_Icc
            (((continuous_const.mul (hd a)).add (continuous_const.mul (hu a))).div_const 2).integrableOn_Icc
            measurableSet_Icc
          intro α _
          let x := ‖f a α - g a α‖
          let y := ‖f a α + g a α‖
          change x * y ≤ (t * x ^ 2 + t⁻¹ * y ^ 2) / 2
          have hsq := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg (t * x - y))
          have hid : t⁻¹ * (t * x - y) ^ 2 = t * x ^ 2 - 2 * x * y + t⁻¹ * y ^ 2 := by
            field_simp
            ring
          linarith only [hsq, hid]
        _ = _ := by
          rw [integral_div, integral_add, integral_const_mul, integral_const_mul]
          · exact (continuous_const.mul (hd a)).integrableOn_Icc
          · exact (continuous_const.mul (hu a)).integrableOn_Icc
    _ = _ := by rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]

open Classical in
/-- The weighted comparison of squared modes on the reduced major arc cells. -/
theorem p08_leaf_cell_energy_comparison (X P : ℝ) (n : ℕ)
    (f g : ℕ × ℕ → ℝ → ℂ) (hf : ∀ t, Continuous (f t)) (hg : ∀ t, Continuous (g t))
    {tau : ℝ} (htau : 0 < tau) :
    ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, g t α ^ 2 * e (-(n * α))‖ ≤
      (tau * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) +
        tau⁻¹ * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2)) / 2 := by
  exact cell_difference_energy_k7q2 X P n f g hf hg htau

open Classical in
/-- The companion energy is bounded by the prime arc and difference energies. -/
theorem p08_leaf_companion_energy {X : ℕ} (hX : 1 ≤ X) {P Y : ℝ}
    (hP : 0 < P) (hPX : P ≤ (X : ℝ)) (hsep : 2 * P ^ 2 < (X : ℝ)) (hcut : P ≤ Y)
    (g : ℕ × ℕ → ℝ → ℂ) (hg : ∀ t, Continuous (g t)) :
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
          (α - (t.2 : ℝ) / (t.1 + 1)) + g t α‖ ^ 2) ≤
      8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) +
      2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1)) - g t α‖ ^ 2) := by
  classical
  let f (t : ℕ × ℕ) (α : ℝ) :=
    eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y (α - (t.2 : ℝ) / (t.1 + 1))

  change (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
    8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
    2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2)
  have hcell (t : ℕ × ℕ) (_ : t ∈ eq25ArcIndices P) :
      (∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
        8 * (∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
          2 * (∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
    have hf : Continuous (f t) := by
      unfold f eq25PrimitivePrimeArc e
      fun_prop
    have h1 : Continuous (fun α => 8 * ‖f t α‖ ^ 2) := continuous_const.mul (hf.norm.pow 2)
    have h2 : Continuous (fun α => 2 * ‖f t α - g t α‖ ^ 2) :=
      continuous_const.mul ((hf.sub (hg t)).norm.pow 2)
    have hi1 : IntegrableOn (fun α => 8 * ‖f t α‖ ^ 2) (eq25ArcCell X P t) := h1.integrableOn_Icc
    have hi2 : IntegrableOn (fun α => 2 * ‖f t α - g t α‖ ^ 2) (eq25ArcCell X P t) := h2.integrableOn_Icc
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    apply setIntegral_mono_on ((hf.add (hg t)).norm.pow 2).integrableOn_Icc
      (h1.add h2).integrableOn_Icc measurableSet_Icc
    intro α _
    change ‖f t α + g t α‖ ^ 2 ≤ 8 * ‖f t α‖ ^ 2 + 2 * ‖f t α - g t α‖ ^ 2
    have hnorm : ‖f t α + g t α‖ ≤ 2 * ‖f t α‖ + ‖f t α - g t α‖ := by
      rw [show f t α + g t α = (2 : ℂ) * f t α - (f t α - g t α) by ring]
      simpa [norm_mul] using norm_sub_le ((2 : ℂ) * f t α) (f t α - g t α)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsq, sq_nonneg (2 * ‖f t α‖ - ‖f t α - g t α‖)]
  calc
    _ ≤ ∑ t ∈ eq25ArcIndices P, (8 * (∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
          2 * (∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2)) := sum_le_sum hcell
    _ = 8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
      simp only [sum_add_distrib, mul_sum]

open Classical in
/-- LEAF. Class HARD. OPEN. P0045 page 5, Lemma 4.1. Pintz ELAZ page 245,
Theorem 10. Pintz 2018 pages 16 to 28, displays 6.1 and 8.1 to 8.28.
The averaged truncation at every parameter in the range. The dissected
prime integral is approximated by the squared model on the same cells.
The model contains the pole and exactly the low zeros with their orders.
The count of the indexed zeros and the gap above the conductor lcms are
hypotheses here, so this statement asks no more than display 8.28 does
at a parameter for which the target asserts its bound. The constants
ε, σ, D and the threshold may depend on H, T, κ and M. -/
theorem p08_truncation_estimate :
    ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∀ (κ : ℝ) (M : ℕ), 0 < κ →
        ∃ (ε σ D : ℝ) (X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ 0 ≤ D ∧
          ∀ X : ℕ, X0 ≤ X →
            ∀ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M →
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) →
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                      (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
                    ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
                          e (-(n * α))‖ ≤
                    B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  sorry

end LeanLab.LPZ2007

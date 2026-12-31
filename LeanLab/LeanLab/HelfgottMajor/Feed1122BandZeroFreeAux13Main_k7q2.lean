import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13Data_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13Bapprox_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13Grid_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13Char_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN_k7q2
import LeanLab.HelfgottMajor.ZeroCount1623
/-!
# Helper module for Feed1122BandZeroFree: conductor thirteen zero-free window (tag k7q2)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
open LeanLab.HelfgottMajor.ZeroCount1623
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000

lemma height_thirteen_le_k7q2 : 2 * Real.pi * Real.exp 1 / (13 : ℝ) ≤ 132 / 100 := by
  have hp : Real.pi < 3.1416 := Real.pi_lt_d4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hp0 : 0 < Real.pi := Real.pi_pos
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

lemma U_bound_all_thirteen_k7q2 (b : ℕ) (hb53 : 53 ≤ b) (hb64 : b ≤ 64) :
    ((b : ℝ)) ^ (-3 / 2 : ℝ) ≤
      ((fun b : ℕ =>
        if b = 53 then ((2591709 : ℚ) / 1000000000) else if b = 54 then ((2520052 : ℚ) / 1000000000) else if b = 55 then ((2451636 : ℚ) / 1000000000) else if b = 56 then ((2386262 : ℚ) / 1000000000) else if b = 57 then ((2323741 : ℚ) / 1000000000) else if b = 58 then ((2263905 : ℚ) / 1000000000) else if b = 59 then ((2206592 : ℚ) / 1000000000) else if b = 60 then ((2151658 : ℚ) / 1000000000) else if b = 61 then ((2098966 : ℚ) / 1000000000) else if b = 62 then ((2048390 : ℚ) / 1000000000) else if b = 63 then ((1999813 : ℚ) / 1000000000) else if b = 64 then ((1953126 : ℚ) / 1000000000) else 0) b : ℝ) := by
  interval_cases b
  · simpa using Ubound_z4q7 53 (by norm_num) ((2591709 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 54 (by norm_num) ((2520052 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 55 (by norm_num) ((2451636 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 56 (by norm_num) ((2386262 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 57 (by norm_num) ((2323741 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 58 (by norm_num) ((2263905 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 59 (by norm_num) ((2206592 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 60 (by norm_num) ((2151658 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 61 (by norm_num) ((2098966 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 62 (by norm_num) ((2048390 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 63 (by norm_num) ((1999813 : ℚ) / 1000000000) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 64 (by norm_num) ((1953126 : ℚ) / 1000000000) (by norm_num) (by norm_num)

lemma sum_norm_rpow_le_thirteen_k7q2 (χ : DirichletCharacter ℂ 13) (sre : ℝ)
    (hsre : 1 / 2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ a‖ * ((4 * 13 + a : ℕ) : ℝ) ^ (-sre - 1) ≤
      ((539917 / 20000000 : ℚ) : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ =>
    if b = 53 then ((2591709 : ℚ) / 1000000000) else if b = 54 then ((2520052 : ℚ) / 1000000000) else if b = 55 then ((2451636 : ℚ) / 1000000000) else if b = 56 then ((2386262 : ℚ) / 1000000000) else if b = 57 then ((2323741 : ℚ) / 1000000000) else if b = 58 then ((2263905 : ℚ) / 1000000000) else if b = 59 then ((2206592 : ℚ) / 1000000000) else if b = 60 then ((2151658 : ℚ) / 1000000000) else if b = 61 then ((2098966 : ℚ) / 1000000000) else if b = 62 then ((2048390 : ℚ) / 1000000000) else if b = 63 then ((1999813 : ℚ) / 1000000000) else if b = 64 then ((1953126 : ℚ) / 1000000000) else 0
  have hterm : ∀ a ∈ (Finset.Icc 1 13 : Finset ℕ),
      ‖χ a‖ * ((4 * 13 + a : ℕ) : ℝ) ^ (-sre - 1) ≤ ((U (52 + a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    by_cases ha13 : a = 13
    · subst a
      have h0 : χ (13 : ZMod 13) = 0 := by
        rw [show (13 : ZMod 13) = 0 by decide]
        exact χ.map_zero' (by decide)
      simp [h0, U]
    · have ha12 : a ≤ 12 := by omega
      have h1 : 1 ≤ a := ha'.1
      have hb1 : 1 ≤ 52 + a := by omega
      have hb64 : 52 + a ≤ 64 := by omega
      have hb53 : 53 ≤ 52 + a := by omega
      have hU := U_bound_all_thirteen_k7q2 (52 + a) hb53 hb64
      have hterm := term_chi_rpow_le_z4q7 χ a (52 + a) hb1 sre hsre (U (52 + a)) hU
      simpa [U, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hterm
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), U (52 + a)) = (539917 / 20000000 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), U (52 + a)) ≤ (539917 / 20000000 : ℚ) := by
    rw [hval]
  have hle' : ((∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), U (52 + a) : ℚ) : ℝ) ≤
      ((539917 / 20000000 : ℚ) : ℝ) := Rat.cast_le.mpr hle
  have hleR : (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ((U (52 + a) : ℚ) : ℝ)) ≤
      ((539917 / 20000000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle'
  exact hsum.trans hleR

lemma cell_bounds_thirteen_k7q2 (i : Fin 29) :
    (1 / 2 : ℚ) ≤ cellSig13_k7q2 i.val ∧
    cellSig13_k7q2 i.val ≤ 1 ∧
    (1 : ℚ) ≤ cellT13_k7q2 i.val ∧
    cellT13_k7q2 i.val ≤ 57 / 10 ∧
    0 ≤ cellRc13_k7q2 i.val ∧
    cellRc13_k7q2 i.val ≤ 72 / 1000 ∧
    cellDs13_k7q2 i.val ^ 2 + cellDt13_k7q2 i.val ^ 2 ≤ cellRc13_k7q2 i.val ^ 2 ∧
    ((cellRc13_k7q2 i.val ≤ 38 / 1000 ∧ cellEp13_k7q2 i.val = 1 / 100) ∨
      (cellRc13_k7q2 i.val ≤ 72 / 1000 ∧ cellEp13_k7q2 i.val = 1 / 10)) ∧
    cellCsigma13_k7q2 i.val = 1 / (cellSig13_k7q2 i.val - cellDs13_k7q2 i.val + 1) := by
  fin_cases i <;> norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2, cellRc13_k7q2, cellEp13_k7q2, cellCsigma13_k7q2]

lemma cell_Cden_pos_thirteen_k7q2 (i : Fin 29) :
    (0 : ℚ) < cellSig13_k7q2 i.val - cellDs13_k7q2 i.val + 1 := by
  fin_cases i <;> norm_num [cellSig13_k7q2, cellDs13_k7q2]

lemma wOf13_norm_le_one_k7q2 (j : Fin 11) (a : ℕ) (ha : a ∈ Finset.Icc 1 12) :
    ‖(((wOf13_k7q2 j.val a).1 : ℂ) + ((wOf13_k7q2 j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
  have hsq : ‖(((wOf13_k7q2 j.val a).1 : ℂ) + ((wOf13_k7q2 j.val a).2 : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
    rw [TC_norm_sq_z4q7]
    obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
    fin_cases j <;> interval_cases a <;> norm_num [wOf13_k7q2, dlog13_k7q2, approxRoot13_k7q2]
  nlinarith [norm_nonneg (((wOf13_k7q2 j.val a).1 : ℂ) + ((wOf13_k7q2 j.val a).2 : ℂ) * Complex.I)]

lemma exists_cell_thirteen_k7q2 (s : ℂ)
    (hsre0 : (1 / 2 : ℝ) ≤ s.re) (hsre1 : s.re ≤ 1)
    (hsim0 : 1 < s.im) (hsimTb : s.im ≤ (132 / 100 : ℝ)) :
    ∃ i : Fin 29,
      ((cellSig13_k7q2 i.val : ℝ) - (cellDs13_k7q2 i.val : ℝ) ≤ s.re ∧
       s.re ≤ (cellSig13_k7q2 i.val : ℝ) + (cellDs13_k7q2 i.val : ℝ) ∧
       (cellT13_k7q2 i.val : ℝ) - (cellDt13_k7q2 i.val : ℝ) ≤ s.im ∧
       s.im ≤ (cellT13_k7q2 i.val : ℝ) + (cellDt13_k7q2 i.val : ℝ)) := by
  by_cases hsigA : s.re ≤ 5 / 8
  · -- sigma slice 0
    by_cases htA : s.im ≤ 57 / 50
    · by_cases ht0 : s.im ≤ 107 / 100
      · -- fine A t0
        by_cases hsh : s.re ≤ 9 / 16
        · by_cases hth : s.im ≤ 207 / 200
          ·
            refine ⟨⟨0, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          ·
            refine ⟨⟨1, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · by_cases hth : s.im ≤ 207 / 200
          ·
            refine ⟨⟨2, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          ·
            refine ⟨⟨3, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · -- fine A t1
        by_cases hsh : s.re ≤ 9 / 16
        · by_cases hth : s.im ≤ 221 / 200
          ·
            refine ⟨⟨4, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          ·
            refine ⟨⟨5, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · by_cases hth : s.im ≤ 221 / 200
          ·
            refine ⟨⟨6, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          ·
            refine ⟨⟨7, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · by_cases ht21 : s.im ≤ 121 / 100
      ·
        refine ⟨⟨8, by decide⟩, ?_⟩
        norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · by_cases ht28 : s.im ≤ 128 / 100
        ·
          refine ⟨⟨9, by decide⟩, ?_⟩
          norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        ·
          refine ⟨⟨10, by decide⟩, ?_⟩
          norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · by_cases hsigB : s.re ≤ 3 / 4
    · -- sigma slice 1
      by_cases ht0 : s.im ≤ 107 / 100
      · -- fine B t0
        by_cases hsh : s.re ≤ 11 / 16
        · by_cases hth : s.im ≤ 207 / 200
          ·
            refine ⟨⟨11, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          ·
            refine ⟨⟨12, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · by_cases hth : s.im ≤ 207 / 200
          ·
            refine ⟨⟨13, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          ·
            refine ⟨⟨14, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · by_cases ht14 : s.im ≤ 57 / 50
        ·
          refine ⟨⟨15, by decide⟩, ?_⟩
          norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · by_cases ht21 : s.im ≤ 121 / 100
          ·
            refine ⟨⟨16, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          · by_cases ht28 : s.im ≤ 128 / 100
            ·
              refine ⟨⟨17, by decide⟩, ?_⟩
              norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
            ·
              refine ⟨⟨18, by decide⟩, ?_⟩
              norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · by_cases hsigC : s.re ≤ 7 / 8
      · -- sigma slice 2
        by_cases ht0 : s.im ≤ 107 / 100
        ·
          refine ⟨⟨19, by decide⟩, ?_⟩
          norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · by_cases ht14 : s.im ≤ 57 / 50
          ·
            refine ⟨⟨20, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          · by_cases ht21 : s.im ≤ 121 / 100
            ·
              refine ⟨⟨21, by decide⟩, ?_⟩
              norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
            · by_cases ht28 : s.im ≤ 128 / 100
              ·
                refine ⟨⟨22, by decide⟩, ?_⟩
                norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
              ·
                refine ⟨⟨23, by decide⟩, ?_⟩
                norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · -- sigma slice 3
        by_cases ht0 : s.im ≤ 107 / 100
        ·
          refine ⟨⟨24, by decide⟩, ?_⟩
          norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · by_cases ht14 : s.im ≤ 57 / 50
          ·
            refine ⟨⟨25, by decide⟩, ?_⟩
            norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          · by_cases ht21 : s.im ≤ 121 / 100
            ·
              refine ⟨⟨26, by decide⟩, ?_⟩
              norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
            · by_cases ht28 : s.im ≤ 128 / 100
              ·
                refine ⟨⟨27, by decide⟩, ?_⟩
                norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
              ·
                refine ⟨⟨28, by decide⟩, ?_⟩
                norm_num [cellSig13_k7q2, cellT13_k7q2, cellDs13_k7q2, cellDt13_k7q2]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma LFunction_ne_zero_right_thirteen_k7q2 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    {s : ℂ} (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 < s.im)
    (hsimT : s.im ≤ 2 * Real.pi * Real.exp 1 / (13 : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨j, hrow⟩ := character_row_thirteen_k7q2 χ hχ
  have hTbR : s.im ≤ (132 / 100 : ℝ) := hsimT.trans height_thirteen_le_k7q2
  have hTb : s.im ≤ ((132 / 100 : ℚ) : ℝ) := by
    have h' : ((132 / 100 : ℚ) : ℝ) = (132 / 100 : ℝ) := by norm_num
    rw [h']
    exact hTbR
  have hwq : wOf13_k7q2 j.val 13 = (0, 0) := by simp [wOf13_k7q2]
  have hchiq : χ (13 : ZMod 13) = 0 := by
    rw [show (13 : ZMod 13) = 0 by decide]
    exact χ.map_zero' (by decide)
  have hwnorm : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖(((wOf13_k7q2 j.val a).1 : ℂ) + ((wOf13_k7q2 j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
    intro a ha
    exact wOf13_norm_le_one_k7q2 j a (by simpa using ha)
  obtain ⟨i, hcov⟩ := exists_cell_thirteen_k7q2 s hsre0 hsre1 hsim0 hTbR
  rcases hcov with ⟨hσc0, hσc1, htc0, htc1⟩
  have hcb := cell_bounds_thirteen_k7q2 i
  rcases hcb with ⟨hσ0q, hσ1q, ht1q, ht6q, hrc0q, hrc72q, hsqQ, hepQ, hCeq⟩
  refine LFunction_ne_zero_of_cell_k7q2 (B := Btab13_k7q2 i.val) 4 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    χ (wOf13_k7q2 j.val) hrow hwq hchiq hwnorm s hsre0 hsre1 hsim0
    (cellSig13_k7q2 i.val) (cellT13_k7q2 i.val) (cellDs13_k7q2 i.val) (cellDt13_k7q2 i.val)
    (cellRc13_k7q2 i.val) (cellEp13_k7q2 i.val) ((132 : ℚ) / 100) (cellCsigma13_k7q2 i.val) ((539917 : ℚ) / 20000000)
    hTb (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact_mod_cast hσ0q
  · exact_mod_cast hσ1q
  · exact_mod_cast ht1q
  · exact_mod_cast ht6q
  · exact_mod_cast hrc0q
  · exact_mod_cast hrc72q
  · exact hsqQ
  · exact hσc0
  · exact hσc1
  · exact htc0
  · exact htc1
  · have hCposR : (0 : ℝ) < ((cellSig13_k7q2 i.val : ℚ) : ℝ) - ((cellDs13_k7q2 i.val : ℚ) : ℝ) + 1 := by
      exact_mod_cast cell_Cden_pos_thirteen_k7q2 i
    have hden : ((cellSig13_k7q2 i.val : ℚ) : ℝ) - ((cellDs13_k7q2 i.val : ℚ) : ℝ) + 1 ≤ s.re + 1 := by
      linarith
    have hpos2 : (0 : ℝ) < s.re + 1 := by linarith
    have hEq : ((cellCsigma13_k7q2 i.val : ℚ) : ℝ) =
        1 / (((cellSig13_k7q2 i.val : ℚ) : ℝ) - ((cellDs13_k7q2 i.val : ℚ) : ℝ) + 1) := by
      rw [hCeq]
      push_cast
      ring
    rw [hEq]
    exact one_div_le_one_div_of_le hCposR hden
  · exact B_approx_thirteen_k7q2 i
  · exact Btab13_one_k7q2 i
  · exact hepQ
  · exact grid_check_thirteen_k7q2 i j
  · norm_num
  · have hq := q_rpow_sum_eq_N_k7q2 (q := 13) 4 χ s.re
    have hsum := sum_norm_rpow_le_thirteen_k7q2 χ s.re hsre0
    rw [hq]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
lemma window_empty_of_thirteen_k7q2 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (13 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro ρ hρmem hρim
  obtain ⟨hρim0, hρim1⟩ := hρim
  have hmem := (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (13 : ℝ))).mem_toFinset.mp hρmem
  rw [stripZeros] at hmem
  obtain ⟨hL, hre0, hre1, himabs⟩ := hmem
  have hzf : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → 1 < z.im →
      z.im ≤ 2 * Real.pi * Real.exp 1 / (13 : ℝ) → DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z h0 h1 h2 h3; exact LFunction_ne_zero_right_thirteen_k7q2 χ hχ h0 h1 h2 h3
  have hleT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (13 : ℝ) := (abs_le.mp himabs).2
  by_cases hhalf : 1 / 2 ≤ ρ.re
  · exact hzf ρ hhalf (le_of_lt hre1) hρim1 hleT hL
  · push_neg at hhalf
    have hrefl := LFunction_one_sub_conj_eq_zero_z4q7 χ hχ (by decide : (13 : ℕ) ≠ 1) hL hre0 hre1
    let z : ℂ := 1 - (starRingEnd ℂ) ρ
    have hzre : z.re = 1 - ρ.re := by simp [z]
    have hzim : z.im = ρ.im := by simp [z]
    exact hzf z (by rw [hzre]; linarith) (by rw [hzre]; linarith)
      (by rw [hzim]; exact hρim1) (by rw [hzim]; exact hleT) hrefl

lemma band_window_zero_free_level_thirteen_aux_k7q2 (χ : DirichletCharacter ℂ q) [NeZero q]
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hmem : ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (13 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
    refine Finset.mem_filter.mpr ⟨?_, by linarith, hgt⟩
    exact (stripZeros_finite χ _).mem_toFinset.mpr hρ
  rw [window_empty_of_thirteen_k7q2 χ hχ] at hmem
  simp at hmem

end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13

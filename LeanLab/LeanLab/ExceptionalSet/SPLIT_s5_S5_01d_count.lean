/-
Split of `SplitS5LuZerosHalves.leaf_zero_count_sqrt`, CLOUD S5 burst-20261127, unit S5-01d.

P0095 W. C. Lu, Exceptional set of Goldbach number, J. Number Theory 130 (2010) 2359-2392,
p. 2369, the trivial part of display (39): the zeros of `L(s, χ)`, `χ` primitive of modulus
`q ≤ P = N^c`, `c = 0.1215`, with `0 < β < 1`, `|γ| ≤ T_q = 4πN/(qQ)`, `Q = N^(3/4)`, number
`≪ N^(1/2)`.

The one cited input is the classical zero count, Davenport, Multiplicative Number Theory,
Ch. 16: `N(T, χ) ≪ (T + 1) log(q(T + 2))` for primitive `χ` mod `q`, summed over the at most
`φ(q) ≤ q` characters mod `q`.  It is the LEAF `leaf_zero_count_modulus`.  The summation over
`q ≤ P` is proved here: `q T_q = 4πN^(1/4)`, `q ≤ N^(1/4)`, `log y ≤ 2 y^(1/2)`, so each modulus
contributes `≪ N^(3/8)` and there are at most `N^c` of them, `c + 3/8 = 0.4965 ≤ 1/2`.

AI wrote this Lean code.  Binary Goldbach is OPEN; this is the almost-all bound.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_01c_halves

namespace LeanLab.ExceptionalSet.SplitS5LuZerosCount
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet.SplitS5LuZerosFinite

/-- LEAF: Davenport, Multiplicative Number Theory, Ch. 16, the classical zero count. MEDIUM.
For primitive `χ` mod `q` and `T ≥ 0`, the zeros of `L(s, χ)` with `0 < β < 1`, `|γ| ≤ T`,
counted with multiplicity, number `≪ (T + 1) log(q(T + 2))`, uniformly in `q` and `T`; summed
over the at most `q` primitive characters mod `q`.  Here a finite set of exponents of modulus
`q` in the box, each label below the multiplicity of its zero, is such a count. -/
theorem leaf_zero_count_modulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 ≤ T → ∀ s : Finset Exponent,
      (∀ x ∈ s, x.modulus = q ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ T ∧
        ((x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction x.character) x.rho)) →
      (s.card : ℝ) ≤ C * q * (T + 1) * Real.log (q * (T + 2)) := by
  sorry

/-- The per modulus bound for Lu's heights: for `1 ≤ q ≤ P`, `N ≥ 1`,
`q (T_q + 1) log(q (T_q + 2)) ≤ A · 2 A^(1/2)` with `A = 16 N^(1/4)`. -/
theorem term_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ PP N) :
    (q : ℝ) * (height39 N q + 1) * Real.log (q * (height39 N q + 2)) ≤
      (16 * (N : ℝ) ^ (1 / 4 : ℝ)) * (2 * (16 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have h14 : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hqT : (q : ℝ) * height39 N q = 4 * Real.pi * (N : ℝ) ^ (1 / 4 : ℝ) := by
    unfold height39
    have h34 : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    field_simp
    rw [mul_comm]; exact hsplit
  have hqle : (q : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_trans hqP ?_
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hA1 : (q : ℝ) * (height39 N q + 1) ≤ 16 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_add, hqT]; nlinarith
  have hA2 : (q : ℝ) * (height39 N q + 2) ≤ 16 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_add, hqT]; nlinarith
  have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
  have hpos2 : 0 ≤ (q : ℝ) * (height39 N q + 2) := by positivity
  have hlog : Real.log (q * (height39 N q + 2)) ≤
      2 * (16 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hpos2 (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) ≤
        (16 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hpos2 hA2 (by norm_num)
    have h3 : ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) / (1 / 2) =
        2 * ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hlog0 : 0 ≤ Real.log (q * (height39 N q + 2)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ q * 2 := by linarith
    nlinarith
  calc (q : ℝ) * (height39 N q + 1) * Real.log (q * (height39 N q + 2))
      ≤ (16 * (N : ℝ) ^ (1 / 4 : ℝ)) * Real.log (q * (height39 N q + 2)) :=
        mul_le_mul_of_nonneg_right hA1 hlog0
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- `leaf_zero_count_sqrt` of `SplitS5LuZerosHalves`, statement verbatim, from the cited zero
count `leaf_zero_count_modulus` and the summation over `q ≤ P`. -/
theorem leaf_zero_count_sqrt_of_leaves :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ((luFamilyH height39 N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hcount⟩ := leaf_zero_count_modulus
  refine ⟨C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)), by positivity, 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set F := luFamilyH height39 N with hF
  have hFmem : ∀ x ∈ F, x ∈ luZeroSet (height39 N) N := by
    intro x hx
    have hfin := luZeroSet_finite (height39 N) N
    rw [hF] at hx
    unfold luFamilyH at hx
    rw [dite_cond_eq_true (eq_true hfin)] at hx
    exact hfin.mem_toFinset.mp hx
  set B := ⌊PP N⌋₊ with hB
  have hmaps : ∀ x ∈ F, x.modulus ∈ Finset.Icc 1 B := by
    intro x hx
    have h := hFmem x hx
    refine Finset.mem_Icc.mpr ⟨x.modulus_pos, ?_⟩
    exact Nat.le_floor h.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  set A := 16 * (N : ℝ) ^ (1 / 4 : ℝ) with hA
  have hterm : ∀ q ∈ Finset.Icc 1 B,
      ((F.filter (fun x => x.modulus = q)).card : ℝ) ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqB⟩ := Finset.mem_Icc.mp hq
    have hqP : (q : ℝ) ≤ PP N := by
      have h0 : 0 ≤ PP N := by unfold PP; positivity
      exact le_trans (by exact_mod_cast hqB) (Nat.floor_le h0)
    have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
    have h := hcount q hq1 (height39 N q) hT0 (F.filter (fun x => x.modulus = q)) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hm := hFmem x hx.1
      rw [← hx.2]
      exact ⟨rfl, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩)
    refine le_trans h ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← mul_assoc]
    exact term_le (by exact_mod_cast hN) hq1 hqP
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hBle : (B : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h0 : 0 ≤ PP N := by unfold PP; positivity
    refine le_trans (Nat.floor_le h0) ?_
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hA12 : A ^ (1 / 2 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hA, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
    norm_num
  have hprod : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have hC' : 0 ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by positivity
  calc (B : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ))))
      ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hBle hC'
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [hA12, hA]; ring
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hprod]

example : type_of% @LeanLab.ExceptionalSet.SplitS5LuZerosHalves.leaf_zero_count_sqrt :=
  leaf_zero_count_sqrt_of_leaves

end LeanLab.ExceptionalSet.SplitS5LuZerosCount

#print axioms LeanLab.ExceptionalSet.SplitS5LuZerosCount.leaf_zero_count_sqrt_of_leaves

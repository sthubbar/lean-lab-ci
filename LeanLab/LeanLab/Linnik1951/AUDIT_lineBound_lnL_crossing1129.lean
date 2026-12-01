/-
AUDIT_lineBound_lnL_crossing1129. AI wrote the Lean code. Binary Goldbach is open.

Fable reset burst 2026-11-29, session S17, unit sweepA. P0093 page 156 Lemma 2 and
page 159, the line after display 5.1.

The leaves line_bound_lnL519 of SPLIT_grh_mellin_transfer519.lean and lineBound_lnL1622
of SPLIT_mellin_transfer1622.lean ask, for all large N, every modulus q up to N^(1/7) and
every nonprincipal character, that Complex.log of the L-function is continuous along the
line 1/2 + 1/ln N + i t. Complex.log is the principal branch, so it jumps wherever the
L-function crosses the negative real axis. This file reduces the negation of both
conclusion bodies to one sign pattern at the modulus 4: for all large N the L-function of
one nonprincipal character modulo 4 takes a negative real value on the line and has
negative imaginary part arbitrarily close to that height. The pattern is a hypothesis
here, not proved in Lean. Numerics for chi_4 show it near t = 2083.558 on the line of
N = 10^30 and on 29 lines closer to the critical line, see
notes/fable-20261129/Linnik1951-sweepA1129.md.

Both body theorems are proved with standard axioms only. The last theorem applies the
519 leaf as imported, so the kernel checks that leaf body. No open step is added.
-/
import LeanLab.Linnik1951.LnLCrossing1117
import LeanLab.Linnik1951.SPLIT_grh_mellin_transfer519

namespace LeanLab.Linnik1951

open Task519

/-- The modulus 4 is at most N to the one seventh once N is at least 16384. -/
theorem four_le_seventh_sw1129 (N : ℕ) (hN : 16384 ≤ N) :
    ((4 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
  have h16 : (16384 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have e : (16384 : ℝ) ^ (1 / 7 : ℝ) = 4 := by
    rw [show (16384 : ℝ) = (4 : ℝ) ^ (7 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Nat.cast_ofNat]
  calc (4 : ℝ) = (16384 : ℝ) ^ (1 / 7 : ℝ) := e.symm
    _ ≤ (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)

/-- FALSE given a sign pattern. The conclusion body of lineBound_lnL1622, copied verbatim,
fails if for all large N the L-function of one nonprincipal character modulo 4 crosses the
negative real axis on the line of N. CONDITIONAL ON the pattern, a hypothesis. -/
theorem not_lineBound_lnL1622_body_of_crossing_sw1129
    (χ4 : DirichletCharacter ℂ 4) (hχ4 : χ4 ≠ 1)
    (hcross : ∃ Nc : ℕ, ∀ N : ℕ, Nc ≤ N → ∃ t0 : ℝ,
      (DirichletCharacter.LFunction χ4 (mellinLine1622 N t0)).re < 0 ∧
      (DirichletCharacter.LFunction χ4 (mellinLine1622 N t0)).im = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t - t0| < ε ∧
        (DirichletCharacter.LFunction χ4 (mellinLine1622 N t)).im < 0) : ¬ (
    ∃ B0 : ℝ, 0 < B0 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          LineBound1622 N B0
            (fun t : ℝ => Complex.log (DirichletCharacter.LFunction χ (mellinLine1622 N t)))) := by
  rintro ⟨B0, hB0, N0, h⟩
  obtain ⟨Nc, hc⟩ := hcross
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max (max N0 Nc) 16384 + 1 := ⟨_, rfl⟩
  have hN0 : N0 < N := by omega
  have hNc : Nc ≤ N := by omega
  have h16 : 16384 ≤ N := by omega
  obtain ⟨t0, hre, him, hnear⟩ := hc N hNc
  have hLB := h N hN0 4 (by norm_num) (four_le_seventh_sw1129 N h16) χ4 hχ4
  unfold LineBound1622 at hLB
  exact not_continuous_lnL_line_of_crossing1117 N 4 χ4 t0 hre him hnear hLB.1

/-- FALSE given a sign pattern. The conclusion body of line_bound_lnL519, copied verbatim,
fails under the same pattern on the line mellinLine519. CONDITIONAL ON the pattern, a
hypothesis. -/
theorem not_line_bound_lnL519_body_of_crossing_sw1129
    (χ4 : DirichletCharacter ℂ 4) (hχ4 : χ4 ≠ 1)
    (hcross : ∃ Nc : ℕ, ∀ N : ℕ, Nc ≤ N → ∃ t0 : ℝ,
      (DirichletCharacter.LFunction χ4 (mellinLine519 N t0)).re < 0 ∧
      (DirichletCharacter.LFunction χ4 (mellinLine519 N t0)).im = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t - t0| < ε ∧
        (DirichletCharacter.LFunction χ4 (mellinLine519 N t)).im < 0) : ¬ (
    ∃ B0 : ℝ, 0 < B0 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          Continuous (fun t : ℝ =>
            Complex.log (DirichletCharacter.LFunction χ (mellinLine519 N t))) ∧
          ∀ t : ℝ, ‖Complex.log (DirichletCharacter.LFunction χ (mellinLine519 N t))‖ ≤
            B0 * Real.log ((N : ℝ) * (|t| + 2)) ^ 3) := by
  rintro ⟨B0, hB0, N0, h⟩
  obtain ⟨Nc, hc⟩ := hcross
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max (max N0 Nc) 16384 + 1 := ⟨_, rfl⟩
  have hN0 : N0 < N := by omega
  have hNc : Nc ≤ N := by omega
  have h16 : 16384 ≤ N := by omega
  obtain ⟨t0, hre, him, hnear⟩ := hc N hNc
  have hLB := h N hN0 4 (by norm_num) (four_le_seventh_sw1129 N h16) χ4 hχ4
  exact not_continuous_log_of_crossing1117
    (fun t => DirichletCharacter.LFunction χ4 (mellinLine519 N t)) t0 hre him hnear hLB.1

/-- The leaf line_bound_lnL519 itself, with GRH, contradicts the sign pattern. The leaf is
used as imported, so the kernel checks that the refuted body is the body of the leaf. -/
theorem line_bound_lnL519_false_of_crossing_sw1129 (hG : LeanLab.DERZ1997.GRH)
    (χ4 : DirichletCharacter ℂ 4) (hχ4 : χ4 ≠ 1)
    (hcross : ∃ Nc : ℕ, ∀ N : ℕ, Nc ≤ N → ∃ t0 : ℝ,
      (DirichletCharacter.LFunction χ4 (mellinLine519 N t0)).re < 0 ∧
      (DirichletCharacter.LFunction χ4 (mellinLine519 N t0)).im = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t - t0| < ε ∧
        (DirichletCharacter.LFunction χ4 (mellinLine519 N t)).im < 0) : False :=
  not_line_bound_lnL519_body_of_crossing_sw1129 χ4 hχ4 hcross (line_bound_lnL519 hG)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.four_le_seventh_sw1129
#print axioms LeanLab.Linnik1951.not_lineBound_lnL1622_body_of_crossing_sw1129
#print axioms LeanLab.Linnik1951.not_line_bound_lnL519_body_of_crossing_sw1129
#print axioms LeanLab.Linnik1951.line_bound_lnL519_false_of_crossing_sw1129

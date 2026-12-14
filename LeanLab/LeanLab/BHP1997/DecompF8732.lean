/-
SPLIT of `route1129_leaf_518` (BHP1997/Route1129ConditionIvSpecific.lean, class OPEN) for FREE-nv-8
task8732. This file imports the target's module, opens the same namespaces, and provides three LEAF
lemmas and one assembly, `route1129_leaf_518_F8732`, whose statement is the target statement
copied character for character. The assembly is proved from the leaves with no sorry; each leaf
carries the only sorries of this file.

The split follows the shape of the target itself: an existential exceptional set `E` with a
cardinality bound (LEAF 1), the integrability clause for every character (LEAF 2), and the mean
square sum over the characters outside `E` (LEAF 3). The assembly takes `E` from LEAF 1 and the
constant `C` as the maximum of the three leaf constants.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129ConditionIvSpecific

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF 1 of the split of `route1129_leaf_518`: there exists an exceptional set of characters
`E A x q` whose cardinality is at most `C * q^(1/2) * (log x)^(-2A)`. This is the cardinality
half of the target's conclusion, with the mean square half removed. -/
theorem LEAF_f8732_exceptional_card
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  sorry

/-- LEAF 2 of the split of `route1129_leaf_518`: for the exceptional set `E` of LEAF 1, every
character `χ` mod `q` gives an interval integrable squared norm of the window character sum minus
`δχ * W(y, z)` on `[x^(11/20+ε)/2, 3 x^(11/20+ε)]`, for every admissible `z`. This is the
integrability conjunct of the target's conclusion, with the bounds removed. -/
theorem LEAF_f8732_integrable
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
            Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2)
          volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  sorry

/-- LEAF 3 of the split of `route1129_leaf_518`: for the exceptional set `E` of LEAF 1, the sum
over the characters outside `E A x q` of the integral of the squared norm of the window character
sum minus `δχ * W(y, z)` is at most `C * (q * sieveQ ε x)^2 * x^(11/20+ε) * (log x)^(-A)`. This is
the mean square conjunct of the target's conclusion, with the cardinality and integrability
conjuncts removed. -/
theorem LEAF_f8732_mean_square_sum
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem: the exact statement of `route1129_leaf_518` from
BHP1997/Route1129ConditionIvSpecific.lean, proved from the three LEAF lemmas above with no
sorry. The exceptional set and its cardinality bound come from `LEAF_f8732_exceptional_card`, the
integrability clause from `LEAF_f8732_integrable` and the mean square sum from
`LEAF_f8732_mean_square_sum`; the constant is the maximum of the three leaf constants. -/
theorem route1129_leaf_518_F8732
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x, |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y => ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) - Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q, ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) - Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := LEAF_f8732_exceptional_card h4 h9 hε hε8 v hc hDc hDLip
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA
  obtain ⟨C2, hC2⟩ := LEAF_f8732_integrable h4 h9 hε hε8 v hc hDc hDLip E A hA
  obtain ⟨C3, hC3⟩ := LEAF_f8732_mean_square_sum h4 h9 hε hε8 v hc hDc hDLip E A hA
  -- The assembly's constant must dominate all three leaf constants, and the
  -- multiplier `(q)^(1/2) * (log x)^(-2A)` is nonnegative only once `log x ≥ 0`,
  -- so the constant also carries a `1` to force `x ≥ 1`.
  refine ⟨max (max C1 (max C2 C3)) 1, fun x hx q hq1 hq2 => ?_⟩
  have hM1 : C1 ≤ max (max C1 (max C2 C3)) 1 :=
    le_trans (le_max_left C1 (max C2 C3)) (le_max_left (max C1 (max C2 C3)) 1)
  have hM2 : C2 ≤ max (max C1 (max C2 C3)) 1 :=
    le_trans (le_max_left C2 C3)
      (le_trans (le_max_right C1 (max C2 C3)) (le_max_left (max C1 (max C2 C3)) 1))
  have hM3 : C3 ≤ max (max C1 (max C2 C3)) 1 :=
    le_trans (le_max_right C2 C3)
      (le_trans (le_max_right C1 (max C2 C3)) (le_max_left (max C1 (max C2 C3)) 1))
  have hx1 : C1 ≤ x := le_trans hM1 hx
  have hx2 : C2 ≤ x := le_trans hM2 hx
  have hx3 : C3 ≤ x := le_trans hM3 hx
  have hxge1 : (1 : ℝ) ≤ x := le_trans (le_max_right (max C1 (max C2 C3)) 1) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le one_pos hxge1
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hxge1
  refine ⟨?_, ?_⟩
  · refine le_trans (hC1 x hx1 q hq1 hq2) ?_
    calc C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
        = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ max (max C1 (max C2 C3)) 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right hM1
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (Real.rpow_nonneg hlog _))
      _ = max (max C1 (max C2 C3)) 1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · intro z hz1 hz2
    refine ⟨hC2 x hx2 q hq1 hq2 z hz1 hz2, ?_⟩
    refine le_trans (hC3 x hx3 q hq1 hq2 z hz1 hz2) ?_
    calc C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C3 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
      _ ≤ max (max C1 (max C2 C3)) 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hM3
            (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hxpos) _))
              (Real.rpow_nonneg hlog _))
      _ = max (max C1 (max C2 C3)) 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompF8732

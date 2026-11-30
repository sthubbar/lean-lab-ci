/-
P0069 Baker Harman Pintz 1997, Section 5, pages 43 and 52. Route step S2-24b, burst-20261129:
a correction and refinement of Route1129ConditionIvSpecific.

What was wrong. `route1129_condition_iv_specific` there has exactly the statement and hypotheses
of `upslack_short_mean_square` of Prep1121UpslackRoute, which main already reaches from the open
leaves `upslack_principal_mean_square`, `upslack_piece_g_mean_square`,
`upslack_piece_h_mean_square`, `upslack_piece_j_mean_square` and
`upslack_piece_kept_mean_square`. And the LEAF `route1129_leaf_518` is coarser than main: for a
non principal character `δχ = 0`, so its bound is exactly `upslack_nonprincipal_mean_square_split`
of Prep1121UpslackLemma29.

What this file does.
1. It states ONE leaf, `route1129_leaf_518_principal`: display 5.18 on page 52 for the principal
   character only, the display 5.2 side of Lemma 29 on page 43, with no exceptional set.
2. It proves `route1129_leaf_518_of_principal`, exactly the statement of `route1129_leaf_518`,
   from that leaf and `upslack_nonprincipal_mean_square_split`, carrying the exceptional set of
   the latter. The integrability clause for non principal characters is proved here: the window
   sum is a bounded measurable step function of `y`. The proof has no hole of its own; it is
   CONDITIONAL on the new leaf and on main's four open piece leaves behind
   `upslack_nonprincipal_mean_square_split`.
3. It proves `upslack_principal_mean_square_of_route`, exactly the statement of main's open leaf
   `upslack_principal_mean_square`, from `route1129_leaf_518_principal`, `route1129_leaf_523` and
   `route1129_leaf_522`. So the 1129 route feeds main: it splits main's one principal leaf into
   5.18 principal, 5.23 and 5.22, instead of duplicating `upslack_short_mean_square`.

New file, no new definition, no existing statement touched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129ConditionIvSpecific
import LeanLab.BHP1997.DQLeaf518Split

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

/-- The squared norm of a window sum `Σ_{m in s, y <= m <= y + yz} c_m` is interval integrable in
`y`: it is a measurable step function bounded by `(Σ_{m in s} |c_m|)^2`. Used for the left side
of P0069 page 52 display 5.18 at a non principal character. PROVED. -/
theorem route1129_window_sq_intervalIntegrable (s : Finset ℕ) (c : ℕ → ℂ) (z a b : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      ‖∑ m ∈ s.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ^ 2) volume a b := by
  have hmeas : Measurable (fun y : ℝ =>
      ∑ m ∈ s.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) := by
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun m _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    have hlin : Measurable (fun y : ℝ => y + y * z) :=
      measurable_id.add (measurable_id.mul_const z)
    exact (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const hlin)
  have hmeas2 : Measurable (fun y : ℝ =>
      ‖∑ m ∈ s.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ^ 2) :=
    hmeas.norm.pow_const 2
  have hbd : ∀ y : ℝ,
      ‖‖∑ m ∈ s.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ^ 2‖ ≤
        (∑ m ∈ s, ‖c m‖) ^ 2 := by
    intro y
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ m ∈ s.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ≤
        ∑ m ∈ s, ‖c m‖ :=
      le_trans (norm_sum_le _ _)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  constructor
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      hmeas2.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      hmeas2.aestronglyMeasurable (Filter.Eventually.of_forall hbd)

/-- LEAF: P0069 page 52 display 5.18 for the principal character `χ0` only, read for b1 as page 53
instructs; the display 5.2 side of Lemma 29 on page 43. Lemmas 34 and 33 give 5.2 for the rescaled
raw weight `(v / D) b1`; Lemma 29 then bounds the mean square over `y` in `[Y/2, 3Y]` of the J
window sum of `b χ0` minus the Perron integral `W(y, z)`. No exceptional set. Page 52 prints
`z^2 Y^3 L^(-A)`, equal to `(qQ)^2 Y L^(-A)` up to a constant on the range of `z`. The non
principal half of 5.18 is `upslack_nonprincipal_mean_square_split` on main and is not part of
this leaf. Integrability included. HARD. -/
theorem route1129_leaf_518_principal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  refine ⟨1, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hx1 : 1 ≤ x := hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := le_trans (by positivity) hz1
  constructor
  · have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    have hint := DQLeaf518Split.leaf_lemma29_integrable
      (upperNormCoeff ε (fun x m => v / D x m)) ε x hx1 q
      (1 : DirichletCharacter ℂ q) z hz0
    simpa only [hd, one_mul, route1129W, route1129G] using hint
  · sorry

/-- P0069 page 52 display 5.18 for the specific upper family, exactly the statement of the LEAF
`route1129_leaf_518`, from the principal leaf above and main's
`upslack_nonprincipal_mean_square_split`, whose exceptional set is carried. For `χ ≠ χ0` one has
`δχ = 0` and the two summands agree; the principal term is added when `χ0` lies outside `E_q`.
No sorry of its own. CONDITIONAL on `route1129_leaf_518_principal` and on main's open leaves
`upslack_piece_g_mean_square`, `upslack_piece_h_mean_square`, `upslack_piece_j_mean_square`,
`upslack_piece_kept_mean_square`. -/
theorem route1129_leaf_518_of_principal : type_of% @route1129_leaf_518 := by
  intro h4 h9 ε hε hε8 v D c K hc hDc hDLip
  obtain ⟨E, hE⟩ := upslack_nonprincipal_mean_square_split h4 h9 hε hε8 v hc hDc hDLip
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, h1⟩ := hE A hA
  obtain ⟨C2, h2⟩ := route1129_leaf_518_principal h4 h9 hε hε8 v hc hDc hDLip A hA
  set M := max (max C1 C2) 1 with hM
  have hC1 : C1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨2 * M, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hxM : M ≤ x := by linarith
  obtain ⟨hcard, hms⟩ := h1 x (le_trans hC1 hxM) q hq hqQ
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hq0 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL _)
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hL _)
  have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · calc ((E A x q).card : ℝ) ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard
      _ ≤ 2 * M * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
        rw [mul_assoc, mul_assoc (2 * M)]
        exact mul_le_mul_of_nonneg_right (by linarith) hq0
  obtain ⟨hint2, hb2⟩ := h2 x (le_trans hC2 hxM) q hq hqQ z hz1 hz2
  refine ⟨fun χ => ?_, ?_⟩
  · by_cases hχ : χ = 1
    · subst hχ
      simpa only [hd, one_mul] using hint2
    · have hd0 : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
      simp only [hd0, zero_mul, sub_zero]
      exact route1129_window_sq_intervalIntegrable (rightInterval ε x)
        (fun m => (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) z _ _
  have hb1 := hms z hz1 hz2
  have hconv : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
          Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * (v : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    have hd0 : Thm2.delta χ = 0 := by simp [Thm2.delta, hne]
    simp only [hd0, zero_mul, zero_div, sub_zero]
  rw [← hconv] at hb1
  have hb2' : ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        Thm2.delta (1 : DirichletCharacter ℂ q) *
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    simpa only [hd, one_mul] using hb2
  have e : ∀ c' : ℝ, c' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
      c' * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := fun c' => by
    ring
  rw [e] at hb1 hb2' ⊢
  have k1 := mul_le_mul_of_nonneg_right hC1 hR
  have k2 := mul_le_mul_of_nonneg_right hC2 hR
  by_cases hmem : (1 : DirichletCharacter ℂ q) ∈
      (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q
  · rw [← Finset.add_sum_erase _ _ hmem]
    linarith
  · rw [Finset.erase_eq_of_notMem hmem] at hb1
    nlinarith

/-- P0069 page 52, "Now (1.9) follows from (5.18), (5.23) and (5.22)", at the principal character
alone: exactly the statement of main's open leaf `upslack_principal_mean_square` of
Prep1121UpslackRoute, from `route1129_leaf_518_principal`, `route1129_leaf_523` and
`route1129_leaf_522`, through `route1129_mean_square_three` on the one element set `{χ0}`. So the
1129 route splits main's principal leaf into three cited displays. No sorry of its own.
CONDITIONAL on those three leaves. -/
theorem upslack_principal_mean_square_of_route : type_of% @upslack_principal_mean_square := by
  intro h4 h9 ε hε hε8 v D c K hc hDc hDLip hDpre A hA
  obtain ⟨C1, h1⟩ := route1129_leaf_518_principal h4 h9 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, h2⟩ := route1129_leaf_523 hε hε8 v hc hDc A hA
  obtain ⟨C3, h3⟩ := route1129_leaf_522 h4 h9 hε hε8 v hc hDc hDLip hDpre A hA
  set M := max (max (max C1 C2) C3) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hC1M : C1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC2M : C2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC3M : C3 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨9 * M, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
  obtain ⟨hint1, hb1⟩ := h1 x (by linarith) q hq hqQ z hz1 hz2
  obtain ⟨hint2, hb2⟩ := h2 x (by linarith) q hq hqQ z hz1 hz2
  obtain ⟨hint3, hb3⟩ := h3 x (by linarith) q hq hqQ z hz1 hz2
  simp only [route1129_window_sum_sub]
  set Y := x ^ (11 / 20 + ε) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hR0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
    positivity
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hmain := route1129_mean_square_three
    ({1} : Finset (DirichletCharacter ℂ q)) hab
    (fun χ y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))
    (fun y => route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
    (fun y => z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
    (fun y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))
    (fun χ hχ => by
      rw [Finset.mem_singleton] at hχ
      subst hχ
      simpa only [hd, one_mul] using hint1) hint2 hint3
  simp only [Finset.sum_singleton, hd, one_mul] at hmain ⊢
  have hK9 : 3 * (C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
      3 * (C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
      3 * (C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) ≤
      9 * M * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
    have e : ∀ c : ℝ, c * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) =
        c * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := fun c => by ring
    rw [e, e, e, e]
    have h1' := mul_le_mul_of_nonneg_right hC1M hR0
    have h2' := mul_le_mul_of_nonneg_right hC2M hR0
    have h3' := mul_le_mul_of_nonneg_right hC3M hR0
    nlinarith
  linarith

#print axioms route1129_window_sq_intervalIntegrable
#print axioms route1129_leaf_518_of_principal
#print axioms upslack_principal_mean_square_of_route

end LeanLab.BHP1997.DecompC165d

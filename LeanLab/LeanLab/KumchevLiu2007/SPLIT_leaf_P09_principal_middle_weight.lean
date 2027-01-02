import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_principal_one_width

/-!
Split leaves for the principal middle frequency band energy bound on the
distinct semiprime indicator. The symmetric frequency band is folded onto
the positive band by evenness, the positive band is split at the high
cutoff, and the lower and upper pieces receive separate quarter budgets.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the split proof. Symmetry of the mean square on the
symmetric frequency band: for a finite set of frequencies and a coefficient
that is fixed by complex conjugation, the squared norm has the same value at
t and -t, so the integral over the symmetric band outside the low band is
twice the integral over the positive part of the band. -/
theorem leaf_P09_principal_middle_weight_even (S : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ m, star (c m) = c m)
    {T P64 : ℝ} (hP64pos : 0 < P64) (hP64leT : P64 ≤ T) :
    (∫ t in (Icc (-T) T \ Icc (-P64) P64), ‖logPolynomial S c t‖ ^ 2) =
      2 * (∫ t in Icc P64 T, ‖logPolynomial S c t‖ ^ 2) := by
  sorry

/-- LEAF. Step 2 of the split proof. The lower part of the positive middle
band on the weight side, from the top of the low band P64 up to the high
cutoff T = highCutoff Y P. For sufficiently large X the mean square of the
distinct semiprime weight polynomial on this interval is at most one
sixteenth of Y times P to the minus four. -/
theorem leaf_P09_principal_middle_weight_lower (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc ((Real.log X ^ B) ^ (64 : ℕ))
                    (highCutoff (windowY X ε) (Real.log X ^ B)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 16) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Step 3 of the split proof. The upper part of the positive middle
band on the weight side, from the high cutoff T = highCutoff Y P up to the
enlarged cutoff T' = highCutoff Y P * P squared. For sufficiently large X the
mean square of the distinct semiprime weight polynomial on this interval is
at most one sixteenth of Y times P to the minus four. -/
theorem leaf_P09_principal_middle_weight_upper (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (highCutoff (windowY X ε) (Real.log X ^ B))
                    (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 16) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- Assembly of `leaf_P09_principal_middle_weight` from the symmetry leaf
and the two positive-band pieces. The symmetric band is twice the positive
band, the positive band is split at the high cutoff, and each piece is
bounded by one sixteenth of the target budget, so the two pieces add to one
eighth of the budget and doubling gives one quarter. -/
theorem leaf_P09_principal_middle_weight_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-(highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2))
                  (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2) \
                Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Xl, hl⟩ := Filter.eventually_atTop.mp
    (leaf_P09_principal_middle_weight_lower B ε hB hε hε')
  obtain ⟨Xu, hu⟩ := Filter.eventually_atTop.mp
    (leaf_P09_principal_middle_weight_upper B ε hB hε hε')
  have hPge1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
  have hP64leT : ∀ᶠ X : ℝ in atTop,
      (Real.log X ^ B) ^ (64 : ℕ) ≤
        highCutoff (windowY X ε) (Real.log X ^ B) := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (62 * B)
      (by norm_num : (0 : ℝ) < 7 / 32)).bound one_pos
    have hXbig : ∀ᶠ X : ℝ in atTop, (10000 : ℝ) ≤ X :=
      Filter.eventually_ge_atTop (10000 : ℝ)
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hval : (Real.log X) ^ (62 * B : ℝ) ≤ X ^ (7 / 32 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
      exact h
    have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
    have hY38eq : (windowY X ε) ^ (3 / 8 : ℝ) =
        X ^ (((7 / 12 + ε / 2) * (3 / 8)) : ℝ) := by
      rw [show windowY X ε = X ^ (7 / 12 + ε / 2 : ℝ) from rfl,
        ← Real.rpow_mul hXpos.le]
    have hpow_le : X ^ (7 / 32 : ℝ) ≤ X ^ (((7 / 12 + ε / 2) * (3 / 8)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
      nlinarith only [hε]
    have hL62 : (Real.log X) ^ (62 * B : ℝ) ≤ (windowY X ε) ^ (3 / 8 : ℝ) := by
      rw [hY38eq]
      exact hval.trans hpow_le
    have hP62eq : (Real.log X ^ B) ^ (62 : ℕ) = (Real.log X) ^ (62 * B : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log X) ^ B) 62, ← Real.rpow_mul hlog0]
      congr 1
      push_cast
      ring
    have hTeq : highCutoff (windowY X ε) (Real.log X ^ B) =
        (windowY X ε) ^ (3 / 8 : ℝ) * (Real.log X ^ B) ^ 2 := by
      unfold highCutoff
      rw [Real.sqrt_eq_rpow]
      have hsub : (windowY X ε) ^ (1 / 2 : ℝ) / (windowY X ε) ^ (1 / 8 : ℝ) =
          (windowY X ε) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_sub hYpos]
        congr 1
        norm_num
      rw [show (windowY X ε) ^ (1 / 2 : ℝ) * (Real.log X ^ B) ^ 2 /
            (windowY X ε) ^ (1 / 8 : ℝ) =
          ((windowY X ε) ^ (1 / 2 : ℝ) / (windowY X ε) ^ (1 / 8 : ℝ)) *
            (Real.log X ^ B) ^ 2 from by ring, hsub]
    have hP64split : (Real.log X ^ B) ^ (64 : ℕ) =
        (Real.log X ^ B) ^ (62 : ℕ) * (Real.log X ^ B) ^ 2 := by
      rw [← pow_add]
    rw [hP64split, hTeq, hP62eq]
    exact mul_le_mul_of_nonneg_right hL62 (pow_nonneg (Real.rpow_nonneg hlog0 B) 2)
  obtain ⟨Xp, hp⟩ := Filter.eventually_atTop.mp hPge1
  obtain ⟨Xb, hb⟩ := Filter.eventually_atTop.mp hP64leT
  refine Filter.eventually_atTop.mpr ⟨max (max Xl Xu) (max Xp Xb), ?_⟩
  intro X hX
  have hXl : Xl ≤ X := (le_trans (le_max_left Xl Xu) (le_trans (le_max_left _ _) hX))
  have hXu : Xu ≤ X := (le_trans (le_max_right Xl Xu) (le_trans (le_max_left _ _) hX))
  have hXp : Xp ≤ X := (le_trans (le_max_left Xp Xb) (le_trans (le_max_right _ _) hX))
  have hXb : Xb ≤ X := (le_trans (le_max_right Xp Xb) (le_trans (le_max_right _ _) hX))
  let Y : ℝ := windowY X ε
  let P : ℝ := Real.log X ^ B
  let T : ℝ := highCutoff Y P
  let T' : ℝ := T * P ^ 2
  let P64 : ℝ := P ^ (64 : ℕ)
  let c : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
  let f : ℝ → ℝ := fun t => ‖logPolynomial (squareWindow Y) c t‖ ^ 2
  have hP1 : 1 ≤ P := hp X hXp
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hP64pos : 0 < P64 := pow_pos hPpos 64
  have hP64leT_X : P64 ≤ T := hb X hXb
  have hTpos : 0 < T := lt_of_lt_of_le hP64pos hP64leT_X
  have hTeT' : T ≤ T' := by
    have : T * 1 ≤ T * P ^ 2 := mul_le_mul_of_nonneg_left hP2 hTpos.le
    simpa [T'] using this
  have hP64leT' : P64 ≤ T' := le_trans hP64leT_X hTeT'
  have hc : ∀ m, star (c m) = c m := by
    intro m
    dsimp [c]
    unfold blockSquareSemiprimeWeight
    split_ifs <;> simp
  have hfcont : Continuous f := by
    have hpoly : Continuous (fun t : ℝ => logPolynomial (squareWindow Y) c t) := by
      unfold logPolynomial
      refine continuous_finsetSum _ ?_
      intro m hm
      refine continuous_const.mul ?_
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact (hpoly.norm).pow 2
  have hIccInt : ∀ a b : ℝ, a ≤ b → (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hpos_split : (∫ t in Icc P64 T', f t) =
      (∫ t in Icc P64 T, f t) + (∫ t in Icc T T', f t) := by
    rw [hIccInt P64 T' hP64leT', hIccInt P64 T hP64leT_X,
      hIccInt T T' hTeT']
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable P64 T) (hfcont.intervalIntegrable T T')).symm
  have heven := leaf_P09_principal_middle_weight_even (squareWindow Y) c hc
    hP64pos hP64leT'
  calc
    (∫ t in Icc (-T') T' \ Icc (-P64) P64,
        ‖logPolynomial (squareWindow Y) c t‖ ^ 2)
        = 2 * (∫ t in Icc P64 T', f t) := heven
    _ = 2 * ((∫ t in Icc P64 T, f t) + (∫ t in Icc T T', f t)) := by
          rw [hpos_split]
    _ ≤ 2 * ((Y / 16) * P ^ (-4 : ℤ)) + 2 * ((Y / 16) * P ^ (-4 : ℤ)) := by
          have hlo : (∫ t in Icc P64 T, f t) ≤ (Y / 16) * P ^ (-4 : ℤ) := by
            simpa [Y, P, T, P64, c, f] using hl X hXl
          have hup : (∫ t in Icc T T', f t) ≤ (Y / 16) * P ^ (-4 : ℤ) := by
            simpa [Y, P, T, T', c, f] using hu X hXu
          have hsum := add_le_add hlo hup
          linarith
    _ = (Y / 4) * P ^ (-4 : ℤ) := by ring

end

end LeanLab.KumchevLiu2007.BlockSplit628

import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_offdiag_t372

/-!
Split the upper frequency band at `3 * T' / 2`. The assembly uses an
eventual cutoff comparison and two disjoint integral estimates.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the upper-band split: the lower frequency endpoint is
eventually below the high cutoff. This is the elementary growth comparison
between the logarithmic scale `P` and the window scale `Y`. -/
theorem leaf_P09_upper_band_cutoff_le_t372_u8r2 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      P ^ (64 : ℕ) / 2 ≤ T' := by
  let c : ℝ := 7 / 12 + ε / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hexp : 0 < 3 * c / 8 := by positivity
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (60 * B) hexp).bound
    (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [hgrowth, Filter.eventually_gt_atTop (1 : ℝ)] with X hg hX
  intro Y P T'
  let L := Real.log X
  have hX0 : 0 < X := by linarith
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := by
    dsimp only [Y, windowY]
    exact Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := by
    dsimp only [P, L]
    exact Real.rpow_pos_of_pos hL _
  let E := Y ^ (1 / 8 : ℝ)
  have hE : 0 < E := Real.rpow_pos_of_pos hY _
  have hpowE (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hY.le (1 / 8 : ℝ) k
  have hY2 : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpowE 4]
    norm_num
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE.ne']
  have hEdef : E = X ^ (c * (1 / 8 : ℝ)) := by
    dsimp only [E, Y, windowY, c]
    rw [← Real.rpow_mul hX0.le]
  have hE3 : E ^ 3 = X ^ (3 * c / 8) := by
    rw [hEdef, ← Real.rpow_mul_natCast hX0.le]
    congr 1
    push_cast
    ring
  have hP60 : P ^ (60 : ℕ) = L ^ (60 * B) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hg' : L ^ (60 * B) ≤ 2 * X ^ (3 * c / 8) := by
    have hL' : 0 < Real.log X := hL
    dsimp only [L]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL' _),
      abs_of_pos (Real.rpow_pos_of_pos hX0 _)] using hg
  have hP64 : P ^ (64 : ℕ) = P ^ (60 : ℕ) * P ^ (4 : ℕ) := by
    rw [show 64 = 60 + 4 by norm_num, pow_add]
  rw [hTeq, hP64, hP60, hE3]
  calc
    L ^ (60 * B) * P ^ 4 / 2 ≤ (2 * X ^ (3 * c / 8)) * P ^ 4 / 2 := by
      gcongr
    _ = X ^ (3 * c / 8) * P ^ 4 := by ring

private theorem continuous_logPolynomial_t13790 (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => logPolynomial S c t) := by
  unfold logPolynomial
  refine continuous_finsetSum _ ?_
  intro m hm
  refine continuous_const.mul ?_
  unfold LeanLab.PNTPort.LargeSieve.e
  fun_prop

private theorem diag_sum_nonneg_t13790 (S : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    0 ≤ ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0 := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs <;> positivity

private theorem integrand_le_fourth_t13790 (S : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
        ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
      ‖logPolynomial S (fun p => χ p) t‖ ^ 4 := by
  linarith [diag_sum_nonneg_t13790 S χ]

private theorem band_subset_Icc_two_T_t13790 {T' : ℝ} {band : Set ℝ}
    (hband : ∀ t ∈ band, |t| ≤ 2 * T') :
    band ⊆ Icc (-(2 * T')) (2 * T') := by
  intro t ht
  exact abs_le.mp (hband t ht)

/-- The off-diagonal integrand is at most the fourth power, so a subband
integral is at most the fourth-moment integral on the symmetric interval of
radius `2 * T'`. -/
private theorem subband_integrand_le_fourth_Icc_t13790
    (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {T' : ℝ}
    {band : Set ℝ} (hmeas : MeasurableSet band)
    (hsub : band ⊆ Icc (-(2 * T')) (2 * T')) :
    (∫ t in band,
        ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
          ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
            if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
      ∫ t in Icc (-(2 * T')) (2 * T'),
        ‖logPolynomial S (fun p => χ p) t‖ ^ 4 := by
  let F : ℝ → ℝ := fun t =>
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0
  let G : ℝ → ℝ := fun t => ‖logPolynomial S (fun p => χ p) t‖ ^ 4
  have hGcont : Continuous G :=
    ((continuous_logPolynomial_t13790 S (fun p => χ p)).norm).pow 4
  have hFcont : Continuous F := hGcont.sub continuous_const
  have hGIcc : IntegrableOn G (Icc (-(2 * T')) (2 * T')) :=
    hGcont.integrableOn_Icc
  have hFband : IntegrableOn F band :=
    (hFcont.integrableOn_Icc (a := -(2 * T')) (b := 2 * T')).mono_set hsub
  have hGband : IntegrableOn G band := hGIcc.mono_set hsub
  have h₁ : (∫ t in band, F t) ≤ ∫ t in band, G t :=
    setIntegral_mono_on hFband hGband hmeas fun t _ =>
      integrand_le_fourth_t13790 S χ t
  have h₂ : (∫ t in band, G t) ≤ ∫ t in Icc (-(2 * T')) (2 * T'), G t :=
    setIntegral_mono_set hGIcc (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => hsub ht)
  exact h₁.trans h₂

private theorem factorSupport_prime_le_t13790 (Y P z : ℝ) (hY : 0 < Y) (hP : 0 < P)
    (hz : z = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (p : ℕ)
    (hp : p ∈ factorSupport (Real.sqrt Y) z) :
    p.Prime ∧ p ≤ ⌊Y ^ (1 / 4 : ℝ) * P ^ 2⌋₊ := by
  have hsqrt : Real.sqrt Y / z = Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    rw [hz, Real.sqrt_eq_rpow, zpow_neg, zpow_ofNat]
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hY]
    field_simp [hP.ne', (Real.rpow_pos_of_pos hY _).ne']
  obtain ⟨hrange, hprime, _, hle⟩ := Finset.mem_filter.mp hp
  refine ⟨hprime, ?_⟩
  have hpM : (p : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    rwa [hsqrt] at hle
  exact Nat.le_floor hpM

/-- Mean-value bound for the fourth moment on a subband of `|t| ≤ 2 * T'`. -/
private theorem fourth_moment_subband_le_mv_t13790
    (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 0 < N) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N)
    {T' : ℝ} (hT : 0 ≤ T') {band : Set ℝ}
    (hband : ∀ t ∈ band, |t| ≤ 2 * T') :
    (∫ t in band, ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤
      4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 4) :=
    ((continuous_logPolynomial_t13790 S (fun p => χ p)).norm).pow 4
  have hsub : band ⊆ Icc (-(2 * T')) (2 * T') :=
    band_subset_Icc_two_T_t13790 hband
  have hbandInt :
      (∫ t in band, ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤
        ∫ t in Icc (-(2 * T')) (2 * T'),
          ‖logPolynomial S (fun p => χ p) t‖ ^ 4 :=
    setIntegral_mono_set hcont.integrableOn_Icc
      (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => hsub ht)
  have hmv := prime_fourth_moment_mean_value_t12874 S (fun p => χ p) N hN hS
    (fun p _ => χ.norm_le_one _) (2 * T') (by linarith)
  exact hbandInt.trans hmv

/-- LEAF. Step 2 of the upper-band split: the lower subband estimate. The
frequency range is `P ^ 64 / 2 ≤ |t|`, `T' < |t|` and
`|t| ≤ 3 * T' / 2`, and its integral carries one eighth of the budget. -/
theorem leaf_P09_upper_band_lower_t372_u8r2 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 3 * T' / 2},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  have hBpos : 0 < B := by linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    ((tendsto_rpow_atTop hBpos).comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).eventually
      (eventually_ge_atTop (max 2 M0))] with X hX hL1 hP1 hEbig
  dsimp only
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 3 * T' / 2}
  have hX0 : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) _
  have hP1' : 1 ≤ P := hP1
  let E := Y ^ (1 / 8 : ℝ)
  have hEeq : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := by
    dsimp only [E, Y, windowY]
    rw [← Real.rpow_mul hX0.le]
  have hE2 : 2 ≤ E := by
    rw [hEeq]
    exact (le_max_left _ _).trans hEbig
  have hEM0 : M0 ≤ E := by
    rw [hEeq]
    exact (le_max_right _ _).trans hEbig
  have hE0 : 0 < E := by linarith
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hY.le (1 / 8 : ℝ) k
  have hY2 : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpow 4]
    norm_num
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE0.ne']
  have hT0 : 0 ≤ T' := by rw [hTeq]; positivity
  have hmid : 3 * T' / 2 ≤ 2 * T' := by linarith
  have hbandAbs : ∀ t ∈ band, |t| ≤ 2 * T' := fun t ht => ht.2.2.trans hmid
  have hmeas : MeasurableSet band := by
    have hset : band = (fun t : ℝ => |t|) ⁻¹'
        (Ioi T' ∩ Ici (P ^ (64 : ℕ) / 2) ∩ Iic (3 * T' / 2)) := by
      ext t; simp [band, and_left_comm, and_comm]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Ici |>.inter measurableSet_Iic)
      continuous_abs.measurable
  have hred := subband_integrand_le_fourth_Icc_t13790 S χ hmeas
    (band_subset_Icc_two_T_t13790 hbandAbs)
  let M := E ^ 2 * P ^ 2
  have hMeq : Y ^ (1 / 4 : ℝ) * P ^ 2 = M := by
    have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by
      rw [← hpow 2]
      norm_num
    rw [hY4]
  let N := ⌊M⌋₊
  have hMpos : 0 < M := by positivity
  have hME : E ≤ M := by
    dsimp only [M]
    have hE1 : 1 ≤ E := by linarith
    have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1'
    nlinarith [mul_le_mul_of_nonneg_left hP2 (sq_nonneg E),
      mul_le_mul_of_nonneg_right hE1 hE0.le]
  have hN : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ N := by
    intro p hp
    have hz : Task506b.z0 X B ε = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
      dsimp only [Y, P, Task506b.z0, Task506b.Y, windowY]
    have hpm := factorSupport_prime_le_t13790 Y P (Task506b.z0 X B ε) hY hP hz p hp
    refine ⟨hpm.1, ?_⟩
    simpa only [N, hMeq] using hpm.2
  have hmv := prime_fourth_moment_mean_value_t12874 S (fun p => χ p) N hN hS
    (fun p _ => χ.norm_le_one _) (2 * T') (by linarith)
  have hred' :
      (∫ t in band,
          ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
            ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
        4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 :=
    hred.trans hmv
  -- Mean value yields a polylogarithmic multiple of Y, larger than the target
  -- for B at least one tenth. The remaining saving needs cancellation.
  sorry

/-- LEAF. Step 3 of the upper-band split: the upper subband estimate. The
frequency range is `3 * T' / 2 < |t| ≤ 2 * T'`, and its integral carries one
eighth of the budget. The cutoff leaf places this piece inside the upper band.
-/
theorem leaf_P09_upper_band_upper_t372_u8r2 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | 3 * T' / 2 < |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  have hBpos : 0 < B := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    ((tendsto_rpow_atTop hBpos).comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).eventually
      (eventually_ge_atTop (2 : ℝ))] with X hX hL1 hP1 hEbig
  dsimp only
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let band : Set ℝ := {t : ℝ | 3 * T' / 2 < |t| ∧ |t| ≤ 2 * T'}
  have hX0 : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) _
  have hP1' : 1 ≤ P := hP1
  let E := Y ^ (1 / 8 : ℝ)
  have hEeq : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := by
    dsimp only [E, Y, windowY]
    rw [← Real.rpow_mul hX0.le]
  have hE2 : 2 ≤ E := by
    rw [hEeq]
    exact hEbig
  have hE0 : 0 < E := by linarith
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hY.le (1 / 8 : ℝ) k
  have hY2 : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpow 4]
    norm_num
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE0.ne']
  have hT0 : 0 ≤ T' := by rw [hTeq]; positivity
  have hbandAbs : ∀ t ∈ band, |t| ≤ 2 * T' := fun t ht => ht.2
  have hmeas : MeasurableSet band := by
    have hset : band = (fun t : ℝ => |t|) ⁻¹' (Ioi (3 * T' / 2) ∩ Iic (2 * T')) := by
      ext t; simp [band]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Iic)
      continuous_abs.measurable
  have hred := subband_integrand_le_fourth_Icc_t13790 S χ hmeas
    (band_subset_Icc_two_T_t13790 hbandAbs)
  let M := E ^ 2 * P ^ 2
  have hMeq : Y ^ (1 / 4 : ℝ) * P ^ 2 = M := by
    have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by
      rw [← hpow 2]
      norm_num
    rw [hY4]
  let N := ⌊M⌋₊
  have hMpos : 0 < M := by positivity
  have hME : E ≤ M := by
    dsimp only [M]
    have hE1 : 1 ≤ E := by linarith
    have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1'
    nlinarith [mul_le_mul_of_nonneg_left hP2 (sq_nonneg E),
      mul_le_mul_of_nonneg_right hE1 hE0.le]
  have hN : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ N := by
    intro p hp
    have hz : Task506b.z0 X B ε = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
      dsimp only [Y, P, Task506b.z0, Task506b.Y, windowY]
    have hpm := factorSupport_prime_le_t13790 Y P (Task506b.z0 X B ε) hY hP hz p hp
    refine ⟨hpm.1, ?_⟩
    simpa only [N, hMeq] using hpm.2
  have hmv := prime_fourth_moment_mean_value_t12874 S (fun p => χ p) N hN hS
    (fun p _ => χ.norm_le_one _) (2 * T') (by linarith)
  have hred' :
      (∫ t in band,
          ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
            ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
        4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 :=
    hred.trans hmv
  sorry

/-- Assembly of the upper-band estimate from the cutoff ordering and the
lower and upper subband estimates. The two eighth budgets add to the quarter
budget. -/
theorem leaf_P09_offdiag_upper_band_t372_split (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 4 := by
  obtain ⟨Xord, hord⟩ := Filter.eventually_atTop.mp
    (leaf_P09_upper_band_cutoff_le_t372_u8r2 B ε hB hε hε')
  obtain ⟨XL, hL⟩ := Filter.eventually_atTop.mp
    (leaf_P09_upper_band_lower_t372_u8r2 B ε hB hε hε')
  obtain ⟨XU, hU⟩ := Filter.eventually_atTop.mp
    (leaf_P09_upper_band_upper_t372_u8r2 B ε hB hε hε')
  refine Filter.eventually_atTop.mpr ⟨max (max Xord XL) XU, ?_⟩
  intro X hX
  have hXord : Xord ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXL : XL ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXU : XU ≤ X := (le_max_right _ _).trans hX
  dsimp only
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let F : ℝ → ℝ := fun t =>
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0
  let inner : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 3 * T' / 2}
  let outer : Set ℝ := {t : ℝ | 3 * T' / 2 < |t| ∧ |t| ≤ 2 * T'}
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 2 * T'}
  have hPord : P ^ (64 : ℕ) / 2 ≤ T' := by
    have h := hord X hXord
    dsimp only at h
    exact h
  have hPnonneg : 0 ≤ P ^ (64 : ℕ) / 2 := by positivity
  have hTnonneg : 0 ≤ T' := hPnonneg.trans hPord
  have hTmid : T' ≤ 3 * T' / 2 := by linarith
  have hmidTwice : 3 * T' / 2 ≤ 2 * T' := by linarith
  have hinner_meas : MeasurableSet inner := by
    have hset : inner = (fun t : ℝ => |t|) ⁻¹'
        (Ioi T' ∩ Ici (P ^ (64 : ℕ) / 2) ∩ Iic (3 * T' / 2)) := by
      ext t; simp [inner, and_left_comm, and_comm]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Ici |>.inter measurableSet_Iic)
      continuous_abs.measurable
  have houter_meas : MeasurableSet outer := by
    have hset : outer = (fun t : ℝ => |t|) ⁻¹'
        (Ioi (3 * T' / 2) ∩ Iic (2 * T')) := by
      ext t; simp [outer]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Iic)
      continuous_abs.measurable
  have hdisj : Disjoint inner outer := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : |t| ≤ 3 * T' / 2 := ht1.2.2
    have h2 : 3 * T' / 2 < |t| := ht2.1
    linarith
  have hband_union : band = inner ∪ outer := by
    ext t
    simp only [band, inner, outer, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hle : |t| ≤ 3 * T' / 2
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2, h3.trans hmidTwice⟩
      · have hTlt : T' < |t| := hTmid.trans_lt h1
        have hA : P ^ (64 : ℕ) / 2 ≤ |t| :=
          hPord.trans (hTmid.trans (le_of_lt h1))
        exact ⟨hA, hTlt, h2⟩
  have hinner_band : inner ⊆ band := by
    intro t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.trans hmidTwice⟩
  have houter_band : outer ⊆ band := by
    intro t ht
    have hTlt : T' < |t| := hTmid.trans_lt ht.1
    have hA : P ^ (64 : ℕ) / 2 ≤ |t| :=
      hPord.trans (hTmid.trans (le_of_lt ht.1))
    exact ⟨hA, hTlt, ht.2⟩
  have hFcont : Continuous F := by
    have hpoly : Continuous (fun t : ℝ => logPolynomial S (fun p => χ p) t) := by
      unfold logPolynomial
      refine continuous_finsetSum _ ?_
      intro m hm
      refine continuous_const.mul ?_
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have hpow : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 4) :=
      (hpoly.norm).pow 4
    dsimp only [F]
    exact hpow.sub continuous_const
  have hintIcc : IntegrableOn F (Icc (-(2 * T')) (2 * T')) :=
    hFcont.integrableOn_Icc
  have hband_subIcc : band ⊆ Icc (-(2 * T')) (2 * T') := by
    intro t ht
    refine ⟨?_, le_trans (le_abs_self t) ht.2.2⟩
    have hneg : -|t| ≤ t := neg_abs_le t
    linarith [abs_nonneg t, ht.2.2]
  have hbandInt : IntegrableOn F band := hintIcc.mono_set hband_subIcc
  have hinnerInt : IntegrableOn F inner := hbandInt.mono_set hinner_band
  have houterInt : IntegrableOn F outer := hbandInt.mono_set houter_band
  have hSplit : (∫ t in band, F t) =
      (∫ t in inner, F t) + (∫ t in outer, F t) := by
    rw [hband_union]
    exact setIntegral_union hdisj houter_meas hinnerInt houterInt
  change (∫ t in band, F t) ≤ Y * P ^ (-12 : ℤ) / 4
  rw [hSplit]
  have hi : (∫ t in inner, F t) ≤ Y * P ^ (-12 : ℤ) / 8 :=
    hL X hXL q hq hqP χ hχ
  have ho : (∫ t in outer, F t) ≤ Y * P ^ (-12 : ℤ) / 8 :=
    hU X hXU q hq hqP χ hχ
  calc (∫ t in inner, F t) + (∫ t in outer, F t)
      ≤ Y * P ^ (-12 : ℤ) / 8 + Y * P ^ (-12 : ℤ) / 8 := add_le_add hi ho
    _ = Y * P ^ (-12 : ℤ) / 4 := by ring

end

end LeanLab.KumchevLiu2007.BlockSplit628

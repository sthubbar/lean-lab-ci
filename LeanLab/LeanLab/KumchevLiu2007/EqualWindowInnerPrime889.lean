/-
Kumchev and Liu 2007, P0088 page 6 display 26.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.EqualWindowPrimeCount889
import LeanLab.KumchevLiu2007.ShorterResidueInnerModel889
import LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.Decomp556b
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms
import LeanLab.KumchevLiu2007.BlockSquareCorrection628

namespace LeanLab.KumchevLiu2007.Task889

open MeasureTheory Finset Task556a Task556d BlockSplit628
open scoped BigOperators
open private shorter_residue_discounted_window from LeanLab.KumchevLiu2007.ShorterResidueInnerModel889
open private card_arcPairs_le from LeanLab.KumchevLiu2007.BlockSquareCorrection628

/-- The finite square model is bounded by its coefficient mass. -/
private theorem square_model_sup (Y H P : ℝ) (hY : 1 ≤ Y) (hP : 2 ≤ P)
    (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (α : ℝ) :
    ‖S2star Y H P α‖ ≤ 8 * P ^ 2 * Real.sqrt Y := by
  classical
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hY0 : 0 ≤ Y := by linarith
  have hzsq : z ^ 2 = Real.sqrt Y / P ^ 4 := by
    dsimp [z]
    rw [zpow_neg, zpow_ofNat, mul_pow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hY0, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hT (β : ℝ) : ‖T2 Y P β‖ ≤ 4 * Real.sqrt Y := by
    unfold T2
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ squareWindow Y, (2 : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hmlo := (mem_filter.mp hm).2.1
        have hzm : z ≤ Real.sqrt (m : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          rw [hzsq]
          refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) ?_).trans hmlo
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4
          norm_num at h
          linarith
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply, Circle.norm_coe,
          mul_one] using BlockSplit628.abs_f2Weight_le_two z (m : ℝ) hz hzm
      _ = (squareWindow Y).card * (2 : ℝ) := by simp
      _ ≤ _ := by
        have hcount := Eq33RouteC.squareWindow_card_le Y
        have hroot := (Real.one_le_sqrt).mpr hY
        linarith
  have hcard := card_arcPairs_le (show 1 ≤ P by linarith)
  unfold S2star
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ arcPairs P, 4 * Real.sqrt Y := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : α ∈ arc (H / P) v
      · rw [Set.indicator_of_mem hv, norm_mul, norm_div, Complex.norm_natCast]
        have hcoef : ‖U1534.gaussS v.1 v.2‖ / (v.1.totient : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (Eq33RouteC.gaussS_norm_le _ _) (by positivity)
        simpa only [one_mul] using
          mul_le_mul hcoef (hT (α - v.2 / (v.1 : ℝ))) (norm_nonneg _) zero_le_one
      · simp only [Set.indicator_of_notMem hv, norm_zero]
        positivity
    _ = (arcPairs P).card * (4 * Real.sqrt Y) := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * Real.sqrt Y by positivity)
      nlinarith only [h]

/-- Display 26 from the corrected prime-character discrepancy at saving twelve
in the cutoff. The estimate covers every window at least as large as X to seven twelfths. -/
theorem inner_prime_correction_of_window_defect (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hdefect : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖Prep1121KLMajor.primeDefect χ X (windowY X ε) u v‖ ≤
          C * windowY X ε * Real.log X ^ (-(12 * B))) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 / 6 : ℝ) < H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, T, hC, hchars⟩ := hdefect
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ))
    -- The two comparisons allow the cutoffs to be absorbed by powers of X.
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((Eq33RouteF.log_rpow_le_eventually (2 * B) (7 / 48) (1 / 4) (by norm_num) (by norm_num)).and
      (Eq33RouteF.log_rpow_le_eventually (10 * B) (7 / 12) 1 (by norm_num) one_pos))
  let D := C * (1 + 4 * Real.pi) + 1
  refine ⟨48 * D, max (max (max T T') U) 3, by dsimp [D]; positivity, by
    exact (show (2 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _), ?_⟩
  intro X H hX hlow hhi
  let P := Real.log X ^ B
  let Y := windowY X ε
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hY0 : 0 < Y := by linarith
  have hYbase : X ^ (7 / 12 : ℝ) ≤ Y :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hYcut : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    change X ^ (7 / 48 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hTX : T ≤ X := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hP2 : 2 ≤ P := hT' X
    (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX)
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hpres := hU X (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  have hpow (n : ℕ) : P ^ n = Real.log X ^ ((n : ℝ) * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]
  have h10 : P ^ 10 ≤ Y := (show P ^ 10 ≤ X ^ (7 / 12 : ℝ) by
    simpa [hpow 10] using hpres.2).trans hYbase
  have h2 : P ^ 2 ≤ 1 / 4 * X ^ (7 / 48 : ℝ) := by simpa [hpow 2] using hpres.1
  have hH : 2 * P ^ 2 < H := by
    have hlen : X ^ (7 / 48 : ℝ) ≤ X ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    nlinarith only [h2, hlow, hlen, sq_nonneg P]
  have hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4 * P ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (by positivity)
      _ ≤ X ^ (7 / 48 : ℝ) := by linarith
      _ ≤ _ := hYcut
  have hpowneg : Real.log X ^ (-(12 * B)) = P ^ (-12 : ℤ) := by
    dsimp [P]
    rw [← Real.rpow_mul_intCast hL.le]
    push_cast
    ring_nf
  have hsmallp (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
      (((primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q)).card : ℝ) ≤ P := by
    have hsub : (primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q) ⊆ Icc 1 q := by
      intro m hm
      obtain ⟨_, hp, hc⟩ := mem_filter.mp hm
      have hd : m ∣ q := by
        by_contra hn
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
      exact mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_of_dvd (by omega) hd⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    simp at h
    exact (Nat.cast_le.mpr h).trans hqP
  have hPabsorb : P ≤ Y * P ^ (-9 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith only [h10]
  let S := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  have hprime (α : ℝ) (hα : α ∈ S) :
      ‖primeSum X Y α - S1star X Y H P α‖ ≤ D * Y * P ^ (-9 : ℤ) := by
    have hchar (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
        (χ : DirichletCharacter ℂ q) (u v : ℝ) (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
        ‖Prep1121KLMajor.primeDefect χ X Y u v‖ ≤ C * Y * P ^ (-12 : ℤ) := by
      rw [hpowneg.symm]
      exact hchars X hTX q hq hqP χ u v hu huv hv
    have h := inner_prime_discrepancy_of_prefix X Y H P (C * Y * P ^ (-12 : ℤ)) P
      hY1 hP1 (by positivity) hH hhi hchar hsmallp α hα
    have hPsum : P ^ (-12 : ℤ) * P ^ 3 = P ^ (-9 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hP0.ne']
      norm_num
    calc
      _ ≤ _ := h
      _ = C * (1 + 4 * Real.pi) * Y * P ^ (-9 : ℤ) + P := by
        rw [← hPsum]
        ring
      _ ≤ _ := by dsimp [D]; linarith only [hPabsorb]
  let K := (D * Y * P ^ (-9 : ℤ)) * (8 * P ^ 2 * Real.sqrt Y)
  have hS : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_majorArcs _ _)
  have hR : 0 < Y * P ^ (-2 : ℤ) := by positivity
  have hPR : P ≤ Y * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = P ^ 3 := by ring
      _ ≤ P ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
      _ ≤ Y := h10
  have hvol : volume S ≤ ENNReal.ofReal (6 * P ^ 4 / Y) := by
    have hv := Eq33RouteC.majorArcs_unit_volume_le (Y * P ^ (-2 : ℤ)) P hP0 hR hPR
    convert hv using 2
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hvol' : volume.real S ≤ 6 * P ^ 4 / Y := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ 6 * P ^ 4 / Y by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hint : (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤
      ∫ _ in S, K := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const K) (ae_restrict_of_forall_mem hS fun α hα => ?_)
    dsimp only
    rw [norm_mul]
    exact mul_le_mul (hprime α hα) (square_model_sup Y H P hY1 hP2 hz α) (norm_nonneg _) (by
      dsimp [D]; positivity)
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  have hEq : (6 * P ^ 4 / Y) * K = 48 * D * Real.sqrt Y * P ^ (-3 : ℤ) := by
    dsimp [K]
    rw [show P ^ (-9 : ℤ) = (P ^ 9)⁻¹ by rw [zpow_neg, zpow_ofNat],
      show P ^ (-3 : ℤ) = (P ^ 3)⁻¹ by rw [zpow_neg, zpow_ofNat]]
    field_simp
    ring
  change (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤ _
  calc
    _ ≤ ∫ _ in S, K := hint
    _ = volume.real S * K := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (6 * P ^ 4 / Y) * K := mul_le_mul_of_nonneg_right hvol' hK
    _ = 48 * D * Real.sqrt Y * P ^ (-3 : ℤ) := hEq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)

/-- The sealed low-theta term D estimate follows from the corrected prime-character
discrepancy throughout the full prime window. -/
theorem termD_low_theta_of_window_defect
    (hdefect : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
          ‖Prep1121KLMajor.primeDefect χ X (windowY X ε) u v‖ ≤
            C * windowY X ε * Real.log X ^ (-(12 * B))) :
    type_of% @Task768e.leaf_termD_low_theta := by
  intro B hB ε hε hεhi η hη
  obtain ⟨C, T, hC, hT, hprime⟩ := inner_prime_correction_of_window_defect B ε hB hε
    (hdefect B hB ε hε hεhi)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Eq33RouteF.log_rpow_le_eventually (4 * B) (1 / 12) 1 (by norm_num) one_pos)
  refine ⟨C, max T S, hC, ?_⟩
  intro X H hX hlo _ hhi
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  let P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP4 : P ^ 4 ≤ X ^ (1 / 12 : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hL.le, mul_comm]
    simpa only [Nat.cast_ofNat, one_mul] using hS X ((le_max_right _ _).trans hX)
  have hBase : X ^ (7 / 18 : ℝ) ≤ windowY X ε ^ (2 / 3 + η) := by
    rw [windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le
      (by nlinarith [mul_nonneg hε.le hη.le])
  have hLength : X ^ (1 / 6 : ℝ) < H := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hP.le 4)
    change windowY X ε ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H at hlo
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hlo
    calc
      _ ≤ X ^ (1 / 6 : ℝ) * X ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_left hP4 (by positivity)
      _ = X ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ < X ^ (7 / 18 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
      _ ≤ _ := hBase.trans hlo
  exact hprime X H hXT hLength hhi

/-- Display 26 for the full prime window at epsilon five sixths.
The primes dividing a modulus contribute a separate finite error. -/
theorem inner_prime_correction_equal_window (B : ℝ) (hB : 0 < B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 / 6 : ℝ) < H → H ≤ X * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (X * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X X α - S1star X X H (Real.log X ^ B) α) *
            S2star X H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt X * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  have hY (X : ℝ) : windowY X (5 / 6) = X := by
    rw [windowY, show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  obtain ⟨C, T, hC, _, hchars⟩ := prime_defect_equal_window (12 * B) B (by positivity) hB
  have hgeneral := inner_prime_correction_of_window_defect B (5 / 6) hB (by norm_num)
    ⟨C, T, hC, by simpa only [hY, sub_self] using hchars⟩
  simpa only [hY] using hgeneral

/-- The fourth contribution has the shorter-residue mean-square saving under
the corrected prime-character estimate in the whole prime window. -/
theorem shorter_residue_inner_prime_mean_square_of_window_defect
    (A B ε : ℝ) (hA : 2 ≤ A) (hB : 6 * A ≤ B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6)
    (hdefect : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖Prep1121KLMajor.primeDefect χ X (windowY X ε) u v‖ ≤
          C * windowY X ε * Real.log X ^ (-(12 * B))) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H < windowY X ε ^ (3 / 4 : ℝ) →
        let Y := windowY X ε
        (∑ n ∈ intervalNumbers X H, ‖termD X Y H (Real.log X ^ B) n‖ ^ 2) ≤
          C * H * Y / Real.log X ^ (3 * A) := by
  obtain ⟨D, T, hD, _, hDarc⟩ :=
    inner_prime_correction_of_window_defect B ε (by linarith) hε hdefect
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (shorter_residue_discounted_window B ε hε)
  refine ⟨2 * D ^ 2, max (max T S) 3, by positivity,
    (show (2 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _), ?_⟩
  intro X H hX hlo hhi
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr
    (Real.exp_one_lt_three.le.trans hX3)
  have hL : 0 < Real.log X := by linarith
  let P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  let Y := windowY X ε
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0.le _
  have hHP : H ≤ Y * P ^ (-4 : ℤ) :=
    hhi.le.trans (hS X (((le_max_right _ _).trans (le_max_left _ _)).trans hX))
  have hH16 : X ^ (1 / 6 : ℝ) < H :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by linarith)).trans_lt hlo
  have hpower : (P ^ (-(1 / 4 : ℝ))) ^ 2 = Real.log X ^ (-B / 2) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hP.le, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hsum (n : ℕ) : ‖termD X Y H P n‖ ^ 2 ≤ D ^ 2 * Y / Real.log X ^ (3 * A) := by
    have h := (inner_prime_correction_norm_le X Y H P n).trans
      (hDarc X H (((le_max_left _ _).trans (le_max_left _ _)).trans hX) hH16 hHP)
    calc
      _ ≤ (D * Real.sqrt Y * P ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ = D ^ 2 * Y * Real.log X ^ (-B / 2) := by rw [mul_pow, mul_pow, Real.sq_sqrt hY0, hpower]
      _ ≤ D ^ 2 * Y * Real.log X ^ (-(3 * A)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
      _ = _ := by rw [Real.rpow_neg hL.le, div_eq_mul_inv]
  have hH1 : 1 ≤ H := (Real.one_le_rpow (by linarith) (by linarith : 0 ≤ 1 - ε)).trans hlo.le
  have hcard : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hX0.le]
    exact Task506aTask271a.interval_card_le hX0.le hH1
  calc
    _ ≤ ∑ _n ∈ intervalNumbers X H, D ^ 2 * Y / Real.log X ^ (3 * A) :=
      sum_le_sum fun n _ => hsum n
    _ = (intervalNumbers X H).card * (D ^ 2 * Y / Real.log X ^ (3 * A)) := by simp
    _ ≤ (2 * H) * (D ^ 2 * Y / Real.log X ^ (3 * A)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- The fourth contribution has the required mean-square saving on the shorter
equal-window residue with theta margin one twelfth. -/
theorem shorter_residue_inner_prime_mean_square_equal_window (A B : ℝ)
    (hA : 2 ≤ A) (hB : 6 * A ≤ B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 / 6 : ℝ) < H → H < X ^ (3 / 4 : ℝ) →
        (∑ n ∈ intervalNumbers X H, ‖termD X X H (Real.log X ^ B) n‖ ^ 2) ≤
          C * H * X / Real.log X ^ (3 * A) := by
  have hY (X : ℝ) : windowY X (5 / 6) = X := by
    rw [windowY, show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  have hB' : 0 < B := by linarith
  obtain ⟨C, T, hC, _, hchars⟩ :=
    prime_defect_equal_window (12 * B) B (by positivity) hB'
  have hgeneral := shorter_residue_inner_prime_mean_square_of_window_defect A B (5 / 6)
    hA hB (by norm_num) le_rfl ⟨C, T, hC, by simpa only [hY, sub_self] using hchars⟩
  simpa only [hY, show (1 - 5 / 6 : ℝ) = 1 / 6 by norm_num] using hgeneral

/-- The equal-window shorter major estimate follows from the two square terms. -/
theorem shorter_residue_major_mean_square_equal_window_of_square_terms
    (A : ℝ) (hA : 2 ≤ A)
    (hsquare : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ η : ℝ, 0 < η ∧ ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (1 / 6 : ℝ) < H → H < X ^ (2 / 3 + η) →
          let P := Real.log X ^ B
          (∑ n ∈ intervalNumbers X H, ‖termB X X H P n + termC X X H P n‖ ^ 2) ≤
            C * H * X / Real.log X ^ (3 * A)) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ η : ℝ, 0 < η ∧ ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (1 / 6 : ℝ) < H → H < X ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H, ‖majorError X X H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * X / Real.log X ^ (3 * A) := by
  have hY (X : ℝ) : windowY X (5 / 6) = X := by
    rw [windowY, show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  obtain ⟨Ba, hBa, ha⟩ := shorter_residue_inner_model_mean_square A hA
  obtain ⟨Bs, _, hs⟩ := hsquare
  refine ⟨max (max Ba Bs) (6 * A), hBa.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro B hB
  have hBpos : 0 < B := hBa.trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans hB)
  obtain ⟨Ca, Xa, hCa, _, ha⟩ := ha B (((le_max_left _ _).trans (le_max_left _ _)).trans hB)
    (5 / 6) (by norm_num) le_rfl
  obtain ⟨Cd, Xd, hCd, _, hd⟩ :=
    shorter_residue_inner_prime_mean_square_equal_window A B hA ((le_max_right _ _).trans hB)
  obtain ⟨η, hη, Cs, Xs, hCs, _, hs⟩ := hs B (((le_max_right _ _).trans (le_max_left _ _)).trans hB)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (shorter_residue_discounted_window B (5 / 6) (by norm_num))
  refine ⟨min η (1 / 12), lt_min hη (by norm_num), 4 * Ca + 4 * Cd + 2 * Cs,
    max (max Xa Xd) (max Xs (max T 3)), by positivity,
    (show (2 : ℝ) ≤ 3 by norm_num).trans (by simp), ?_⟩
  intro X H hX hlo hhi
  have hXa : Xa ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXd : Xd ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXs : Xs ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXT : T ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX3 : 3 ≤ X := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hH34 : H < X ^ (3 / 4 : ℝ) := hhi.trans_le
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right η (1 / 12)]))
  have hHθ : H < X ^ (2 / 3 + η) := hhi.trans_le
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left η (1 / 12)]))
  let P := Real.log X ^ B
  let f (n : ℕ) := termA X X H P n - series2 n P * (singInt X X P n : ℂ)
  let d (n : ℕ) := termD X X H P n
  let g (n : ℕ) := termB X X H P n + termC X X H P n
  have hdisc : H ≤ windowY X (5 / 6) * P ^ (-4 : ℤ) := by
    exact hH34.le.trans (by simpa only [hY, P] using hT X hXT)
  have hH : 0 < H := (Real.rpow_pos_of_pos (by linarith : 0 < X) _).trans hlo
  have hEq (n : ℕ) : majorError X X H P n = (f n + d n) + g n := by
    have he := Task768e.major_error_decomposition_pos hX3 hBpos hH hdisc n
    dsimp only at he
    rw [hY] at he
    simpa only [f, d, g, P, add_assoc, add_left_comm, add_comm] using he
  let M := H * X / Real.log X ^ (3 * A)
  have hfa : (∑ n ∈ intervalNumbers X H, ‖f n‖ ^ 2) ≤ Ca * M := by
    have hlo' : X ^ (1 - 5 / 6 : ℝ) < H := by
      simpa only [show (1 - 5 / 6 : ℝ) = 1 / 6 by norm_num] using hlo
    simpa only [f, P, M, hY, mul_div_assoc, ← mul_assoc] using
      ha X H hXa hlo' (by simpa only [hY] using hH34)
  have hda : (∑ n ∈ intervalNumbers X H, ‖d n‖ ^ 2) ≤ Cd * M := by
    simpa only [d, P, M, mul_div_assoc, ← mul_assoc] using hd X H hXd hlo hH34
  have hga : (∑ n ∈ intervalNumbers X H, ‖g n‖ ^ 2) ≤ Cs * M := by
    simpa only [g, P, M, mul_div_assoc, ← mul_assoc] using hs X H hXs hlo hHθ
  have hfd := (Task506aTask129b.mean_square_add (intervalNumbers X H) f d).trans
    (add_le_add (mul_le_mul_of_nonneg_left hfa (by norm_num))
      (mul_le_mul_of_nonneg_left hda (by norm_num)))
  change (∑ n ∈ intervalNumbers X H, ‖majorError X X H P n‖ ^ 2) ≤ _
  simp_rw [hEq]
  refine (Task506aTask129b.mean_square_add (intervalNumbers X H) (fun n => f n + d n) g).trans ?_
  calc
    _ ≤ 2 * (2 * (Ca * M) + 2 * (Cd * M)) + 2 * (Cs * M) :=
      add_le_add (mul_le_mul_of_nonneg_left hfd (by norm_num))
        (mul_le_mul_of_nonneg_left hga (by norm_num))
    _ = _ := by dsimp [M]; ring

section

open Filter Prep1121KLMajor
open scoped BigOperators
open private bipc_primeWindow_filter_eq_Ico bipc_zpow_log bipc_sum_Ico_norm_telescope from
  LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction

/-- Recenter shorter prime windows to cover every fixed larger prime window.
At the full endpoint use the maximal prime-counting estimate. -/
theorem prime_defect_wide_window_of_A12Corr (hshort : A12Corr)
    (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖primeDefect χ X (windowY X ε) u v‖ ≤ C * windowY X ε * Real.log X ^ (-A) := by
  classical
  rcases hεhi.eq_or_lt with he | he
  · subst ε
    have hY (X : ℝ) : windowY X (5 / 6) = X := by
      rw [windowY, show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    obtain ⟨C, X0, hC, _, hprime⟩ := prime_defect_equal_window A B hA hB
    exact ⟨C, X0, hC, by simpa only [hY, sub_self] using hprime⟩
  let δ := min ε (1 / 6 : ℝ)
  let β := 2 * B + A / 5 + 1
  let θ := 7 / 12 + δ / 2
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδlo : δ ≤ ε := min_le_left _ _
  have hδhi : δ ≤ 1 / 6 := min_le_right _ _
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  obtain ⟨C, T, hC, hprime⟩ := hshort β (by dsimp [β]; positivity) δ hδ (by linarith)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 1 - (7 / 12 + ε / 2) by linarith)).eventually_ge_atTop (4 : ℝ))
  refine ⟨4 * (C * (2 : ℝ) ^ A), max (max (2 * T) U) (Real.exp 12), by positivity, ?_⟩
  intro X hX q hq hqP χ u v hu huv hv
  have hXT : 2 * T ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXU : U ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXe : Real.exp 12 ≤ X := (le_max_right _ _).trans hX
  have hX0 := (Real.exp_pos 12).trans_le hXe
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (12 : ℝ)]
  let L := Real.log X
  have hL12 : 12 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 12) hXe
    simpa only [Real.log_exp] using h
  have hL : 0 < L := by linarith
  let Y := windowY X ε
  let Z := windowY X δ
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hZ0 : 0 < Z := Real.rpow_pos_of_pos hX0 _
  have hZY : Z ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hY4 : Y ≤ X / 4 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    calc
      _ ≤ Y * X ^ (1 - (7 / 12 + ε / 2)) := mul_le_mul_of_nonneg_left (hU X hXU) hY0.le
      _ = X := by
        dsimp only [Y, windowY]
        rw [← Real.rpow_add hX0, show 7 / 12 + ε / 2 + (1 - (7 / 12 + ε / 2)) = 1 by ring,
          Real.rpow_one]
  let l := (3 / 4 : ℝ) * Z
  let M := (C * (2 : ℝ) ^ A) * Z * L ^ (-A)
  let N := ⌈(v - u) / l⌉₊
  let c (m : ℕ) : ℂ := (if m.Prime then χ m else 0) -
    (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)
  have hl : 0 < l := by dsimp [l]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : v - u ≤ (N : ℝ) * l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hn' : (N : ℝ) * l ≤ 2 * Y := by
    have hN := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr huv) hl.le)
    have htop : (N : ℝ) * l ≤ v - u + l := calc
      _ ≤ ((v - u) / l + 1) * l := mul_le_mul_of_nonneg_right hN.le hl.le
      _ = _ := by field_simp
    dsimp only [l] at htop ⊢
    change X - Y ≤ u at hu
    linarith
  have hlocal : ∀ {a b : ℝ}, X - Y ≤ a → a ≤ b → b ≤ v → b - a ≤ l →
      ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤ M := by
    intro a b ha hab hbv hlen
    have hbX : (3 / 4 : ℝ) * X ≤ b := by linarith
    have hb0 : 0 < b := by linarith
    have hb1 : 1 ≤ b := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have hbhi : b ≤ X := hbv.trans hv
    have hbT : T ≤ b := by linarith
    let d := Real.log b
    have hratio : X / b ≤ 4 / 3 := (div_le_iff₀ hb0).mpr (by linarith)
    have hlogGap := Real.log_le_sub_one_of_pos (div_pos hX0 hb0)
    rw [Real.log_div hX0.ne' hb0.ne'] at hlogGap
    have hd2 : 2 ≤ d := by dsimp [L] at hL12; dsimp [d]; linarith
    have hd0 : 0 < d := by linarith
    have hLd : L ≤ 2 * d := by dsimp [L, d]; linarith
    have hlogPow : L ^ B ≤ d ^ (2 * B) := calc
      _ ≤ (2 * d) ^ B := Real.rpow_le_rpow hL.le hLd hB.le
      _ = (2 : ℝ) ^ B * d ^ B := Real.mul_rpow (by norm_num) hd0.le
      _ ≤ d ^ B * d ^ B := by gcongr
      _ = _ := by rw [← Real.rpow_add hd0, show B + B = 2 * B by ring]
    have hq' : (q : ℝ) ≤ d ^ β := hqP.trans (hlogPow.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [β]; linarith)))
    have hZb : l ≤ windowY b δ := calc
      _ ≤ (3 / 4 : ℝ) ^ θ * X ^ θ := by
        dsimp only [l]
        change (3 / 4 : ℝ) * X ^ θ ≤ _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hθ1
      _ = ((3 / 4 : ℝ) * X) ^ θ := (Real.mul_rpow (by norm_num) hX0.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hbX hθ0
    have hcover : b - windowY b δ ≤ a := by linarith
    have hbY : 0 ≤ b - windowY b δ := sub_nonneg.mpr (by
      simpa only [windowY, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb1 hθ1)
    have hshort' := hprime b hbT q hq hq' χ a b hcover hab le_rfl
    rw [primeDefect, bipc_primeWindow_filter_eq_Ico b (windowY b δ) a b hbY hcover le_rfl]
      at hshort'
    change ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤ C * windowY b δ * (d ^ β) ^ (-5 : ℤ) at hshort'
    rw [bipc_zpow_log d β hd0.le, show -5 * β = -(5 * β) by ring] at hshort'
    have hLogPow : L ^ A ≤ (2 : ℝ) ^ A * d ^ A := calc
      _ ≤ (2 * d) ^ A := Real.rpow_le_rpow hL.le hLd hA.le
      _ = _ := Real.mul_rpow (by norm_num) hd0.le
    have hdecay : d ^ (-(5 * β)) ≤ (2 : ℝ) ^ A * L ^ (-A) := calc
      _ ≤ d ^ (-A) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [β]; linarith)
      _ ≤ _ := by
        rw [Real.rpow_neg hd0.le, Real.rpow_neg hL.le, ← one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hd0 _) (Real.rpow_pos_of_pos hL _)).mpr
          (by simpa only [one_mul] using hLogPow)
    have hZb' : windowY b δ ≤ Z := Real.rpow_le_rpow hb0.le hbhi hθ0
    calc
      _ ≤ _ := hshort'
      _ ≤ C * Z * ((2 : ℝ) ^ A * L ^ (-A)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZb' hC.le) hdecay (by positivity) (by positivity)
      _ = M := by dsimp [M]; ring
  rw [primeDefect, bipc_primeWindow_filter_eq_Ico X Y u v (by linarith) hu hv]
  change ‖∑ n ∈ Finset.Ico ⌈u⌉₊ ⌈v⌉₊, c n‖ ≤ _
  calc
    _ ≤ (N : ℝ) * M :=
      bipc_sum_Ico_norm_telescope c (X - Y) v l M hl hM hlocal N u hu huv hn
    _ = ((4 / 3 : ℝ) * (C * (2 : ℝ) ^ A) * L ^ (-A)) * (N * l) := by dsimp [M, l]; ring
    _ ≤ ((4 / 3 : ℝ) * (C * (2 : ℝ) ^ A) * L ^ (-A)) * (2 * Y) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ ≤ 4 * (C * (2 : ℝ) ^ A) * Y * L ^ (-A) := by
      have h := mul_nonneg (show 0 ≤ C * (2 : ℝ) ^ A * L ^ (-A) by positivity) hY0.le
      linarith only [h]

/-- Display 26 on the full sealed low-theta range from the standard corrected
short-interval hypothesis. -/
theorem termD_low_theta_of_A12Corr (hshort : A12Corr) : type_of% @Task768e.leaf_termD_low_theta := by
  apply termD_low_theta_of_window_defect
  intro B hB ε hε hεhi
  exact prime_defect_wide_window_of_A12Corr hshort (12 * B) B ε (by positivity) hB hε hεhi

/-- The exact shorter major mean square follows from the joint square-term
estimate and the standard corrected short prime-character hypothesis. -/
theorem shorter_residue_major_mean_square_of_square_terms_of_A12Corr
    (A : ℝ) (hA : 2 ≤ A) (hshort : A12Corr)
    (hsquare : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          let Y := windowY X ε
          let P := Real.log X ^ B
          (∑ n ∈ intervalNumbers X H, ‖BlockSplit628.termB X Y H P n +
              BlockSplit628.termC X Y H P n‖ ^ 2) ≤
            C * H * Y / Real.log X ^ (3 * A)) :
    type_of% (Task768r.leaf_low_H_residue_major_mean_square A hA) := by
  apply shorter_residue_major_mean_square_of_other_terms A hA
  obtain ⟨Bs, hBs, hs⟩ := hsquare
  refine ⟨max Bs (6 * A), hBs.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hlo hhi
  have hB6 : 6 * A ≤ B := (le_max_right _ _).trans hB
  have hε : 0 < ε := by linarith
  obtain ⟨η, hη, Cs, Xs, hCs, hXs, hs⟩ := hs B ((le_max_left _ _).trans hB) ε hlo hhi
  obtain ⟨Cd, Xd, hCd, hXd, hd⟩ := shorter_residue_inner_prime_mean_square_of_window_defect
    A B ε hA hB6 hε hhi (prime_defect_wide_window_of_A12Corr hshort (12 * B) B ε
      (by linarith) (by linarith) hε hhi)
  refine ⟨min η (1 / 12), lt_min hη (by norm_num), 2 * Cs + 2 * Cd,
    max Xs Xd, by positivity, hXs.trans (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY h718 hshortH hθ
  have hXd' : Xd ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith [hXd.trans hXd']
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hH34 : H < Y ^ (3 / 4 : ℝ) := hθ.trans_le
    (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_right η (1 / 12)]))
  have hHθ : H < Y ^ (2 / 3 + η) := hθ.trans_le
    (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_left η (1 / 12)]))
  have hs' := hs X H ((le_max_left _ _).trans hX) hlow hHX hHY h718 hshortH hHθ
  have hd' := hd X H hXd' hlow hH34
  let f (n : ℕ) := BlockSplit628.termB X Y H P n + BlockSplit628.termC X Y H P n
  let d (n : ℕ) := BlockSplit628.termD X Y H P n
  change (∑ n ∈ intervalNumbers X H, ‖f n + d n‖ ^ 2) ≤ _
  refine (Task506aTask129b.mean_square_add (intervalNumbers X H) f d).trans ?_
  calc
    _ ≤ 2 * (Cs * H * Y / Real.log X ^ (3 * A)) +
        2 * (Cd * H * Y / Real.log X ^ (3 * A)) :=
      add_le_add (mul_le_mul_of_nonneg_left hs' (by norm_num))
        (mul_le_mul_of_nonneg_left hd' (by norm_num))
    _ = _ := by ring

end

end LeanLab.KumchevLiu2007.Task889

import LeanLab.KumchevLiu2007.SPLIT_P09_principal_one_width

/-!
Split leaves for the principal distinct semiprime one-width energy bound.
The centered coefficient is the distinct semiprime indicator with the smooth
model subtracted. The leaves bound the low and the middle frequency band
energies of the weight part and of the model part separately; the assembly
combines them by Mellin windowing at the enlarged cutoff.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Step 1 of the split proof. The low frequency band on the weight
side: for sufficiently large X, with Y = windowY X ε and P = (log X) ^ B,
the mean square of the Dirichlet polynomial of the distinct semiprime
indicator over frequencies of absolute value at most P to the 64 is at most
one quarter of Y times P to the minus 4. -/
theorem leaf_P09_principal_low_weight (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Step 2 of the split proof. The low frequency band on the model
side: for sufficiently large X, with Y = windowY X ε, P = (log X) ^ B and
the smooth model coefficient built from f2Weight at the cutoff
Task506b.z0 X B ε, the mean square of the model Dirichlet polynomial over
frequencies of absolute value at most P to the 64 is at most one quarter of
Y times P to the minus 4. -/
theorem leaf_P09_principal_low_model (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Step 3 of the split proof. The middle frequency band on the
weight side, the hard step: for sufficiently large X, with Y = windowY X ε,
P = (log X) ^ B and the enlarged cutoff
T' = highCutoff Y P * P ^ 2, the mean square of the distinct semiprime
indicator Dirichlet polynomial over frequencies in Icc (-T') T' outside the
low band Icc (-P^64) (P^64) is at most one quarter of Y times P to the
minus 4. -/
theorem leaf_P09_principal_middle_weight (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-(highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2))
                  (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2) \
                Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Step 4 of the split proof. The middle frequency band on the model
side: for sufficiently large X, with Y = windowY X ε, P = (log X) ^ B, the
smooth model coefficient built from f2Weight at the cutoff Task506b.z0 X B ε
and the enlarged cutoff T' = highCutoff Y P * P ^ 2, the mean square of the
model Dirichlet polynomial over frequencies in Icc (-T') T' outside the low
band Icc (-P^64) (P^64) is at most one quarter of Y times P to the minus 4.
This is the summation by parts step for the smooth coefficient. -/
theorem leaf_P09_principal_middle_model (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-(highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2))
                  (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2) \
                Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

private theorem continuous_norm_sq_logPolynomial {S : Finset ℕ} {c : ℕ → ℂ} :
    Continuous fun t : ℝ => ‖logPolynomial S c t‖ ^ 2 := by
  unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
  fun_prop

private theorem logPolynomial_sub (S : Finset ℕ) (w g : ℕ → ℂ) (t : ℝ) :
    logPolynomial S (fun m => w m - g m) t =
      logPolynomial S w t - logPolynomial S g t := by
  unfold logPolynomial
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun m _ => sub_mul (w m) (g m) _)

private theorem norm_sub_sq_le (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h3 := pow_le_pow_left₀ (norm_nonneg (a - b)) h1 2
  linarith

/-- The assembly of the split. The centered coefficient splits into the
weight part minus the model part; the low and middle band mean squares are
controlled by the four leaves above; the Mellin window at the enlarged
cutoff brings the bound to the relative square energy at the single
relative width equal to exp of one over the cutoff minus one. -/
theorem leaf_P09_principal_one_width_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      relativeSquareEnergy Y (Real.exp (1 / T) - 1)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
        K * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  obtain ⟨XM, hmodel⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  have hPge1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X0a, hX0⟩ := Filter.eventually_atTop.mp
    ((leaf_tail_budget B ε hB hε).and
      ((blockSquareWidth_eventually B ε hB hε).and
        (hPge1.and
          ((leaf_P09_principal_low_weight B ε hB hε hε').and
            ((leaf_P09_principal_low_model B ε hB hε hε').and
              ((leaf_P09_principal_middle_weight B ε hB hε hε').and
                (leaf_P09_principal_middle_model B ε hB hε hε')))))))
  refine ⟨32 + 8 * D, max X0a XM, by positivity, ?_⟩
  intro X hX
  have hXa : X0a ≤ X := (le_max_left X0a XM).trans hX
  have hXm : XM ≤ X := (le_max_right X0a XM).trans hX
  obtain ⟨⟨hY, hPpos, hT1, _⟩, ⟨⟨_, hP4Y, _⟩, ⟨hP1, ⟨hloww, ⟨hlowm, ⟨hmidw, hmidmm⟩⟩⟩⟩⟩⟩ :=
    hX0 X hXa
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let T' := T * P ^ 2
  let δ := Real.exp (1 / T) - 1
  let w : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
  let g : ℕ → ℂ := fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
      1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let c : ℕ → ℂ := fun m => w m - g m
  let F : ℝ → ℝ := fun t => ‖logPolynomial (squareWindow Y) c t‖ ^ 2
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hT'1 : 1 ≤ T' := by
    have hP2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
    dsimp [T']
    nlinarith
  have hT'0 : 0 < T' := zero_lt_one.trans_le hT'1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hδle : δ ≤ 2 / T := by
    have h1T : 0 < 1 / T := by positivity
    have h1Tle : 1 / T ≤ 1 := (div_le_one hT0).mpr hT1
    have habs : |1 / T| ≤ 1 := by rwa [abs_of_pos h1T]
    have h := Real.abs_exp_sub_one_le habs
    rw [abs_of_pos h1T] at h
    calc δ ≤ |δ| := le_abs_self _
      _ ≤ 2 * (1 / T) := h
      _ = 2 / T := by ring
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4 := by
    intro m hm
    have hw : ‖w m‖ ≤ 1 := by
      show ‖(if IsSquare m then (0 : ℂ) else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    have hg : ‖g m‖ ≤ 3 := hmodel X hXm m hm
    dsimp only [c]
    exact (norm_sub_le _ _).trans (by linarith)
  let s := Icc (-T') T'
  let low := Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hcont : Continuous F := by
    unfold F logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hIs : IntegrableOn F s := hcont.integrableOn_Icc
  have hIlow : IntegrableOn F low := hcont.integrableOn_Icc
  have hcontw : Continuous fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2 :=
    continuous_norm_sq_logPolynomial
  have hcontm : Continuous fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2 :=
    continuous_norm_sq_logPolynomial
  have hIntWw : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2) low :=
    hcontw.integrableOn_Icc
  have hIntWm : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2) low :=
    hcontm.integrableOn_Icc
  have hIntWs : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2) s :=
    hcontw.integrableOn_Icc
  have hIntMs : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2) s :=
    hcontm.integrableOn_Icc
  have hms : MeasurableSet (s \ low) := measurableSet_Icc.diff measurableSet_Icc
  have hIntWd : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2) (s \ low) :=
    hIntWs.mono_set Set.sdiff_subset
  have hIntMd : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2) (s \ low) :=
    hIntMs.mono_set Set.sdiff_subset
  have hIntFd : IntegrableOn F (s \ low) := hIs.mono_set Set.sdiff_subset
  have hpt : ∀ t : ℝ, F t ≤ 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
      ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := by
    intro t
    have hdecomp : logPolynomial (squareWindow Y) c t =
        logPolynomial (squareWindow Y) w t - logPolynomial (squareWindow Y) g t := by
      have hc' : c = fun m => w m - g m := rfl
      rw [hc']
      exact logPolynomial_sub _ _ _ _
    rw [show F t = ‖logPolynomial (squareWindow Y) c t‖ ^ 2 from rfl, hdecomp]
    exact norm_sub_sq_le _ _
  have hlowF : (∫ t in low, F t) ≤ Y * P ^ (-4 : ℤ) := by
    have hmono : (∫ t in low, F t) ≤ ∫ t in low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
        ‖logPolynomial (squareWindow Y) g t‖ ^ 2) :=
      setIntegral_mono_on hIlow ((hIntWw.add hIntWm).const_mul 2) measurableSet_Icc
        (fun t _ => hpt t)
    have hsum : (∫ t in low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
          ‖logPolynomial (squareWindow Y) g t‖ ^ 2)) =
        2 * ((∫ t in low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
          ∫ t in low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := by
      rw [integral_const_mul, integral_add hIntWw hIntWm]
    rw [hsum] at hmono
    calc (∫ t in low, F t) ≤ 2 * ((∫ t in low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
            ∫ t in low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := hmono
      _ ≤ 2 * ((Y / 4) * P ^ (-4 : ℤ) + (Y / 4) * P ^ (-4 : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add hloww hlowm
      _ = Y * P ^ (-4 : ℤ) := by ring
  have hmidF : (∫ t in s \ low, F t) ≤ Y * P ^ (-4 : ℤ) := by
    have hmono : (∫ t in s \ low, F t) ≤ ∫ t in s \ low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
        ‖logPolynomial (squareWindow Y) g t‖ ^ 2) :=
      setIntegral_mono_on hIntFd ((hIntWd.add hIntMd).const_mul 2) hms
        (fun t _ => hpt t)
    have hsum : (∫ t in s \ low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
          ‖logPolynomial (squareWindow Y) g t‖ ^ 2)) =
        2 * ((∫ t in s \ low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
          ∫ t in s \ low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := by
      rw [integral_const_mul, integral_add hIntWd hIntMd]
    rw [hsum] at hmono
    calc (∫ t in s \ low, F t) ≤ 2 * ((∫ t in s \ low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
            ∫ t in s \ low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := hmono
      _ ≤ 2 * ((Y / 4) * P ^ (-4 : ℤ) + (Y / 4) * P ^ (-4 : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add hmidw hmidmm
      _ = Y * P ^ (-4 : ℤ) := by ring
  have hmeas : MeasurableSet (s ∩ low) := measurableSet_Icc.inter measurableSet_Icc
  have hpart := setIntegral_sdiff hmeas hIs (inter_subset_left : s ∩ low ⊆ s)
  have hset : s \ (s ∩ low) = s \ low := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hset] at hpart
  have hinter : (∫ t in s ∩ low, F t) ≤ ∫ t in low, F t :=
    setIntegral_mono_set hIlow (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)
  have hband : (∫ t in s, F t) ≤ 2 * Y * P ^ (-4 : ℤ) := by linarith
  have hcentral : 4 * Y * (δ ^ 2 * ∫ t in s, F t) ≤
      32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    have hδsq : δ ^ 2 ≤ (2 / T) ^ 2 := pow_le_pow_left₀ hδ.le hδle 2
    have hint_nn : 0 ≤ ∫ t in s, F t := setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
    calc 4 * Y * (δ ^ 2 * ∫ t in s, F t)
        ≤ 4 * Y * ((2 / T) ^ 2 * (2 * Y * P ^ (-4 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hδsq hband hint_nn (by positivity)
      _ = 32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring
  have hratio : Real.sqrt Y / T' = Y ^ (1 / 8 : ℝ) / P ^ 4 := by
    have hM0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
    have hH0 : 0 < Y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hY0 _
    dsimp [T', T, highCutoff]
    field_simp [hM0.ne', hH0.ne', hPpos.ne']
  have hratio_ge1 : 1 ≤ Real.sqrt Y / T' := by
    rw [hratio, one_le_div (pow_pos hPpos 4)]
    exact hP4Y.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))
  have hratio_sq : Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2 ≤
      2 * (Real.sqrt Y / T') ^ 2 := by
    have h1 : Real.sqrt Y / T' ≤ (Real.sqrt Y / T') ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hratio_ge1 (show (1 : ℕ) ≤ 2 by norm_num)
    linarith
  have htail_scale : Y * (Real.sqrt Y / T') ^ 2 = (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    dsimp [T']
    rw [zpow_neg, zpow_ofNat, div_pow, mul_pow, Real.sq_sqrt hY0.le]
    field_simp [hT0.ne', hPpos.ne']
  have htail_bound : 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) ≤
      8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    have hlast := htail Y T' hY hT'1 c hc
    calc 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2)
        ≤ 4 * Y * (D * (Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2)) :=
          mul_le_mul_of_nonneg_left hlast (by positivity)
      _ ≤ 4 * Y * (D * (2 * (Real.sqrt Y / T') ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_sq hD.le) (by positivity)
      _ = 8 * D * (Y * (Real.sqrt Y / T') ^ 2) := by ring
      _ = 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by rw [htail_scale]; ring
  change relativeSquareEnergy Y δ c ≤ (32 + 8 * D) * (Y / T) ^ 2 * P ^ (-4 : ℤ)
  calc relativeSquareEnergy Y δ c
      ≤ 4 * Y * (δ ^ 2 * (∫ t in s, F t) + ∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) :=
        leaf_mellin_window hY0 hT'0 hδ c
    _ = 4 * Y * (δ ^ 2 * (∫ t in s, F t)) +
        4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) := by ring
    _ ≤ 32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) + 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) :=
        add_le_add hcentral htail_bound
    _ = (32 + 8 * D) * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

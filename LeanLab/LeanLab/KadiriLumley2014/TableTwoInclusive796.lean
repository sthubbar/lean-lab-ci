/-
P0059 arXiv 1407.7902v1, page 2 display 2.1, page 9 display 2.64 and page 13 Table 2.
The Table 2 caption includes the threshold. AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
import LeanLab.KadiriLumley2014.Corollary

namespace LeanLab.KadiriLumley2014.TableTwoInclusive796

open Real Set MeasureTheory
open Task64 Task92 Task259

/-- Page 13 Table 2, including equality at the row threshold.
CONDITIONAL ON the actual endpoint budget, Costa Pereira and Montgomery Vaughan. -/
theorem row_at_or_above_threshold (hC : CostaEstimate)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    {r : PrintedRow} (hr : r ∈ tableTwo) {x : ℝ} (hx : r.threshold ≤ x)
    (hE : (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r))) :
    ∃ p : ℕ, p.Prime ∧ (1 - 1 / (r.gapDenom : ℝ)) * x < p ∧ (p : ℝ) < x := by
  obtain ⟨a, ha, hD⟩ := tableTwo_rounding_consistent hr
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hδ1 : (r.deltaQ : ℝ) ≤ 0.0001 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.1
    norm_num at h ⊢
    exact h
  have hu : (0 : ℝ) < r.uQ := by
    have h : (1 / 10 ^ 12 : ℝ) ≤ r.uQ := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
      norm_num at hc ⊢
      exact hc
    exact (by norm_num : (0 : ℝ) < 1 / 10 ^ 12).trans_le h
  have hu1 : (r.uQ : ℝ) ≤ 0.0001 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2
    norm_num at h ⊢
    exact h
  have hrow := (tableTwo_rounding_arithmetic r hr).1
  have haQ : (0 : ℝ) ≤ r.aQ := by exact_mod_cast hrow.2.2.2.1
  have hb : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hrow.2.2.2.2.1
    push_cast at h
    exact h
  have ha0 := haQ.trans ha.1
  have ha2 := ha.2.trans hb
  have hxbase := (tableTwo_threshold_ge_base hr).trans hx
  have hx0 : 0 ≤ x := (show (0 : ℝ) ≤ evenBase by norm_num [evenBase]).trans hxbase
  let B : ℝ := 1 + (r.deltaQ : ℝ) * (1 - a)
  have hB : 0 < B := by
    have hn := mul_nonneg hδ.le (show 0 ≤ 1 - a by linarith)
    dsimp [B]
    linarith
  have hscale := mul_pos (Real.exp_pos (r.uQ : ℝ)) hB
  let X := x / (Real.exp r.uQ * B)
  have hX0 : 0 ≤ X := div_nonneg hx0 hscale.le
  have htop : Real.exp r.uQ * (X * B) = x := by
    calc
      _ = X * (Real.exp r.uQ * B) := by ring
      _ = x := div_mul_cancel₀ _ hscale.ne'
  have hYX : rowEndpointX r ≤ X := by
    apply div_le_div₀ hx0 hx hscale
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    dsimp [B]
    nlinarith [mul_nonneg hδ.le ha0]
  have hw : r.threshold < Real.exp r.uQ * ((X + Real.exp 38) * B) := by
    rw [add_mul, mul_add, htop]
    exact hx.trans_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨hY38, _, hYgap⟩ := rowEndpointX_domain hr ha (by linarith) hw
  have hX38 := hY38.trans hYX
  have hXpos := (Real.exp_pos 38).trans_le hX38
  have hgap : 1 < X * (Real.exp r.uQ - 1) := by
    exact hYgap.trans_le (mul_le_mul_of_nonneg_right hYX (sub_nonneg.mpr (Real.one_le_exp hu.le)))
  have hm := (tableTwo_parameters r hr).1
  have hbgt := zero_budget_of_endpoint (show 0 < r.m by omega) hδ hu ha0 ha.2 hb hY38 hYX hYgap hE
  have htail : tailThetaIntegral r.m r.deltaQ r.uQ X a ≤ tailCoefficient r.deltaQ r.uQ X * tailMass r.m a :=
    tail_bound_of_pointwise r.m hδ.le hX0 ha0 ha2 (fun t ht =>
      BrunTitchmarshMV.brun_titchmarsh_pointwise_of_MV hMV hδ.le hδ1 hu hu1 hX38 hgap ht)
  have hpsi := (smoothed_explicit_lower hm hδ hδ1 hu hu1 hX38).2
  have hmargin : (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt X +
      tailCoefficient r.deltaQ r.uQ X * tailMass r.m a /
        (∫ t in (0 : ℝ)..1, weight r.m t) < psiAverage r.m r.deltaQ r.uQ X := by
    linarith
  have hpos := central_positive_of_psi_margin hC r.m hδ.le hδ1 hu.le hu1 hX38 ha0 ha2 htail hmargin
  obtain ⟨p, hp, hlo, hhi⟩ := prime_of_smoothing hδ hu.le hXpos ha0 ha2 hpos
  have hlow := lower_endpoint_identity (X := X) hB.ne' hD
  change Real.exp r.uQ * (X * B) > (p : ℝ) at hhi
  change (1 - 1 / (r.gapDenom : ℝ)) * (Real.exp r.uQ * (X * B)) = X * (1 + (r.deltaQ : ℝ) * a) at hlow
  rw [htop] at hhi hlow
  exact ⟨p, hp, by rwa [hlow], hhi⟩

/-- Page 6 Theorem 2.4 part a and page 11 Theorem 3.2 part a.
The positive ordinate, open strip verification is equivalent to VerifiedHeight. -/
theorem verified_height_iff_open_strip {H : ℝ} :
    VerifiedHeight H ↔ ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      0 < z.im → z.im ≤ H → z.re = 1 / 2 := by
  constructor
  · intro h z hz ha hb hc hg
    exact h z hz ha.le hb.le hc.le hg
  · intro h z hz ha hb hc hg
    have hb' : z.re < 1 := lt_of_not_ge (fun h1 => riemannZeta_ne_zero_of_one_le_re h1 hz)
    have ha' : 0 < z.re := by
      by_contra! h0
      by_cases him : z.im = 0
      · have hre := le_antisymm h0 ha
        have hz0 : z = 0 := Complex.ext (by simpa using hre) (by simpa using him)
        rw [hz0, riemannZeta_zero] at hz
        norm_num at hz
      · exact LeanLab.PNTPort.ZetaZeros.zeta_ne_zero_of_re_nonpos h0 him hz
    have him := stripZero_im_ne_zero ⟨z, hz, ha', hb'⟩
    exact h z hz ha' hb' (lt_of_le_of_ne hc him.symm) hg

/-- Page 13 Table 2 with its inclusive threshold and both prime endpoints strict.
CONDITIONAL ON Dusart's theta estimate, Montgomery and Vaughan's short interval
bound, and Theorem 3.2 parts a, c and d. -/
theorem table_two_at_or_above_of_inputs
    (hDus : ∀ t : ℝ, 122568683 ≤ t → |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hHeight : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      0 < z.im → z.im ≤ 30610000000 → z.re = 1 / 2)
    (hRegion : ZeroFreeRegion 5.69693)
    (hRosser : RosserCountBound) {r : PrintedRow} (hr : r ∈ tableTwo) {x : ℝ} (hx : r.threshold ≤ x) :
    ∃ p : ℕ, p.Prime ∧ (1 - 1 / (r.gapDenom : ℝ)) * x < p ∧ (p : ℝ) < x :=
  row_at_or_above_threshold (CostaSplit.costa_of_dusart hDus) hMV hr hx
    (Task796.table_endpoint_budget_of_original_verifications hr (verified_height_iff_open_strip.mpr hHeight) hRegion hRosser)

/-- Page 1 Theorem 1.1 for every printed row of Table 2.
CONDITIONAL ON Dusart, Montgomery and Vaughan, Platt, Kadiri and Rosser. -/
theorem table_two_intervals_of_inputs
    (hDus : ∀ t : ℝ, 122568683 ≤ t → |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hHeight : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      0 < z.im → z.im ≤ 30610000000 → z.re = 1 / 2)
    (hRegion : ZeroFreeRegion 5.69693)
    (hRosser : RosserCountBound) : TableTwoIntervals := by
  intro r hr x hx
  exact table_two_at_or_above_of_inputs hDus hMV hHeight hRegion hRosser hr hx.le

/-- Page 2 Corollary 1.2 and the ladder on page 13. CONDITIONAL ON the even
verification through 4 times 10 to the power 18 and the five published
prime-interval inputs. -/
theorem corollary1_2_of_original_verifications (hEven : EvenGoldbachUpTo (4 * 10 ^ 18))
    (hDus : ∀ t : ℝ, 122568683 ≤ t → |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hHeight : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      0 < z.im → z.im ≤ 30610000000 → z.re = 1 / 2)
    (hRegion : ZeroFreeRegion 5.69693)
    (hRosser : RosserCountBound) :
    ∀ n : ℕ, Odd n → 5 < n → n < 1966196911 * (4 * 10 ^ 18) → IsTernarySum n := by
  have hRows := table_two_intervals_of_inputs hDus hMV hHeight hRegion hRosser
  have h0 := hRows ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ (by decide +kernel)
  have h60 := hRows ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ row60_mem
  have hfirst : KLRow (4 * 10 ^ 18) 36082898 := by
    convert h0 using 1
    norm_num [PrintedRow.threshold, evenBase]
  exact corollary1_2_of hfirst (by simpa [PrintedRow.threshold] using h60) hEven

end LeanLab.KadiriLumley2014.TableTwoInclusive796

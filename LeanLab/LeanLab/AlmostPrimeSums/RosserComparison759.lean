/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
The discrete stopping comparison for both original Rosser main sums.
-/
import LeanLab.AlmostPrimeSums.RosserProfile759
import LeanLab.AlmostPrimeSums.RosserStopping759

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.RosserRecursion759

open Finset Real Set Filter MeasureTheory BoundingSieve
open LeanLab.AlmostPrimeSums.RosserDelay759
open scoped Topology

/-- The density charge at the sixth root cutoff is smaller than any
fixed fraction of the logarithmic error. This is the cutoff scale
in the partial summation behind BJS p. 11 equation 34. -/
theorem rosser_cutoff_density759 (K M η : ℝ) (hη : 0 < η) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      K / (L / (2 * L ^ (1 / 6 : ℝ))) * M ≤ η * L ^ (-(1 / 3 : ℝ)) := by
  have hlim : Tendsto (fun L : ℝ => (2 * K * M) * L ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * K * M)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (hlim.eventually_le_const hη)
  refine ⟨max 1 L₁, le_max_left _ _, ?_⟩
  intro L hL
  have hp : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hreal : L ^ (1 / 6 : ℝ) / L = L ^ (-(1 / 2 : ℝ)) * L ^ (-(1 / 3 : ℝ)) := by
    conv_lhs => rhs; rw [← rpow_one L]
    rw [← rpow_sub hp, ← rpow_add hp]
    norm_num
  have he : K / (L / (2 * L ^ (1 / 6 : ℝ))) * M =
      ((2 * K * M) * L ^ (-(1 / 2 : ℝ))) * L ^ (-(1 / 3 : ℝ)) := by
    calc
      _ = (2 * K * M) * (L ^ (1 / 6 : ℝ) / L) := by
        rw [div_div_eq_mul_div]
        ring
      _ = _ := by rw [hreal]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (hL₁ L ((le_max_right _ _).trans hL)) (rpow_nonneg hp.le _)

/-- A strict kernel contraction leaves room for the small prime sum
and both density charges. This is scalar bookkeeping for the
discrete comparison in BJS p. 11 equation 34. -/
theorem rosser_step_error_budget759 (V δ M W R H E small : ℝ)
    (hV : 0 ≤ V) (hδ : 0 ≤ δ) (hM : 1 ≤ M) (hW : 0 ≤ W)
    (hE : 0 ≤ E) (hR : R ≤ M * W) (hH : H ≤ M * (1 + E) * W)
    (hδE : δ * M ≤ E / 100000) (hδone : δ * M ≤ 1 / 100000)
    (hsmall : small ≤ (V * (E * W)) / 100000) :
    small + V * (δ * H + (1 + δ) * (R + (9999 / 10000 : ℝ) * E * W)) ≤
      V * (R + (19999 / 20000 : ℝ) * E * W) := by
  have hδR : δ * R ≤ (E * W) / 100000 := by
    calc
      _ ≤ (δ * M) * W := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hR hδ
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hδE hW
  have hδH : δ * H ≤ 2 * (E * W) / 100000 := by
    have h01 := mul_le_mul_of_nonneg_right hδone hE
    have h02 := mul_le_mul_of_nonneg_right (add_le_add hδE h01) hW
    calc
      _ ≤ ((δ * M) + (δ * M) * E) * W := by
        convert mul_le_mul_of_nonneg_left hH hδ using 1; ring
      _ ≤ _ := by linarith only [h02]
  have hδq : δ * ((9999 / 10000 : ℝ) * E * W) ≤ (E * W) / 100000 := by
    have hh : δ ≤ 1 / 100000 :=
      (le_mul_of_one_le_right hδ hM).trans hδone
    have ha := mul_le_mul_of_nonneg_right hh (mul_nonneg hE hW)
    calc
      _ ≤ δ * (E * W) := by
        apply mul_le_mul_of_nonneg_left _ hδ
        rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hE hW) (by norm_num)
      _ ≤ _ := by linarith only [ha]
  have hinner : δ * H + (1 + δ) * (R + (9999 / 10000 : ℝ) * E * W) ≤
      R + (19999 / 20000 : ℝ) * E * W - (E * W) / 100000 := by
    linarith only [hδR, hδH, hδq]
  linarith only [mul_le_mul_of_nonneg_left hinner hV, hsmall]

/-- The alternating residuals of the dimension one sieve profiles.
The signs are those in Iwaniec p. 172 equation 1.9. -/
noncomputable def jrResidual759 (b : Bool) (u : ℝ) : ℝ :=
  if b then jr1965F u - 1 else 1 - jr1965f u

/-- The two parity weights in the moving log level comparison.
Derived from BJS p. 5 equation 7 and p. 12 equation 39. -/
noncomputable def jrWeight759 (b : Bool) (u : ℝ) : ℝ :=
  if b then upperLogWeight759 u else lowerLogWeight759 u

/-- The child majorant in the prime recursion after extracting the
parent log level. Derived from BJS p. 11 equation 34. -/
noncomputable def jrChild759 (b : Bool) (E t : ℝ) : ℝ :=
  jrResidual759 (!b) (t - 1) + E * (logScaleFactor759 t * jrWeight759 (!b) (t - 1))

private theorem jrResidual759_controls (b : Bool) :
    ContinuousOn (jrResidual759 b) (Ici 1) ∧ AntitoneOn (jrResidual759 b) (Ici 1) ∧
      ∀ t ≥ 1, 0 ≤ jrResidual759 b t := by
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 :=
    fun _ ht => mem_Ioi.mpr (zero_lt_one.trans_le ht.out)
  cases b
  · constructor
    · exact (continuousOn_const.sub continuousOn_jr1965f).mono hsub
    constructor
    · intro x hx y hy hxy
      exact sub_le_sub_left (monotoneOn_jr1965f (hsub hx) (hsub hy) hxy) 1
    · intro t ht
      exact sub_nonneg.mpr (by
        simpa only [jr1965CommonLimit_eq_one759] using jr1965f_le_commonLimit ht)
  · constructor
    · exact (continuousOn_jr1965F.sub continuousOn_const).mono hsub
    constructor
    · intro x hx y hy hxy
      exact sub_le_sub_right (antitoneOn_jr1965F (hsub hx) (hsub hy) hxy) 1
    · intro t ht
      exact sub_nonneg.mpr (by
        simpa only [jr1965CommonLimit_eq_one759] using commonLimit_le_jr1965F ht)

private theorem jrWeight759_controls (b : Bool) :
    ContinuousOn (jrWeight759 b) (Ioi 0) ∧ AntitoneOn (jrWeight759 b) (Ioi 0) ∧
      ∀ t > 0, 0 ≤ jrWeight759 b t := by
  cases b
  · exact ⟨lowerLogWeight759_controls.1, lowerLogWeight759_controls.2,
      fun _ ht => lowerLogWeight759_nonneg ht⟩
  · exact ⟨upperLogWeight759_controls.1, upperLogWeight759_controls.2,
      fun _ ht => upperLogWeight759_nonneg ht⟩

/-- The child majorant is continuous, nonnegative and decreasing on
the comparison domain. Derived from BJS p. 11 equation 34. -/
theorem jrChild759_controls (b : Bool) {E : ℝ} (hE : 0 ≤ E) :
    ContinuousOn (jrChild759 b E) (Ici 2) ∧ AntitoneOn (jrChild759 b E) (Ici 2) ∧
      ∀ t ≥ 2, 0 ≤ jrChild759 b E t := by
  have hOne : Ici (2 : ℝ) ⊆ Ioi 1 := fun _ ht => mem_Ioi.mpr (by linarith [ht.out])
  have hsub1 : MapsTo (fun t : ℝ => t - 1) (Ici 2) (Ici 1) :=
    fun _ ht => mem_Ici.mpr (by linarith [ht.out])
  have hsub0 : MapsTo (fun t : ℝ => t - 1) (Ici 2) (Ioi 0) :=
    fun _ ht => mem_Ioi.mpr (by linarith [ht.out])
  obtain ⟨hRc, hRm, hRn⟩ := jrResidual759_controls (!b)
  obtain ⟨hWc, hWm, hWn⟩ := jrWeight759_controls (!b)
  obtain ⟨hGc, hGm⟩ := logScaleFactor759_controls
  have hcont : ContinuousOn (fun t : ℝ => t - 1) (Ici 2) := by fun_prop
  constructor
  · exact (hRc.comp hcont hsub1).add (((hGc.mono hOne).mul (hWc.comp hcont hsub0)).const_mul E)
  constructor
  · intro x hx y hy hxy
    have hxy' := sub_le_sub_right hxy 1
    exact add_le_add (hRm (hsub1 hx) (hsub1 hy) hxy')
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (hGm (hOne hx) (hOne hy) hxy) (hWm (hsub0 hx) (hsub0 hy) hxy')
          (hWn _ (hsub0 hy)) (logScaleFactor759_nonneg hx.out)) hE)
  · intro t ht
    have hm : t ∈ Ici (2 : ℝ) := ht
    exact add_nonneg (hRn _ (hsub1 hm))
      (mul_nonneg hE (mul_nonneg (logScaleFactor759_nonneg ht) (hWn _ (hsub0 hm))))

private theorem jrResidual759_le_exp_div (b : Bool) {t : ℝ} (ht : 1 ≤ t) :
    jrResidual759 b t ≤ (jr1965DelayConstant * exp 2) * (exp (-t) / t) := by
  have hA : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hdiff : jr1965F t - jr1965f t = delayDifference jr1965DelayConstant t / t := by
    simp [jr1965F, jr1965f, delayFunction, delayDifference, sub_div]
  have hmodel : jrResidual759 b t ≤ jr1965F t - jr1965f t := by
    cases b
    · have h := commonLimit_le_jr1965F ht
      rw [jr1965CommonLimit_eq_one759] at h
      exact sub_le_sub_right h _
    · have h := jr1965f_le_commonLimit ht
      rw [jr1965CommonLimit_eq_one759] at h
      exact sub_le_sub_left h _
  rw [hdiff] at hmodel
  refine hmodel.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (delayDifference_le_exp hA) (by linarith)

private theorem jrWeight759_le_exp_div (b : Bool) {t : ℝ} (ht : 0 < t) :
    jrWeight759 b t ≤ 3 * (exp (-t) / t) := by
  cases b
  · change lowerLogWeight759 t ≤ _
    unfold lowerLogWeight759
    split_ifs with h
    · rw [← mul_div_assoc]
      apply (le_div_iff₀ ht).mpr
      calc
        _ ≤ 3 * exp (-t) := by nlinarith only [mul_le_mul_of_nonneg_left h (exp_nonneg (-t))]
        _ = _ := by ring
    · rw [mul_div_assoc]
  · change upperLogWeight759 t ≤ _
    unfold upperLogWeight759
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) (by norm_num)) ht.le

private theorem exp_div_le_jrWeight759 (b : Bool) {t : ℝ}
    (ht : 2 ≤ t) (hgate : b = true → 3 ≤ t) :
    exp (-t) / t ≤ jrWeight759 b t := by
  have ht0 : 0 < t := by linarith
  cases b
  · change _ ≤ lowerLogWeight759 t
    unfold lowerLogWeight759
    split_ifs with h
    · exact div_le_self (exp_nonneg _) (by linarith)
    · exact div_le_div_of_nonneg_right
        (by nlinarith only [exp_nonneg (-t)] : exp (-t) ≤ 3 * exp (-t)) ht0.le
  · change _ ≤ upperLogWeight759 t
    unfold upperLogWeight759
    rw [max_eq_left (hgate rfl)]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [exp_nonneg (-t)] : exp (-t) ≤ 3 * exp (-t)) ht0.le

private theorem shifted_exp_div_le759 {t : ℝ} (ht : 2 ≤ t) :
    exp (-(t - 1)) / (t - 1) ≤ (2 * exp 1) * (exp (-t) / t) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  rw [show -(t - 1) = 1 + (-t) by ring, exp_add, ← mul_div_assoc]
  apply (div_le_div_iff₀ ht1 ht0).mpr
  have h := mul_le_mul_of_nonneg_left (show t ≤ 2 * (t - 1) by linarith)
    (mul_nonneg (exp_nonneg 1) (exp_nonneg (-t)))
  nlinarith only [h]

/-- A single explicit coefficient controls the continuous parent
residual, the child boundary charge and the cube endpoint constant.
Derived from the exponential delay bound in Iwaniec p. 172
and BJS pp. 11 to 12 equations 34 and 39. -/
theorem jrComparison_coefficient759 :
    ∃ M : ℝ, 1 ≤ M ∧ jr1965DelayConstant / 3 ≤ M * exp (-3) ∧
      ∀ (b : Bool) (t E : ℝ), 2 ≤ t → (b = true → 3 ≤ t) → 0 ≤ E →
        jrResidual759 b t ≤ M * jrWeight759 b t ∧
          jrChild759 b E t ≤ M * (1 + E) * jrWeight759 b t := by
  let A := jr1965DelayConstant
  let M := 1 + A * exp 2 + A * exp 3 + (A * exp 2) * (2 * exp 1) + 12 * exp 1
  have hA : 0 < A := by dsimp [A, jr1965DelayConstant]; positivity
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hA.le (exp_nonneg 2), mul_nonneg hA.le (exp_nonneg 3),
      mul_nonneg (mul_nonneg hA.le (exp_nonneg 2)) (show 0 ≤ 2 * exp 1 by positivity),
      exp_nonneg 1]
  have hM2 : A * exp 2 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hA.le (exp_nonneg 3),
      mul_nonneg (mul_nonneg hA.le (exp_nonneg 2)) (show 0 ≤ 2 * exp 1 by positivity),
      exp_nonneg 1]
  have hM3 : A * exp 3 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hA.le (exp_nonneg 2),
      mul_nonneg (mul_nonneg hA.le (exp_nonneg 2)) (show 0 ≤ 2 * exp 1 by positivity),
      exp_nonneg 1]
  have hM4 : A * exp 2 * (2 * exp 1) ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hA.le (exp_nonneg 2), mul_nonneg hA.le (exp_nonneg 3), exp_nonneg 1]
  have hM5 : 12 * exp 1 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hA.le (exp_nonneg 2), mul_nonneg hA.le (exp_nonneg 3),
      mul_nonneg (mul_nonneg hA.le (exp_nonneg 2)) (show 0 ≤ 2 * exp 1 by positivity)]
  refine ⟨M, hM1, ?_, ?_⟩
  · have he : exp 3 * exp (-3) = 1 := by rw [← exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_right hM3 (exp_nonneg (-3))
    rw [mul_assoc, he, mul_one] at h
    exact (div_le_self hA.le (by norm_num)).trans h
  · intro b t E ht hgate hE
    let W := jrWeight759 b t
    have hw : 0 ≤ W := (jrWeight759_controls b).2.2 _ (by linarith)
    have hew := exp_div_le_jrWeight759 b ht hgate
    have hG2 : logScaleFactor759 t ≤ 2 := by
      calc
        _ ≤ logScaleFactor759 2 := logScaleFactor759_controls.2
          (by norm_num : (2 : ℝ) ∈ Set.Ioi 1) (by exact mem_Ioi.mpr (by linarith)) ht
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) := by norm_num [logScaleFactor759]
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one _
    have hshift : exp (-(t - 1)) / (t - 1) ≤ (2 * exp 1) * W :=
      (shifted_exp_div_le759 ht).trans (mul_le_mul_of_nonneg_left hew (by positivity))
    have hleft : jrResidual759 (!b) (t - 1) ≤ M * W := by
      calc
        _ ≤ (A * exp 2) * (exp (-(t - 1)) / (t - 1)) :=
          jrResidual759_le_exp_div _ (by linarith)
        _ ≤ (A * exp 2) * ((2 * exp 1) * W) :=
          mul_le_mul_of_nonneg_left hshift (mul_nonneg hA.le (exp_nonneg _))
        _ = (A * exp 2 * (2 * exp 1)) * W := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hM4 hw
    have hright : logScaleFactor759 t * jrWeight759 (!b) (t - 1) ≤ M * W := by
      calc
        _ ≤ 2 * (3 * (exp (-(t - 1)) / (t - 1))) := by
          exact mul_le_mul hG2 (jrWeight759_le_exp_div _ (by linarith))
            ((jrWeight759_controls (!b)).2.2 _ (by linarith)) (by norm_num)
        _ ≤ 2 * (3 * ((2 * exp 1) * W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift (by norm_num)) (by norm_num)
        _ = (12 * exp 1) * W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM5 hw
    constructor
    · exact (jrResidual759_le_exp_div b (by linarith)).trans
        (mul_le_mul hM2 hew (by positivity) (zero_le_one.trans hM1))
    · calc
        jrChild759 b E t ≤ M * W + E * (M * W) :=
          add_le_add hleft (mul_le_mul_of_nonneg_left hright hE)
        _ = _ := by ring

/-- One inductive step at a ratio at least three for upper parity
or at least two for lower parity. The actual prime sum retains both
density charges. The error coefficient decreases by a fixed factor.
Derived from BJS p. 11 equation 34 and Iwaniec p. 198 equation 8.2. -/
theorem allStopping535_regular_step759 (s : BoundingSieve) (b : Bool)
    (K D a z C M : ℝ) (hK : 0 ≤ K) (hden : LinearDensity s K)
    (ha : 2 ≤ a) (haz : a ≤ z) (hD : 1 < D) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hu : 2 ≤ log D / log z) (hgate : b = true → 3 ≤ log D / log z)
    (hmodel : jrResidual759 b (log D / log z) ≤ M * jrWeight759 b (log D / log z))
    (hboundary : jrChild759 b (C * log D ^ (-(1 / 3 : ℝ))) (log D / log z) ≤
      M * (1 + C * log D ^ (-(1 / 3 : ℝ))) * jrWeight759 b (log D / log z))
    (hδE : K / log a * M ≤ (C * log D ^ (-(1 / 3 : ℝ))) / 100000)
    (hδ1 : K / log a * M ≤ 1 / 100000)
    (hsmall : (∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a),
      s.nu p * allStopping535 s (!b) (D / p) p) ≤
      prefixVolume535 s z * ((C * log D ^ (-(1 / 3 : ℝ))) * jrWeight759 b (log D / log z)) / 100000)
    (hchild : ∀ p ∈ s.prodPrimes.primeFactors, a ≤ (p : ℝ) → (p : ℝ) < z →
      allStopping535 s (!b) (D / p) p ≤ prefixVolume535 s p *
        (jrResidual759 (!b) (log (D / p) / log p) +
          C * log (D / p) ^ (-(1 / 3 : ℝ)) * jrWeight759 (!b) (log (D / p) / log p))) :
    allStopping535 s b D z ≤ prefixVolume535 s z *
      (jrResidual759 b (log D / log z) +
        (19999 / 20000 : ℝ) * (C * log D ^ (-(1 / 3 : ℝ))) * jrWeight759 b (log D / log z)) := by
  let L := log D
  let u := L / log z
  let v := L / log a
  let E := C * L ^ (-(1 / 3 : ℝ))
  let W := jrWeight759 b u
  let R := jrResidual759 b u
  let H := jrChild759 b E
  let V := prefixVolume535 s z
  let δ := K / log a
  have hpL : 0 < L := log_pos hD
  have hla : 0 < log a := log_pos (by linarith)
  have hlz : 0 < log z := log_pos (by linarith)
  have huv : u ≤ v :=
    div_le_div_of_nonneg_left hpL.le hla (log_le_log (by linarith) haz)
  have hzL : log z ≤ L := by
    have h := (le_div_iff₀ hlz).mp hu
    linarith
  have hzD : z ≤ D :=
    (log_le_log_iff (by linarith : 0 < z) (by linarith : 0 < D)).mp hzL
  have hcub (hb : b = true) : z ^ 3 ≤ D := by
    apply (log_le_log_iff (pow_pos (by linarith : 0 < z) _) (by linarith : 0 < D)).mp
    rw [log_pow]
    exact (le_div_iff₀ hlz).mp (hgate hb)
  have hE : 0 ≤ E := mul_nonneg hC (rpow_nonneg hpL.le _)
  have hW : 0 ≤ W := (jrWeight759_controls b).2.2 _ (by show 0 < u; linarith)
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le
  obtain ⟨hcont, hmono, hpos⟩ := jrChild759_controls b hE
  have hsub : Icc u v ⊆ Ici 2 := fun _ ht => hu.trans ht.1
  have hch (p : ℕ) (hp : p ∈ s.prodPrimes.primeFactors) (hpa : a ≤ (p : ℝ))
      (hpz : (p : ℝ) < z) :
      allStopping535 s (!b) (D / p) p ≤
        (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)) *
          H (L / log p) := by
    have hp1 : 1 < (p : ℝ) := by linarith
    have hpD : (p : ℝ) < D := hpz.trans_le hzD
    have hlog : log (D / p) / log p = L / log p - 1 := by
      rw [log_div (by linarith : D ≠ 0) (by linarith : (p : ℝ) ≠ 0), sub_div,
        div_self (log_pos hp1).ne']
    have hmove := logScaleFactor759_mul_error hp1 hpD
    have hscale : C * log (D / p) ^ (-(1 / 3 : ℝ)) = E * logScaleFactor759 (L / log p) := by
      rw [hmove]
      dsimp only [E, L]
      ring
    have hh := hchild p hp hpa hpz
    rw [hlog, hscale] at hh
    unfold prefixVolume535 at hh
    simpa only [H, jrChild759, Nat.cast_lt, mul_assoc] using hh
  have hstep := allStopping535_step_le759 s b K D a z hK hden ha haz hD hcub H
    (hcont.mono hsub) (fun _ ht => hpos _ (hsub ht)) (hmono.mono hsub) hch
  have hint : (∫ t in u..v, H t) ≤ u * (R + (9999 / 10000 : ℝ) * E * W) := by
    cases b
    · simpa only [H, R, W, jrChild759, jrResidual759, jrWeight759, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, mul_add, mul_assoc, mul_left_comm, mul_comm] using
        jr1965_lower_child_integral_le759 u v E hu huv hE
    · simpa only [H, R, W, jrChild759, jrResidual759, jrWeight759, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, mul_add, mul_assoc, mul_left_comm, mul_comm] using
        jr1965_upper_child_integral_le759 u v E (hgate rfl) huv hE
  have hδ : 0 ≤ δ := div_nonneg hK hla.le
  have hfac : 0 ≤ (1 + δ) * log z / L := by positivity
  have hInt' : ((1 + δ) * log z / L) * (∫ t in u..v, H t) ≤
      (1 + δ) * (R + (9999 / 10000 : ℝ) * E * W) := by
    refine (mul_le_mul_of_nonneg_left hint hfac).trans_eq ?_
    dsimp only [u]
    field_simp [hpL.ne', hlz.ne']
  have hbud := rosser_step_error_budget759 V δ M W R (H u) E _ hV hδ hM hW hE
    hmodel hboundary hδE hδ1 hsmall
  refine hstep.trans (le_trans ?_ hbud)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hInt' (δ * H u)) hV) _

private theorem jr_cutoff_geometry759 {L : ℝ} (hL : 64 ≤ L) :
    2 ≤ L ^ (1 / 6 : ℝ) ∧ 2 ≤ exp (L / (2 * L ^ (1 / 6 : ℝ))) := by
  let r := L ^ (1 / 6 : ℝ)
  have hp : 0 < L := by linarith
  have hr : 2 ≤ r := by
    have h64 : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num,
        ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h64]
    exact rpow_le_rpow (by norm_num) hL (by norm_num)
  have hpow : r ^ (6 : ℕ) = L := by
    dsimp [r]
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have hr5 : (2 : ℝ) ^ (5 : ℕ) ≤ r ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hr _
  have hlog2 : log (2 : ℝ) ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hr, ?_⟩
  apply (log_le_log_iff (by norm_num : (0 : ℝ) < 2) (exp_pos _)).mp
  rw [log_exp]
  change log 2 ≤ L / (2 * r)
  rw [← hpow]
  have he : r ^ (6 : ℕ) / (2 * r) = r ^ (5 : ℕ) / 2 := by
    field_simp [show r ≠ 0 by linarith]
  rw [he]
  norm_num at hr5
  linarith

private theorem prefixVolume535_nonnegative759 (s : BoundingSieve) (z : ℝ) :
    0 ≤ prefixVolume535 s z :=
  Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le

private theorem allStopping535_at_two759 (s : BoundingSieve) (b : Bool) (D : ℝ) :
    allStopping535 s b D 2 = 0 := by
  have hp : s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < 2) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hlt
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hz := stopping535_eq_zero_of_card s 0 D 2 (by simp only [hp, Finset.card_empty, le_refl])
  rw [allStopping535_first_prime, hz, hp, sum_empty, add_zero]
  cases b <;> rfl

set_option maxHeartbeats 1800000 in
/-- Uniform comparison of the complete upper and lower stopping sums
with the normalized Jurkat Richert residuals. The induction is on the
cardinality of the current prime prefix. The finite recursion is
Nathanson pp. 242 to 245. The three level regimes use Iwaniec
pp. 197 to 201 and BJS pp. 11 to 12 equations 34 and 39. -/
theorem allStopping535_global_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (b : Bool) (D z : ℝ),
      2 ≤ z → 1 < D → (b = true → 1 ≤ log D / log z) →
      (b = false → 2 ≤ log D / log z) → LinearDensity s K →
      allStopping535 s b D z ≤ prefixVolume535 s z *
        (jrResidual759 b (log D / log z) +
          C * log D ^ (-(1 / 3 : ℝ)) * jrWeight759 b (log D / log z)) := by
  let η : ℝ := 1 / 100000
  let q : ℝ := 19999 / 20000
  have hη : 0 < η := by norm_num [η]
  have hq : 0 ≤ q := by norm_num [q]
  obtain ⟨M, hM, hMc, hmodels⟩ := jrComparison_coefficient759
  obtain ⟨L₁, _, hsmall⟩ := allStopping535_small_prime_relative759 K η hK hη
  obtain ⟨L₂, _, hhigh⟩ := allStopping535_high_ratio_relative759 K η hK hη
  obtain ⟨L₃, _, hcharge⟩ := rosser_cutoff_density759 K M η hη
  let L₀ := max 64 (max L₁ (max L₂ L₃))
  have h64 : 64 ≤ L₀ := le_max_left _ _
  have hL₀ : 0 < L₀ := by linarith
  have h₁ : L₁ ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : L₂ ≤ L₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h₃ : L₃ ≤ L₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  let S := max 3 (L₀ / log 2)
  let W₀ := 3 * exp (-S) / S
  let E₀ := L₀ ^ (-(1 / 3 : ℝ))
  let B := exp (2 * (log (L₀ / log 2) + K / log 2))
  let C := 1 + 2 * B / (E₀ * W₀)
  have hS : 3 ≤ S := le_max_left _ _
  have hSp : 0 < S := by linarith
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  have hE₀ : 0 < E₀ := rpow_pos_of_pos hL₀ _
  have hC : 1 ≤ C := by
    dsimp only [C]
    have h : 0 ≤ 2 * B / (E₀ * W₀) :=
      div_nonneg (mul_nonneg (by norm_num) (exp_nonneg _)) (mul_nonneg hE₀.le hW₀.le)
    linarith only [h]
  have hW₀eq (b : Bool) : jrWeight759 b S = W₀ := by
    cases b
    · change lowerLogWeight759 S = W₀
      rcases hS.eq_or_lt with he | he
      · simp only [W₀, ← he, lowerLogWeight759, le_rfl, ite_true]
        ring
      · rw [lowerLogWeight759, ite_eq_right (not_le.mpr he)]
    · change upperLogWeight759 S = W₀
      rw [upperLogWeight759, max_eq_left hS]
  have hB : B ≤ q * C * (E₀ * W₀) := by
    have he : C * (E₀ * W₀) = E₀ * W₀ + 2 * B := by
      dsimp [C]
      field_simp [hE₀.ne', hW₀.ne']
    have hb : 0 ≤ B := exp_nonneg _
    have hz : 0 ≤ E₀ * W₀ := mul_nonneg hE₀.le hW₀.le
    dsimp [q]
    nlinarith only [he, hb, hz]
  have hlow (s : BoundingSieve) (b : Bool) (D z : ℝ) (hz : 2 < z) (hD : 1 < D)
      (hu : 1 ≤ log D / log z) (hL : log D ≤ L₀) (hden : LinearDensity s K) :
      allStopping535 s b D z ≤ prefixVolume535 s z *
        (jrResidual759 b (log D / log z) + q * (C * log D ^ (-(1 / 3 : ℝ))) *
          jrWeight759 b (log D / log z)) := by
    let u := log D / log z
    have hlz : 0 < log z := log_pos (by linarith)
    have hpL : 0 < log D := log_pos hD
    have hzD : z ≤ D := (log_le_log_iff (by linarith : 0 < z) (by linarith : 0 < D)).mp
      (by simpa using (le_div_iff₀ hlz).mp hu)
    have huS : u ≤ S := calc
      _ ≤ L₀ / log z := div_le_div_of_nonneg_right hL hlz.le
      _ ≤ L₀ / log 2 := div_le_div_of_nonneg_left hL₀.le (log_pos (by norm_num))
        (log_le_log (by norm_num) hz.le)
      _ ≤ _ := le_max_right _ _
    have hW : W₀ ≤ jrWeight759 b u := by
      rw [← hW₀eq b]
      exact (jrWeight759_controls b).2.1 (by change 0 < u; linarith)
        (by exact hSp) huS
    have hE : E₀ ≤ log D ^ (-(1 / 3 : ℝ)) :=
      rpow_le_rpow_of_nonpos hpL hL (by norm_num)
    have hbound := mul_le_mul_of_nonneg_left (mul_le_mul hE hW hW₀.le (rpow_nonneg hpL.le _))
      (mul_nonneg hq (zero_le_one.trans hC))
    have hr : 0 ≤ jrResidual759 b u := (jrResidual759_controls b).2.2 _ hu
    have hm : B ≤ jrResidual759 b u + q * (C * log D ^ (-(1 / 3 : ℝ))) * jrWeight759 b u := by
      have hh := hB.trans hbound
      calc
        _ ≤ q * (C * log D ^ (-(1 / 3 : ℝ))) * jrWeight759 b u := by
          simpa only [mul_assoc] using hh
        _ ≤ _ := le_add_of_nonneg_left hr
    exact (allStopping535_bounded_level759 K L₀ hK s z D b hz hzD hL hden).trans
      (mul_le_mul_of_nonneg_left hm (prefixVolume535_nonnegative759 s z))
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro s
  suffices hmain : ∀ n : ℕ, ∀ (b : Bool) (D z : ℝ),
      (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)).card ≤ n →
      2 ≤ z → 1 < D → (b = true → 1 ≤ log D / log z) →
      (b = false → 2 ≤ log D / log z) → LinearDensity s K →
      allStopping535 s b D z ≤ prefixVolume535 s z * (jrResidual759 b (log D / log z) +
        C * log D ^ (-(1 / 3 : ℝ)) * jrWeight759 b (log D / log z)) by
    intro b D z
    exact hmain _ b D z le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have normal (b : Bool) (D z : ℝ)
        (hn : (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)).card ≤ n)
        (hz : 2 ≤ z) (hD : 1 < D) (hu : 2 ≤ log D / log z)
        (hb : b = true → 3 ≤ log D / log z) (hd : LinearDensity s K) :
        allStopping535 s b D z ≤ prefixVolume535 s z *
          (jrResidual759 b (log D / log z) + q * (C * log D ^ (-(1 / 3 : ℝ))) *
            jrWeight759 b (log D / log z)) := by
      let L := log D
      let u := L / log z
      have hpL : 0 < L := log_pos hD
      have hlz : 0 < log z := log_pos (by linarith)
      have hd0 : 0 < D := by linarith
      have hu1 : 1 ≤ u := by linarith
      have hr : 0 ≤ jrResidual759 b u := (jrResidual759_controls b).2.2 _ hu1
      have hw : 0 ≤ jrWeight759 b u := (jrWeight759_controls b).2.2 _ (by linarith)
      rcases hz.eq_or_lt with rfl | hz'
      · rw [allStopping535_at_two759]
        exact mul_nonneg (prefixVolume535_nonnegative759 s 2)
          (add_nonneg hr (mul_nonneg (mul_nonneg hq (mul_nonneg (zero_le_one.trans hC)
            (rpow_nonneg hpL.le _))) hw))
      by_cases hl : L ≤ L₀
      · exact hlow s b D z hz' hD hu1 hl hd
      have hl' : L₀ ≤ L := le_of_not_ge hl
      let r := L ^ (1 / 6 : ℝ)
      let a := exp (L / (2 * r))
      obtain ⟨hr2, ha⟩ := jr_cutoff_geometry759 (h64.trans hl')
      have hrp : 0 < r := by linarith
      have he : 0 ≤ L ^ (-(1 / 3 : ℝ)) := rpow_nonneg hpL.le _
      have hV := prefixVolume535_nonnegative759 s z
      have hW := exp_div_le_jrWeight759 b hu hb
      have hE : 0 ≤ C * L ^ (-(1 / 3 : ℝ)) := mul_nonneg (zero_le_one.trans hC) he
      by_cases hh : r ≤ u
      · refine (hhigh s z D b hz' hd0 (h₂.trans hl') hh hd).trans ?_
        have hc : η ≤ q * C := by
          have hp := mul_le_mul_of_nonneg_left hC hq
          dsimp [η, q] at *
          linarith only [hp]
        have hcoef := mul_le_mul hc hW (div_nonneg (exp_nonneg _) (by linarith : 0 ≤ u))
          (mul_nonneg hq (zero_le_one.trans hC))
        have hs := mul_le_mul_of_nonneg_right hcoef he
        have hf : η * L ^ (-(1 / 3 : ℝ)) * (exp (-u) / u) ≤
            jrResidual759 b u + q * (C * L ^ (-(1 / 3 : ℝ))) * jrWeight759 b u := by
          calc
            _ ≤ q * (C * L ^ (-(1 / 3 : ℝ))) * jrWeight759 b u := by
              simpa only [mul_assoc, mul_left_comm, mul_comm] using hs
            _ ≤ _ := le_add_of_nonneg_left hr
        have ht := mul_le_mul_of_nonneg_left hf hV
        convert ht using 1
        ring
      have hur : u ≤ r := le_of_not_ge hh
      have haz : a ≤ z := by
        apply (log_le_log_iff (exp_pos _) (by linarith : 0 < z)).mp
        rw [log_exp]
        apply (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr
        have hh' := (div_le_iff₀ hlz).mp hur
        nlinarith only [hh', mul_nonneg hrp.le hlz.le]
      have hδ := hcharge L (h₃.trans hl')
      change _ ≤ η * L ^ (-(1 / 3 : ℝ)) at hδ
      have he1 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        exact rpow_le_one_of_one_le_of_nonpos (by linarith [h64.trans hl']) (by norm_num)
      have hCE : L ^ (-(1 / 3 : ℝ)) ≤ C * L ^ (-(1 / 3 : ℝ)) :=
        le_mul_of_one_le_left he hC
      have hδE : K / log a * M ≤ (C * L ^ (-(1 / 3 : ℝ))) / 100000 := by
        change K / log (exp (L / (2 * r))) * M ≤ _
        rw [log_exp]
        exact hδ.trans (by dsimp [η]; linarith only [hCE])
      have hδ1 : K / log a * M ≤ 1 / 100000 := by
        change K / log (exp (L / (2 * r))) * M ≤ _
        rw [log_exp]
        exact hδ.trans (by dsimp [η]; linarith only [he1])
      have hzD : z ≤ D := (log_le_log_iff (by linarith : 0 < z) hd0).mp
        (by simpa using (le_div_iff₀ hlz).mp hu1)
      have hSml := hsmall s (!b) D a z hd0 (h₁.trans hl') ha haz hz' hzD hur (by
        change log (exp (L / (2 * r))) ≤ _
        rw [log_exp]) hd
      have hm1 := mul_le_mul hCE hW (div_nonneg (exp_nonneg _) (by linarith : 0 ≤ u)) hE
      have hm2 := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hη.le hV)
      have hsml : (∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a),
          s.nu p * allStopping535 s (!b) (D / p) p) ≤
          prefixVolume535 s z * ((C * L ^ (-(1 / 3 : ℝ))) * jrWeight759 b u) / 100000 := by
        apply hSml.trans
        dsimp [η] at hm2
        linarith only [hm2]
      obtain ⟨hmR, hmH⟩ := hmodels b u (C * L ^ (-(1 / 3 : ℝ))) hu hb hE
      refine allStopping535_regular_step759 s b K D a z C M hK hd ha haz hD (zero_le_one.trans hC)
        hM hu hb hmR hmH hδE hδ1 hsml ?_
      intro p hp hpa hpz
      have hp2 : (2 : ℝ) ≤ p := ha.trans hpa
      have hpD : (p : ℝ) < D := hpz.trans_le hzD
      have hD' : 1 < D / p := (lt_div_iff₀ (by linarith : 0 < (p : ℝ))).mpr (by simpa using hpD)
      have hlp : 0 < log (p : ℝ) := log_pos (by linarith)
      have hlog : log (D / p) / log p = L / log p - 1 := by
        rw [log_div hd0.ne' (by linarith : (p : ℝ) ≠ 0), sub_div, div_self hlp.ne']
      have hu' : u ≤ L / log p := div_le_div_of_nonneg_left hpL.le hlp (log_le_log (by linarith) hpz.le)
      have hcard := (stopping535_prefix_card_lt s z hp hpz).trans_le hn
      apply ih _ hcard (!b) (D / p) p le_rfl hp2 hD' _ _ hd
      · intro _
        rw [hlog]
        linarith
      · intro heq
        have heq' : b = true := by cases b <;> simp_all
        rw [hlog]
        linarith [hb heq']
    intro b D z hn hz hD hupper hlower hd
    let L := log D
    let u := L / log z
    have hpL : 0 < L := log_pos hD
    have hE : 0 ≤ C * L ^ (-(1 / 3 : ℝ)) := mul_nonneg (zero_le_one.trans hC) (rpow_nonneg hpL.le _)
    have hu : 1 ≤ u := by cases b <;> first | exact hupper rfl | linarith [hlower rfl]
    have hW : 0 ≤ jrWeight759 b u := (jrWeight759_controls b).2.2 _ (by linarith)
    have hV := prefixVolume535_nonnegative759 s z
    have hweaken : prefixVolume535 s z * (jrResidual759 b u + q * (C * L ^ (-(1 / 3 : ℝ))) *
        jrWeight759 b u) ≤
        prefixVolume535 s z * (jrResidual759 b u + (C * L ^ (-(1 / 3 : ℝ))) * jrWeight759 b u) := by
      apply mul_le_mul_of_nonneg_left _ hV
      have he := mul_le_mul_of_nonneg_right (show q ≤ 1 by norm_num [q]) (mul_nonneg hE hW)
      linarith only [he]
    rcases hz.eq_or_lt with rfl | hz'
    · rw [allStopping535_at_two759]
      have hr := (jrResidual759_controls b).2.2 _ hu
      exact mul_nonneg hV (add_nonneg hr (mul_nonneg hE hW))
    by_cases hl : L ≤ L₀
    · exact (hlow s b D z hz' hD hu hl hd).trans hweaken
    cases b
    · exact (normal false D z hn hz hD (hlower rfl) (by simp) hd).trans hweaken
    by_cases h3 : 3 ≤ u
    · exact (normal true D z hn hz hD (by linarith) (fun _ => h3) hd).trans hweaken
    have h3' : u ≤ 3 := le_of_not_ge h3
    let w := exp (L / 3)
    let r := L ^ (1 / 6 : ℝ)
    have hd0 : 0 < D := by linarith
    have hlz : 0 < log z := log_pos (by linarith)
    have hwD : w ^ 3 = D := rosser_first_threshold_cube D hd0
    have hl' : L₀ ≤ L := le_of_not_ge hl
    obtain ⟨hr, ha⟩ := jr_cutoff_geometry759 (h64.trans hl')
    have hw2 : 2 ≤ w := by
      refine ha.trans (exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_left hpL.le (by norm_num) (by linarith)
    have hwz : w ≤ z := by
      apply (log_le_log_iff (exp_pos _) (by linarith : 0 < z)).mp
      rw [log_exp]
      linarith [(div_le_iff₀ hlz).mp h3']
    have hD8 : 8 ≤ D := by
      rw [← hwD]
      simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hw2 3
    have hDz : D ≤ z ^ 3 := hwD ▸ pow_le_pow_left₀ (exp_pos _).le hwz 3
    have hwsubset : s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < w) ⊆
        s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z) := by
      intro p hp
      obtain ⟨hP, hpw⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hP, hpw.trans_le hwz⟩
    have hwcard : (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < w)).card ≤ n :=
      (Finset.card_le_card hwsubset).trans hn
    have hratio : L / log w = 3 := by
      dsimp [w]
      rw [log_exp]
      field_simp [hpL.ne']
    have hend := normal true D w hwcard hw2 hD (by rw [hratio]; norm_num) (fun _ => hratio.ge) hd
    rw [hratio] at hend
    let A := jr1965DelayConstant
    let E := C * L ^ (-(1 / 3 : ℝ))
    let W := exp (-3)
    have hj : jrResidual759 true 3 = A / 3 - 1 := by
      change jr1965F 3 - 1 = _
      rw [jr1965F_eq_of_le_three le_rfl]
      rfl
    have hW3 : jrWeight759 true 3 = W := by
      change 3 * exp (-max (3 : ℝ) 3) / 3 = _
      rw [max_self]
      dsimp [W]
      ring
    rw [hj, hW3] at hend
    have hA : 0 ≤ A := by dsimp [A, jr1965DelayConstant]; positivity
    have hR : -1 ≤ A / 3 - 1 + q * E * W := by
      have h1 : 0 ≤ A / 3 := by positivity
      have h2 : 0 ≤ q * E * W := mul_nonneg (mul_nonneg hq hE) (exp_nonneg _)
      exact (show -1 ≤ A / 3 - 1 by linarith only [h1]).trans (le_add_of_nonneg_right h2)
    have htrans := allStopping535_upper_cube_le759 s K D z _ hK hD8 hz hDz hR hd hend
    let δ := 3 * K / L
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδcmp : δ ≤ K / (L / (2 * r)) := by
      dsimp [δ]
      rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hpL.le
      nlinarith only [mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * r by linarith) hK]
    have hcharge' := (mul_le_mul_of_nonneg_right hδcmp (zero_le_one.trans hM)).trans
      (hcharge L (h₃.trans hl'))
    have hCE : L ^ (-(1 / 3 : ℝ)) ≤ E := le_mul_of_one_le_left (rpow_nonneg hpL.le _) hC
    have hδE : δ * M ≤ η * E := hcharge'.trans (mul_le_mul_of_nonneg_left hCE hη.le)
    have hδ1 : δ * M ≤ η := hcharge'.trans (mul_le_of_le_one_right hη.le
      (rpow_le_one_of_one_le_of_nonpos (by linarith [h64.trans hl']) (by norm_num)))
    have heW : 0 ≤ E * W := mul_nonneg hE (exp_nonneg _)
    have hδF := (mul_le_mul_of_nonneg_left hMc hδ).trans (by
      have hh := mul_le_mul_of_nonneg_right hδE (show 0 ≤ W from exp_nonneg _)
      simpa only [mul_assoc] using hh)
    have hδErr : δ * (q * E * W) ≤ η * (E * W) := by
      have hδ' := (le_mul_of_one_le_right hδ hM).trans hδ1
      have hq1 : q ≤ 1 := by norm_num [q]
      have hh := mul_le_mul hδ' hq1 hq hη.le
      have h := mul_le_mul_of_nonneg_right hh heW
      linarith only [h]
    have hscalar : (1 + δ) * (A / 3 + q * E * W) ≤ A / 3 + E * W := by
      dsimp [η, q] at *
      linarith only [hδF, hδErr, heW]
    have hf : jrResidual759 true u = A / u - 1 := by
      change jr1965F u - 1 = _
      rw [jr1965F_eq_of_le_three h3']
      rfl
    have hw' : jrWeight759 true u = 3 * W / u := by
      change 3 * exp (-max u 3) / u = _
      rw [max_eq_right h3']
    have hpU : 0 < u := by linarith
    refine htrans.trans (mul_le_mul_of_nonneg_left ?_ hV)
    change 3 / u * (1 + δ) * (1 + (A / 3 - 1 + q * E * W)) - 1 ≤
      jrResidual759 true u + E * jrWeight759 true u
    rw [hf, hw']
    have hh := mul_le_mul_of_nonneg_left hscalar (div_nonneg (by norm_num) hpU.le : 0 ≤ 3 / u)
    have heq : 3 / u * (A / 3 + E * W) = A / u + E * (3 * W / u) := by ring
    rw [heq] at hh
    linarith only [hh]

private theorem jrWeight759_le_three (b : Bool) {s : ℝ} (hs : 1 ≤ s) :
    jrWeight759 b s ≤ 3 := by
  have h0 : 0 < s := by linarith
  have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ 3 * (exp (-s) / s) := jrWeight759_le_exp_div b h0
    _ ≤ 3 * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ((div_le_self (exp_nonneg _) hs).trans he)
    _ = 3 := mul_one _

/-- The original upper Rosser main sum in the sealed range with the
logarithmic exponent minus one third. Iwaniec pp. 171 to 172 Theorem 1
and BJS p. 5 equations 6 and 8. -/
theorem jr_mainSum_upper_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      s.mainSum (rosserWeight D true) ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Decomp1527a.Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := allStopping535_global_comparison759 K hK
  refine ⟨3 * C, by positivity, ?_⟩
  intro s z D hz hzD hDz hP hden
  let u := log D / log z
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hLow : 1 ≤ u := (le_div_iff₀ hlz).mpr (by simpa using log_le_log hz0 hzD)
  have hHigh : u ≤ 5 := by
    apply (div_le_iff₀ hlz).mpr
    have h := log_le_log hD0 hDz
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have hfilter := Finset.filter_eq_self.mpr hP
  have hstop := subsetMain535_eq_stopping s D z true
  simp only [hfilter, subsetMain535_eq_mainSum, prefixVolume535, ite_true] at hstop
  rw [hstop]
  have h := hbound s true D z hz hD (fun _ => hLow) (by simp) hden
  simp only [prefixVolume535, hfilter, jrResidual759, ite_true] at h
  change allStopping535 s true D z ≤ V *
    (jr1965F u - 1 + C * log D ^ (-(1 / 3 : ℝ)) * jrWeight759 true u) at h
  rw [jr1965F_eq_Fsieve759 hLow hHigh] at h
  have he := mul_le_mul_of_nonneg_left (jrWeight759_le_three true hLow)
    (mul_nonneg hC.le (rpow_nonneg (log_pos hD).le (-(1 / 3 : ℝ))))
  have hh := mul_le_mul_of_nonneg_left he hV
  change V + allStopping535 s true D z ≤ V *
    (Decomp1527a.Fsieve u + (3 * C) * log D ^ (-(1 / 3 : ℝ)))
  linarith only [h, hh]

/-- The original lower Rosser main sum in the sealed range with the
logarithmic exponent minus one third. Iwaniec pp. 171 to 172 Theorem 1
and BJS p. 5 equations 6 and 8. -/
theorem jr_mainSum_lower_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Decomp1527a.fsieve (log D / log z) - C * log D ^ (-(1 / 3 : ℝ))) ≤ s.mainSum (rosserWeight D false) := by
  obtain ⟨C, hC, hbound⟩ := allStopping535_global_comparison759 K hK
  refine ⟨3 * C, by positivity, ?_⟩
  intro s z D hz hzD hDz hP hden
  let u := log D / log z
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by nlinarith
  have hD0 : 0 < D := by linarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hLow : 2 ≤ u := by
    apply (le_div_iff₀ hlz).mpr
    have h := log_le_log (pow_pos hz0 2) hzD
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hHigh : u ≤ 4 := by
    apply (div_le_iff₀ hlz).mpr
    have h := log_le_log hD0 hDz
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have hfilter := Finset.filter_eq_self.mpr hP
  have hstop := subsetMain535_eq_stopping s D z false
  simp only [hfilter, subsetMain535_eq_mainSum, prefixVolume535, Bool.false_eq_true, ite_false] at hstop
  rw [hstop]
  have h := hbound s false D z hz hD (by simp) (fun _ => hLow) hden
  simp only [prefixVolume535, hfilter, jrResidual759, Bool.false_eq_true, ite_false] at h
  change allStopping535 s false D z ≤ V *
    (1 - jr1965f u + C * log D ^ (-(1 / 3 : ℝ)) * jrWeight759 false u) at h
  rw [jr1965f_eq_fsieve759 hLow hHigh] at h
  have he := mul_le_mul_of_nonneg_left (jrWeight759_le_three false (by linarith : 1 ≤ u))
    (mul_nonneg hC.le (rpow_nonneg (log_pos hD).le (-(1 / 3 : ℝ))))
  have hh := mul_le_mul_of_nonneg_left he hV
  change V * (Decomp1527a.fsieve u - (3 * C) * log D ^ (-(1 / 3 : ℝ))) ≤
    V + -allStopping535 s false D z
  linarith only [h, hh]

end LeanLab.AlmostPrimeSums.Decomp1527b

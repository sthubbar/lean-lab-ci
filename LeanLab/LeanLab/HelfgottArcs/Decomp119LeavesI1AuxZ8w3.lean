import LeanLab.HelfgottArcs.Decomp119
import LeanLab.HelfgottArcs.MobiusOddResonant325

namespace LeanLab.HelfgottArcs.Decomp119LeavesI1

open LeanLab.HelfgottArcs LeanLab.HelfgottArcs.Decomp119 MeasureTheory Set Real
open scoped FourierTransform RealInnerProductSpace

lemma witness_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    1 ≤ (⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1) ∧
      ((⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) ∧
      x ^ ((1 : ℝ) / 3) / 6 < ((⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1 : ℕ) : ℝ) := by
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 3) with htdef
  set w := x ^ ((2 : ℝ) / 3) with hwdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have htw : t * w = x := by
    rw [htdef, hwdef, ← Real.rpow_add hx0]; norm_num
  have hw : w = t * t := by
    have h := Real.rpow_add hx0 ((1:ℝ)/3) ((1:ℝ)/3)
    have e : ((1:ℝ)/3) + ((1:ℝ)/3) = (2:ℝ)/3 := by norm_num
    rw [e] at h
    rw [hwdef, htdef]
    exact h
  have h6 : (6e6 : ℝ) ^ (3 : ℕ) ≤ x := by
    have e : (6e6 : ℝ) ^ (3 : ℕ) = 2.16e20 := by norm_num
    rw [e]; exact hx
  have ht : (6e6 : ℝ) ≤ t := by
    rw [htdef]
    have h1 : ((6e6 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h6 (by norm_num)
    have h2 : ((6e6 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 6e6 := by
      rw [← Real.rpow_natCast (6e6) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 6e6)]
      norm_num
    linarith
  have hy0 : 0 < t / 6 := by positivity
  have hlt : t / 6 < ((⌊t / 6⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (t / 6)
    push_cast
    exact this
  have hqle : ((⌊t / 6⌋₊ + 1 : ℕ) : ℝ) ≤ t / 6 + 1 := by
    have := Nat.floor_le (show (0:ℝ) ≤ t / 6 by positivity)
    push_cast; linarith
  have hs0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hs6 : Real.sqrt 6 ≤ 5 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hK0 : 0 < 500 * Real.sqrt 6 := by positivity
  have hKle : 500 * Real.sqrt 6 ≤ 2500 := by nlinarith [hs0, hs6]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hw, le_div_iff₀ hK0]
    have h1 : ((⌊t / 6⌋₊ + 1 : ℕ) : ℝ) ≤ t := by linarith
    have hmul : ((⌊t / 6⌋₊ + 1 : ℕ) : ℝ) * (500 * Real.sqrt 6) ≤ t * 2500 :=
      mul_le_mul h1 hKle hK0.le ht0.le
    have h2 : t * 2500 ≤ t * t := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    linarith
  · exact hlt

private lemma params_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    6e6 ≤ x ^ ((1 : ℝ) / 3) ∧ 1 ≤ U x ∧ 4 * U x ≤ x ∧
      x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x ∧
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ U x → 4 * Real.exp 2 ≤ x / m := by
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 3) with htdef
  set w := x ^ ((2 : ℝ) / 3) with hwdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have htw : t * w = x := by
    rw [htdef, hwdef, ← Real.rpow_add hx0]; norm_num
  have hw : w = t * t := by
    have h := Real.rpow_add hx0 ((1:ℝ)/3) ((1:ℝ)/3)
    have e : ((1:ℝ)/3) + ((1:ℝ)/3) = (2:ℝ)/3 := by norm_num
    rw [e] at h
    rw [hwdef, htdef]
    exact h
  have h6 : (6e6 : ℝ) ^ (3 : ℕ) ≤ x := by
    have e : (6e6 : ℝ) ^ (3 : ℕ) = 2.16e20 := by norm_num
    rw [e]; exact hx
  have ht : (6e6 : ℝ) ≤ t := by
    rw [htdef]
    have h1 : ((6e6 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h6 (by norm_num)
    have h2 : ((6e6 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 6e6 := by
      rw [← Real.rpow_natCast (6e6) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 6e6)]
      norm_num
    linarith
  have hs0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hs6 : Real.sqrt 6 ≤ 5 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hs1 : (1:ℝ) ≤ Real.sqrt 6 := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 6 by norm_num)
  have hK0 : 0 < 500 * Real.sqrt 6 := by positivity
  refine ⟨ht, ?_, ?_, htw, ?_⟩
  · show 1 ≤ U x
    unfold U
    rw [← htdef]
    have h1 : (1:ℝ) ≤ 500 * Real.sqrt 6 := by nlinarith
    have := mul_le_mul h1 ht (by norm_num) hK0.le
    linarith
  · unfold U
    rw [← htdef, ← htw, hw]
    have hsq : 4 * (500 * Real.sqrt 6) ≤ t * t := by nlinarith [ht, hs6, hs0]
    have hmul := mul_le_mul_of_nonneg_right hsq ht0.le
    nlinarith [hmul]
  · intro m hm1 hmU
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hexp40 : 4 * Real.exp 2 ≤ 40 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3 : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
      rw [h2]; nlinarith [Real.exp_pos 2]
    have hUeq : x / U x = t * t / (500 * Real.sqrt 6) := by
      unfold U
      rw [← htdef, ← htw, hw]
      have htne : t ≠ 0 := ht0.ne'
      field_simp
    have hle : x / U x ≤ x / m := div_le_div_of_nonneg_left hx0.le hm0 hmU
    have h40 : (40:ℝ) ≤ x / U x := by
      rw [hUeq, le_div_iff₀ hK0]
      have hKle : 500 * Real.sqrt 6 ≤ 2500 := by nlinarith [hs0, hs6]
      have h1 : (40:ℝ) * (500 * Real.sqrt 6) ≤ 40 * 2500 := by nlinarith
      have h2 : (40:ℝ) * 2500 ≤ t * t := by nlinarith [ht, ht0]
      linarith
    linarith

private lemma log_envelope_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    Real.log x / x ^ ((1 : ℝ) / 3) ≤ 47 / 6e6 ∧
      Real.log x ^ 2 / x ^ ((1 : ℝ) / 3) ≤ 47 ^ 2 / 6e6 := by
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 3) with htdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have hx00 : (0:ℝ) < 2.16e20 := by norm_num
  set s := x / 2.16e20 with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef]; rw [le_div_iff₀ hx00]; linarith
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  set w := s ^ ((1 : ℝ) / 6) with hwdef
  have hw1 : 1 ≤ w := by
    rw [hwdef]
    exact Real.one_le_rpow hs1 (by norm_num)
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw1
  have hw6 : w ^ (6 : ℕ) = s := by
    rw [hwdef, ← Real.rpow_natCast w 6, ← Real.rpow_mul hs0.le]
    norm_num
  have hlogx0 : Real.log 2.16e20 < 47 := MinorMain.L_bounds.2
  have hlogs : Real.log s = 6 * Real.log w := by
    rw [← hw6, Real.log_pow]; norm_num
  have hlogw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw0
  have hxeq : x = 2.16e20 * s := by rw [hsdef]; field_simp
  have hlogx : Real.log x ≤ 47 * w := by
    rw [hxeq, Real.log_mul hx00.ne' hs0.ne']
    nlinarith [hlogs, hlogw, hlogx0, hw1]
  have ht : t = 6e6 * w ^ (2 : ℕ) := by
    rw [htdef, hxeq]
    have e : (2.16e20 : ℝ) = (6e6 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [e]
    rw [Real.mul_rpow (by positivity) hs0.le]
    have h1 : ((6e6:ℝ)^(3:ℕ)) ^ ((1:ℝ)/3) = 6e6 := by
      have hh := Real.rpow_mul (by norm_num : (0:ℝ) ≤ 6e6) (3:ℝ) ((1:ℝ)/3)
      rw [show (3:ℝ) * ((1:ℝ)/3) = 1 by norm_num, Real.rpow_one] at hh
      have hh' : ((6e6:ℝ)^(3:ℕ)) = (6e6)^(3:ℝ) := (Real.rpow_natCast (6e6) 3).symm
      rw [hh']
      exact hh.symm
    have h2 : s ^ ((1 : ℝ) / 3) = w ^ (2 : ℕ) := by
      have hh2 := Real.rpow_mul hs0.le ((1:ℝ)/6) (2:ℝ)
      rw [show ((1:ℝ)/6)*(2:ℝ) = (1:ℝ)/3 by norm_num] at hh2
      rw [hwdef, ← Real.rpow_natCast (s ^ ((1:ℝ)/6)) 2]
      exact hh2
    rw [h2, h1]
  have hlogx' : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  constructor
  · rw [div_le_iff₀ ht0, ht]
    have h47 : Real.log x ≤ 47 * w ^ (2 : ℕ) := by
      have : w ≤ w ^ (2:ℕ) := by nlinarith [hw1]
      nlinarith [hlogx, this]
    have : (47 / 6e6 : ℝ) * (6e6 * w ^ (2 : ℕ)) = 47 * w ^ (2 : ℕ) := by
      field_simp
    rw [this]; exact h47
  · rw [div_le_iff₀ ht0, ht]
    have hl2 : Real.log x ^ 2 ≤ (47 * w ^ (2 : ℕ)) ^ 2 := by
      have h1 : Real.log x ^ 2 ≤ (47 * w) ^ 2 := by nlinarith [hlogx, hlogx']
      have h2 : (47 * w) ^ 2 ≤ (47 * w ^ (2 : ℕ)) ^ 2 := by
        have : w ≤ w ^ (2:ℕ) := by nlinarith [hw1]
        nlinarith [hw0]
      linarith
    have : (47 ^ 2 / 6e6 : ℝ) * (6e6 * w ^ (2 : ℕ)) = 47 ^ 2 * w ^ (2 : ℕ) := by
      field_simp
    rw [this]
    have hsq : (47 * w ^ (2 : ℕ)) ^ 2 = 47 ^ 2 * (w ^ (2 : ℕ)) ^ 2 := by ring
    nlinarith [hl2, hsq, hw0]


lemma witness_min_k7q2 : min (1 : ℝ) (0.798437 / (1 / 2 : ℝ) ^ 2) = 1 := by
  norm_num


private lemma reapprox_k7q2 (α V : ℝ) (hV : 1 ≤ V) :
    ∃ a' : ℤ, ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ 2 * V ∧ Int.gcd a' q' = 1 ∧
      ∀ m : ℕ, (m : ℝ) ≤ V → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q') := by
  have hV0 : (0:ℝ) < V := by linarith
  set n : ℕ := ⌊2 * V⌋₊ with hn
  have hnpos : 0 < n := by
    have h1 : (1:ℝ) ≤ 2 * V := by linarith
    have h2 : 1 ≤ n := Nat.le_floor (by exact_mod_cast h1)
    omega
  obtain ⟨r, herr, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le (2 * α) hnpos
  have hden : 1 ≤ r.den := Rat.den_pos r
  have hdenle : (r.den : ℝ) ≤ 2 * V := by
    have h1 : (r.den : ℝ) ≤ n := by exact_mod_cast hrden
    have h2 : (n : ℝ) ≤ 2 * V := Nat.floor_le (by positivity)
    linarith
  have hgcd : Int.gcd r.num r.den = 1 := by
    have h := r.reduced
    simpa [Int.gcd] using h.gcd_eq_one
  refine ⟨r.num, r.den, hden, hdenle, hgcd, ?_⟩
  intro m hmV
  have hqpos : (0:ℝ) < r.den := by exact_mod_cast Rat.den_pos r
  have hdiff : 2 * α * m - (r.num : ℝ) * m / r.den = m * (2 * α - (r : ℝ)) := by
    rw [Rat.cast_def]; field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m:ℝ) * |2 * α - (r : ℝ)| ≤ V * (1 / (((n:ℝ) + 1) * (r.den : ℝ))) :=
    mul_le_mul hmV herr (abs_nonneg _) hV0.le
  have h2V : 2 * V < (n : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * V)
    have e : ((n : ℕ) : ℝ) = (⌊2 * V⌋₊ : ℝ) := by rw [hn]
    push_cast at this ⊢
    rw [e]; exact this
  have h3 : V * (1 / (((n:ℝ) + 1) * (r.den : ℝ))) ≤ 1 / (2 * (r.den : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : V * 2 ≤ V * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hV0.le
    nlinarith [hV0, hqpos]
  linarith

private lemma weight_affine_k7q2 (ρ t : ℝ) (hρ : 0 < ρ) :
    eta2rho ρ t = Real.log (ρ / 4) * eta2 t + eta2rho 4 t := by
  by_cases ht : 0 < t
  · simp only [eta2rho]
    have hmul : ρ / 4 * (4 * t) = ρ * t := by ring
    rw [← hmul, Real.log_mul (by positivity) (by positivity)]
    ring
  · simp [eta2rho, eta2, ht]

private lemma split_k7q2 (ρ ξ : ℝ) (hρ : 0 < ρ) :
    fhat (eta2rho ρ) ξ = (Real.log (ρ / 4) : ℂ) * fhat eta2 ξ + fhat (eta2rho 4) ξ := by
  have hc : Continuous (fun t : ℝ => e (-(t * ξ))) := by
    unfold e; fun_prop
  have i2 : Integrable (fun t : ℝ => e (-(t * ξ)) * (eta2 t : ℂ)) :=
    eta2_integrable.ofReal.bdd_mul hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => (norm_e _).le))
  have i4 : Integrable (fun t : ℝ => e (-(t * ξ)) * (eta2rho 4 t : ℂ)) :=
    (eta2rho_integrable (by norm_num : (0 : ℝ) < 4)).ofReal.bdd_mul
      hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => (norm_e _).le))
  have heq : (fun t : ℝ => e (-(t * ξ)) * (eta2rho ρ t : ℂ)) =
      (fun t : ℝ => (Real.log (ρ / 4) : ℂ) * (e (-(t * ξ)) * (eta2 t : ℂ))) +
      (fun t : ℝ => e (-(t * ξ)) * (eta2rho 4 t : ℂ)) := by
    funext t
    rw [weight_affine_k7q2 ρ t hρ]
    simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  unfold fhat
  rw [heq, integral_add' (i2.const_mul (Real.log (ρ / 4) : ℂ)) i4, integral_const_mul]



private lemma integral_log_sq_pos_k7q2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, Real.log t ^ 2) =
      b * (Real.log b ^ 2 - 2 * Real.log b + 2) -
        a * (Real.log a ^ 2 - 2 * Real.log a + 2) := by
  have hpos : ∀ t ∈ uIcc a b, 0 < t := fun t ht =>
    lt_of_lt_of_le (lt_min ha hb) ht.1
  have hc : ContinuousOn (fun t : ℝ => Real.log t) (uIcc a b) :=
    continuousOn_id.log (fun t ht => (hpos t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t)]
  · ring
  · intro t ht
    have hl := Real.hasDerivAt_log (hpos t ht).ne'
    have hd := (((hasDerivAt_id' t).mul (hl.pow 2)).sub
      (((hasDerivAt_id' t).const_mul 2).mul hl)).add
      ((hasDerivAt_id' t).const_mul 2)
    exact hd.congr_deriv (by simp only [Pi.pow_apply]; field_simp [(hpos t ht).ne']; ring)
  · exact (hc.pow 2).intervalIntegrable

private lemma integral_abs_log_eta2_k7q2 : (∫ t, |Real.log t * eta2 t|) = 2 - Real.log 4 := by
  have hL : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hR : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hc : ContinuousOn (fun t : ℝ => |Real.log t * eta2 t|) (Ioi 0) :=
    ((continuousOn_id.log (fun t ht => ne_of_gt ht)).mul eta2_continuous.continuousOn).abs
  have hcL : ContinuousOn (fun t : ℝ => Real.log (4 * t)) (Icc (1 / 4) (1 / 2)) := by
    apply (continuousOn_const.mul continuousOn_id).log
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact mul_ne_zero (by norm_num) ht0.ne'
  have iLogL : IntervalIntegrable (fun t => Real.log (4 * t)) volume (1 / 4) (1 / 2) :=
    hcL.intervalIntegrable_of_Icc hL
  have iSqL : IntervalIntegrable (fun t => Real.log (4 * t) ^ 2) volume (1 / 4) (1 / 2) :=
    (hcL.pow 2).intervalIntegrable_of_Icc hL
  have iaL : IntervalIntegrable (fun t => |Real.log t * eta2 t|) volume (1 / 4) (1 / 2) :=
    (hc.mono (fun t ht => show 0 < t from by linarith [ht.1])).intervalIntegrable_of_Icc hL
  have iaR : IntervalIntegrable (fun t => |Real.log t * eta2 t|) volume (1 / 2) 1 :=
    (hc.mono (fun t ht => show 0 < t from by linarith [ht.1])).intervalIntegrable_of_Icc hR
  have eL : (∫ t in (1 / 4 : ℝ)..(1 / 2), |Real.log t * eta2 t|) =
      4 * Real.log 4 * (∫ t in (1 / 4 : ℝ)..(1 / 2), Real.log (4 * t)) -
        4 * (∫ t in (1 / 4 : ℝ)..(1 / 2), Real.log (4 * t) ^ 2) := by
    rw [intervalIntegral.integral_congr (g := fun t =>
      4 * Real.log 4 * Real.log (4 * t) - 4 * Real.log (4 * t) ^ 2)]
    · rw [intervalIntegral.integral_sub (iLogL.const_mul _) (iSqL.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · intro t ht
      rw [uIcc_of_le hL] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hn : Real.log t ≤ 0 := Real.log_nonpos ht0.le (by linarith [ht.2])
      dsimp only
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn (eta2_nonneg t)),
        eta2_of_mem_left ht.1 ht.2, Real.log_mul (by norm_num) ht0.ne']
      ring
  have eR : (∫ t in (1 / 2 : ℝ)..1, |Real.log t * eta2 t|) =
      4 * (∫ t in (1 / 2 : ℝ)..1, Real.log t ^ 2) := by
    rw [intervalIntegral.integral_congr (g := fun t => 4 * Real.log t ^ 2),
      intervalIntegral.integral_const_mul]
    intro t ht
    rw [uIcc_of_le hR] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hn : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
    dsimp only
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn (eta2_nonneg t)),
      eta2_of_mem_right ht.1 ht.2]
    ring
  have jL1 : (∫ t in (1 / 4 : ℝ)..(1 / 2), Real.log (4 * t)) =
      (2 * Real.log 2 - 1) / 4 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.log t)
      (by norm_num : (4 : ℝ) ≠ 0), integral_log]
    norm_num
    ring
  have jL2 : (∫ t in (1 / 4 : ℝ)..(1 / 2), Real.log (4 * t) ^ 2) =
      (2 * Real.log 2 ^ 2 - 4 * Real.log 2 + 2) / 4 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.log t ^ 2)
      (by norm_num : (4 : ℝ) ≠ 0), integral_log_sq_pos_k7q2 _ _ (by norm_num) (by norm_num)]
    norm_num
    ring
  have hh : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have jR2 : (∫ t in (1 / 2 : ℝ)..1, Real.log t ^ 2) =
      (4 - 2 * Real.log 2 ^ 2 - 4 * Real.log 2) / 4 := by
    rw [integral_log_sq_pos_k7q2 _ _ (by norm_num) (by norm_num), hh]
    norm_num
    ring
  have hwhole : (∫ t, |Real.log t * eta2 t|) =
      ∫ t in (1 / 4 : ℝ)..1, |Real.log t * eta2 t| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (1 / 4 : ℝ) 1)]
    · rw [← intervalIntegral.integral_of_le (hL.trans hR)]
    · intro t ht
      have hz : eta2 t = 0 := by
        apply le_antisymm _ (eta2_nonneg t)
        apply le_of_not_gt
        intro hp
        have hs := (eta2_pos_iff t).1 hp
        exact ht ⟨hs.1, hs.2.le⟩
      rw [hz, mul_zero, abs_zero]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals iaL iaR,
    eL, eR, jL1, jL2, jR2, h4]
  ring

private lemma integral_log_eta2_k7q2 : (∫ t, Real.log t * eta2 t) = -(2 - Real.log 4) := by
  have h := integral_abs_log_eta2_k7q2
  have hneg : (fun t => |Real.log t * eta2 t|) = fun t => -(Real.log t * eta2 t) := by
    funext t
    by_cases ht : 0 < t
    · by_cases hp : 0 < eta2 t
      · have hs := (eta2_pos_iff t).1 hp
        have hneg : Real.log t * eta2 t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith [hs.1]) hs.2.le) hp.le
        rw [abs_of_nonpos hneg]
      · push_neg at hp
        have hz : eta2 t = 0 := le_antisymm hp (eta2_nonneg t)
        rw [hz, mul_zero, abs_zero, neg_zero]
    · have hz : eta2 t = 0 := by simp [eta2, ht]
      rw [hz, mul_zero, abs_zero, neg_zero]
  rw [hneg, MeasureTheory.integral_neg] at h
  linarith

private lemma integrable_log_eta2_k7q2 : Integrable (fun t : ℝ => Real.log t * eta2 t) := by
  have hc : ContinuousOn (fun t : ℝ => Real.log t * eta2 t) (Icc (1 / 4) 1) :=
    ((continuousOn_id.log (fun t ht => by
        have : (0:ℝ) < t := by linarith [ht.1]
        exact ne_of_gt this)).mul eta2_continuous.continuousOn)
  have hOn : IntegrableOn (fun t : ℝ => Real.log t * eta2 t) (Icc (1 / 4) 1) :=
    hc.integrableOn_Icc
  refine integrableOn_iff_integrable_of_support_subset (s := Icc (1 / 4 : ℝ) 1) ?_ |>.mp hOn
  intro t ht
  have hne : eta2 t ≠ 0 := by
    intro hz; apply ht; simp [hz]
  exact eta2_support hne

private lemma integral_eta2rho4_k7q2 : (∫ t, |eta2rho 4 t|) = 2 * Real.log 4 - 2 := by
  have hpt : (fun t : ℝ => |eta2rho 4 t|) =
      fun t => Real.log 4 * eta2 t + Real.log t * eta2 t := by
    funext t
    by_cases ht : 0 < t
    · by_cases hp : 0 < eta2 t
      · have hs := (eta2_pos_iff t).1 hp
        have hlog4 : 0 ≤ Real.log (4 * t) := Real.log_nonneg (by linarith [hs.1])
        have he : eta2rho 4 t = Real.log (4 * t) * eta2 t := rfl
        rw [he, abs_of_nonneg (mul_nonneg hlog4 hp.le),
          Real.log_mul (by norm_num : (4:ℝ) ≠ 0) ht.ne']
        ring
      · push_neg at hp
        have hz : eta2 t = 0 := le_antisymm hp (eta2_nonneg t)
        simp [eta2rho, hz]
    · have hz : eta2 t = 0 := by simp [eta2, ht]
      simp [eta2rho, hz]
  rw [hpt, MeasureTheory.integral_add (eta2_integrable.const_mul (Real.log 4))
      integrable_log_eta2_k7q2, MeasureTheory.integral_const_mul,
    integral_eta2, integral_log_eta2_k7q2]
  ring

private lemma sizes_k7q2 (ξ : ℝ) :
    ‖fhat eta2 ξ‖ ≤ 1 ∧ ‖fhat (eta2rho 4) ξ‖ ≤ 2 * Real.log 4 - 2 := by
  constructor
  · exact norm_fhat_eta2_le_one ξ
  · calc ‖fhat (eta2rho 4) ξ‖ ≤ ∫ t, |eta2rho 4 t| := norm_fhat_le_integral_abs _ _
      _ = 2 * Real.log 4 - 2 := integral_eta2rho4_k7q2

private lemma separation_k7q2 (x α : ℝ) (a : ℤ) (q : ℕ) (δ : ℝ) (h : MinorHyp x α a q δ)
    (hq : x ^ ((1 : ℝ) / 3) / 6 < q) (a' : ℤ) (q' : ℕ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1) (hsmall : (q' : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6) :
    8 * (x ^ ((1 : ℝ) / 3) / 6) * (1 - 2 / (9 * x ^ ((1 : ℝ) / 3))) ≤
      q' * |x * (2 * α - a' / q')| := by
  have hx : 2.16e20 ≤ x := h.1
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have htw : t * x ^ ((2 : ℝ) / 3) = x := by
    rw [ht, ← Real.rpow_add hx0]; norm_num
  have hw : x ^ ((2 : ℝ) / 3) = t * t := by
    have hh := Real.rpow_add hx0 ((1:ℝ)/3) ((1:ℝ)/3)
    have e : ((1:ℝ)/3) + ((1:ℝ)/3) = (2:ℝ)/3 := by norm_num
    rw [e] at hh
    rw [ht]
    exact hh
  have hq1 : 1 ≤ q := h.2.1
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqQ : (q : ℝ) ≤ 3 / 4 * x ^ ((2 : ℝ) / 3) := h.2.2.2.1
  have hgcd : Int.gcd a q = 1 := h.2.2.2.2.1
  have hδ : |δ / x| ≤ 1 / ((q : ℝ) * (3 / 4 * x ^ ((2 : ℝ) / 3))) := h.2.2.2.2.2
  have heq : 2 * α = (a : ℝ) / q + δ / x := h.2.2.1
  have hq'0 : (0:ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  have hQ1 : (0:ℝ) < 3 / 4 * x ^ ((2 : ℝ) / 3) := by positivity
  have hyq : t / 6 < (q : ℝ) := hq
  have hyq' : (q' : ℝ) ≤ t / 6 := hsmall
  -- distinct fractions
  have hne : (a : ℝ) / q ≠ (a' : ℝ) / q' := by
    intro he
    have hcast : (a : ℝ) * q' = (a' : ℝ) * q := by
      field_simp [hq0.ne', hq'0.ne'] at he
      linarith
    have hcastZ : a * (q' : ℤ) = a' * (q : ℤ) := by exact_mod_cast hcast
    have hc0 : Int.gcd (q : ℤ) a = 1 := by rw [Int.gcd_comm]; exact hgcd
    have hdvd : (q : ℤ) ∣ (q' : ℤ) := by
      have h2 : (q : ℤ) ∣ a * (q' : ℤ) := by
        refine ⟨a', ?_⟩
        rw [mul_comm (q : ℤ) a']
        exact hcastZ
      exact Int.dvd_of_dvd_mul_right_of_gcd_one h2 hc0
    have hqle : q ≤ q' := by exact_mod_cast Int.le_of_dvd (by omega) hdvd
    have hq'le : (q' : ℝ) ≤ t / 6 := hsmall
    have : (q : ℝ) ≤ t / 6 := le_trans (by exact_mod_cast hqle) hq'le
    linarith
  have hgapZ : (1:ℤ) ≤ |a * (q' : ℤ) - a' * (q : ℤ)| := by
    have hnz : a * (q' : ℤ) - a' * (q : ℤ) ≠ 0 := by
      intro hz
      apply hne
      have : (a : ℝ) * q' = (a' : ℝ) * q := by
        have := congrArg (fun z : ℤ => (z:ℝ)) hz
        push_cast at this
        linarith
      field_simp [hq0.ne', hq'0.ne']
      linarith
    exact Int.one_le_abs hnz
  have hgap : 1 / ((q : ℝ) * q') ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
    have hd : (a : ℝ) / q - (a' : ℝ) / q' = ((a * (q' : ℤ) - a' * (q : ℤ) : ℤ) : ℝ) / ((q:ℝ) * q') := by
      push_cast; field_simp [hq0.ne', hq'0.ne']
    rw [hd, abs_div, abs_of_pos (by positivity : (0:ℝ) < (q:ℝ) * q')]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := hgapZ
    have h2 : ((1:ℤ) : ℝ) ≤ |((a * (q' : ℤ) - a' * (q : ℤ)) : ℤ)| := by exact_mod_cast this
    simpa using h2
  have hdiff : (a : ℝ) / q - (a' : ℝ) / q' = (2 * α - a' / q') - δ / x := by
    rw [heq]; ring
  have htri : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ |2 * α - a' / q'| + 1 / ((q : ℝ) * (3 / 4 * x ^ ((2 : ℝ) / 3))) := by
    rw [hdiff]
    calc |(2 * α - a' / q') - δ / x| ≤ |2 * α - a' / q'| + |δ / x| := abs_sub _ _
      _ ≤ _ := by linarith [hδ]
  have hb1 : |2 * α - a' / q'| ≥ 1 / ((q : ℝ) * q') - 1 / ((q : ℝ) * (3 / 4 * x ^ ((2 : ℝ) / 3))) := by
    linarith
  have hQeq : (3 / 4 * x ^ ((2 : ℝ) / 3)) = 3 / 4 * (t * t) := by rw [hw]
  have hq'lt : (q' : ℝ) < 3 / 4 * x ^ ((2 : ℝ) / 3) := by
    rw [hQeq]; nlinarith [hq'0, ht0, hyq', show t / 6 < t * t * 3 / 4 by nlinarith [ht0]]
  have hbr : 0 ≤ 1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3)) := by
    have := hq'lt
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ hQ1 hq'0]
    nlinarith [hq'lt]
  have hstep : |2 * α - a' / q'| ≥ (1 / (q : ℝ)) * (1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) := by
    have : 1 / ((q : ℝ) * q') - 1 / ((q : ℝ) * (3 / 4 * x ^ ((2 : ℝ) / 3))) =
        (1 / (q : ℝ)) * (1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) := by
      field_simp
    linarith
  have hqleQ : (1 / (q : ℝ)) ≥ 1 / (3 / 4 * x ^ ((2 : ℝ) / 3)) := by
    rw [ge_iff_le, div_le_div_iff₀ hQ1 hq0]
    nlinarith [hqQ]
  have hstep2 : |2 * α - a' / q'| ≥ (1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) *
      (1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) := by
    have := mul_le_mul_of_nonneg_right hqleQ hbr
    nlinarith
  rw [abs_mul, abs_of_pos hx0]
  -- multiply bound by x q'
  have hmul : x * q' * ((1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) *
      (1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3)))) ≤
      x * q' * |2 * α - a' / q'| := by
    apply mul_le_mul_of_nonneg_left hstep2 (by positivity)
  have hL : x * q' * ((1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) *
      (1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3)))) =
      (x / (3 / 4 * x ^ ((2 : ℝ) / 3))) * (1 - (q' : ℝ) / (3 / 4 * x ^ ((2 : ℝ) / 3))) := by
    field_simp [hQ1.ne', hq'0.ne']
  have hxeq : x = t * (t * t) := by
    rw [← hw]; exact htw.symm
  have hxQ : x / (3 / 4 * x ^ ((2 : ℝ) / 3)) = 8 * (t / 6) := by
    rw [hQeq, hxeq]
    field_simp [ht0.ne']
    ring
  have hratio : (q' : ℝ) / (3 / 4 * x ^ ((2 : ℝ) / 3)) ≤ 2 / (9 * t) := by
    rw [hQeq, div_le_div_iff₀ (by positivity : (0:ℝ) < 3 / 4 * (t * t)) (by positivity : (0:ℝ) < 9 * t)]
    have h1 : (q' : ℝ) ≤ t / 6 := hyq'
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 9 * t)
    linarith [hmul, show 9 * t * (t / 6) = 2 * (3 / 4 * (t * t)) by ring]
  have hQpos : (0:ℝ) < 3 / 4 * x ^ ((2 : ℝ) / 3) := hQ1
  have hbracket : 1 - (q' : ℝ) / (3 / 4 * x ^ ((2 : ℝ) / 3)) ≥ 1 - 2 / (9 * t) := by linarith
  have hprod : (x / (3 / 4 * x ^ ((2 : ℝ) / 3))) * (1 - (q' : ℝ) / (3 / 4 * x ^ ((2 : ℝ) / 3))) ≥
      (8 * (t / 6)) * (1 - 2 / (9 * t)) := by
    rw [← hxQ]
    apply mul_le_mul_of_nonneg_left hbracket (by positivity)
  have hfin : x * q' * |2 * α - a' / q'| = q' * (x * |2 * α - a' / q'|) := by ring
  have hxabs : |x * (2 * α - a' / q')| = x * |2 * α - a' / q'| := by
    rw [abs_mul, abs_of_pos hx0]
  calc 8 * (x ^ ((1 : ℝ) / 3) / 6) * (1 - 2 / (9 * x ^ ((1 : ℝ) / 3))) = (8 * (t / 6)) * (1 - 2 / (9 * t)) := by rw [ht]
    _ ≤ (x / (3 / 4 * x ^ ((2 : ℝ) / 3))) * (1 - (q' : ℝ) / (3 / 4 * x ^ ((2 : ℝ) / 3))) := hprod
    _ = x * q' * ((1 / (3 / 4 * x ^ ((2 : ℝ) / 3))) *
        (1 / (q' : ℝ) - 1 / (3 / 4 * x ^ ((2 : ℝ) / 3)))) := hL.symm
    _ ≤ x * q' * |2 * α - a' / q'| := hmul
    _ = (q' : ℝ) * |x * (2 * α - (a' : ℝ) / q')| := by
      rw [hxabs]; ring
  exact mul_le_mul_of_nonneg_left hxabs.le (by positivity)

private lemma res_err_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) (q' : ℕ) :
    ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        32 * ((m : ℝ) / x) * Real.log (x / (4 * m)) ≤
      32 * Real.log x * U x ^ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hU1 : 1 ≤ U x := (params_k7q2 x hx).2.1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hNle : (⌊U x⌋₊ : ℝ) ≤ U x := Nat.floor_le (by linarith)
  have hterm : ∀ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
      32 * ((m : ℝ) / x) * Real.log (x / (4 * m)) ≤
      32 * ((m : ℝ) / x) * Real.log x := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have harg : x / (4 * m) ≤ x := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * m)]
      have hm1 : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have h4 : (1:ℝ) ≤ 4 * m := by linarith
      nlinarith [mul_nonneg hx0.le (show (0:ℝ) ≤ 4 * m - 1 by linarith)]
    have hpos : 0 < x / (4 * m) := by positivity
    have hlog := Real.log_le_log hpos harg
    have h320 : 0 ≤ 32 * ((m : ℝ) / x) := by positivity
    exact mul_le_mul_of_nonneg_left hlog h320
  have hsum1 : ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
      32 * ((m : ℝ) / x) * Real.log (x / (4 * m)) ≤
      ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        32 * ((m : ℝ) / x) * Real.log x :=
    Finset.sum_le_sum hterm
  have hsum2 : ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
      32 * ((m : ℝ) / x) * Real.log x =
      (32 * Real.log x / x) * ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m), (m : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hsub : ((Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) : Finset ℕ) ⊆ Finset.Icc 1 ⌊U x⌋₊ := by
    intro m hm; simp only [Finset.mem_filter] at hm; exact hm.1
  have hsumS : ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m), (m : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 ⌊U x⌋₊, (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro m _ _; positivity)
  have hIcc : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, (m : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp [Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert (by simp [Finset.mem_Icc])]
      rw [ih]
      push_cast
      ring
  have hN : ∑ m ∈ Finset.Icc 1 ⌊U x⌋₊, (m : ℝ) ≤ U x ^ 2 := by
    rw [hIcc]
    have hN0 : (0:ℝ) ≤ (⌊U x⌋₊ : ℝ) := by positivity
    have hNu : (⌊U x⌋₊ : ℝ) + 1 ≤ 2 * U x := by linarith
    have : (⌊U x⌋₊ : ℝ) * ((⌊U x⌋₊ : ℝ) + 1) ≤ (U x) * (2 * U x) := by
      apply mul_le_mul hNle hNu (by positivity) (by linarith)
    nlinarith [this]
  have h32 : 0 ≤ 32 * Real.log x / x := by positivity
  calc ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        32 * ((m : ℝ) / x) * Real.log (x / (4 * m))
      ≤ ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
          32 * ((m : ℝ) / x) * Real.log x := hsum1
    _ = (32 * Real.log x / x) *
          ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m), (m : ℝ) := hsum2
    _ ≤ (32 * Real.log x / x) * U x ^ 2 := mul_le_mul_of_nonneg_left (hsumS.trans hN) h32
    _ = 32 * Real.log x * U x ^ 2 / x := by ring

private lemma eta2_zero_of_le_quarter_k7q2 {t : ℝ} (h : t ≤ 1 / 4) : eta2 t = 0 := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact eta2_of_lt h
  · rw [eta2_of_mem_left le_rfl (by norm_num)]; norm_num

private lemma eta2_zero_of_one_le_k7q2 {t : ℝ} (h : 1 ≤ t) : eta2 t = 0 := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact eta2_of_gt h
  · rw [eta2_of_mem_right (by norm_num) le_rfl]; norm_num

private lemma odd_reindex_k7q2 (N : ℕ) (f : ℕ → ℂ) (hf : ∀ k, N ≤ k → f k = 0) :
    ∑ k ∈ (Finset.range N).filter Odd, f k = ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  have hinj : Set.InjOn (fun j : ℕ => 2 * j + 1) ↑(Finset.range N) := by
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only at h
    omega
  rw [← Finset.sum_image hinj]
  have himg : (Finset.range N).image (fun j : ℕ => 2 * j + 1) =
      (Finset.range (2 * N)).filter Odd := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨hk, hodd⟩
      exact ⟨k / 2, by omega, by omega⟩
  rw [himg]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.range (2 * N)).filter Odd)
      (p := fun k => k < N), add_comm]
  have hzero : ∑ k ∈ ((Finset.range (2 * N)).filter Odd).filter (fun k => ¬ k < N), f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact hf k (by omega)
  rw [hzero, zero_add]
  apply Finset.sum_congr
  · apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
    omega
  · intro k hk; rfl

private lemma decomp_k7q2 (α x : ℝ) (hx : 0 < x) :
    I₁ α x = ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter Odd,
      (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range ⌈x⌉₊,
          ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
            e (α * m * (2 * k + 1)) := by
  set N := ⌈x⌉₊ with hNdef
  set W := ⌊U x⌋₊ with hWdef
  have hxN : ∀ n : ℕ, n < N → (n : ℝ) < x := fun n hn => Nat.lt_ceil.mp hn
  have hNpos : 0 < N := Nat.ceil_pos.mpr hx
  -- Step 1: I₁ as sum over odd n in range N
  have hLHS : I₁ α x = ∑ n ∈ (Finset.range N).filter Odd,
      (((cut (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (U x) * ArithmeticFunction.log) n : ℝ) : ℂ) *
        (e (α * n) * (eta2 (n / x) : ℂ)) := by
    unfold I₁ weighted
    trans ∑ n ∈ Finset.range N,
        (if Odd n then
          ((((cut (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (U x) * ArithmeticFunction.log) n : ℝ) : ℂ) *
            (e (α * n) * (eta2 (n / x) : ℂ))) else 0)
    · apply Finset.sum_congr rfl
      intro n hn
      by_cases ho : Odd n <;> simp [ho]
    · rw [← Finset.sum_filter]
  -- Step 2: expand the convolution
  have hconv : ∀ n ∈ (Finset.range N).filter Odd,
      (((cut (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (U x) * ArithmeticFunction.log) n : ℝ) : ℂ) =
      ∑ p ∈ n.divisorsAntidiagonal,
        ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) := by
    intro n hn
    rw [ArithmeticFunction.mul_apply]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [ArithmeticFunction.log_apply, cut, ArithmeticFunction.coe_mk]
    rfl
  have hE : I₁ α x = ∑ n ∈ (Finset.range N).filter Odd,
      ∑ p ∈ n.divisorsAntidiagonal,
        ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) *
          (e (α * n) * (eta2 (n / x) : ℂ)) := by
    rw [hLHS]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hconv n hn, Finset.sum_mul]
  -- Step 3: sigma form
  set s := (Finset.range N).filter Odd with hsdef
  have hS : I₁ α x = ∑ a ∈ s.sigma (fun n => n.divisorsAntidiagonal),
      ((((if (a.2.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius a.2.1 : ℤ) : ℝ) else 0) * Real.log (a.2.2 : ℝ) : ℝ)) : ℂ) *
        (e (α * a.1) * (eta2 (a.1 / x) : ℂ)) := by
    rw [hE, Finset.sum_sigma']
  -- Step 4: bijection to product set
  set t := (s ×ˢ s).filter (fun p : ℕ × ℕ => p.1 * p.2 < N) with htdef
  have hP : I₁ α x = ∑ p ∈ t,
      ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) *
        (e (α * (p.1 * p.2)) * (eta2 ((p.1 * p.2) / x) : ℂ)) := by
    rw [hS]
    refine Finset.sum_bij (fun a ha => a.2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma] at ha
      have hmn := (Nat.mem_divisorsAntidiagonal.mp ha.2).1
      have hn0 := (Nat.mem_divisorsAntidiagonal.mp ha.2).2
      simp only [hsdef, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨hnlt, hno⟩ := ha.1
      have hmul : a.2.1 * a.2.2 = a.1 := hmn
      have hodd : Odd a.2.1 ∧ Odd a.2.2 := Nat.odd_mul.mp (hmul ▸ hno)
      have hp1 : 0 < a.2.1 := by
        by_contra h0
        have : a.2.1 = 0 := by omega
        rw [this] at hmul; simp at hmul; omega
      have hp2 : 0 < a.2.2 := by
        by_contra h0
        have : a.2.2 = 0 := by omega
        rw [this] at hmul; simp at hmul; omega
      have hlt' : a.2.1 * a.2.2 < N := by rw [hmul]; exact hnlt
      have h1 : a.2.1 < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right a.2.1 hp2) hlt'
      have h2 : a.2.2 < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left a.2.2 hp1) hlt'
      rw [htdef, Finset.mem_filter, Finset.mem_product, hsdef, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨⟨h1, hodd.1⟩, ⟨h2, hodd.2⟩⟩, hlt'⟩
    · intro a ha b hb heq
      rw [Finset.mem_sigma] at ha hb
      have h1 := (Nat.mem_divisorsAntidiagonal.mp ha.2).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hb.2).1
      have hna : a.1 = b.1 := by rw [← h1, ← h2, heq]
      exact Sigma.ext hna (by simp [heq])
    · intro p hp
      rw [htdef, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨hp1, hp2⟩ := hp.1
      have hlt : p.1 * p.2 < N := hp.2
      rw [hsdef, Finset.mem_filter, Finset.mem_range] at hp1 hp2
      obtain ⟨h1, ho1⟩ := hp1
      obtain ⟨h2, ho2⟩ := hp2
      have hp0 : p.1 * p.2 ≠ 0 := by
        apply Nat.mul_ne_zero
        · have := Nat.odd_iff.mp ho1; omega
        · have := Nat.odd_iff.mp ho2; omega
      refine ⟨⟨p.1 * p.2, p⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, hsdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hlt, Nat.odd_mul.mpr ⟨ho1, ho2⟩⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp0⟩⟩
    · intro a ha
      simp only [Finset.mem_sigma] at ha
      have hmn := (Nat.mem_divisorsAntidiagonal.mp ha.2).1
      have hsub : (a.1 : ℝ) = ((a.2.1 * a.2.2 : ℕ) : ℝ) := by exact_mod_cast hmn.symm
      rw [hsub]
      push_cast
      ring
  -- Step 5: split product sum into m and k
  have hprod : ∑ p ∈ t,
      ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) *
        (e (α * (p.1 * p.2)) * (eta2 ((p.1 * p.2) / x) : ℂ)) =
      ∑ m ∈ s, ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) := by
    rw [htdef, Finset.sum_filter, Finset.sum_product]
  -- Step 6: fixed m inner sum comparison
  have hinner : ∀ m ∈ s,
      ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
      (if ((m : ℕ) : ℝ) ≤ U x then
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) else 0) := by
    intro m hm
    simp only [hsdef, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmN, hmo⟩ := hm
    have hm1 : 1 ≤ m := by
      have : m % 2 = 1 := Nat.odd_iff.mp hmo
      omega
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    by_cases hcut : ((m : ℕ) : ℝ) ≤ U x
    · simp only [hcut, if_true]
      have hstep : ∑ k ∈ s,
          (if m * k < N then
            (((((ArithmeticFunction.moebius m : ℤ) : ℝ) * Real.log (k : ℝ) : ℝ)) : ℂ) *
              (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
            ∑ k ∈ s, ((Real.log (k : ℝ) * eta2 (m * k / x) : ℝ) : ℂ) * e (α * m * k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hlt : m * k < N
        · simp only [hlt, if_true]
          push_cast; ring
        · simp only [hlt, if_false]
          have hge : (1:ℝ) ≤ ((m * k : ℕ) : ℝ) / x := by
            have hxle : x ≤ (N : ℝ) := Nat.le_ceil x
            have h3 : x ≤ ((m * k : ℕ) : ℝ) := le_trans hxle (by exact_mod_cast (le_of_not_gt hlt))
            rw [le_div_iff₀ hx]
            linarith [show (0:ℝ) ≤ ((m * k : ℕ) : ℝ) from by positivity]
          have hzt : eta2 (m * k / x) = 0 := by
            have : m * k / x = ((m * k : ℕ) : ℝ) / x := by push_cast; ring
            rw [this]; exact eta2_zero_of_one_le_k7q2 hge
          rw [hzt]; simp
      rw [hstep]
      congr 1
      have hf : ∀ k : ℕ, N ≤ k → ((Real.log (k : ℝ) * eta2 (m * k / x) : ℝ) : ℂ) * e (α * m * k) = 0 := by
        intro k hk
        have hxle : x ≤ (N : ℝ) := Nat.le_ceil x
        have h3 : x ≤ ((m * k : ℕ) : ℝ) := le_trans hxle (by
          exact_mod_cast (le_trans hk (Nat.le_mul_of_pos_left k hm1)))
        have hge : (1:ℝ) ≤ ((m * k : ℕ) : ℝ) / x := by
          rw [le_div_iff₀ hx]
          linarith [show (0:ℝ) ≤ ((m * k : ℕ) : ℝ) from by positivity]
        have hzt : eta2 (m * k / x) = 0 := by
          have : m * k / x = ((m * k : ℕ) : ℝ) / x := by push_cast; ring
          rw [this]; exact eta2_zero_of_one_le_k7q2 hge
        rw [hzt]; simp
      rw [odd_reindex_k7q2 N (fun k => ((Real.log (k : ℝ) * eta2 (m * k / x) : ℝ) : ℂ) * e (α * m * k)) hf]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    · simp [hcut]
  rw [hP, hprod]
  -- restrict the m-sum to those with cut true
  have hstep1 : ∑ m ∈ s, ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
      ∑ m ∈ s.filter (fun m : ℕ => ((m : ℕ) : ℝ) ≤ U x), ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro m hm_s hm_notin
    simp only [Finset.mem_filter] at hm_notin
    have hc : ¬ ((m : ℕ) : ℝ) ≤ U x := fun h => hm_notin ⟨hm_s, h⟩
    simp [hc]
  rw [hstep1]
  have hstep2 : ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x), ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
      ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) := by
    calc ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x), ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0)
        = ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x),
            (if ((m : ℕ) : ℝ) ≤ U x then
              (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.range N,
                  ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
                    e (α * m * (2 * j + 1)) else 0) :=
          Finset.sum_congr rfl (fun m hm => hinner m (Finset.mem_filter.mp hm).1)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [if_pos (Finset.mem_filter.mp hm).2]
  rw [hstep2]
  have hTzero : ∀ m : ℕ, N ≤ m →
      ∑ j ∈ Finset.range N,
        ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
          e (α * m * (2 * j + 1)) = 0 := by
    intro m hmN
    apply Finset.sum_eq_zero
    intro j hj
    have hxle : x ≤ (N : ℝ) := Nat.le_ceil x
    have hmx : x ≤ (m : ℝ) := le_trans hxle (by exact_mod_cast hmN)
    have h2j : (1:ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * j + 1 by omega)
    have hm0 : (0:ℝ) ≤ (m : ℝ) := by positivity
    have h1 : (m:ℝ) * 1 ≤ (m:ℝ) * ((2 * j + 1 : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_left h2j hm0
    have hge : (1:ℝ) ≤ ((m : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) / x := by
      rw [le_div_iff₀ hx]
      nlinarith [hmx, h1]
    have hzt' : eta2 (m * (2 * j + 1) / x) = 0 := by
      have he : m * (2 * j + 1) / x = ((m : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) / x := by push_cast; ring
      rw [he]; exact eta2_zero_of_one_le_k7q2 hge
    rw [hzt']; simp
  have hAsub : s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x) ⊆ (Finset.Icc 1 W).filter Odd := by
    intro m hm
    simp only [Finset.mem_filter, hsdef, Finset.mem_range] at hm
    obtain ⟨⟨hmN, hmo⟩, hcut⟩ := hm
    have hm1 : 1 ≤ m := by
      have : m % 2 = 1 := Nat.odd_iff.mp hmo
      omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hm1, Nat.le_floor hcut⟩, hmo⟩
  have hunion : ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) =
      ∑ m ∈ (Finset.Icc 1 W).filter Odd,
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) := by
    apply Finset.sum_subset hAsub
    intro m hmM hmnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmM
    have hmo : Odd m := hmM.2
    have hN : N ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hWU : ((m : ℕ) : ℝ) ≤ U x := by
        have h1 : (m : ℝ) ≤ W := by exact_mod_cast hmM.1.2
        have hU0 : (0:ℝ) ≤ U x := by unfold U; positivity
        have h2 : (W : ℝ) ≤ U x := Nat.floor_le hU0
        linarith
      apply hmnot
      simp only [Finset.mem_filter, hsdef, Finset.mem_range]
      exact ⟨⟨hlt, hmo⟩, hWU⟩
    rw [hTzero m hN, mul_zero]
  exact hunion

private lemma phase_point_k7q2 (α : ℝ) (a' : ℤ) (q' m : ℕ) (N : ℝ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1) (hnd : ¬ q' ∣ m)
    (hph : |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q')) :
    1 / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)| ∧
      (((a' * m) % (q' : ℤ)).toNat ∈ Finset.Icc 1 (q' - 1)) ∧
      min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
        (q' : ℝ) / ((min (((a' * m) % (q' : ℤ)).toNat) (q' - ((a' * m) % (q' : ℤ)).toNat) : ℕ) : ℝ) := by
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < q' := by exact_mod_cast hqpos
  set r : ℕ := ((a' * (m : ℤ)) % (q' : ℤ)).toNat with hrdef
  have hr0 : 0 ≤ (a' * (m : ℤ)) % (q' : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hqpos))
  have hrlt : r < q' := by
    have hh := Int.emod_lt_of_pos (a' * (m : ℤ)) (show (0:ℤ) < q' by exact_mod_cast hqpos)
    dsimp [r]; omega
  have hne : (a' * (m : ℤ)) % (q' : ℤ) ≠ 0 := by
    intro he
    have hd : (q' : ℤ) ∣ a' * (m : ℤ) := Int.dvd_iff_emod_eq_zero.mpr he
    have hc' : Int.gcd (q' : ℤ) a' = 1 := by rw [Int.gcd_comm]; exact hg
    have hd' : (q' : ℤ) ∣ (m : ℤ) := Int.dvd_of_dvd_mul_right_of_gcd_one hd hc'
    exact hnd (Int.ofNat_dvd.mp hd')
  have hp : 0 < r := by dsimp [r]; have := hr0; omega
  have hmem : r ∈ Finset.Icc 1 (q' - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hm1 : (1:ℝ) ≤ ((min r (q' - r) : ℕ) : ℝ) := by
    have : 1 ≤ min r (q' - r) := by omega
    exact_mod_cast this
  have hdist := integer_residue_distance252 (a' * (m : ℤ)) q' hqpos
  have hdist' : |(a' : ℝ) * m / (q' : ℝ) - round ((a' : ℝ) * m / (q' : ℝ))| =
      ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) := by
    have hcast : (((a' * (m : ℤ)) : ℤ) : ℝ) = (a' : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast] at hdist
    have hrw : (min r (q' - r) : ℕ) = min ((a' * (m : ℤ)) % (q' : ℤ)).toNat
        (q' - ((a' * (m : ℤ)) % (q' : ℤ)).toNat) := by rw [← hrdef]
    rw [hrw]
    simpa [Int.cast_mul, Int.cast_natCast] using hdist
  have hnear := nearest_distance_stable252 (2 * α * m) ((a' : ℝ) * m / (q' : ℝ))
  rw [hdist'] at hnear
  have hlow : ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) - 1 / (2 * (q' : ℝ)) ≤
      |2 * α * m - round (2 * α * m)| := by linarith
  have hge : ((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)| := by
    have h1 : 1 / (2 * (q' : ℝ)) ≤ ((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) :=
      div_le_div_of_nonneg_right hm1 (by positivity)
    have h2 : ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) - 1 / (2 * (q' : ℝ)) =
        ((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) +
          (((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) - 1 / (2 * (q' : ℝ))) := by
      field_simp; ring
    linarith
  refine ⟨?_, hmem, ?_⟩
  · have hlow' : 1 / (q' : ℝ) ≤ ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) :=
      div_le_div_of_nonneg_right hm1 hq0.le
    have h3 : 1 / (2 * (q' : ℝ)) = 1 / (q' : ℝ) - 1 / (2 * (q' : ℝ)) := by
      field_simp; ring
    rw [h3]
    linarith
  · have hminpos : (0:ℝ) < ((min r (q' - r) : ℕ) : ℝ) := by linarith
    have hdpos : 0 < |2 * α * m - round (2 * α * m)| := lt_of_lt_of_le (by positivity) hge
    apply (min_le_right _ _).trans
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * |2 * α * m - round (2 * α * m)|) hminpos]
    have hmm := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * (q' : ℝ))).mp hge
    nlinarith [hmm]

private lemma reciprocal_block_k7q2 (α V : ℝ) (a' : ℤ) (q' : ℕ) (N : ℝ) (M : ℕ)
    (s : Finset ℕ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1)
    (hph : ∀ m : ℕ, (m : ℝ) ≤ V → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q'))
    (hs : s ⊆ Finset.Ico M (M + q'))
    (hV : ∀ m ∈ s, (m : ℝ) ≤ V)
    (hnd : ∀ m ∈ s, ¬ q' ∣ m) :
    (∀ m ∈ s, 1 / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)|) ∧
    ∑ m ∈ s, min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
      2 * (q' : ℝ) * (1 + Real.log q') := by
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < q' := by exact_mod_cast hqpos
  have hmem : ∀ m ∈ s, ((a' * (m : ℤ)) % (q' : ℤ)).toNat ∈ Finset.Icc 1 (q' - 1) := fun m hm =>
    (phase_point_k7q2 α a' q' m N hq' hg (hnd m hm) (hph m (hV m hm))).2.1
  refine ⟨fun m hm => (phase_point_k7q2 α a' q' m N hq' hg (hnd m hm) (hph m (hV m hm))).1, ?_⟩
  set r : ℕ → ℕ := fun m => ((a' * (m : ℤ)) % (q' : ℤ)).toNat with hrdef
  have hinj : Set.InjOn r ↑s := by
    intro n hn m hm heq
    have heq' : ((a' * (n : ℤ)) % (q' : ℤ)) = ((a' * (m : ℤ)) % (q' : ℤ)) := by
      have hcast := congrArg (fun k : ℕ => (k : ℤ)) heq
      simp only [hrdef] at hcast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hqpos))),
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hqpos)))] at hcast
      exact hcast
    exact coprime_residue_injective252 a' q' M hqpos hg (hs hn) (hs hm) heq'
  have hstep : ∑ m ∈ s, min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
      ∑ m ∈ s, (q' : ℝ) / ((min (r m) (q' - r m) : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    exact (phase_point_k7q2 α a' q' m N hq' hg (hnd m hm) (hph m (hV m hm))).2.2
  have himg : ∑ m ∈ s, (q' : ℝ) / ((min (r m) (q' - r m) : ℕ) : ℝ) =
      ∑ k ∈ s.image r, (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) := by
    have h := Finset.sum_image (s := s) (g := r)
      (f := fun k : ℕ => (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ)) hinj
    exact h.symm
  have hsub : s.image r ⊆ Finset.Icc 1 (q' - 1) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact hmem m hm
  have hharm : ∑ k ∈ Finset.Icc 1 (q' - 1), (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) ≤
      2 * (q' : ℝ) * (1 + Real.log q') := by
    exact residue_harmonic252 q' hq'
  calc ∑ m ∈ s, min N (1 / (2 * |2 * α * m - round (2 * α * m)|))
      ≤ ∑ m ∈ s, (q' : ℝ) / ((min (r m) (q' - r m) : ℕ) : ℝ) := hstep
    _ = ∑ k ∈ s.image r, (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) := himg
    _ ≤ ∑ k ∈ Finset.Icc 1 (q' - 1), (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro k _ _; positivity)
    _ ≤ 2 * (q' : ℝ) * (1 + Real.log q') := hharm

private lemma reciprocal_k7q2 (α V : ℝ) (hV : 1 ≤ V) (a' : ℤ) (q' : ℕ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1)
    (hph : ∀ m : ℕ, (m : ℝ) ≤ V → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q'))
    (N : ℝ) :
    (∀ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => ¬ q' ∣ m),
        1 / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)|) ∧
      ∑ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => ¬ q' ∣ m),
        min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
          2 * (V + q') * (1 + Real.log q') := by
  set W := ⌊V⌋₊ with hW
  set S := (Finset.Icc 1 W).filter (fun m => ¬ q' ∣ m) with hS
  have hV0 : (0:ℝ) < V := by linarith
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < q' := by exact_mod_cast hqpos
  have hWV : (W : ℝ) ≤ V := Nat.floor_le (by linarith)
  have hSmem : ∀ m ∈ S, m ≤ W ∧ (m : ℝ) ≤ V ∧ ¬ q' ∣ m := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.2, le_trans (by exact_mod_cast hm.1.2) hWV, hm.2⟩
  constructor
  · intro m hm
    exact (phase_point_k7q2 α a' q' m N hq' hg (hSmem m hm).2.2
      (hph m (hSmem m hm).2.1)).1
  · set g : ℕ → ℕ := fun m => (m - 1) / q' with hgdef
    have hmaps : ∀ m ∈ S, g m ∈ Finset.range (W / q' + 1) := by
      intro m hm
      rw [Finset.mem_range]
      have hmW : m ≤ W := (hSmem m hm).1
      have : g m ≤ W / q' := Nat.div_le_div_right (by omega)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (W / q' + 1)) (g := g) hmaps]
    calc ∑ b ∈ Finset.range (W / q' + 1),
          ∑ m ∈ S.filter (fun m => g m = b), min N (1 / (2 * |2 * α * m - round (2 * α * m)|))
        ≤ ∑ _b ∈ Finset.range (W / q' + 1), (2 * (q' : ℝ) * (1 + Real.log q')) := by
          apply Finset.sum_le_sum
          intro b hb
          have hsub : S.filter (fun m => g m = b) ⊆ Finset.Ico (b * q' + 1) (b * q' + 1 + q') := by
            intro m hm
            rw [Finset.mem_filter] at hm
            obtain ⟨hmS, hgb⟩ := hm
            have hm1W := (hSmem m hmS)
            rw [hS, Finset.mem_filter, Finset.mem_Icc] at hmS
            obtain ⟨⟨hm1, hmW⟩, hndm⟩ := hmS
            rw [Finset.mem_Ico]
            have hgb' : (m - 1) / q' = b := by simpa [g] using hgb
            have h1 : b * q' ≤ m - 1 := by
              rw [← hgb']
              exact Nat.div_mul_le_self (m - 1) q'
            have h2 : m - 1 < b * q' + q' := by
              rw [← hgb']
              have hdm := Nat.div_add_mod (m - 1) q'
              rw [mul_comm q' ((m - 1) / q')] at hdm
              have hmod := Nat.mod_lt (m - 1) hqpos
              have hlt := Nat.add_lt_add_left hmod ((m - 1) / q' * q')
              rw [hdm] at hlt
              exact hlt
            constructor <;> omega
          have hblock := reciprocal_block_k7q2 α V a' q' N (b * q' + 1)
            (S.filter (fun m => g m = b)) hq' hg hph hsub
            (fun m hm => (hSmem m (Finset.mem_filter.mp hm).1).2.1)
            (fun m hm => (hSmem m (Finset.mem_filter.mp hm).1).2.2)
          exact hblock.2
        _ = ((W / q' + 1 : ℕ) : ℝ) * (2 * (q' : ℝ) * (1 + Real.log q')) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 2 * (V + q') * (1 + Real.log q') := by
          have hcardmul : ((W / q' + 1 : ℕ) : ℝ) * (q' : ℝ) ≤ V + q' := by
            have h1 : (W / q' + 1) * q' ≤ W + q' := by
              have hdm := Nat.div_add_mod W q'
              rw [mul_comm q' (W / q')] at hdm
              have hmod := Nat.mod_lt W hqpos
              calc (W / q' + 1) * q' = W / q' * q' + q' := by ring
                _ ≤ W + q' := by omega
            have h3 : ((W + q' : ℕ) : ℝ) ≤ V + q' := by
              have : ((W : ℕ) : ℝ) ≤ V := hWV
              push_cast; linarith
            exact le_trans (by exact_mod_cast h1) h3
          have hnn : (0:ℝ) ≤ 1 + Real.log (q' : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast hq' : (1:ℝ) ≤ q')
            linarith
          nlinarith [hcardmul, hq0, hnn, hq']

private lemma nonres_k7q2 (α x : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (hq' : 1 ≤ q')
    (hq2 : (q' : ℝ) ≤ 2 * U x) (hg : Int.gcd a' q' = 1)
    (hph : ∀ m : ℕ, (m : ℝ) ≤ U x → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q')) :
    ‖∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ ¬ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ ≤
      48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) := by
  have hx0 : 0 < x := by linarith
  have hx4 : 4 * U x ≤ x := (params_k7q2 x hx).2.2.1
  have hU1 : 1 ≤ U x := (params_k7q2 x hx).2.1
  have hU0 : 0 < U x := by linarith
  have hWV : (⌊U x⌋₊ : ℝ) ≤ U x := Nat.floor_le (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hq0 : (0:ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  set S := (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ ¬ q' ∣ m) with hS
  have hrec := reciprocal_k7q2 α (U x) hU1 a' q' hq' hg hph ⌈x⌉₊
  have hT : ∀ m ∈ S, ‖∑ k ∈ Finset.range ⌈x⌉₊,
        ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
          e (α * m * (2 * k + 1))‖ ≤
      8 * Real.log 2 * Real.log x *
        min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmW⟩, hmo, hnd⟩ := hm
    have hm0 : 0 < m := by omega
    have hmU : (m : ℝ) ≤ U x := le_trans (by exact_mod_cast hmW) hWV
    have hnd' : ¬ q' ∣ m := hnd
    have hphase : 1 / (2 * (q' : ℝ)) ≤ |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))| :=
      hrec.1 m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmW⟩, hnd'⟩)
    have hphase' : 0 < |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))| :=
      lt_of_lt_of_le (by positivity) hphase
    have hm0r : (0:ℝ) < (m : ℝ) := by exact_mod_cast hm0
    have hbound := odd_log_eta2_phase_bound325 x (m : ℝ) α hm0r
      (show 4 * (m : ℝ) ≤ x by nlinarith [hmU, hx4]) ⌈x⌉₊
      (by simpa only [mul_assoc] using hphase')
    have hbound' : ‖∑ i ∈ Finset.range ⌈x⌉₊,
        (Real.log (2 * (i : ℝ) + 1) * eta2 ((m:ℝ) * (2 * (i : ℝ) + 1) / x)) •
          e (α * (m : ℝ) * (2 * (i : ℝ) + 1))‖ ≤
        8 * Real.log 2 * Real.log (x / m) *
          min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) := by
      simpa only [mul_assoc] using hbound
    have hsmul : (∑ i ∈ Finset.range ⌈x⌉₊,
        (Real.log (2 * (i : ℝ) + 1) * eta2 ((m:ℝ) * (2 * (i : ℝ) + 1) / x)) •
          e (α * (m : ℝ) * (2 * (i : ℝ) + 1))) =
        ∑ k ∈ Finset.range ⌈x⌉₊,
          ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
            e (α * m * (2 * k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Complex.real_smul]
    rw [← hsmul]
    have hm1r : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hlogm : Real.log (x / m) ≤ Real.log x := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
      nlinarith [hx0, hm1r]
    have hminpos : 0 ≤ min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) :=
      le_min (by positivity) (by positivity)
    have hfac : 8 * Real.log 2 * Real.log (x / m) ≤ 8 * Real.log 2 * Real.log x := by
      have hh : 0 ≤ 8 * Real.log 2 := by positivity
      exact mul_le_mul_of_nonneg_left hlogm hh
    refine hbound'.trans ?_
    exact mul_le_mul_of_nonneg_right hfac hminpos
  have hnorm1 : ‖∑ m ∈ S,
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ ≤
      ∑ m ∈ S, ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ *
        ‖∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro m hm
    rw [norm_mul]
  have hnorm2 : ∑ m ∈ S, ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ *
        ‖∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ ≤
      ∑ m ∈ S, (8 * Real.log 2 * Real.log x) *
        min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) := by
    apply Finset.sum_le_sum
    intro m hm
    have hmu : ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      have := ArithmeticFunction.abs_moebius_le_one (n := m)
      exact_mod_cast this
    have hTc := hT m hm
    have hTnn : 0 ≤ ‖∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ := norm_nonneg _
    calc ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ *
          ‖∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖
        ≤ 1 * ‖∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ :=
          mul_le_mul_of_nonneg_right hmu hTnn
      _ ≤ 8 * Real.log 2 * Real.log x *
            min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) := by
          rw [one_mul]; exact hTc
  have hsplit : ∑ m ∈ S, (8 * Real.log 2 * Real.log x) *
        min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) =
      (8 * Real.log 2 * Real.log x) *
        ∑ m ∈ S, min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) := by
    rw [Finset.mul_sum]
  have hSsub : S ⊆ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => ¬ q' ∣ m) := by
    intro m hm
    rw [hS, Finset.mem_filter] at hm
    rw [Finset.mem_filter]
    exact ⟨hm.1, hm.2.2⟩
  have hsumle : ∑ m ∈ S, min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
      2 * (U x + q') * (1 + Real.log q') := by
    calc ∑ m ∈ S, min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|))
        ≤ ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => ¬ q' ∣ m),
            min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (by intro m _ _; positivity)
      _ ≤ 2 * (U x + q') * (1 + Real.log q') := hrec.2
  have hlogq : Real.log (q' : ℝ) ≤ Real.log (2 * U x) := by
    apply Real.log_le_log hq0 hq2
  have hlog2U : 0 ≤ 1 + Real.log (2 * U x) := by
    have h2U : (1:ℝ) ≤ 2 * U x := by linarith
    have := Real.log_nonneg h2U
    linarith
  have hUq : U x + q' ≤ 3 * U x := by linarith
  calc ‖∑ m ∈ S, (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖
      ≤ ∑ m ∈ S, ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ *
          ‖∑ k ∈ Finset.range ⌈x⌉₊,
            ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * k + 1))‖ := hnorm1
    _ ≤ ∑ m ∈ S, (8 * Real.log 2 * Real.log x) *
          min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) := hnorm2
    _ = (8 * Real.log 2 * Real.log x) *
          ∑ m ∈ S, min (⌈x⌉₊ : ℝ) (1 / (2 * |2 * α * m - round (2 * α * m)|)) := hsplit
    _ ≤ (8 * Real.log 2 * Real.log x) * (2 * (U x + q') * (1 + Real.log q')) :=
        mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ ≤ (8 * Real.log 2 * Real.log x) * (2 * (3 * U x) * (1 + Real.log (2 * U x))) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hA : 2 * (U x + q') ≤ 2 * (3 * U x) := by linarith [hUq]
        have hB : 1 + Real.log (q' : ℝ) ≤ 1 + Real.log (2 * U x) := by linarith [hlogq]
        have hB0 : 0 ≤ 1 + Real.log (q' : ℝ) := by
          have h1 : (1:ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'
          have := Real.log_nonneg h1
          linarith
        have hmul := mul_le_mul hA hB hB0 (by positivity : (0:ℝ) ≤ 2 * (3 * U x))
        linarith [hmul]
    _ = 48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) := by ring

private lemma resonant_reindex_k7q2 (V : ℝ) (q' : ℕ) (hq' : 1 ≤ q') (hqo : Odd q') (g : ℕ → ℂ) :
    ∑ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * g m =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) *
        ∑ r ∈ (Finset.Icc 1 (⌊V⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q'),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) := by
  have hqpos : 0 < q' := by omega
  set W := ⌊V⌋₊ with hW
  set M := W / q' with hM
  set S := (Finset.Icc 1 W).filter (fun m => Odd m ∧ q' ∣ m) with hS
  set S0 := (Finset.Icc 1 M).filter Odd with hS0
  have hbi : ∑ m ∈ S, (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * g m =
      ∑ r ∈ S0, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) * g (q' * r) := by
    refine Finset.sum_bij (fun m _ => m / q') ?_ ?_ ?_ ?_
    · intro m hm
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmW⟩, hmo, hd⟩ := hm
      rw [hS0, Finset.mem_filter, Finset.mem_Icc]
      have hmul : q' * (m / q') = m := Nat.mul_div_cancel' hd
      have hodd := Nat.odd_mul.mp (hmul ▸ hmo)
      refine ⟨⟨?_, ?_⟩, hodd.2⟩
      · by_contra h0
        have h0' : m / q' = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [h0'] at hmul
        simp at hmul
        omega
      · rw [hM]
        exact (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm (m / q') q', hmul]; exact hmW)
    · intro m hm m2 hm2 heq
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm hm2
      have h1 := Nat.mul_div_cancel' hm.2.2
      have h2 := Nat.mul_div_cancel' hm2.2.2
      rw [← h1, ← h2, heq]
    · intro r hr
      rw [hS0, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrM⟩, hro⟩ := hr
      refine ⟨q' * r, ?_, ?_⟩
      · rw [hS, Finset.mem_filter, Finset.mem_Icc]
        have hdiv : q' * r / q' = r := Nat.mul_div_cancel_left r hqpos
        refine ⟨⟨?_, ?_⟩, hqo.mul hro, dvd_mul_right q' r⟩
        · have hpos : 0 < q' * r := Nat.mul_pos hqpos (by omega)
          omega
        · have := (Nat.le_div_iff_mul_le hqpos).mp hrM
          simpa [mul_comm] using this
      · exact Nat.mul_div_cancel_left r hqpos
    · intro m hm
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
      have hcancel := Nat.mul_div_cancel' hm.2.2
      rw [hcancel]
  rw [hbi]
  have hfac : ∀ r, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * ((((if r.Coprime q' then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0)) : ℝ) : ℂ) := by
    intro r
    have h := Mobius325.moebius_multiple_factor325 q' r
    have hc := congrArg (fun z : ℝ => (z : ℂ)) h
    simpa only [Mobius325.coprimeMu, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply,
      Complex.ofReal_mul] using hc
  have hsum : ∑ r ∈ S0, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) * g (q' * r) =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) *
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q'),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) := by
    set X : ℕ → ℂ := fun r => ((((if r.Coprime q' then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0)) : ℝ) : ℂ) with hX
    have hstep1 : ∑ r ∈ S0, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) * g (q' * r) =
        ∑ r ∈ S0, ((((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * X r) * g (q' * r) :=
      Finset.sum_congr rfl (fun r _ => by rw [hfac r])
    have hstep2 : ∑ r ∈ S0, ((((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * X r) * g (q' * r) =
        (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * ∑ r ∈ S0, X r * g (q' * r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    have hstep3 : ∑ r ∈ S0, X r * g (q' * r) =
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q'),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) := by
      have h2 : ∀ r, X r * g (q' * r) =
          if r.Coprime q' then (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) else 0 := by
        intro r
        by_cases h : r.Coprime q'
        · rw [if_pos h]
          simp only [hX, if_pos h, Complex.ofReal_mul]
        · rw [if_neg h]
          simp only [hX, if_neg h, Complex.ofReal_zero, zero_mul]
      simp_rw [h2]
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp only [hS0, Finset.mem_filter]
      tauto
    rw [hstep1, hstep2, hstep3]
  exact hsum

private lemma mobius_split_k7q2 (x V ξ : ℝ) (hx : 0 < x) (q' : ℕ) (hq' : 1 ≤ q') (hqo : Odd q') :
    ∑ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * (((x / (2 * m)) : ℝ) : ℂ) *
          fhat (eta2rho (x / m)) ξ =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * (((x / (2 * q')) : ℝ) : ℂ) *
        (fhat eta2 ξ *
            (((∑ r ∈ (Finset.Icc 1 (⌊V⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q'),
              ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * q' * r)) : ℝ)) : ℂ)) +
          fhat (eta2rho 4) ξ *
            (((∑ r ∈ (Finset.Icc 1 (⌊V⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q'),
              ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) : ℝ)) : ℂ))) := by
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < (q' : ℝ) := by exact_mod_cast hqpos
  trans ∑ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ((((x / (2 * m)) : ℝ) : ℂ) * fhat (eta2rho (x / m)) ξ)
  · apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [resonant_reindex_k7q2 V q' hq' hqo
    (fun m => (((x / (2 * m)) : ℝ) : ℂ) * fhat (eta2rho (x / m)) ξ)]
  rw [mul_assoc]
  congr 1
  set R := (Finset.Icc 1 (⌊V⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q') with hR
  have hstep : ∀ r ∈ R,
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) *
        ((((x / (2 * ((q' * r : ℕ) : ℝ)) : ℝ) : ℂ)) * fhat (eta2rho (x / (((q' * r : ℕ) : ℝ)))) ξ) =
      (((x / (2 * q') : ℝ) : ℂ)) *
        (fhat eta2 ξ *
            ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r : ℝ) * Real.log (x / (4 * (q' : ℝ) * r)) : ℂ) +
          fhat (eta2rho 4) ξ *
            ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r : ℝ) : ℂ)) := by
    intro r hr
    rw [hR, Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hr1, hrM⟩, hro, hcop⟩ := hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hq'r : (0:ℝ) < (q' : ℝ) * r := by positivity
    have hqmul : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
    rw [hqmul]
    have hρ : 0 < x / ((q' : ℝ) * r) := by positivity
    have hsplit := split_k7q2 (x / ((q' : ℝ) * r)) ξ hρ
    have hlogeq : (x / ((q' : ℝ) * r)) / 4 = x / (4 * (q' : ℝ) * r) := by
      field_simp
    rw [hsplit, hlogeq]
    have hqr_ne : ((q' : ℝ) * r) ≠ 0 := hq'r.ne'
    have hq_ne : (q' : ℝ) ≠ 0 := hq0.ne'
    have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
    push_cast
    field_simp [hq_ne, hr_ne, hqr_ne]
  calc ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) *
        ((((x / (2 * ((q' * r : ℕ) : ℝ)) : ℝ) : ℂ)) * fhat (eta2rho (x / (((q' * r : ℕ) : ℝ)))) ξ)
      = ∑ r ∈ R, (((x / (2 * q') : ℝ) : ℂ)) *
          (fhat eta2 ξ *
              ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r : ℝ) * Real.log (x / (4 * (q' : ℝ) * r)) : ℂ) +
            fhat (eta2rho 4) ξ *
              ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r : ℝ) : ℂ)) :=
        Finset.sum_congr rfl hstep
    _ = (((x / (2 * q') : ℝ) : ℂ)) *
          (fhat eta2 ξ *
              ((∑ r ∈ R, ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * (q' : ℝ) * r)) : ℝ)) : ℂ) +
            fhat (eta2rho 4) ξ *
              ((∑ r ∈ R, ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) : ℝ)) : ℂ)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          try push_cast
          try ring
        · rw [Finset.mul_sum]

/-- The derivative of the phase in the paper's Fourier normalization. -/
theorem hasDerivAt_e_neg_mul_k7q2 (δ t : ℝ) :
    HasDerivAt (fun s : ℝ => e (-(s * δ)))
      ((-2 * π * Complex.I * (δ : ℂ)) * e (-(t * δ))) t := by
  have h := ((((hasDerivAt_id' t).mul_const δ).neg).ofReal_comp.const_mul
    (2 * (π : ℂ) * Complex.I)).cexp
  apply h.congr_deriv
  simp only [e, Pi.neg_apply, one_mul, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Integration by parts with the paper's Fourier phase on a smooth interval. -/
theorem interval_fourier_parts_k7q2 (a b δ : ℝ) (f f' : ℝ → ℝ)
    (hf : ContinuousOn f (uIcc a b)) (hf' : ContinuousOn f' (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (f' t) t) :
    (-2 * π * Complex.I * (δ : ℂ)) *
        (∫ t in a..b, e (-(t * δ)) * (f t : ℂ)) =
      (f b : ℂ) * e (-(b * δ)) - (f a : ℂ) * e (-(a * δ)) -
        ∫ t in a..b, e (-(t * δ)) * (f' t : ℂ) := by
  have hc : Continuous (fun t : ℝ => e (-(t * δ))) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e_neg_mul_k7q2 δ t).continuousAt
  have hfc : ContinuousOn (fun t => (f t : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have hfc' : ContinuousOn (fun t => (f' t : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hf'
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc hc.continuousOn
    (fun t ht => (hd t ht).ofReal_comp) (fun t _ => hasDerivAt_e_neg_mul_k7q2 δ t)
    hfc'.intervalIntegrable ((continuous_const.mul hc).intervalIntegrable a b)
  have heq : (-2 * π * Complex.I * (δ : ℂ)) *
      (∫ t in a..b, e (-(t * δ)) * (f t : ℂ)) =
      ∫ t in a..b, (f t : ℂ) * ((-2 * π * Complex.I * (δ : ℂ)) * e (-(t * δ))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [heq, hp]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  ring

/-- The eta2 Fourier transform after one integration by parts on each smooth piece. -/
theorem mul_fhat_eta2_eq_k7q2 (δ : ℝ) :
    (-2 * π * Complex.I * (δ : ℂ)) * fhat eta2 δ =
      -((∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * δ)) * ((4 / t : ℝ) : ℂ)) +
        ∫ t in (1 / 2 : ℝ)..1, e (-(t * δ)) * ((-4 / t : ℝ) : ℂ)) := by
  have hwhole : fhat eta2 δ =
      ∫ t in (1 / 4 : ℝ)..1, e (-(t * δ)) * (eta2 t : ℂ) := by
    unfold fhat
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 / 4 : ℝ) 1)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    · intro t ht
      have hz : eta2 t = 0 := by
        by_contra hn
        exact ht (eta2_support hn)
      simp only [hz, Complex.ofReal_zero, mul_zero]
  have hc : Continuous (fun t : ℝ => e (-(t * δ)) * (eta2 t : ℂ)) :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e_neg_mul_k7q2 δ t).continuousAt).mul
      (Complex.continuous_ofReal.comp eta2_continuous)
  have hdL : ContinuousOn (fun t : ℝ => 4 / t) (uIcc (1 / 4 : ℝ) (1 / 2)) := by
    refine continuousOn_const.div continuousOn_id ?_
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    linarith [ht.1]
  have hdR : ContinuousOn (fun t : ℝ => -4 / t) (uIcc (1 / 2 : ℝ) 1) := by
    refine continuousOn_const.div continuousOn_id ?_
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    linarith [ht.1]
  have hL := interval_fourier_parts_k7q2 (1 / 4) (1 / 2) δ eta2 (fun t => 4 / t)
    eta2_continuous.continuousOn hdL (by
      intro t ht
      norm_num at ht
      exact eta2_hasDerivAt_left ht.1 ht.2)
  have hR := interval_fourier_parts_k7q2 (1 / 2) 1 δ eta2 (fun t => -4 / t)
    eta2_continuous.continuousOn hdR (by
      intro t ht
      norm_num at ht
      exact eta2_hasDerivAt_right ht.1 ht.2)
  have hq : eta2 (1 / 4) = 0 := by
    rw [eta2_of_mem_left le_rfl (by norm_num)]
    norm_num
  have ho : eta2 1 = 0 := by
    rw [eta2_of_mem_right (by norm_num) le_rfl]
    norm_num
  rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (1 / 4) (1 / 2)) (hc.intervalIntegrable (1 / 2) 1), mul_add, hL, hR,
    hq, ho]
  simp only [Complex.ofReal_zero, zero_mul]
  ring

/-- The Fourier phase does not increase the L1 bound on a finite interval. -/
theorem norm_interval_fourier_le_k7q2 (a b δ : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) :
    ‖∫ t in a..b, e (-(t * δ)) * (f t : ℂ)‖ ≤ ∫ t in a..b, |f t| := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The first derivative norm gives inverse frequency decay of eta2. -/
theorem norm_fhat_eta2_le_inv_k7q2 {δ : ℝ} (hδ : δ ≠ 0) :
    ‖fhat eta2 δ‖ ≤ 4 * log 2 / (π * |δ|) := by
  have hh := congrArg norm (mul_fhat_eta2_eq_k7q2 δ)
  rw [norm_mul, norm_neg] at hh
  have hc : ‖-2 * π * Complex.I * (δ : ℂ)‖ = 2 * π * |δ| := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  rw [hc] at hh
  have hb : ‖(∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * δ)) * ((4 / t : ℝ) : ℂ)) +
      ∫ t in (1 / 2 : ℝ)..1, e (-(t * δ)) * ((-4 / t : ℝ) : ℂ)‖ ≤ 8 * log 2 := by
    calc _ ≤ ‖∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * δ)) * ((4 / t : ℝ) : ℂ)‖ +
        ‖∫ t in (1 / 2 : ℝ)..1, e (-(t * δ)) * ((-4 / t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (∫ t in (1 / 4 : ℝ)..(1 / 2), |4 / t|) +
          ∫ t in (1 / 2 : ℝ)..1, |-4 / t| :=
        add_le_add (norm_interval_fourier_le_k7q2 _ _ δ (by norm_num) _)
          (norm_interval_fourier_le_k7q2 _ _ δ (by norm_num) _)
      _ = 8 * log 2 := eta2_deriv_L1
  have hm := hh.le.trans hb
  rw [le_div_iff₀ (mul_pos pi_pos (abs_pos.mpr hδ))]
  nlinarith


private lemma eta2rho_hasDerivAt_left_k7q2 {ρ t : ℝ} (hρ : 0 < ρ) (h1 : 1 / 4 < t) (h2 : t < 1 / 2) :
    HasDerivAt (eta2rho ρ) (4 * Real.log (4 * ρ * t ^ 2) / t) t := by
  have ht : 0 < t := by linarith
  have hl : HasDerivAt (fun s => Real.log (ρ * s)) (ρ * 1 / (ρ * t)) t :=
    ((hasDerivAt_id t).const_mul ρ).log (by simp only [id]; positivity)
  have := hl.mul (eta2_hasDerivAt_left h1 h2)
  have e : eta2rho ρ = fun s => Real.log (ρ * s) * eta2 s := rfl
  rw [e]
  convert this using 1
  rw [eta2_of_mem_left h1.le h2.le]
  rw [show 4 * ρ * t ^ 2 = (4 * t) * (ρ * t) by ring,
    Real.log_mul (by positivity) (by positivity)]
  field_simp
  try ring

private lemma eta2rho_hasDerivAt_right_k7q2 {ρ t : ℝ} (hρ : 0 < ρ) (h1 : 1 / 2 < t) (h2 : t < 1) :
    HasDerivAt (eta2rho ρ) (-4 * Real.log (ρ * t ^ 2) / t) t := by
  have ht : 0 < t := by linarith
  have hl : HasDerivAt (fun s => Real.log (ρ * s)) (ρ * 1 / (ρ * t)) t :=
    ((hasDerivAt_id t).const_mul ρ).log (by simp only [id]; positivity)
  have := hl.mul (eta2_hasDerivAt_right h1 h2)
  have e : eta2rho ρ = fun s => Real.log (ρ * s) * eta2 s := rfl
  rw [e]
  convert this using 1
  rw [eta2_of_mem_right h1.le h2.le]
  rw [show ρ * t ^ 2 = t * (ρ * t) by ring,
    Real.log_mul (by positivity) (by positivity)]
  field_simp
  try ring

private lemma eta2rho_hasDerivAt_out_k7q2 {ρ t : ℝ} (h : t < 1 / 4 ∨ 1 < t) :
    HasDerivAt (eta2rho ρ) 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  rcases h with h | h
  · filter_upwards [Iio_mem_nhds h] with s hs
    simp [eta2rho, eta2_of_lt hs]
  · filter_upwards [Ioi_mem_nhds h] with s hs
    simp [eta2rho, eta2_of_gt hs]

private lemma gL_cont_k7q2 {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fun t : ℝ => 4 * Real.log (4 * ρ * t ^ 2) / t) (Icc (1 / 4) (1 / 2)) := by
  have hlog : ContinuousOn (fun t : ℝ => Real.log (4 * ρ * t ^ 2)) (Icc (1 / 4) (1 / 2)) := by
    apply ContinuousOn.log (f := fun t : ℝ => 4 * ρ * t ^ 2) (by fun_prop)
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    positivity
  have hnum : ContinuousOn (fun t : ℝ => 4 * Real.log (4 * ρ * t ^ 2)) (Icc (1 / 4) (1 / 2)) :=
    continuousOn_const.mul hlog
  exact hnum.div continuousOn_id (fun t ht => ne_of_gt (by have := ht.1; linarith))

private lemma gR_cont_k7q2 {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fun t : ℝ => -4 * Real.log (ρ * t ^ 2) / t) (Icc (1 / 2) 1) := by
  have hlog : ContinuousOn (fun t : ℝ => Real.log (ρ * t ^ 2)) (Icc (1 / 2) 1) := by
    apply ContinuousOn.log (f := fun t : ℝ => ρ * t ^ 2) (by fun_prop)
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    positivity
  have hnum : ContinuousOn (fun t : ℝ => -4 * Real.log (ρ * t ^ 2)) (Icc (1 / 2) 1) :=
    continuousOn_const.mul hlog
  exact hnum.div continuousOn_id (fun t ht => ne_of_gt (by have := ht.1; linarith))

private lemma mul_fhat_eta2rho_eq_k7q2 (ρ δ : ℝ) (hρ : 0 < ρ) :
    (-2 * π * Complex.I * (δ : ℂ)) * fhat (eta2rho ρ) δ =
      -((∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * δ)) * (4 * Real.log (4 * ρ * t ^ 2) / t : ℝ)) +
        ∫ t in (1 / 2 : ℝ)..1, e (-(t * δ)) * (-4 * Real.log (ρ * t ^ 2) / t : ℝ)) := by
  have hwhole : fhat (eta2rho ρ) δ =
      ∫ t in (1 / 4 : ℝ)..1, e (-(t * δ)) * (eta2rho ρ t : ℂ) := by
    unfold fhat
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 / 4 : ℝ) 1)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    · intro t ht
      have hz : eta2 t = 0 := by
        by_contra hn
        exact ht (eta2_support hn)
      simp only [eta2rho, hz, mul_zero, Complex.ofReal_zero]
  have hc : Continuous (fun t : ℝ => e (-(t * δ)) * (eta2rho ρ t : ℂ)) :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e_neg_mul_k7q2 δ t).continuousAt).mul
      (Complex.continuous_ofReal.comp (eta2rho_continuous hρ))
  have hdL : ContinuousOn (fun t : ℝ => 4 * Real.log (4 * ρ * t ^ 2) / t)
      (uIcc (1 / 4 : ℝ) (1 / 2)) := by
    simpa only [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] using gL_cont_k7q2 hρ
  have hdR : ContinuousOn (fun t : ℝ => -4 * Real.log (ρ * t ^ 2) / t)
      (uIcc (1 / 2 : ℝ) 1) := by
    simpa only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] using gR_cont_k7q2 hρ
  have hL := interval_fourier_parts_k7q2 (1 / 4) (1 / 2) δ (eta2rho ρ)
    (fun t => 4 * Real.log (4 * ρ * t ^ 2) / t)
    (eta2rho_continuous hρ).continuousOn hdL (by
      intro t ht
      norm_num at ht
      exact eta2rho_hasDerivAt_left_k7q2 hρ ht.1 ht.2)
  have hR := interval_fourier_parts_k7q2 (1 / 2) 1 δ (eta2rho ρ)
    (fun t => -4 * Real.log (ρ * t ^ 2) / t)
    (eta2rho_continuous hρ).continuousOn hdR (by
      intro t ht
      norm_num at ht
      exact eta2rho_hasDerivAt_right_k7q2 hρ ht.1 ht.2)
  have hq : eta2rho ρ (1 / 4) = 0 := by
    unfold eta2rho
    rw [eta2_of_mem_left le_rfl (by norm_num)]
    norm_num
  have ho : eta2rho ρ 1 = 0 := by
    unfold eta2rho
    rw [eta2_of_mem_right (by norm_num) le_rfl]
    norm_num
  rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (1 / 4) (1 / 2)) (hc.intervalIntegrable (1 / 2) 1), mul_add, hL, hR,
    hq, ho]
  simp only [Complex.ofReal_zero, zero_mul]
  ring

private lemma integral_abs_deriv_eta2rho_k7q2 {ρ : ℝ} (hρ : 4 ≤ ρ) :
    (∫ t, |deriv (eta2rho ρ) t|) = 2 * eta2rho ρ (1 / 2) := by
  have hr : 0 < ρ := by linarith
  have hL : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hR : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set gL : ℝ → ℝ := fun t => 4 * Real.log (4 * ρ * t ^ 2) / t with hgL
  set gR : ℝ → ℝ := fun t => -4 * Real.log (ρ * t ^ 2) / t with hgR
  have signL : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), 0 ≤ gL t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hq : 1 ≤ 4 * ρ * t ^ 2 := by nlinarith [ht.1, sq_nonneg (t - 1 / 4)]
    exact div_nonneg (by nlinarith [Real.log_nonneg hq]) ht0.le
  have signR : ∀ t ∈ Icc (1 / 2 : ℝ) 1, gR t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hq : 1 ≤ ρ * t ^ 2 := by nlinarith [ht.1, sq_nonneg (t - 1 / 2)]
    have hlog := Real.log_nonneg hq
    apply div_nonpos_of_nonpos_of_nonneg _ ht0.le
    nlinarith
  have eqL : EqOn (fun t => |deriv (eta2rho ρ) t|) gL (Ioo (1 / 4 : ℝ) (1 / 2)) := by
    intro t ht
    dsimp only
    rw [(eta2rho_hasDerivAt_left_k7q2 hr ht.1 ht.2).deriv]
    exact abs_of_nonneg (signL t ⟨ht.1.le, ht.2.le⟩)
  have eqR : EqOn (fun t => |deriv (eta2rho ρ) t|) (fun t => -gR t) (Ioo (1 / 2 : ℝ) 1) := by
    intro t ht
    dsimp only
    rw [(eta2rho_hasDerivAt_right_k7q2 hr ht.1 ht.2).deriv]
    exact abs_of_nonpos (signR t ⟨ht.1.le, ht.2.le⟩)
  have iL : IntervalIntegrable gL volume (1 / 4) (1 / 2) :=
    (by simpa [hgL] using (gL_cont_k7q2 hr).intervalIntegrable_of_Icc hL)
  have iR : IntervalIntegrable gR volume (1 / 2) 1 :=
    (by simpa [hgR] using (gR_cont_k7q2 hr).intervalIntegrable_of_Icc hR)
  have iaL : IntervalIntegrable (fun t => |deriv (eta2rho ρ) t|) volume (1 / 4) (1 / 2) :=
    iL.congr_uIoo (by rw [uIoo_of_le hL]; exact eqL.symm)
  have iaR : IntervalIntegrable (fun t => |deriv (eta2rho ρ) t|) volume (1 / 2) 1 :=
    iR.neg.congr_uIoo (by rw [uIoo_of_le hR]; exact eqR.symm)
  have eL : (∫ t in (1 / 4 : ℝ)..(1 / 2), gL t) = eta2rho ρ (1 / 2) - eta2rho ρ (1 / 4) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
      (eta2rho_continuous hr).continuousOn
      (fun t ht => eta2rho_hasDerivAt_left_k7q2 hr ht.1 ht.2) iL
  have eR : (∫ t in (1 / 2 : ℝ)..1, gR t) = eta2rho ρ 1 - eta2rho ρ (1 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
      (eta2rho_continuous hr).continuousOn
      (fun t ht => eta2rho_hasDerivAt_right_k7q2 hr ht.1 ht.2) iR
  have hwhole : (∫ t, |deriv (eta2rho ρ) t|) = ∫ t in (1 / 4 : ℝ)..1, |deriv (eta2rho ρ) t| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 / 4 : ℝ) 1)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hL.trans hR)]
    · intro t ht
      have hout : t < 1 / 4 ∨ 1 < t := by
        simpa only [mem_Icc, not_and_or, not_le] using ht
      rw [(eta2rho_hasDerivAt_out_k7q2 hout).deriv, abs_zero]
  rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals iaL iaR,
    intervalIntegral.integral_congr_Ioo_of_le hL eqL,
    intervalIntegral.integral_congr_Ioo_of_le hR eqR,
    intervalIntegral.integral_neg, eL, eR]
  have hq : eta2rho ρ (1 / 4) = 0 := by
    unfold eta2rho
    rw [eta2_of_mem_left (t := (1 / 4 : ℝ)) le_rfl (by norm_num)]
    norm_num
  have ho : eta2rho ρ 1 = 0 := by
    unfold eta2rho
    rw [eta2_of_mem_right (t := (1 : ℝ)) (by norm_num) le_rfl]
    norm_num
  rw [hq, ho]
  ring

private lemma integral_abs_deriv_eta2rho_lt_k7q2 {ρ : ℝ} (hρ : 4 ≤ ρ) :
    (∫ t, |deriv (eta2rho ρ) t|) < 8 * Real.log 2 * Real.log ρ := by
  rw [integral_abs_deriv_eta2rho_k7q2 hρ]
  exact eta2rho_deriv_bound hρ

private lemma norm_fhat_eta2rho_lt_inv_k7q2 {ρ δ : ℝ} (hρ : 4 ≤ ρ) (hδ : δ ≠ 0) :
    ‖fhat (eta2rho ρ) δ‖ < 4 * Real.log 2 * Real.log ρ / (π * |δ|) := by
  have hr : 0 < ρ := by linarith
  have hL : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hR : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set gL : ℝ → ℝ := fun t => 4 * Real.log (4 * ρ * t ^ 2) / t with hgL
  set gR : ℝ → ℝ := fun t => -4 * Real.log (ρ * t ^ 2) / t with hgR
  have eL : (∫ t in (1 / 4 : ℝ)..(1 / 2), |gL t|) =
      ∫ t in (1 / 4 : ℝ)..(1 / 2), |deriv (eta2rho ρ) t| := by
    apply intervalIntegral.integral_congr_Ioo_of_le hL
    intro t ht
    dsimp only
    rw [(eta2rho_hasDerivAt_left_k7q2 hr ht.1 ht.2).deriv]
  have eR : (∫ t in (1 / 2 : ℝ)..1, |gR t|) =
      ∫ t in (1 / 2 : ℝ)..1, |deriv (eta2rho ρ) t| := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro t ht
    dsimp only
    rw [(eta2rho_hasDerivAt_right_k7q2 hr ht.1 ht.2).deriv]
  have iL : IntervalIntegrable (fun t => |deriv (eta2rho ρ) t|) volume (1 / 4) (1 / 2) :=
    ((gL_cont_k7q2 hr).abs.intervalIntegrable_of_Icc hL).congr_uIoo (by
      rw [uIoo_of_le hL]
      intro t ht
      dsimp only
      rw [(eta2rho_hasDerivAt_left_k7q2 hr ht.1 ht.2).deriv])
  have iR : IntervalIntegrable (fun t => |deriv (eta2rho ρ) t|) volume (1 / 2) 1 :=
    ((gR_cont_k7q2 hr).abs.intervalIntegrable_of_Icc hR).congr_uIoo (by
      rw [uIoo_of_le hR]
      intro t ht
      dsimp only
      rw [(eta2rho_hasDerivAt_right_k7q2 hr ht.1 ht.2).deriv])
  have hwhole : (∫ t, |deriv (eta2rho ρ) t|) = ∫ t in (1 / 4 : ℝ)..1, |deriv (eta2rho ρ) t| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 / 4 : ℝ) 1)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hL.trans hR)]
    · intro t ht
      have hout : t < 1 / 4 ∨ 1 < t := by
        simpa only [mem_Icc, not_and_or, not_le] using ht
      rw [(eta2rho_hasDerivAt_out_k7q2 hout).deriv, abs_zero]
  have hsum : (∫ t in (1 / 4 : ℝ)..(1 / 2), |gL t|) +
      (∫ t in (1 / 2 : ℝ)..1, |gR t|) = ∫ t, |deriv (eta2rho ρ) t| := by
    rw [eL, eR, hwhole, intervalIntegral.integral_add_adjacent_intervals iL iR]
  have hh := congrArg norm (mul_fhat_eta2rho_eq_k7q2 ρ δ hr)
  rw [norm_mul, norm_neg] at hh
  have hc : ‖-2 * π * Complex.I * (δ : ℂ)‖ = 2 * π * |δ| := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  rw [hc] at hh
  have hb : ‖(∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * δ)) * (4 * Real.log (4 * ρ * t ^ 2) / t : ℝ)) +
      ∫ t in (1 / 2 : ℝ)..1, e (-(t * δ)) * (-4 * Real.log (ρ * t ^ 2) / t : ℝ)‖ < 8 * Real.log 2 * Real.log ρ := by
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
      (norm_interval_fourier_le_k7q2 _ _ δ hL _) (norm_interval_fourier_le_k7q2 _ _ δ hR _))) ?_
    rw [hsum]
    exact integral_abs_deriv_eta2rho_lt_k7q2 hρ
  have hm := hh.le.trans_lt hb
  rw [lt_div_iff₀ (mul_pos pi_pos (abs_pos.mpr hδ))]
  nlinarith

private lemma log24_bound_k7q2 : Real.log 24 < 3.178054 := by
  have hx : (0:ℝ) ≤ 3.178054 := by norm_num
  have hsum := Real.sum_le_exp_of_nonneg hx 25
  have h24 : (24:ℝ) < ∑ i ∈ Finset.range 25, (3.178054 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one]
    norm_num
  have he : (24:ℝ) < Real.exp 3.178054 := lt_of_lt_of_le h24 hsum
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr he

private lemma mobius_bounds_k7q2 (x : ℝ) (q' M : ℕ) (hq' : 1 ≤ q') (hM : 1 ≤ M)
    (hx : 4 * ((q' : ℝ) * M) ≤ x) :
    |∑ r ∈ (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q'),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r)| ≤ 1 ∧
      |∑ r ∈ (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q'),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * (q' : ℝ) * r))| ≤
        Real.log (x / (4 * (q' : ℝ))) := by
  have hQpos : (0:ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hx0 : 0 < x := by nlinarith [hx, hQpos, hMpos]
  have hQ0 : (q' : ℝ) ≠ 0 := hQpos.ne'
  have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
  set R := (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q') with hR
  have hS0 : |∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r)| ≤ 1 := by
    have h := Mobius325.odd_coprime_mobius_bound325 (M : ℝ) q'
    simpa [hR] using h
  refine ⟨hS0, ?_⟩
  set B : ℝ := x / (4 * (q' : ℝ) * M) with hB
  have hBpos : 0 < B := by rw [hB]; positivity
  have hBge : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity)]
    nlinarith [hx]
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hBge
  have hsplit : ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * (q' : ℝ) * r)) =
      Real.log B * ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) +
        ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log ((M : ℝ) / r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hR, Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hr1, hrM⟩, hro, hcop⟩ := hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hlog : Real.log (x / (4 * (q' : ℝ) * r)) = Real.log B + Real.log ((M : ℝ) / r) := by
      rw [← Real.log_mul hBpos.ne' (by positivity)]
      congr 1
      rw [hB]
      field_simp [hQ0, hM0, hr0.ne']
      try ring
    rw [hlog]
    ring
  have hlogM : |∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log ((M : ℝ) / r)| ≤
      Real.log M := by
    have h := Mobius325.odd_coprime_mobius_log_bound325 q' M hM
    simpa [hR] using h
  have hlogeq : Real.log B + Real.log M = Real.log (x / (4 * (q' : ℝ))) := by
    rw [hB]
    have h1 : x / (4 * (q' : ℝ) * M) * M = x / (4 * (q' : ℝ)) := by
      field_simp [hQ0, hM0]
    rw [← Real.log_mul (by positivity : x / (4 * (q' : ℝ) * M) ≠ 0) hM0, h1]
  calc |∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * (q' : ℝ) * r))|
      = |Real.log B * ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) +
          ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log ((M : ℝ) / r)| := by
          rw [hsplit]
    _ ≤ |Real.log B * ∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r)| +
          |∑ r ∈ R, (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log ((M : ℝ) / r)| := abs_add_le _ _
    _ ≤ |Real.log B| * 1 + Real.log M := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg hlogB]
            exact mul_le_mul_of_nonneg_left hS0 hlogB
          · exact hlogM
    _ = Real.log (x / (4 * (q' : ℝ))) := by
          rw [abs_of_nonneg hlogB, mul_one, hlogeq]

private lemma exp8_gt_2500_k7q2 : (2500:ℝ) < Real.exp 8 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8) 16
  have hsum : (2500:ℝ) < ∑ i ∈ Finset.range 16, (8:ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one]
    norm_num
  linarith

private lemma log_2500_lt_k7q2 : Real.log 2500 < 8 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (exp8_gt_2500_k7q2)

private lemma log_2U_le_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    Real.log (2 * U x) ≤ (1 / 3) * Real.log x + 8 := by
  have hx0 : 0 < x := by linarith
  have ht : (6e6 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := (params_k7q2 x hx).1
  have hs65 : Real.sqrt 6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hUpos : 0 < U x := by unfold U; positivity
  have hle : 2 * U x ≤ 2500 * x ^ ((1 : ℝ) / 3) := by
    unfold U
    have h1 : (2:ℝ) * (500 * Real.sqrt 6) ≤ 2500 := by nlinarith [Real.sqrt_nonneg 6, hs65]
    have ht0 : 0 < x ^ ((1 : ℝ) / 3) := by linarith
    nlinarith [h1, ht0]
  have hlelog : Real.log (2 * U x) ≤ Real.log (2500 * x ^ ((1 : ℝ) / 3)) :=
    Real.log_le_log (by positivity) hle
  have hlog2u : Real.log (2 * U x) = Real.log 2 + Real.log (U x) :=
    Real.log_mul (by norm_num) hUpos.ne'
  have hlogR : Real.log (2500 * x ^ ((1 : ℝ) / 3)) = Real.log 2500 + (1 / 3) * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
  rw [hlogR] at hlelog
  have h2500 := log_2500_lt_k7q2
  linarith [hlelog, h2500]

private lemma x_div_third_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    x / x ^ ((1 : ℝ) / 3) = x ^ ((2 : ℝ) / 3) := by
  have hsp : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := (params_k7q2 x hx).2.2.2.1
  have ht0 : x ^ ((1 : ℝ) / 3) ≠ 0 := by
    have : (6e6:ℝ) ≤ x ^ ((1 : ℝ) / 3) := (params_k7q2 x hx).1
    linarith
  calc x / x ^ ((1 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) / x ^ ((1 : ℝ) / 3) := by
        rw [hsp]
    _ = x ^ ((2 : ℝ) / 3) := by
        rw [div_eq_iff ht0]; ring

private lemma x_div_t6_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    x / (x ^ ((1 : ℝ) / 3) / 6) = 6 * x ^ ((2 : ℝ) / 3) := by
  have hxr := x_div_third_k7q2 x hx
  calc x / (x ^ ((1 : ℝ) / 3) / 6) = 6 * (x / x ^ ((1 : ℝ) / 3)) := by
        rw [div_div_eq_mul_div]; ring
    _ = 6 * x ^ ((2 : ℝ) / 3) := by rw [hxr]

private lemma x_div_2t6_k7q2 (x : ℝ) (hx : 2.16e20 ≤ x) :
    x / (2 * (x ^ ((1 : ℝ) / 3) / 6)) = 3 * x ^ ((2 : ℝ) / 3) := by
  have h1 := x_div_t6_k7q2 x hx
  calc x / (2 * (x ^ ((1 : ℝ) / 3) / 6)) = (x / (x ^ ((1 : ℝ) / 3) / 6)) / 2 := by ring
    _ = (6 * x ^ ((2 : ℝ) / 3)) / 2 := by rw [h1]
    _ = 3 * x ^ ((2 : ℝ) / 3) := by ring

set_option maxHeartbeats 6000000 in
private lemma main_resonant_k7q2 (x α : ℝ) (a : ℤ) (q : ℕ) (δ : ℝ) (h : MinorHyp x α a q δ)
    (hq : x ^ ((1 : ℝ) / 3) / 6 < q) (a' : ℤ) (q' : ℕ) (hq' : 1 ≤ q')
    (hq2 : (q' : ℝ) ≤ 2 * U x) (hg : Int.gcd a' q' = 1) :
    ‖∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * (((x / (2 * m)) : ℝ) : ℂ) *
          fhat (eta2rho (x / m)) (-(x * (2 * α - a' / q') / 2))‖ ≤
      x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) := by
  have hx : 2.16e20 ≤ x := h.1
  have hx0 : 0 < x := by linarith
  have hL : 46.45 < Real.log x :=
    MinorMain.L_bounds.1.trans_le (Real.log_le_log (by norm_num) hx)
  have hx4 : 4 * U x ≤ x := (params_k7q2 x hx).2.2.1
  have hU1 : 1 ≤ U x := (params_k7q2 x hx).2.1
  have hU0 : 0 < U x := by linarith
  have ht : (6e6 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := (params_k7q2 x hx).1
  have ht0 : 0 < x ^ ((1 : ℝ) / 3) := by linarith
  have hq0 : (0:ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  have hLnn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hXpos : 0 < x ^ ((2 : ℝ) / 3) := by positivity
  have hRHSnn : 0 ≤ x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) := by positivity
  by_cases hqo : Odd q'
  swap
  · have hempty : (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨_, hmo, hd⟩ := hm
      have hqev : Even q' := Nat.not_odd_iff_even.mp hqo
      obtain ⟨c, rfl⟩ := hd
      exact (Nat.not_even_iff_odd.mpr hmo) (hqev.mul_right c)
    rw [hempty, Finset.sum_empty, norm_zero]
    exact hRHSnn
  set ξ : ℝ := -(x * (2 * α - (a' : ℝ) / q') / 2) with hξdef
  have hsplit := mobius_split_k7q2 x (U x) ξ hx0 q' hq' hqo
  set R : Finset ℕ := (Finset.Icc 1 (⌊U x⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q') with hR
  set S0 : ℝ := ∑ r ∈ (Finset.Icc 1 (⌊U x⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q'),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) with hS0def
  set S1 : ℝ := ∑ r ∈ (Finset.Icc 1 (⌊U x⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q'),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * (q' : ℝ) * r)) with hS1def
  have hxi : -(x * (2 * α - (a' : ℝ) / q') / 2) = ξ := by rw [hξdef]
  have hLHS : ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * (((x / (2 * m)) : ℝ) : ℂ) *
          fhat (eta2rho (x / m)) (-(x * (2 * α - a' / q') / 2)) =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * (((x / (2 * q')) : ℝ) : ℂ) *
        (fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)) := by
    have h1 : (S1 : ℂ) = ∑ r ∈ R, (((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) * Real.log (x / (4 * (q' : ℝ) * r)) : ℝ) : ℂ) := by
      rw [hS1def, hR, Complex.ofReal_sum]
    have h0 : (S0 : ℂ) = ∑ r ∈ R, (((((ArithmeticFunction.moebius r : ℤ) : ℝ) / r) : ℝ) : ℂ) := by
      rw [hS0def, hR, Complex.ofReal_sum]
    rw [hxi, h0, h1]
    exact hsplit
  rw [hLHS]
  by_cases hM0 : ⌊U x⌋₊ / q' = 0
  · have hzero : S0 = 0 ∧ S1 = 0 := by
      constructor <;> simp [hS0def, hS1def, hM0]
    obtain ⟨hS0z, hS1z⟩ := hzero
    rw [hS0z, hS1z]
    simp
    exact hRHSnn
  · have hM1 : 1 ≤ ⌊U x⌋₊ / q' := Nat.one_le_iff_ne_zero.mpr hM0
    have h4qM : 4 * ((q' : ℝ) * ((⌊U x⌋₊ / q' : ℕ) : ℝ)) ≤ x := by
      have h1 : q' * (⌊U x⌋₊ / q') ≤ ⌊U x⌋₊ := by
        have := Nat.div_mul_le_self ⌊U x⌋₊ q'
        calc q' * (⌊U x⌋₊ / q') = ⌊U x⌋₊ / q' * q' := by ring
          _ ≤ ⌊U x⌋₊ := this
      have h2 : ((q' * (⌊U x⌋₊ / q') : ℕ) : ℝ) ≤ U x :=
        le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
      have h3 : (q' : ℝ) * ((⌊U x⌋₊ / q' : ℕ) : ℝ) = ((q' * (⌊U x⌋₊ / q') : ℕ) : ℝ) :=
        (Nat.cast_mul q' (⌊U x⌋₊ / q')).symm
      rw [h3]
      nlinarith [h2, hx4]
    have hmb := mobius_bounds_k7q2 x q' (⌊U x⌋₊ / q') hq' hM1 h4qM
    have hS0b : |S0| ≤ 1 := hmb.1
    have hS1b : |S1| ≤ Real.log (x / (4 * (q' : ℝ))) := hmb.2
    -- norm of the bracket
    have hsum_bracket : ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ =
        ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ := rfl
    have hlogxq : Real.log (x / (q' : ℝ)) = Real.log (x / (4 * (q' : ℝ))) + Real.log 4 := by
      rw [Real.log_div hx0.ne' hq0.ne', Real.log_div hx0.ne' (by positivity : (4 * (q' : ℝ)) ≠ 0),
        Real.log_mul (by norm_num) hq0.ne']
      ring
    have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    -- Case A: y < q'
    by_cases hqy : x ^ ((1 : ℝ) / 3) / 6 < q'
    · -- use bounded Fourier sizes
      have hsizes := sizes_k7q2 ξ
      have hbr : ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ ≤
          Real.log (x / (q' : ℝ)) + Real.log 4 - 2 := by
        calc _ ≤ ‖fhat eta2 ξ * (S1 : ℂ)‖ + ‖fhat (eta2rho 4) ξ * (S0 : ℂ)‖ := norm_add_le _ _
          _ = ‖fhat eta2 ξ‖ * ‖(S1 : ℂ)‖ + ‖fhat (eta2rho 4) ξ‖ * ‖(S0 : ℂ)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ 1 * ‖(S1 : ℂ)‖ + (2 * Real.log 4 - 2) * ‖(S0 : ℂ)‖ := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right hsizes.1 (norm_nonneg _)
              · exact mul_le_mul_of_nonneg_right hsizes.2 (norm_nonneg _)
          _ ≤ 1 * |S1| + (2 * Real.log 4 - 2) * |S0| := by
              rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * Real.log (x / (4 * (q' : ℝ))) + (2 * Real.log 4 - 2) * 1 := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left hS1b (by norm_num)
              · exact mul_le_mul_of_nonneg_left hS0b (by
                  have h2g : (0.69:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
                  rw [hlog4eq]; linarith)
          _ = Real.log (x / (q' : ℝ)) + Real.log 4 - 2 := by rw [hlogxq]; ring
      -- assemble
      have hμ : ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
        have := ArithmeticFunction.abs_moebius_le_one (n := q')
        exact_mod_cast this
      calc ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * (((x / (2 * q')) : ℝ) : ℂ) *
            (fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ))‖
          = ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ)‖ * ‖(((x / (2 * q')) : ℝ) : ℂ)‖ *
              ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ 1 * (x / (2 * q')) * (Real.log (x / (q' : ℝ)) + Real.log 4 - 2) := by
              have hx2 : ‖(((x / (2 * q')) : ℝ) : ℂ)‖ = x / (2 * q') := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
              simp only [norm_mul, hx2]
              have hx2nn : 0 ≤ x / (2 * q') := by positivity
              have h1 := mul_le_mul_of_nonneg_left hbr hx2nn
              have hbnn : 0 ≤ ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ := norm_nonneg _
              have h0 : ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ)‖ * (x / (2 * q')) *
                    ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ ≤
                  1 * (x / (2 * q')) * ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ := by
                apply mul_le_mul_of_nonneg_right _ hbnn
                exact mul_le_mul_of_nonneg_right hμ hx2nn
              have h0' : ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ)‖ * (x / (2 * q')) *
                    ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ ≤
                  x / (2 * q') * (Real.log (x / (q' : ℝ)) + Real.log 4 - 2) := by
                have h1' : 1 * (x / (2 * q')) * ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ ≤
                    x / (2 * q') * (Real.log (x / (q' : ℝ)) + Real.log 4 - 2) := by
                  simpa using h1
                simpa using h0.trans h1'
              simpa using h0'
        _ ≤ x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) := by
              have hqx : x / (2 * q') < 3 * x ^ ((2 : ℝ) / 3) := by
                have hy : 0 < x ^ ((1 : ℝ) / 3) / 6 := by positivity
                have h1 : x / (2 * q') < x / (2 * (x ^ ((1 : ℝ) / 3) / 6)) := by
                  apply div_lt_div_of_pos_left hx0 (by positivity) (by linarith)
                rw [x_div_2t6_k7q2 x hx] at h1; exact h1
              have hlogqlt : Real.log (x / (q' : ℝ)) < Real.log 6 + 2 / 3 * Real.log x := by
                have h1 : x / (q' : ℝ) < 6 * x ^ ((2 : ℝ) / 3) := by
                  have hy : 0 < x ^ ((1 : ℝ) / 3) / 6 := by positivity
                  have := (div_lt_div_of_pos_left hx0 (by positivity) hqy)
                  rw [x_div_t6_k7q2 x hx] at this; exact this
                have hlog6x := Real.log_lt_log (by positivity : (0:ℝ) < x / (q' : ℝ)) h1
                have hmulpos : 0 < 6 * x ^ ((2 : ℝ) / 3) := by positivity
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at hlog6x
                linarith
              have hbrpos : 0 ≤ Real.log (x / (q' : ℝ)) + Real.log 4 - 2 := by
                have hqlog : Real.log (x / (q' : ℝ)) = Real.log x - Real.log (q' : ℝ) :=
                  Real.log_div hx0.ne' hq0.ne'
                have hlogq_le : Real.log (q' : ℝ) ≤ Real.log (2 * U x) := Real.log_le_log hq0 hq2
                have hlog2U := log_2U_le_k7q2 x hx
                have hlog2g : (0.69:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
                linarith [hqlog, hlogq_le, hlog2U, hL, hlog4eq, hlog2g]
              have hprod_le : x / (2 * q') * (Real.log (x / (q' : ℝ)) + Real.log 4 - 2) ≤
                  3 * x ^ ((2 : ℝ) / 3) * ((2 / 3) * Real.log x + Real.log 6 + Real.log 4 - 2) := by
                apply mul_le_mul (by linarith [hqx]) (by linarith [hlogqlt]) hbrpos (by positivity)
              have hfinal : 3 * x ^ ((2 : ℝ) / 3) * ((2 / 3) * Real.log x + Real.log 6 + Real.log 4 - 2) ≤
                  x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) := by
                have hlog24 : Real.log 6 + Real.log 4 = Real.log 24 := by
                  rw [← Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]
                  norm_num
                have hb := log24_bound_k7q2
                have hX := hXpos
                have : 3 * ((2 / 3) * Real.log x + Real.log 6 + Real.log 4 - 2) ≤
                    2 * Real.log x + 3.534162 := by
                  nlinarith [hlog24, hb]
                calc 3 * x ^ ((2 : ℝ) / 3) * ((2 / 3) * Real.log x + Real.log 6 + Real.log 4 - 2)
                    = x ^ ((2 : ℝ) / 3) * (3 * ((2 / 3) * Real.log x + Real.log 6 + Real.log 4 - 2)) := by ring
                  _ ≤ x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) :=
                      mul_le_mul_of_nonneg_left this hX.le
              have h1' : 1 * (x / (2 * q')) * (Real.log (x / (q' : ℝ)) + Real.log 4 - 2) =
                  x / (2 * q') * (Real.log (x / (q' : ℝ)) + Real.log 4 - 2) := by ring
              rw [h1']
              exact le_trans hprod_le hfinal
    · -- Case B: q' ≤ y
      push_neg at hqy
      have hsep := separation_k7q2 x α a q δ h hq a' q' hq' hg hqy
      have hypos : 0 < x ^ ((1 : ℝ) / 3) / 6 := by positivity
      set D : ℝ := |x * (2 * α - (a' : ℝ) / q')| with hDdef
      have hq'delta : 8 * (x ^ ((1 : ℝ) / 3) / 6) * (1 - 2 / (9 * x ^ ((1 : ℝ) / 3))) ≤
          (q' : ℝ) * D := by rw [hDdef]; exact hsep
      have hdelta_pos : 0 < D := by
        rw [hDdef]
        have hfac : 1 - 2 / (9 * x ^ ((1 : ℝ) / 3)) ≥ 1 / 2 := by
          have h1 : (1:ℝ) ≤ x ^ ((1 : ℝ) / 3) / 3 := by
            have : (18:ℝ) ≤ x ^ ((1 : ℝ) / 3) := by linarith
            linarith
          have h2 : 2 / (9 * x ^ ((1 : ℝ) / 3)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [ht]
          linarith
        have : 0 < 8 * (x ^ ((1 : ℝ) / 3) / 6) * (1 - 2 / (9 * x ^ ((1 : ℝ) / 3))) := by
          have : 0 < 1 - 2 / (9 * x ^ ((1 : ℝ) / 3)) := by linarith
          positivity
        have hq'pos : (0:ℝ) < q' := hq0
        by_contra h0
        push_neg at h0
        have hzero : D = 0 := le_antisymm h0 (abs_nonneg _)
        rw [hzero, mul_zero] at hq'delta
        linarith
      have hξeq : |ξ| = D / 2 := by
        rw [hDdef]
        rw [hξdef, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul,
          abs_of_pos hx0]
      have hlogxq : Real.log (x / (q' : ℝ)) = Real.log (x / (4 * (q' : ℝ))) + Real.log 4 := by
        rw [Real.log_div hx0.ne' hq0.ne', Real.log_div hx0.ne' (by positivity : (4 * (q' : ℝ)) ≠ 0),
          Real.log_mul (by norm_num) hq0.ne']
        ring
      have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hdecay1 := norm_fhat_eta2_le_inv_k7q2 (δ := ξ) (by
        intro h0; rw [h0, abs_zero] at hξeq; have := hdelta_pos; linarith [hξeq])
      have hdecay4 := norm_fhat_eta2rho_lt_inv_k7q2 (ρ := 4) (by norm_num) (δ := ξ) (by
        intro h0; rw [h0, abs_zero] at hξeq; have := hdelta_pos; linarith [hξeq])
      have hbr : ‖fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ)‖ ≤
          (8 * Real.log 2 / (Real.pi * D)) * Real.log (x / (q' : ℝ)) := by
        have hpi := Real.pi_pos
        calc _ ≤ ‖fhat eta2 ξ * (S1 : ℂ)‖ + ‖fhat (eta2rho 4) ξ * (S0 : ℂ)‖ := norm_add_le _ _
          _ = ‖fhat eta2 ξ‖ * ‖(S1 : ℂ)‖ + ‖fhat (eta2rho 4) ξ‖ * ‖(S0 : ℂ)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ (4 * Real.log 2 / (Real.pi * |ξ|)) * |S1| +
                (4 * Real.log 2 * Real.log 4 / (Real.pi * |ξ|)) * |S0| := by
              apply add_le_add
              · rw [Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul hdecay1 (le_refl _) (abs_nonneg S1) (by positivity)
              · rw [Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (le_of_lt hdecay4) (le_refl _) (abs_nonneg S0) (by positivity)
          _ ≤ (4 * Real.log 2 / (Real.pi * |ξ|)) * Real.log (x / (4 * (q' : ℝ))) +
                (4 * Real.log 2 * Real.log 4 / (Real.pi * |ξ|)) * 1 := by
              apply add_le_add
              · have hpos : 0 ≤ 4 * Real.log 2 / (Real.pi * |ξ|) := by
                  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
                  positivity
                exact mul_le_mul_of_nonneg_left hS1b hpos
              · have hpos : 0 ≤ 4 * Real.log 2 * Real.log 4 / (Real.pi * |ξ|) := by
                  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
                  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
                  have := Real.pi_pos
                  positivity
                exact mul_le_mul_of_nonneg_left hS0b hpos
          _ = (4 * Real.log 2 / (Real.pi * |ξ|)) * (Real.log (x / (4 * (q' : ℝ))) + Real.log 4) := by
              rw [mul_add, mul_one]
              congr 1
              ring
          _ = (4 * Real.log 2 / (Real.pi * |ξ|)) * Real.log (x / (q' : ℝ)) := by rw [hlogxq]
          _ = (8 * Real.log 2 / (Real.pi * D)) * Real.log (x / (q' : ℝ)) := by
              rw [hξeq]
              have hpi := Real.pi_pos
              have hd : 0 < D := hdelta_pos
              field_simp; ring
      have hμ : ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
        have := ArithmeticFunction.abs_moebius_le_one (n := q')
        exact_mod_cast this
      have hnorm : ‖(((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * (((x / (2 * q')) : ℝ) : ℂ) *
            (fhat eta2 ξ * (S1 : ℂ) + fhat (eta2rho 4) ξ * (S0 : ℂ))‖ ≤
          (x / (2 * q')) * ((8 * Real.log 2 / (Real.pi * D)) * Real.log (x / (q' : ℝ))) := by
        have hx2 : ‖(((x / (2 * q')) : ℝ) : ℂ)‖ = x / (2 * q') := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        simp only [norm_mul, hx2]
        have hx2nn : 0 ≤ x / (2 * q') := by positivity
        have h1 := mul_le_mul hμ hbr (norm_nonneg _) (by norm_num)
        nlinarith [h1, hx2nn]
      refine hnorm.trans ?_
      -- final numeric bound
      have hfac : 1 - 2 / (9 * x ^ ((1 : ℝ) / 3)) ≥ 1 / 2 := by
        have h1 : (18:ℝ) ≤ x ^ ((1 : ℝ) / 3) := by linarith
        have h2 : 2 / (9 * x ^ ((1 : ℝ) / 3)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [ht]
        linarith
      have hderiv : x / (2 * q') * (8 * Real.log 2 / (Real.pi * D)) *
          Real.log (x / (q' : ℝ)) ≤
          (6 * Real.log 2 / Real.pi) * Real.log x * x ^ ((2 : ℝ) / 3) := by
        have hqpos := hq0
        have hdpos := hdelta_pos
        have hpi := Real.pi_pos
        have hxeq : x = x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := (params_k7q2 x hx).2.2.2.1.symm
        have hlogxq_le : Real.log (x / (q' : ℝ)) ≤ Real.log x := by
          apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ hq0]
          have hp1 : (1:ℝ) ≤ q' := by exact_mod_cast hq'
          nlinarith [hx0, hp1]
        have hlogxq_nn : 0 ≤ Real.log (x / (q' : ℝ)) := by
          apply Real.log_nonneg
          rw [le_div_iff₀ hq0]
          have hp1 : (1:ℝ) ≤ q' := by exact_mod_cast hq'
          have : q' ≤ 2 * U x := hq2
          have h2 : 2 * U x ≤ 2500 * x ^ ((1 : ℝ) / 3) := by
            unfold U
            have hs65 : Real.sqrt 6 ≤ 5 / 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
            have hc6 : (2:ℝ) * (500 * Real.sqrt 6) ≤ 2500 := by nlinarith [Real.sqrt_nonneg 6, hs65]
            nlinarith [hc6, ht0]
          have h3 : 2500 * x ^ ((1 : ℝ) / 3) ≤ x := by
            have hxq : (2500:ℝ) ≤ x ^ ((2 : ℝ) / 3) := by
              have h4 := (params_k7q2 x hx).1
              have hsq : x ^ ((2 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hx0]; norm_num
              rw [hsq]; nlinarith [h4]
            nlinarith [hxq, ht0]
          nlinarith [hq2, h2, h3]
        -- q'|δ'| ≥ 8 y (1 - ...) = 8 y /2 = 4y
        have hqδ : x / ((q' : ℝ) * D) ≤
            x / (4 * (x ^ ((1 : ℝ) / 3) / 6)) := by
          have hden : 4 * (x ^ ((1 : ℝ) / 3) / 6) ≤ (q' : ℝ) * D := by
            nlinarith [hq'delta, hfac]
          have hpos1 : 0 < 4 * (x ^ ((1 : ℝ) / 3) / 6) := by positivity
          have hpos2 : 0 < (q' : ℝ) * D := by positivity
          exact div_le_div_of_nonneg_left hx0.le hpos1 hden
        have hcalc : (x / (2 * q')) * (8 * Real.log 2 / (Real.pi * D)) *
            Real.log (x / (q' : ℝ)) =
            (4 * Real.log 2 / Real.pi) * Real.log (x / (q' : ℝ)) *
              (x / ((q' : ℝ) * D)) := by
          field_simp
          ring
        rw [hcalc]
        have hx4y : x / (4 * (x ^ ((1 : ℝ) / 3) / 6)) = (3 / 2) * x ^ ((2 : ℝ) / 3) := by
          have h1 : 4 * (x ^ ((1 : ℝ) / 3) / 6) = (2 / 3) * x ^ ((1 : ℝ) / 3) := by ring
          rw [h1]
          have hxr := x_div_third_k7q2 x hx
          calc x / ((2 / 3) * x ^ ((1 : ℝ) / 3)) = (3 / 2) * (x / x ^ ((1 : ℝ) / 3)) := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                ring_nf
            _ = (3 / 2) * x ^ ((2 : ℝ) / 3) := by rw [hxr]
        have hstep : (4 * Real.log 2 / Real.pi) * Real.log (x / (q' : ℝ)) *
              (x / ((q' : ℝ) * D)) ≤
            (4 * Real.log 2 / Real.pi) * Real.log x * ((3 / 2) * x ^ ((2 : ℝ) / 3)) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left hlogxq_le (by positivity)
          · rw [← hx4y]; exact hqδ
          · positivity
          · positivity
        have hlt : (4 * Real.log 2 / Real.pi) * Real.log x * ((3 / 2) * x ^ ((2 : ℝ) / 3)) ≤
            (6 * Real.log 2 / Real.pi) * Real.log x * x ^ ((2 : ℝ) / 3) := by
          have : (4 * Real.log 2 / Real.pi) * Real.log x * ((3 / 2) * x ^ ((2 : ℝ) / 3)) =
              (6 * Real.log 2 / Real.pi) * Real.log x * x ^ ((2 : ℝ) / 3) := by ring
          rw [this]
        linarith
      have hreassoc : x / (2 * q') * (8 * Real.log 2 / (Real.pi * D) * Real.log (x / (q' : ℝ))) =
          x / (2 * q') * (8 * Real.log 2 / (Real.pi * D)) * Real.log (x / (q' : ℝ)) := by ring
      rw [hreassoc]
      refine hderiv.trans ?_
      have hc : (0:ℝ) ≤ 3 * Real.log 2 / Real.pi := by
        have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity
      have h1 : (6 * Real.log 2 / Real.pi) * Real.log x * x ^ ((2 : ℝ) / 3) ≤
          2 * Real.log x * x ^ ((2 : ℝ) / 3) := by
        have hlog2lt : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
          linarith
        have hpi : (3:ℝ) < Real.pi := by linarith [Real.pi_gt_three]
        have hcoef : 6 * Real.log 2 / Real.pi ≤ 2 := by
          rw [div_le_iff₀ Real.pi_pos]; nlinarith [hpi, hlog2lt]
        have hLX : 0 ≤ Real.log x * x ^ ((2 : ℝ) / 3) := mul_nonneg hLnn hXpos.le
        calc (6 * Real.log 2 / Real.pi) * Real.log x * x ^ ((2 : ℝ) / 3)
            = (6 * Real.log 2 / Real.pi) * (Real.log x * x ^ ((2 : ℝ) / 3)) := by ring
          _ ≤ 2 * (Real.log x * x ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_right hcoef hLX
          _ = 2 * Real.log x * x ^ ((2 : ℝ) / 3) := by ring
      calc (6 * Real.log 2 / Real.pi) * Real.log x * x ^ ((2 : ℝ) / 3)
          ≤ 2 * Real.log x * x ^ ((2 : ℝ) / 3) := h1
        _ ≤ x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) := by
            have : 0 ≤ x ^ ((2 : ℝ) / 3) * (3.534162 : ℝ) := by positivity
            nlinarith [hXpos]

private lemma deriv_log_quad_k7q2 (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log (a * s ^ 2)) (2 / t) t := by
  have h1 : HasDerivAt (fun s : ℝ => a * s ^ 2) (a * (2 * t)) t := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    simpa [mul_assoc] using hp.const_mul a
  have h2 := h1.log (by positivity)
  convert h2 using 1
  field_simp [ht.ne']
  try ring

private lemma deriv_weighted_k7q2 (a c t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => c * Real.log (a * s ^ 2) / s)
      (c * (2 - Real.log (a * t ^ 2)) / t ^ 2) t := by
  have hL := deriv_log_quad_k7q2 a t ha ht
  have hL' := hL.const_mul c
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / t ^ 2) t := by
    have h0 := hasDerivAt_inv ht.ne'
    convert h0 using 1
    field_simp
  have hmul := hL'.mul hinv
  convert hmul using 1
  · funext s
    simp only [Pi.mul_apply, div_eq_mul_inv]
  · field_simp [ht.ne']
    try ring

private lemma cont_log_quad_k7q2 (a x y : ℝ) (ha : 0 < a) (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => Real.log (a * t ^ 2)) (Set.Icc x y) := by
  apply ContinuousOn.log (f := fun t : ℝ => a * t ^ 2) (by fun_prop)
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
  positivity

private lemma cont_weighted_k7q2 (a c x y : ℝ) (ha : 0 < a) (hx : 0 < x) (hc : 0 < y ∨ x ≤ y) :
    ContinuousOn (fun t : ℝ => c * (2 - Real.log (a * t ^ 2)) / t ^ 2) (Set.Icc x y) := by
  have hlog := cont_log_quad_k7q2 a x y ha hx
  have hnum : ContinuousOn (fun t : ℝ => c * (2 - Real.log (a * t ^ 2))) (Set.Icc x y) :=
    continuousOn_const.mul (continuousOn_const.sub hlog)
  apply hnum.div (by fun_prop)
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
  positivity

private lemma decay2_k7q2 {ρ ξ : ℝ} (hρ : 4 * Real.exp 2 ≤ ρ) (hξ : ξ ≠ 0) :
    ‖fhat (eta2rho ρ) ξ‖ ≤ 12 * Real.log (ρ / 4) / (Real.pi ^ 2 * ξ ^ 2) := by
  have he1 : (1:ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hr : 0 < ρ := by linarith [Real.exp_pos 2]
  have hρ4 : 4 ≤ ρ := by linarith
  have hpi := Real.pi_pos
  have hlam : 2 ≤ Real.log (ρ / 4) := by
    have h1 : Real.exp 2 ≤ ρ / 4 := by linarith
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hlamnn : 0 ≤ Real.log (ρ / 4) := by linarith
  have hlogρ : Real.log 4 ≤ Real.log ρ := Real.log_le_log (by norm_num) hρ4
  have hlog4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogρnn : 0 ≤ Real.log ρ := by linarith
  have hξabs : 0 < |ξ| := abs_pos.mpr hξ
  -- ============ left piece ============
  set fL : ℝ → ℝ := fun s => 4 * Real.log (4 * ρ * s ^ 2) / s with hfLdef
  set gL : ℝ → ℝ := fun t => 4 * (2 - Real.log (4 * ρ * t ^ 2)) / t ^ 2 with hgLdef
  have hdL : ∀ t ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), HasDerivAt fL (gL t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simpa only [hfLdef, hgLdef] using deriv_weighted_k7q2 (4 * ρ) 4 t (by positivity) ht0
  have hcL : ContinuousOn gL (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    simpa only [hgLdef] using
      cont_weighted_k7q2 (4 * ρ) 4 (1 / 4) (1 / 2) (by positivity) (by norm_num) (Or.inr (by norm_num))
  have hFLcont : ContinuousOn fL (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    simp only [hfLdef]
    have hlog := cont_log_quad_k7q2 (4 * ρ) (1 / 4) (1 / 2) (by positivity) (by norm_num)
    apply (continuousOn_const.mul hlog).div continuousOn_id
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 4) ht.1
    exact ht0.ne'
  have hL := interval_fourier_parts_k7q2 (1 / 4) (1 / 2) ξ fL gL
    (by simpa only [uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] using hFLcont)
    (by simpa only [uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] using hcL)
    (by intro t ht; norm_num at ht; exact hdL t ht)
  have hsignL : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), gL t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog : 2 ≤ Real.log (4 * ρ * t ^ 2) := by
      have hq : Real.exp 2 ≤ 4 * ρ * t ^ 2 := by
        have h1 : Real.exp 2 ≤ ρ / 4 := by linarith
        have h2 : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
        nlinarith [h1, h2, hr]
      have := Real.log_le_log (Real.exp_pos 2) hq
      rwa [Real.log_exp] at this
    simp only [hgLdef]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
    nlinarith
  have hintL : IntervalIntegrable gL volume (1 / 4) (1 / 2) :=
    hcL.intervalIntegrable_of_Icc (by norm_num)
  have hFL : (∫ t in (1 / 4 : ℝ)..(1 / 2), gL t) = fL (1 / 2) - fL (1 / 4) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hFLcont (fun t ht => hdL t ht) hintL
  have hFL1 : fL (1 / 4) = 16 * Real.log (ρ / 4) := by
    simp only [hfLdef]
    have harg : 4 * ρ * (1 / 4 : ℝ) ^ 2 = ρ / 4 := by ring
    rw [harg]
    field_simp
    ring
  have hFL2 : fL (1 / 2) = 8 * Real.log ρ := by
    simp only [hfLdef]
    have harg : 4 * ρ * (1 / 2 : ℝ) ^ 2 = ρ := by ring
    rw [harg]
    field_simp
    ring
  have habsL : (∫ t in (1 / 4 : ℝ)..(1 / 2), |gL t|) = fL (1 / 4) - fL (1 / 2) := by
    have hcongr : (∫ t in (1 / 4 : ℝ)..(1 / 2), |gL t|) =
        ∫ t in (1 / 4 : ℝ)..(1 / 2), (-gL t) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (by
        intro t ht
        simp only [abs_of_nonpos (hsignL t ⟨ht.1.le, ht.2.le⟩)])
    rw [hcongr, intervalIntegral.integral_neg, hFL]
    ring
  -- ============ right piece ============
  set fR : ℝ → ℝ := fun s => -4 * Real.log (ρ * s ^ 2) / s with hfRdef
  set gR : ℝ → ℝ := fun t => -4 * (2 - Real.log (ρ * t ^ 2)) / t ^ 2 with hgRdef
  have hdR : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt fR (gR t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simpa only [hfRdef, hgRdef] using deriv_weighted_k7q2 ρ (-4) t hr ht0
  have hcR : ContinuousOn gR (Set.Icc (1 / 2 : ℝ) 1) := by
    simpa only [hgRdef] using
      cont_weighted_k7q2 ρ (-4) (1 / 2) 1 hr (by norm_num) (Or.inr (by norm_num))
  have hFRcont : ContinuousOn fR (Set.Icc (1 / 2 : ℝ) 1) := by
    simp only [hfRdef]
    have hlog := cont_log_quad_k7q2 ρ (1 / 2) 1 hr (by norm_num)
    apply (continuousOn_const.mul hlog).div continuousOn_id
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) ht.1
    exact ht0.ne'
  have hR := interval_fourier_parts_k7q2 (1 / 2) 1 ξ fR gR
    (by simpa only [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] using hFRcont)
    (by simpa only [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] using hcR)
    (by intro t ht; norm_num at ht; exact hdR t ht)
  have hsignR : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ gR t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog : 2 ≤ Real.log (ρ * t ^ 2) := by
      have hq : Real.exp 2 ≤ ρ * t ^ 2 := by
        have h1 : Real.exp 2 ≤ ρ / 4 := by linarith
        have h2 : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
        nlinarith [h1, h2, hr]
      have := Real.log_le_log (Real.exp_pos 2) hq
      rwa [Real.log_exp] at this
    simp only [hgRdef]
    apply div_nonneg _ (sq_nonneg t)
    nlinarith
  have hintR : IntervalIntegrable gR volume (1 / 2) 1 :=
    hcR.intervalIntegrable_of_Icc (by norm_num)
  have hFR : (∫ t in (1 / 2 : ℝ)..1, gR t) = fR 1 - fR (1 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hFRcont (fun t ht => hdR t ht) hintR
  have hFR1 : fR 1 = -4 * Real.log ρ := by
    simp only [hfRdef]
    have harg : ρ * (1 : ℝ) ^ 2 = ρ := by ring
    rw [harg]
    field_simp
  have hFR2 : fR (1 / 2) = -8 * Real.log (ρ / 4) := by
    simp only [hfRdef]
    have harg : ρ * (1 / 2 : ℝ) ^ 2 = ρ / 4 := by ring
    rw [harg]
    field_simp
    ring
  have habsR : (∫ t in (1 / 2 : ℝ)..1, |gR t|) = fR 1 - fR (1 / 2) := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..1, |gR t|) = ∫ t in (1 / 2 : ℝ)..1, gR t :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (by
        intro t ht
        simp only [abs_of_nonneg (hsignR t ⟨ht.1.le, ht.2.le⟩)])
    rw [hcongr, hFR]
  -- integrals of the Fourier transforms
  have hAE : (∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (fL t : ℂ)) =
      ∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (4 * Real.log (4 * ρ * t ^ 2) / t : ℝ) := by
    rfl
  have hB : ‖∫ t in (1 / 2 : ℝ)..1, e (-(t * ξ)) * (fR t : ℂ)‖ ≤
      16 * Real.log (ρ / 4) / (2 * Real.pi * |ξ|) := by
    have hR' := congrArg norm hR
    rw [norm_mul] at hR'
    have hfac : ‖-2 * π * Complex.I * (ξ : ℂ)‖ = 2 * π * |ξ| := by
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    rw [hfac] at hR'
    have hrhs : ‖(fR 1 : ℂ) * e (-(1 * ξ)) - (fR (1 / 2) : ℂ) * e (-((1 / 2) * ξ)) -
        ∫ t in (1 / 2 : ℝ)..1, e (-(t * ξ)) * (gR t : ℂ)‖ ≤
        16 * Real.log (ρ / 4) := by
      calc _ ≤ ‖(fR 1 : ℂ) * e (-(1 * ξ)) - (fR (1 / 2) : ℂ) * e (-((1 / 2) * ξ))‖ +
            ‖∫ t in (1 / 2 : ℝ)..1, e (-(t * ξ)) * (gR t : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖(fR 1 : ℂ) * e (-(1 * ξ))‖ + ‖(fR (1 / 2) : ℂ) * e (-((1 / 2) * ξ))‖) +
            ‖∫ t in (1 / 2 : ℝ)..1, e (-(t * ξ)) * (gR t : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) (le_refl _)
        _ ≤ (|fR 1| + |fR (1 / 2)|) + ∫ t in (1 / 2 : ℝ)..1, |gR t| := by
            apply add_le_add
            · apply add_le_add
              · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
              · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
            · exact norm_interval_fourier_le_k7q2 _ _ ξ (by norm_num) _
        _ = 16 * Real.log (ρ / 4) := by
            rw [habsR, hFR1, hFR2]
            rw [abs_of_nonpos (by linarith : -4 * Real.log ρ ≤ 0),
              abs_of_nonpos (by linarith : -8 * Real.log (ρ / 4) ≤ 0)]
            ring
    have hm := hR'.le.trans hrhs
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hpi) hξabs)]
    nlinarith [hm, hpi, hξabs]
  have hA : ‖∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (fL t : ℂ)‖ ≤
      32 * Real.log (ρ / 4) / (2 * Real.pi * |ξ|) := by
    have hL' := congrArg norm hL
    rw [norm_mul] at hL'
    have hfac : ‖-2 * π * Complex.I * (ξ : ℂ)‖ = 2 * π * |ξ| := by
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    rw [hfac] at hL'
    have hrhs : ‖(fL (1 / 2) : ℂ) * e (-((1 / 2) * ξ)) - (fL (1 / 4) : ℂ) * e (-((1 / 4) * ξ)) -
        ∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (gL t : ℂ)‖ ≤
        32 * Real.log (ρ / 4) := by
      calc _ ≤ ‖(fL (1 / 2) : ℂ) * e (-((1 / 2) * ξ)) - (fL (1 / 4) : ℂ) * e (-((1 / 4) * ξ))‖ +
            ‖∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (gL t : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖(fL (1 / 2) : ℂ) * e (-((1 / 2) * ξ))‖ + ‖(fL (1 / 4) : ℂ) * e (-((1 / 4) * ξ))‖) +
            ‖∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (gL t : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) (le_refl _)
        _ ≤ (|fL (1 / 2)| + |fL (1 / 4)|) + ∫ t in (1 / 4 : ℝ)..(1 / 2), |gL t| := by
            apply add_le_add
            · apply add_le_add
              · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
              · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
            · exact norm_interval_fourier_le_k7q2 _ _ ξ (by norm_num) _
        _ = 32 * Real.log (ρ / 4) := by
            rw [habsL, hFL1, hFL2]
            rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 16 * Real.log (ρ / 4)),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ 8 * Real.log ρ)]
            ring
    have hm := hL'.le.trans hrhs
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hpi) hξabs)]
    nlinarith [hm, hpi, hξabs]
  -- ============ combine ============
  have hmain := congrArg norm (mul_fhat_eta2rho_eq_k7q2 ρ ξ hr)
  rw [norm_mul, norm_neg] at hmain
  have hfac : ‖-2 * π * Complex.I * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  rw [hfac] at hmain
  have hsum : ‖(∫ t in (1 / 4 : ℝ)..(1 / 2), e (-(t * ξ)) * (fL t : ℂ)) +
      ∫ t in (1 / 2 : ℝ)..1, e (-(t * ξ)) * (fR t : ℂ)‖ ≤
      48 * Real.log (ρ / 4) / (2 * Real.pi * |ξ|) := by
    refine (norm_add_le _ _).trans ?_
    have := add_le_add hA hB
    have heq : 32 * Real.log (ρ / 4) / (2 * Real.pi * |ξ|) +
        16 * Real.log (ρ / 4) / (2 * Real.pi * |ξ|) =
        48 * Real.log (ρ / 4) / (2 * Real.pi * |ξ|) := by
      field_simp; ring
    linarith [this, heq]
  have hfin := hmain.le.trans hsum
  -- 2π|ξ| * ‖fhat‖ ≤ 48 λ/(2π|ξ|)
  have hposfac : 0 < 2 * Real.pi * |ξ| := by positivity
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hpi) (by positivity : 0 < ξ ^ 2))]
  have hsq : (2 * Real.pi * |ξ|) ^ 2 = 4 * (Real.pi ^ 2 * ξ ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  have h2 := (le_div_iff₀ hposfac).mp hfin
  -- h2 : 2π|ξ| * ‖fhat‖ * (2π|ξ|) ≤ 48λ
  have : (2 * Real.pi * |ξ|) * ‖fhat (eta2rho ρ) ξ‖ * (2 * Real.pi * |ξ|) =
      ‖fhat (eta2rho ρ) ξ‖ * (4 * (Real.pi ^ 2 * ξ ^ 2)) := by
    rw [← hsq]; ring
  rw [this] at h2
  nlinarith [h2]


private lemma rescale_k7q2 (ρ θ ξ : ℝ) (hρ : 0 < ρ) :
    (𝓕 (fun u : ℝ => (eta2rho ρ ((2 * u + 1) / ρ) : ℂ) * e (θ * u))) ξ =
      ((ρ / 2 : ℝ) : ℂ) * e ((ξ - θ) / 2) * fhat (eta2rho ρ) (ρ * (ξ - θ) / 2) := by
  set A : ℝ := (ρ / 4 - 1) / 2 with hA
  set B : ℝ := (ρ - 1) / 2 with hB
  set f : ℝ → ℂ := fun u => (eta2rho ρ ((2 * u + 1) / ρ) : ℂ) * e (θ * u) with hf
  have hAB : A ≤ B := by
    rw [hA, hB]; linarith
  have hsupp_s' : ∀ s : ℝ, s ∉ Set.Icc (1 / 4 : ℝ) 1 → eta2rho ρ s = 0 := by
    intro s hs
    have hz : eta2 s = 0 := by
      by_contra hn
      exact hs ⟨(eta2_support hn).1, (eta2_support hn).2⟩
    simp [eta2rho, hz]
  have hnot_icc : ∀ u, u ∉ Set.Icc A B → ¬ ((1 / 4 : ℝ) ≤ (2 * u + 1) / ρ ∧ (2 * u + 1) / ρ ≤ 1) := by
    intro u hu ⟨hlo, hhi⟩
    apply hu
    constructor
    · have h1 : (1 / 4) * ρ ≤ 2 * u + 1 := (le_div_iff₀ hρ).mp hlo
      rw [hA]; linarith
    · have h2 : 2 * u + 1 ≤ 1 * ρ := (div_le_iff₀ hρ).mp hhi
      rw [hB]; linarith
  have hsupp_f : ∀ u : ℝ, u ∉ Set.Icc A B → f u = 0 := by
    intro u hu
    have hnc := hnot_icc u hu
    have hz : eta2 ((2 * u + 1) / ρ) = 0 := by
      by_contra hn
      exact hnc ⟨(eta2_support hn).1, (eta2_support hn).2⟩
    simp [hf, eta2rho, hz]
  have hbridge : (𝓕 f) ξ = ∫ u : ℝ, e (-(u * ξ)) * f u := by
    rw [Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with u
    have hin : ⟪u, ξ⟫ = u * ξ := by simp; ring
    rw [hin, Circle.smul_def, Real.fourierChar_apply]
    congr 1
    simp only [e]
    congr 1
    push_cast
    ring
  have hstep1 : (∫ u : ℝ, e (-(u * ξ)) * f u) = ∫ u in A..B, e (-(u * ξ)) * f u := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc A B)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
    · intro u hu
      simp only [hsupp_f u hu, mul_zero]
  rw [hbridge, hstep1]
  set F : ℝ → ℂ := fun s => e (-(((ρ * s - 1) / 2) * (ξ - θ))) * (eta2rho ρ s : ℂ) with hF
  have hc : (2 : ℝ) / ρ ≠ 0 := by positivity
  have hcongr : (∫ u in A..B, e (-(u * ξ)) * f u) =
      ∫ u in A..B, F ((2 / ρ) * u + 1 / ρ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [hf, hF]
    have harg : (2 / ρ) * u + 1 / ρ = (2 * u + 1) / ρ := by
      field_simp [hρ.ne']
    have hexp : e (-(u * ξ)) * e (θ * u) = e (-(((ρ * ((2 / ρ) * u + 1 / ρ) - 1) / 2) * (ξ - θ))) := by
      simp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hρ.ne']
      ring
    have hre : e (-(u * ξ)) * (↑(eta2rho ρ ((2 * u + 1) / ρ)) * e (θ * u)) =
        (e (-(u * ξ)) * e (θ * u)) * ↑(eta2rho ρ ((2 * u + 1) / ρ)) := by ring
    rw [hre, hexp, harg]
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_mul_add (f := F) (a := A) (b := B)
    (c := 2 / ρ) (d := 1 / ρ) hc
  rw [hsub]
  have eA : (2 / ρ) * A + 1 / ρ = 1 / 4 := by rw [hA]; field_simp [hρ.ne']; ring
  have eB : (2 / ρ) * B + 1 / ρ = 1 := by rw [hB]; field_simp [hρ.ne']; ring
  rw [eA, eB]
  set t : ℝ := ρ * (ξ - θ) / 2 with ht
  have hFfact : ∀ s, F s = e ((ξ - θ) / 2) * (e (-(s * t)) * (eta2rho ρ s : ℂ)) := by
    intro s
    simp only [hF, ht, e]
    rw [show Complex.exp (2 * ↑π * Complex.I * ↑(-((ρ * s - 1) / 2 * (ξ - θ)))) * ↑(eta2rho ρ s) =
        Complex.exp (2 * ↑π * Complex.I * ↑(-((ρ * s - 1) / 2 * (ξ - θ)))) * (Complex.exp 0 * ↑(eta2rho ρ s)) by simp]
    rw [show Complex.exp 0 * ↑(eta2rho ρ s) = (1:ℂ) * ↑(eta2rho ρ s) by simp]
    simp only [one_mul]
    rw [show Complex.exp (2 * ↑π * Complex.I * ↑((ξ - θ) / 2)) *
        (Complex.exp (2 * ↑π * Complex.I * ↑(-(s * (ρ * (ξ - θ) / 2)))) * ↑(eta2rho ρ s)) =
        (Complex.exp (2 * ↑π * Complex.I * ↑((ξ - θ) / 2)) *
          Complex.exp (2 * ↑π * Complex.I * ↑(-(s * (ρ * (ξ - θ) / 2))))) * ↑(eta2rho ρ s) by ring]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [show (∫ s in (1 / 4 : ℝ)..1, F s) =
      ∫ s in (1 / 4 : ℝ)..1, e ((ξ - θ) / 2) * (e (-(s * t)) * (eta2rho ρ s : ℂ)) from
    intervalIntegral.integral_congr (fun s _ => hFfact s)]
  rw [intervalIntegral.integral_const_mul]
  have hfhat : fhat (eta2rho ρ) t = ∫ s in (1 / 4 : ℝ)..1, e (-(s * t)) * (eta2rho ρ s : ℂ) := by
    unfold fhat
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (1 / 4 : ℝ) 1)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    · intro s hs
      have hz := hsupp_s' s hs
      simp [hz]
  rw [hfhat]
  have hscalar : ((2 / ρ)⁻¹ : ℝ) = ρ / 2 := by field_simp [hρ.ne']
  rw [hscalar]
  simp only [Complex.real_smul]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
private lemma poisson_k7q2 {ρ θ : ℝ} (hρ : 4 * Real.exp 2 ≤ ρ) (hθ : |θ| ≤ 1 / 2) (N : ℕ)
    (hN : ρ < 2 * N + 1) :
    ‖(∑ k ∈ Finset.range N, (eta2rho ρ ((2 * k + 1) / ρ) : ℂ) * e (θ * k)) -
        ((ρ / 2 : ℝ) : ℂ) * e (-(θ / 2)) * fhat (eta2rho ρ) (-(ρ * θ / 2))‖ ≤
      40 * Real.log (ρ / 4) / ρ := by
  have he1 : (1:ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hr : 0 < ρ := by linarith [Real.exp_pos 2]
  have hρ4 : 4 ≤ ρ := by linarith
  have hlam : 0 ≤ Real.log (ρ / 4) := by
    apply Real.log_nonneg
    linarith
  have hpi := Real.pi_pos
  set A : ℝ := (ρ / 4 - 1) / 2 with hA
  set B : ℝ := (ρ - 1) / 2 with hB
  have hApos : 0 < A := by rw [hA]; linarith
  have hBN : B < (N : ℝ) := by rw [hB]; linarith
  set f : ℝ → ℂ := fun u => (eta2rho ρ ((2 * u + 1) / ρ) : ℂ) * e (θ * u) with hf
  have hsupp_s : ∀ s : ℝ, s ∉ Set.Icc (1 / 4 : ℝ) 1 → eta2rho ρ s = 0 := by
    intro s hs
    have hz : eta2 s = 0 := by
      by_contra hn
      exact hs ⟨(eta2_support hn).1, (eta2_support hn).2⟩
    simp [eta2rho, hz]
  have hnot_icc : ∀ u, u ∉ Set.Icc A B → ¬ ((1 / 4 : ℝ) ≤ (2 * u + 1) / ρ ∧ (2 * u + 1) / ρ ≤ 1) := by
    intro u hu ⟨hlo, hhi⟩
    apply hu
    constructor
    · have h1 : (1 / 4) * ρ ≤ 2 * u + 1 := (le_div_iff₀ hr).mp hlo
      rw [hA]; linarith
    · have h2 : 2 * u + 1 ≤ 1 * ρ := (div_le_iff₀ hr).mp hhi
      rw [hB]; linarith
  have hsupp_f : ∀ u : ℝ, u ∉ Set.Icc A B → f u = 0 := by
    intro u hu
    have hnc := hnot_icc u hu
    have hz : eta2 ((2 * u + 1) / ρ) = 0 := by
      by_contra hn
      exact hnc ⟨(eta2_support hn).1, (eta2_support hn).2⟩
    simp [hf, eta2rho, hz]
  have hc : Continuous f := by
    simp only [hf]
    apply Continuous.mul
    · exact Complex.continuous_ofReal.comp
        ((eta2rho_continuous hr).comp (by fun_prop : Continuous fun u : ℝ => (2 * u + 1) / ρ))
    · unfold e; fun_prop
  set R : ℝ := B + 1 with hR
  have hfO : f =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with u hu
    have hfu : f u = 0 := by
      apply hsupp_f u
      intro hmem
      apply hu
      exact ⟨by linarith [hmem.1, hApos, hR], by linarith [hmem.2, hBN, hR]⟩
    rw [hfu, norm_zero, one_mul]
    exact norm_nonneg _
  set c : ℝ := 96 * Real.log (ρ / 4) / (Real.pi ^ 2 * ρ) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hdecay : ∀ n : ℤ, n ≠ 0 → ‖𝓕 f (n : ℝ)‖ ≤ c / (n : ℝ) ^ 2 := by
    intro n hn
    have hFval := rescale_k7q2 ρ θ (n : ℝ) hr
    have hFval' : 𝓕 f (n : ℝ) = ((ρ / 2 : ℝ) : ℂ) * e (((n : ℝ) - θ) / 2) *
        fhat (eta2rho ρ) (ρ * ((n : ℝ) - θ) / 2) := by simpa only [hf] using hFval
    rw [hFval', norm_mul, norm_mul]
    have hfac : ‖((ρ / 2 : ℝ) : ℂ)‖ = ρ / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hfac, norm_e, mul_one]
    have hnabs : (1:ℝ) ≤ |(n : ℝ)| := by
      have : (1:ℤ) ≤ |n| := Int.one_le_abs hn
      have h2 : ((1:ℤ):ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2
    have hhalf : |(n : ℝ)| / 2 ≤ |(n : ℝ) - θ| := by
      have h1 := abs_sub_abs_le_abs_sub (n : ℝ) θ
      have h2 : (0:ℝ) ≤ |(n : ℝ)| - |θ| := by linarith [hnabs, hθ]
      have h3 : |(n : ℝ)| - |θ| ≤ |(|(n : ℝ)| - |θ|)| := le_abs_self _
      linarith
    have hξle : ρ * |(n : ℝ)| / 4 ≤ |ρ * ((n : ℝ) - θ) / 2| := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [hhalf, hr]
    have hξpos : 0 < ρ * |(n : ℝ)| / 4 := by
      apply div_pos _ (by norm_num)
      nlinarith [hnabs, hr]
    have hξne : ρ * ((n : ℝ) - θ) / 2 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hξle; linarith
    have hdec := decay2_k7q2 hρ hξne
    have hden : Real.pi ^ 2 * (ρ * |(n : ℝ)| / 4) ^ 2 ≤ Real.pi ^ 2 * (ρ * ((n : ℝ) - θ) / 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg Real.pi)
      have h := pow_le_pow_left₀ (le_of_lt hξpos) hξle 2
      simpa [abs_pow] using h
    have hstep : ‖fhat (eta2rho ρ) (ρ * ((n : ℝ) - θ) / 2)‖ ≤
        12 * Real.log (ρ / 4) / (Real.pi ^ 2 * (ρ * |(n : ℝ)| / 4) ^ 2) := by
      refine hdec.trans ?_
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    refine (mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ ρ / 2)).trans ?_
    have hden2 : (ρ * |(n : ℝ)| / 4) ^ 2 = ρ ^ 2 * (n : ℝ) ^ 2 / 16 := by
      rw [show (ρ * |(n : ℝ)| / 4) ^ 2 = ρ ^ 2 * |(n : ℝ)| ^ 2 / 16 by ring, sq_abs]
    have heq : ρ / 2 * (12 * Real.log (ρ / 4) / (Real.pi ^ 2 * (ρ * |(n : ℝ)| / 4) ^ 2)) =
        c / (n : ℝ) ^ 2 := by
      rw [hcdef, hden2]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [Real.pi_pos.ne', hr.ne', hn0]
      ring
    rw [heq]
  -- summability of Fourier values
  have hbaseSumm : Summable (fun n : ℤ => c / (n : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_int_pow.mpr (by norm_num)
    have h2 := h1.mul_left c
    refine h2.congr (fun n => ?_)
    simp only [div_eq_mul_inv]
    ring
  have hdeltaSumm : Summable (fun n : ℤ => if n = 0 then ‖𝓕 f (0:ℝ)‖ else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro b hb
    rw [Finset.mem_singleton] at hb
    simp [hb]
  have hgSumm : Summable (fun n : ℤ => c / (n : ℝ) ^ 2 + if n = 0 then ‖𝓕 f (0:ℝ)‖ else 0) :=
    hbaseSumm.add hdeltaSumm
  have hsummF : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℤ => c / (n : ℝ) ^ 2 + if n = 0 then ‖𝓕 f (0:ℝ)‖ else 0) hgSumm ?_
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, add_zero]
      exact hdecay n hn
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc
    (by norm_num : (1:ℝ) < 2) hfO hsummF 0
  have hfour : ∀ n : ℤ, (fourier n) ((0:ℝ) : AddCircle (1:ℝ)) = 1 := by
    intro n
    rw [fourier_coe_apply]
    simp
  have hpois' : (∑' n : ℤ, f (n : ℝ)) = ∑' n : ℤ, 𝓕 f (n : ℝ) := by
    simpa only [zero_add, hfour, mul_one] using hpois
  -- left side is the finite range sum
  have htsum_left : (∑' n : ℤ, f (n : ℝ)) = ∑ k ∈ Finset.range N, f (k : ℝ) := by
    set s : Finset ℤ := (Finset.range N).image (fun k : ℕ => (k : ℤ)) with hs
    rw [tsum_eq_sum (s := s) ?_]
    · rw [hs, Finset.sum_image]
      · rfl
      · intro a ha b hb h
        exact Nat.cast_injective h
    · intro b hb
      have hfz : f (b : ℝ) = 0 := by
        apply hsupp_f
        intro hmem
        apply hb
        have h1 : 0 < b := by
          have h1r : (0:ℝ) < (b : ℝ) := by linarith [hmem.1, hApos]
          exact_mod_cast h1r
        have h2 : b < N := by
          have : (b : ℝ) < (N : ℝ) := by linarith [hmem.2, hBN]
          exact_mod_cast this
        rw [hs, Finset.mem_image]
        refine ⟨b.toNat, Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · exact Int.toNat_of_nonneg (le_of_lt h1)
      exact hfz
  have hsum_range : ∑ k ∈ Finset.range N, f (k : ℝ) =
      ∑ k ∈ Finset.range N, (eta2rho ρ ((2 * k + 1) / ρ) : ℂ) * e (θ * k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [hf]
  have hF0 : 𝓕 f 0 = ((ρ / 2 : ℝ) : ℂ) * e (-(θ / 2)) * fhat (eta2rho ρ) (-(ρ * θ / 2)) := by
    have hFval := rescale_k7q2 ρ θ 0 hr
    have hFval' : 𝓕 f 0 = ((ρ / 2 : ℝ) : ℂ) * e (((0:ℝ) - θ) / 2) *
        fhat (eta2rho ρ) (ρ * ((0:ℝ) - θ) / 2) := by simpa only [hf] using hFval
    rw [hFval']
    rw [show ((0:ℝ) - θ) / 2 = -(θ / 2) by ring,
      show ρ * ((0:ℝ) - θ) / 2 = -(ρ * θ / 2) by ring]
  have htsum_split : (∑' n : ℤ, 𝓕 f (n : ℝ)) =
      𝓕 f 0 + ∑' n : ℤ, (if n = 0 then (0:ℂ) else 𝓕 f (n : ℝ)) := by
    have := hsummF.tsum_eq_add_tsum_ite (0 : ℤ)
    simpa only [Int.cast_zero] using this
  have hremSumm : Summable (fun n : ℤ => if n = 0 then (0:ℂ) else 𝓕 f (n : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => c / (n : ℝ) ^ 2) hbaseSumm ?_
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [if_neg hn]
      exact hdecay n hn
  have hnorm_rem : ‖∑' n : ℤ, (if n = 0 then (0:ℂ) else 𝓕 f (n : ℝ))‖ ≤
      ∑' n : ℤ, c / (n : ℝ) ^ 2 := by
    refine (norm_tsum_le_tsum_norm hremSumm.norm).trans ?_
    apply Summable.tsum_le_tsum ?_ (hremSumm.norm) hbaseSumm
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [if_neg hn]; exact hdecay n hn
  -- evaluate the zeta sum
  have hHasInt : HasSum (fun n : ℤ => (1:ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
    have hf1 : HasSum (fun n : ℕ => (1:ℝ) / (((n : ℤ) : ℝ)) ^ 2) (Real.pi ^ 2 / 6) := by
      simpa using hasSum_zeta_two
    have hshift : HasSum (fun n : ℕ => (1:ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      have hsum0 : HasSum (fun n : ℕ => (1:ℝ) / (n : ℝ) ^ 2)
          (Real.pi ^ 2 / 6 + ∑ i ∈ Finset.range 1, (1:ℝ) / (i : ℝ) ^ 2) := by
        simpa using hasSum_zeta_two
      have h := (hasSum_nat_add_iff (f := fun n : ℕ => (1:ℝ) / (n : ℝ) ^ 2) 1).mpr hsum0
      simpa using h
    have hf2 : HasSum (fun n : ℕ => (1:ℝ) / (((-( (n : ℤ) + 1)) : ℤ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      have hcast : ∀ n : ℕ, (((-( (n : ℤ) + 1)) : ℤ) : ℝ) = -((n : ℝ) + 1) := by
        intro n; push_cast; ring
      have : (fun n : ℕ => (1:ℝ) / (((-( (n : ℤ) + 1)) : ℤ) : ℝ) ^ 2) =
          (fun n : ℕ => (1:ℝ) / ((n : ℝ) + 1) ^ 2) := by
        funext n; rw [hcast n, neg_sq]
      rw [this]; exact hshift
    have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (1:ℝ) / (n : ℝ) ^ 2) hf1 hf2
    have e : Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 = Real.pi ^ 2 / 3 := by ring
    rwa [e] at h
  have hbasesum : (∑' n : ℤ, c / (n : ℝ) ^ 2) = c * (Real.pi ^ 2 / 3) := by
    have h' : HasSum (fun n : ℤ => c / (n : ℝ) ^ 2) (c * (Real.pi ^ 2 / 3)) := by
      have h2 := hHasInt.mul_left c
      have hfun : (fun n : ℤ => c * (1 / (n : ℝ) ^ 2)) = (fun n : ℤ => c / (n : ℝ) ^ 2) := by
        funext n; ring
      rw [hfun] at h2
      simpa using h2
    exact h'.tsum_eq
  have hfin : c * (Real.pi ^ 2 / 3) ≤ 40 * Real.log (ρ / 4) / ρ := by
    rw [hcdef]
    have hpisq : (9:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [show 96 * Real.log (ρ / 4) / (Real.pi ^ 2 * ρ) * (Real.pi ^ 2 / 3) =
        (32 * Real.log (ρ / 4)) / ρ by
      field_simp [Real.pi_pos.ne', hr.ne']
      ring]
    have : (32 * Real.log (ρ / 4)) / ρ ≤ 40 * Real.log (ρ / 4) / ρ := by
      apply div_le_div_of_nonneg_right ?_ hr.le
      linarith
    exact this
  have hmain : ‖(∑ k ∈ Finset.range N, (eta2rho ρ ((2 * k + 1) / ρ) : ℂ) * e (θ * k)) -
      ((ρ / 2 : ℝ) : ℂ) * e (-(θ / 2)) * fhat (eta2rho ρ) (-(ρ * θ / 2))‖ =
      ‖∑' n : ℤ, (if n = 0 then (0:ℂ) else 𝓕 f (n : ℝ))‖ := by
    have h1 : ∑ k ∈ Finset.range N, (eta2rho ρ ((2 * k + 1) / ρ) : ℂ) * e (θ * k) =
        𝓕 f 0 + ∑' n : ℤ, (if n = 0 then (0:ℂ) else 𝓕 f (n : ℝ)) := by
      rw [← htsum_left, htsum_left.symm] at *
      rw [← hsum_range, ← htsum_left, hpois', htsum_split]
    rw [h1, hF0]
    ring_nf
  rw [hmain]
  refine hnorm_rem.trans ?_
  rw [hbasesum]
  exact hfin

private lemma e_add_k7q2 (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma neg_one_pow_odd_k7q2 (c : ℂ) (hc : c ^ 2 = 1) {r : ℕ} (hr : Odd r) : c ^ r = c := by
  obtain ⟨t, rfl⟩ := hr
  rw [pow_add, pow_mul, hc, one_pow, one_mul, pow_one]

private lemma exp_pi_mul_I_nat_k7q2 (n : ℕ) :
    Complex.exp (Real.pi * Complex.I * n) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; ring]
    rw [show Real.pi * Complex.I * ((n : ℂ) + 1) = Real.pi * Complex.I * n + Real.pi * Complex.I by ring]
    rw [Complex.exp_add, ih, Complex.exp_pi_mul_I, pow_succ]
    try ring

private lemma exp_pi_mul_I_int_k7q2 (a : ℤ) :
    Complex.exp (Real.pi * Complex.I * a) = (-1 : ℂ) ^ a.natAbs := by
  cases a with
  | ofNat n =>
    simpa using exp_pi_mul_I_nat_k7q2 n
  | negSucc n =>
    change Complex.exp (Real.pi * Complex.I * ((-(n + 1) : ℤ) : ℂ)) =
      (-1 : ℂ) ^ ((-(n + 1) : ℤ)).natAbs
    have h1 : Real.pi * Complex.I * ((-(n + 1) : ℤ) : ℂ) =
        -(Real.pi * Complex.I * ((n : ℕ) + 1 : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_neg]
    rw [show Real.pi * Complex.I * ((n : ℕ) + 1 : ℂ) =
        Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    rw [exp_pi_mul_I_nat_k7q2 (n + 1)]
    have hnat : ((-(n + 1) : ℤ)).natAbs = n + 1 := by
      rw [show (-(n + 1) : ℤ) = Int.negSucc n from rfl]
      exact Int.natAbs_negSucc n
    rw [hnat]
    have h2 : ((-1 : ℂ) ^ (n + 1)) * ((-1 : ℂ) ^ (n + 1)) = 1 := by
      rw [← pow_add]
      have : (n + 1) + (n + 1) = 2 * (n + 1) := by ring
      rw [this, pow_mul]
      norm_num
    exact inv_eq_of_mul_eq_one_right h2

private lemma e_int_eq_one_k7q2 (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℝ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  simpa using Complex.exp_int_mul_two_pi_mul_I n

private lemma resonant_term_k7q2 (α x : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (hq' : 1 ≤ q')
    (hph : ∀ m : ℕ, (m : ℝ) ≤ U x → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q'))
    (m : ℕ) (hm1 : 1 ≤ m) (hmU : (m : ℝ) ≤ U x) (hmo : Odd m) (hdvd : q' ∣ m) :
    ∃ E : ℂ,
      (∑ k ∈ Finset.range ⌈x⌉₊,
          ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
            e (α * m * (2 * k + 1))) =
        (-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
          fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2)) + E ∧
      ‖E‖ ≤ 40 * (m / x) * Real.log (x / (4 * m)) := by
  have hx0 : 0 < x := by linarith
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set ρ : ℝ := x / m with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρge : 4 * Real.exp 2 ≤ ρ := by
    have h := (params_k7q2 x hx).2.2.2.2 m hm1 hmU
    simpa [hρdef] using h
  have hqpos : 0 < q' := by omega
  set r : ℕ := m / q' with hrdef
  have hmr : m = q' * r := by
    rw [hrdef]; exact (Nat.mul_div_cancel' hdvd).symm
  have hrodd : Odd r := by
    have h1 : Odd (q' * r) := hmr ▸ hmo
    exact (Nat.odd_mul.mp h1).2
  set θ : ℝ := 2 * α * m - (a' : ℝ) * (r : ℕ) with hθdef
  have hθexp : 2 * α * m = (a' : ℝ) * (r : ℕ) + θ := by rw [hθdef]; ring
  have hθabs : |θ| ≤ 1 / 2 := by
    have h1 := hph m hmU
    have hmq : ((r : ℕ) : ℝ) = (m : ℝ) / q' := by
      rw [hmr]; push_cast
      field_simp [show (q' : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hqpos)]
    have h2 : |θ| = |2 * α * m - (a' : ℝ) * m / q'| := by
      rw [hθdef, hmq]
      congr 1
      ring
    rw [h2]
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (1:ℝ) ≤ q' from by exact_mod_cast hq']
  have hT : (∑ k ∈ Finset.range ⌈x⌉₊,
        ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
          e (α * m * (2 * k + 1))) =
      e (α * m) * ∑ k ∈ Finset.range ⌈x⌉₊,
        (eta2rho ρ ((2 * k + 1) / ρ) : ℂ) * e (θ * k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have harg1 : m * (2 * k + 1) / x = (2 * k + 1) / ρ := by
      rw [hρdef]; field_simp [hmpos.ne', hx0.ne']; try ring
    have hf : Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) =
        eta2rho ρ ((2 * k + 1) / ρ) := by
      rw [harg1]
      unfold eta2rho
      field_simp [hρ0.ne']
      try ring
    have hphase : e (α * m * (2 * k + 1)) = e (α * m) * e (θ * k) := by
      have harg : α * m * (2 * k + 1) =
          α * m + ((a' : ℝ) * (r : ℕ) + θ) * k := by
        calc α * m * (2 * k + 1) = α * m + (2 * α * m) * k := by push_cast; ring
          _ = α * m + ((a' : ℝ) * (r : ℕ) + θ) * k := by rw [hθexp]
      have hsplit2 : e (((a' : ℝ) * (r : ℕ) + θ) * k) = e (θ * k) := by
        have hcast : (((a' * (r : ℕ) * k : ℤ)) : ℝ) =
            (a' : ℝ) * (r : ℕ) * k := by
          simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        have heq : ((a' : ℝ) * (r : ℕ) + θ) * k =
            (((a' * (r : ℕ) * k : ℤ)) : ℝ) + θ * k := by
          rw [hcast]; ring
        rw [heq, e_add_k7q2, e_int_eq_one_k7q2, one_mul]
      rw [harg, e_add_k7q2, hsplit2]
    rw [hf, hphase]
    ring
  set N : ℕ := ⌈x⌉₊ with hNdef
  have hN : ρ < 2 * N + 1 := by
    have hxN : x ≤ (N : ℝ) := Nat.le_ceil x
    have hm1r : (1:ℝ) ≤ m := by exact_mod_cast hm1
    rw [hρdef, div_lt_iff₀ hmpos]
    nlinarith
  have hpois := poisson_k7q2 hρge hθabs N hN
  set Bsum : ℂ := ∑ k ∈ Finset.range ⌈x⌉₊, (eta2rho ρ ((2 * k + 1) / ρ) : ℂ) * e (θ * k) with hBsum
  set Pmain : ℂ := ((ρ / 2 : ℝ) : ℂ) * e (-(θ / 2)) * fhat (eta2rho ρ) (-(ρ * θ / 2)) with hPmain
  have hpois' : ‖Bsum - Pmain‖ ≤ 40 * Real.log (ρ / 4) / ρ := by
    simpa only [hBsum, hPmain, hNdef] using hpois
  refine ⟨e (α * m) * (Bsum - Pmain), ?_, ?_⟩
  · rw [hT]
    have hsplit : e (α * m) * Bsum = e (α * m) * Pmain + e (α * m) * (Bsum - Pmain) := by ring
    rw [hsplit]
    congr 1
    -- identify the main term
    rw [hPmain]
    have hρe : ((ρ : ℂ)) = ((x : ℂ)) / (m : ℂ) := by
      rw [hρdef]; push_cast; field_simp [hmpos.ne']
    have hphase2 : e (α * m) * e (-(θ / 2)) = e ((a' : ℝ) * (r : ℕ) / 2) := by
      rw [← e_add_k7q2]
      congr 1
      linarith [hθexp]
    -- e(a' r/2) = (-1)^(a'.natAbs)
    have hphase3 : e ((a' : ℝ) * (r : ℕ) / 2) = (-1 : ℂ) ^ a'.natAbs := by
      unfold e
      have hexp : 2 * (Real.pi : ℂ) * Complex.I *
          (((a' : ℝ) * (r : ℕ) / 2 : ℝ) : ℂ) =
          Real.pi * Complex.I * (((a' * (r : ℕ) : ℤ)) : ℂ) := by
        push_cast; field_simp; try ring
      rw [hexp, exp_pi_mul_I_int_k7q2]
      have habs : (a' * (r : ℕ)).natAbs = a'.natAbs * r := by
        rw [Int.natAbs_mul]; simp
      rw [habs, pow_mul]
      have hsq : (((-1 : ℂ) ^ a'.natAbs)) ^ 2 = 1 := by
        rw [← pow_mul, show a'.natAbs * 2 = 2 * a'.natAbs by ring, pow_mul]
        norm_num
      exact neg_one_pow_odd_k7q2 _ hsq hrodd
    have hfreq : -((ρ : ℝ) * θ / 2) = -(x * (2 * α - (a' : ℝ) / q') / 2) := by
      rw [hρdef, hθdef, hmr]
      have hq0 : (q' : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hqpos)
      have hr0 : (r : ℝ) ≠ 0 := by
        intro h0
        have hr' : r = 0 := by exact_mod_cast h0
        rw [hr', mul_zero] at hmr
        linarith [hmpos]
      field_simp [hq0, hr0]
      push_cast
      ring
    calc e (α * m) * (((ρ / 2 : ℝ) : ℂ) * e (-(θ / 2)) * fhat (eta2rho ρ) (-(ρ * θ / 2)))
        = ((ρ / 2 : ℝ) : ℂ) * (e (α * m) * e (-(θ / 2))) * fhat (eta2rho ρ) (-(ρ * θ / 2)) := by ring
      _ = ((ρ / 2 : ℝ) : ℂ) * e ((a' : ℝ) * (r : ℕ) / 2) * fhat (eta2rho ρ) (-(ρ * θ / 2)) := by
          rw [hphase2]
      _ = ((ρ / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ a'.natAbs * fhat (eta2rho ρ) (-(x * (2 * α - (a' : ℝ) / q') / 2)) := by
          rw [hphase3, hfreq]
      _ = (-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
            fhat (eta2rho ρ) (-(x * (2 * α - (a' : ℝ) / q') / 2)) := by
          have hρsplit : ((ρ / 2 : ℝ) : ℂ) = (((x / (2 * m)) : ℝ) : ℂ) := by
            rw [hρdef]; push_cast; field_simp [hmpos.ne']
          rw [hρsplit]; ring_nf
  · rw [norm_mul, norm_e, one_mul]
    have hlogeq : Real.log (ρ / 4) / ρ = (m / x) * Real.log (x / (4 * m)) := by
      rw [hρdef]
      have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
      have hxne : x ≠ 0 := hx0.ne'
      have h1 : x / m / 4 = x / (4 * m) := by field_simp [hm0, hxne]; try ring
      rw [h1]
      field_simp [hm0, hxne]
    have hlogeq' : 40 * Real.log (ρ / 4) / ρ = 40 * (m / x) * Real.log (x / (4 * m)) := by
      rw [show 40 * Real.log (ρ / 4) / ρ = 40 * (Real.log (ρ / 4) / ρ) by ring, hlogeq]
      ring
    exact hpois'.trans (le_of_eq hlogeq')

lemma core_bound_k7q2 (x α : ℝ) (a : ℤ) (q : ℕ) (δ : ℝ) (h : MinorHyp x α a q δ)
    (hq : x ^ ((1 : ℝ) / 3) / 6 < q) :
    ‖I₁ α x‖ ≤ x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) +
      48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) +
      40 * Real.log x * U x ^ 2 / x := by
  have hx : 2.16e20 ≤ x := h.1
  have hx0 : 0 < x := by linarith
  have hU1 : 1 ≤ U x := (params_k7q2 x hx).2.1
  obtain ⟨a', q', hq1, hq2, hg, hph⟩ := reapprox_k7q2 α (U x) hU1
  rw [decomp_k7q2 α x hx0]
  set S : Finset ℕ := (Finset.Icc 1 ⌊U x⌋₊).filter Odd with hS
  set Tf : ℕ → ℂ := fun m => ∑ k ∈ Finset.range ⌈x⌉₊,
      ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
        e (α * m * (2 * k + 1)) with hTf
  have hsplit1 : ∑ m ∈ S, ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m) =
      (∑ m ∈ S.filter (fun m => q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m)) +
      (∑ m ∈ S.filter (fun m => ¬ q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun m => q' ∣ m)]
  rw [hsplit1]
  -- non-resonant bound
  have hnonres_eq : S.filter (fun m => ¬ q' ∣ m) =
      (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ ¬ q' ∣ m) := by
    rw [hS, Finset.filter_filter]
  have hnonres : ‖∑ m ∈ S.filter (fun m => ¬ q' ∣ m),
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m)‖ ≤
      48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) := by
    rw [hnonres_eq]
    exact nonres_k7q2 α x hx a' q' hq1 hq2 hg hph
  -- resonant part
  have hres_eq : S.filter (fun m => q' ∣ m) =
      (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) := by
    rw [hS, Finset.filter_filter]
  set Efun : ℕ → ℂ := fun m =>
    if hm : m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) then
      (Classical.choose (resonant_term_k7q2 α x hx a' q' hq1 hph m
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2) (Nat.floor_le (by linarith)))
        (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2))
    else 0 with hEdef
  have hres_decomp : ∀ m ∈ S.filter (fun m => q' ∣ m),
      ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m) =
      ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
            fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2)))) +
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m) := by
    intro m hm
    have hm' : m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) := by
      rwa [← hres_eq]
    have hchoose := resonant_term_k7q2 α x hx a' q' hq1 hph m
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2) (Nat.floor_le (by linarith)))
      (Finset.mem_filter.mp hm').2.1 (Finset.mem_filter.mp hm').2.2
    have hEdef_m : Efun m = Classical.choose hchoose := by
      simp only [hEdef, hm', dif_pos]
    have hEq : (∑ k ∈ Finset.range ⌈x⌉₊,
        ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
          e (α * m * (2 * k + 1))) =
        (-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
          fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2)) +
          Classical.choose hchoose := (Classical.choose_spec hchoose).1
    rw [hEdef_m]
    simp only [hTf]
    conv_lhs => rw [hEq]
    ring
  have hres_split : ∑ m ∈ S.filter (fun m => q' ∣ m),
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m) =
      (∑ m ∈ S.filter (fun m => q' ∣ m),
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
            fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2))))) +
      (∑ m ∈ S.filter (fun m => q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    exact hres_decomp
  rw [hres_split]
  have hmain_bound : ‖∑ m ∈ S.filter (fun m => q' ∣ m),
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
            fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2))))‖ ≤
      x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) := by
    have hfactor : ∑ m ∈ S.filter (fun m => q' ∣ m),
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
            fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2)))) =
        ((-1 : ℂ) ^ a'.natAbs) *
          ∑ m ∈ S.filter (fun m => q' ∣ m),
            ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * (((x / (2 * m)) : ℝ) : ℂ) *
              fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    rw [hfactor, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hres := main_resonant_k7q2 x α a q δ h hq a' q' hq1 hq2 hg
    rw [hres_eq]
    exact hres
  have herr_bound : ‖∑ m ∈ S.filter (fun m => q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m)‖ ≤
      40 * Real.log x * U x ^ 2 / x := by
    have h1 : ∀ m ∈ S.filter (fun m => q' ∣ m),
        ‖((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m)‖ ≤
          40 * ((m : ℝ) / x) * Real.log (x / (4 * m)) := by
      intro m hm
      have hm' : m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) := by rwa [← hres_eq]
      have hchoose := resonant_term_k7q2 α x hx a' q' hq1 hph m
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2) (Nat.floor_le (by linarith)))
        (Finset.mem_filter.mp hm').2.1 (Finset.mem_filter.mp hm').2.2
      rw [norm_mul]
      have hμ : ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      have hEdef_m : Efun m = Classical.choose hchoose := by simp only [hEdef, hm', dif_pos]
      rw [hEdef_m]
      have hEnorm := (Classical.choose_spec hchoose).2
      calc ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ * ‖Classical.choose hchoose‖
          ≤ 1 * ‖Classical.choose hchoose‖ := mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        _ = ‖Classical.choose hchoose‖ := one_mul _
        _ ≤ 40 * ((m : ℝ) / x) * Real.log (x / (4 * m)) := hEnorm
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum h1).trans ?_
    have hres_eq2 : S.filter (fun m => q' ∣ m) =
        (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q' ∣ m) := hres_eq
    rw [hres_eq2]
    have hmul : ∀ m, 40 * ((m : ℝ) / x) * Real.log (x / (4 * m)) =
        (5 / 4) * (32 * ((m : ℝ) / x) * Real.log (x / (4 * m))) := by intro m; ring
    simp_rw [hmul]
    rw [← Finset.mul_sum]
    have hr := res_err_k7q2 x hx q'
    have hnn : 0 ≤ (5 / 4 : ℝ) := by norm_num
    exact (mul_le_mul_of_nonneg_left hr hnn).trans_eq (by ring)
  have htri : ‖(∑ m ∈ S.filter (fun m => q' ∣ m),
        ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
            fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2))))) +
      (∑ m ∈ S.filter (fun m => q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m))‖ ≤
      x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) + 40 * Real.log x * U x ^ 2 / x := by
    exact (norm_add_le _ _).trans (add_le_add hmain_bound herr_bound)
  calc ‖((∑ m ∈ S.filter (fun m => q' ∣ m),
          ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
              fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2))))) +
        (∑ m ∈ S.filter (fun m => q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m))) +
        (∑ m ∈ S.filter (fun m => ¬ q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m))‖
      ≤ ‖(∑ m ∈ S.filter (fun m => q' ∣ m),
          ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ a'.natAbs * (((x / (2 * m)) : ℝ) : ℂ) *
              fhat (eta2rho (x / m)) (-(x * (2 * α - (a' : ℝ) / q') / 2))))) +
        (∑ m ∈ S.filter (fun m => q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Efun m))‖ +
        ‖∑ m ∈ S.filter (fun m => ¬ q' ∣ m), ((((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m)‖ :=
          norm_add_le _ _
    _ ≤ (x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) + 40 * Real.log x * U x ^ 2 / x) +
        48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) :=
          add_le_add htri hnonres
    _ = x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) +
      48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) +
      40 * Real.log x * U x ^ 2 / x := by ring

set_option maxHeartbeats 4000000 in
lemma compare_k7q2 (x α : ℝ) (a : ℤ) (q : ℕ) (δ : ℝ) (h : MinorHyp x α a q δ)
    (hq : x ^ ((1 : ℝ) / 3) / 6 < q) :
    x ^ ((2 : ℝ) / 3) * (2 * Real.log x + 3.534162) +
        48 * Real.log 2 * Real.log x * U x * (1 + Real.log (2 * U x)) +
        40 * Real.log x * U x ^ 2 / x ≤
      x / ((⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1 : ℕ) : ℝ) *
          min 1 (0.798437 / (1 / 2 : ℝ) ^ 2) *
          (2 / 3 * Real.log x - 4.99944 +
            1.00303 * (((⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1 : ℕ) : ℝ) /
              Nat.totient (⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1))) +
        0.090843 * x ^ ((2 : ℝ) / 3) + 0.001063 * x ^ ((2 : ℝ) / 3) * Real.log x ^ 2 := by
  rw [witness_min_k7q2, mul_one]
  have hx : 2.16e20 ≤ x := h.1
  have hx0 : 0 < x := by linarith
  set t : ℝ := x ^ ((1 : ℝ) / 3) with htdef
  set P : ℝ := x ^ ((2 : ℝ) / 3) with hPdef
  set L : ℝ := Real.log x with hLdef
  set Q : ℕ := ⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1 with hQdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have hP0 : 0 < P := by rw [hPdef]; positivity
  have ht : (6e6 : ℝ) ≤ t := by rw [htdef]; exact (params_k7q2 x hx).1
  have htw : t * P = x := by rw [htdef, hPdef]; exact (params_k7q2 x hx).2.2.2.1
  have hPtt : P = t * t := by
    have hh := Real.rpow_add hx0 ((1 : ℝ) / 3) ((1 : ℝ) / 3)
    have e : ((1 : ℝ) / 3) + ((1 : ℝ) / 3) = (2 : ℝ) / 3 := by norm_num
    rw [e] at hh
    rw [hPdef, htdef]
    exact hh
  have hL : 46.45 < L := by
    rw [hLdef]
    exact MinorMain.L_bounds.1.trans_le (Real.log_le_log (by norm_num) hx)
  have hLnn : 0 ≤ L := by linarith
  have hw := witness_k7q2 x hx
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hQ1 : 1 ≤ Q := by rw [hQdef]; exact hw1
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQub : (Q : ℝ) ≤ t / 6 + 1 := by
    rw [hQdef]
    have hfl : ((⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6 :=
      Nat.floor_le (by positivity)
    push_cast
    linarith
  have henv := log_envelope_k7q2 x hx
  obtain ⟨henv1, henv2⟩ := henv
  have hLt : L ≤ (47 / 6e6) * t := by
    rw [hLdef, htdef]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < x ^ ((1 : ℝ) / 3))).mp henv1
  have hL2t : L ^ 2 ≤ (47 ^ 2 / 6e6) * t := by
    rw [hLdef, htdef]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < x ^ ((1 : ℝ) / 3))).mp henv2
  have hUeq : U x = (500 * Real.sqrt 6) * t := by rw [htdef]; unfold U; ring
  have hs6 : Real.sqrt 6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hKle : 500 * Real.sqrt 6 ≤ 1250 := by nlinarith [Real.sqrt_nonneg 6]
  have hUpos : 0 < U x := by rw [hUeq]; positivity
  have hU1 : 1 ≤ U x := (params_k7q2 x hx).2.1
  have hUle : U x ≤ 1250 * t := by
    rw [hUeq]
    exact mul_le_mul_of_nonneg_right hKle ht0.le
  have hlog2u := log_2U_le_k7q2 x hx
  have h1p : 1 + Real.log (2 * U x) ≤ L / 3 + 9 := by
    have h2 : Real.log (2 * U x) ≤ (1 / 3) * L + 8 := by rw [hLdef]; exact hlog2u
    linarith
  have hnn1 : 0 ≤ 1 + Real.log (2 * U x) := by
    have h2 : (1 : ℝ) ≤ 2 * U x := by linarith
    have := Real.log_nonneg h2
    linarith
  have hstep1 : L * U x * (1 + Real.log (2 * U x)) ≤ L * ((1250 * t) * (L / 3 + 9)) := by
    have hmulU : U x * (1 + Real.log (2 * U x)) ≤ (1250 * t) * (L / 3 + 9) :=
      mul_le_mul hUle h1p hnn1 (by positivity)
    calc L * U x * (1 + Real.log (2 * U x)) = L * (U x * (1 + Real.log (2 * U x))) := by ring
      _ ≤ L * ((1250 * t) * (L / 3 + 9)) := mul_le_mul_of_nonneg_left hmulU hLnn
  have hstep2 : L * (L / 3 + 9) ≤ (3478 / 18e6) * t := by
    have h' : L * (L / 3 + 9) = L ^ 2 / 3 + 9 * L := by ring
    rw [h']
    nlinarith [hL2t, hLt]
  have hA2 : 48 * Real.log 2 * L * U x * (1 + Real.log (2 * U x)) ≤ 9 * P := by
    have hXnn : 0 ≤ L * U x * (1 + Real.log (2 * U x)) :=
      mul_nonneg (mul_nonneg hLnn hUpos.le) hnn1
    have ha : 48 * Real.log 2 ≤ 48 * (0.6931471808 : ℝ) := by
      have := Real.log_two_lt_d9; nlinarith
    calc 48 * Real.log 2 * L * U x * (1 + Real.log (2 * U x))
        = 48 * Real.log 2 * (L * U x * (1 + Real.log (2 * U x))) := by ring
      _ ≤ 48 * (0.6931471808 : ℝ) * (L * ((1250 * t) * (L / 3 + 9))) := by
          exact mul_le_mul ha hstep1 hXnn (by positivity)
      _ = (48 * (0.6931471808 : ℝ) * 1250) * t * (L * (L / 3 + 9)) := by ring
      _ ≤ (48 * (0.6931471808 : ℝ) * 1250 * (3478 / 18e6)) * (t * t) := by
          calc (48 * (0.6931471808 : ℝ) * 1250) * t * (L * (L / 3 + 9))
              = (48 * (0.6931471808 : ℝ) * 1250 * t) * (L * (L / 3 + 9)) := by ring
            _ ≤ (48 * (0.6931471808 : ℝ) * 1250 * t) * ((3478 / 18e6) * t) :=
                mul_le_mul_of_nonneg_left hstep2 (by positivity)
            _ = (48 * (0.6931471808 : ℝ) * 1250 * (3478 / 18e6)) * (t * t) := by ring
      _ ≤ 9 * P := by
          have hc : 48 * (0.6931471808 : ℝ) * 1250 * (3478 / 18e6) ≤ 9 := by norm_num
          calc (48 * (0.6931471808 : ℝ) * 1250 * (3478 / 18e6)) * (t * t)
              ≤ 9 * (t * t) := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 9 * P := by rw [hPtt]
  have hA3 : 40 * Real.log x * U x ^ 2 / x ≤ (1 / 100 : ℝ) * P := by
    have hU2 : U x ^ 2 ≤ 1250 ^ 2 * t ^ 2 := by
      calc U x ^ 2 ≤ (1250 * t) ^ 2 := pow_le_pow_left₀ hUpos.le hUle 2
        _ = 1250 ^ 2 * t ^ 2 := by ring
    have hLUt : L * U x ^ 2 ≤ (1250 ^ 2 * (47 / 6e6)) * t ^ 3 := by
      calc L * U x ^ 2 ≤ L * (1250 ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hU2 hLnn
        _ ≤ ((47 / 6e6) * t) * (1250 ^ 2 * t ^ 2) := by
            apply mul_le_mul hLt (le_refl _) (by positivity) (by positivity)
        _ = (1250 ^ 2 * (47 / 6e6)) * t ^ 3 := by ring
    have hxeq : x = t * t ^ 2 := by rw [← htw, hPtt]; ring
    have hc : 40 * (1250 ^ 2 * (47 / 6e6)) ≤ (1 / 100 : ℝ) * t ^ 2 := by
      have ht2 : (6e6 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [ht]
      norm_num at ht2 ⊢
      nlinarith [ht2]
    have hleft : 40 * L * U x ^ 2 ≤ (1 / 100 : ℝ) * P * x := by
      have h1 := mul_le_mul_of_nonneg_left hLUt (by norm_num : (0 : ℝ) ≤ 40)
      have h2 : 40 * (1250 ^ 2 * (47 / 6e6)) * t ^ 3 ≤ ((1 / 100 : ℝ) * t ^ 2) * t ^ 3 :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      have h3 : ((1 / 100 : ℝ) * t ^ 2) * t ^ 3 = (1 / 100 : ℝ) * P * x := by
        rw [hxeq, hPtt]; ring
      linarith
    rw [div_le_iff₀ hx0]
    exact hleft
  have hrat1 : (1 : ℝ) ≤ ((Q : ℕ) : ℝ) / Nat.totient Q := by
    have ht_le : (Nat.totient Q : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
    have ht0' : (0 : ℝ) < Nat.totient Q := by
      have : 0 < Nat.totient Q := Nat.totient_pos.mpr hQ1
      exact_mod_cast this
    rw [le_div_iff₀ ht0']
    linarith
  have hFge : 2 / 3 * L - 3.99641 ≤
      2 / 3 * L - 4.99944 + 1.00303 * (((Q : ℕ) : ℝ) / Nat.totient Q) := by
    nlinarith [hrat1]
  have hF0nn : 0 ≤ 2 / 3 * L - 3.99641 := by linarith
  have hxQ : 6 * P - 36 * t ≤ x / (Q : ℝ) := by
    have h1 : x / (t / 6 + 1) ≤ x / (Q : ℝ) := by
      exact div_le_div_of_nonneg_left hx0.le hQ0 hQub
    have h2 : 6 * P - 36 * t ≤ x / (t / 6 + 1) := by
      have ht6 : 0 < t / 6 + 1 := by positivity
      rw [le_div_iff₀ ht6]
      rw [← htw, hPtt]
      have he : (6 * (t * t) - 36 * t) * (t / 6 + 1) = t * (t * t) - 36 * t := by ring
      nlinarith [he, ht0]
    linarith
  have hxQnn : 0 ≤ x / (Q : ℝ) := by positivity
  have hFnn : 0 ≤ 2 / 3 * L - 4.99944 + 1.00303 * (((Q : ℕ) : ℝ) / Nat.totient Q) := by
    linarith [hFge, hF0nn]
  have hprod1 : (6 * P - 36 * t) * (2 / 3 * L - 3.99641) ≤
      x / (Q : ℝ) * (2 / 3 * L - 4.99944 + 1.00303 * (((Q : ℕ) : ℝ) / Nat.totient Q)) :=
    mul_le_mul hxQ hFge hF0nn hxQnn
  have hLsqnn : 0 ≤ 0.001063 * P * L ^ 2 := by positivity
  have hRHS : (6 * P - 36 * t) * (2 / 3 * L - 3.99641) + 0.090843 * P ≤
      x / (Q : ℝ) * (2 / 3 * L - 4.99944 + 1.00303 * (((Q : ℕ) : ℝ) / Nat.totient Q)) +
        0.090843 * P + 0.001063 * P * L ^ 2 := by
    nlinarith [hprod1, hLsqnn]
  have hexp : 4 * P * L - 23.97846 * P - 0.000188 * P ≤
      (6 * P - 36 * t) * (2 / 3 * L - 3.99641) := by
    have hLtP : 24 * L * t ≤ 0.000188 * P := by
      have hLt' : 24 * L * t ≤ 24 * ((47 / 6e6) * t) * t := by
        nlinarith [hLt, ht0]
      have he : 24 * ((47 / 6e6) * t) * t = 0.000188 * (t * t) := by ring
      rw [he] at hLt'
      rw [← hPtt] at hLt'
      exact hLt'
    have hident : (6 * P - 36 * t) * (2 / 3 * L - 3.99641) =
        4 * P * L - 23.97846 * P - 24 * t * L + 143.87076 * t := by ring
    have ht0' : 0 ≤ 143.87076 * t := by positivity
    linarith [hident, hLtP, ht0']
  have hcoreRHS : P * (2 * L + 3.534162) +
      48 * Real.log 2 * L * U x * (1 + Real.log (2 * U x)) +
      40 * L * U x ^ 2 / x ≤ P * (2 * L + 12.544162) := by
    have hid : P * (2 * L + 12.544162) = P * (2 * L + 3.534162) + 9 * P + 0.01 * P := by ring
    linarith [hA2, hA3, hid]
  have hfinal : P * (2 * L + 12.544162) ≤ P * (4 * L - 23.887805) := by
    have hLbig : 2 * L + 12.544162 ≤ 4 * L - 23.887805 := by linarith
    exact mul_le_mul_of_nonneg_left hLbig hP0.le
  calc P * (2 * L + 3.534162) +
        48 * Real.log 2 * L * U x * (1 + Real.log (2 * U x)) +
        40 * L * U x ^ 2 / x
      ≤ P * (2 * L + 12.544162) := hcoreRHS
    _ ≤ P * (4 * L - 23.887805) := hfinal
    _ ≤ (6 * P - 36 * t) * (2 / 3 * L - 3.99641) + 0.090843 * P := by linarith [hexp]
    _ ≤ x / (Q : ℝ) * (2 / 3 * L - 4.99944 + 1.00303 * (((Q : ℕ) : ℝ) / Nat.totient Q)) +
        0.090843 * P + 0.001063 * P * L ^ 2 := hRHS


end LeanLab.HelfgottArcs.Decomp119LeavesI1

/-
P0071 Languasco-Perelli 1996, Corollary 2 from Theorem 4, page 352, in the OneDrive encoding.
PC run 20261020T0503Z-11094, unit U-1179. AI-written Lean code, Claude. Checked only by the
Lean kernel. Binary Goldbach is OPEN; GRH and GMC are unproved hypotheses.

The paper: Theorem 4 with `ξ = 1/(qQ)`, `Q = X^θ/2`, gives Corollary 2 at once, since then
`W = Xξ/2 = X^{1-θ}/q`, so GMC(θ; ξ) is GMC(θ), and
`X^{1/2+ε}(1 + (X/(qQ))^{1/2}) ≤ 2 X^{1+ε}/(qQ)^{1/2}` because `qQ ≤ Q² ≤ X/4`.
The repo encoding proved the same as `cor2_of_thm4`, now in LanguascoPerelli1996/B; this file
proves it for the encoding the other folders import.
* `xiQ`: `ξ = 1/(qQ)` where it lies in `(0, 1/2]`, else `1/2`, so GMC(θ; ξ)'s range condition holds.
* `gmcxi_of_gmc`: GMC(θ) implies GMC(θ; ξ).
* `corollary2_of_theorem4`: Corollary 2 CONDITIONAL ON Theorem 4 only.
-/
import LeanLab.LanguascoPerelli1996.Statements
import LeanLab.LanguascoPerelli1996.Decomp545a
import LeanLab.LanguascoPerelli1996.SPLIT_Decomp597a_828

namespace LeanLab.LanguascoPerelli1996
open Real

noncomputable section

/-- `ξ(X, q) = 1/(qQ)`, `Q = X^θ/2`, where this lies in `(0, 1/2]`; `1/2` otherwise. -/
def xiQ (θ : ℝ) (X : ℝ) (q : ℕ) : ℝ :=
  if 0 < 1 / (q * (X ^ θ / 2)) ∧ 1 / (q * (X ^ θ / 2)) ≤ 1 / 2 then 1 / (q * (X ^ θ / 2)) else 1 / 2

lemma xiQ_range (θ X : ℝ) (q : ℕ) : 0 < xiQ θ X q ∧ xiQ θ X q ≤ 1 / 2 := by
  unfold xiQ; split_ifs with h
  · exact h
  · norm_num

lemma xiQ_eq {θ X : ℝ} {q : ℕ} (hq : 1 ≤ q) (hX : 4 ≤ X ^ θ) :
    xiQ θ X q = 1 / (q * (X ^ θ / 2)) := by
  unfold xiQ
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) * (X ^ θ / 2) := by positivity
  have h2 : 2 ≤ (q : ℝ) * (X ^ θ / 2) := by nlinarith
  rw [if_pos ⟨by positivity, by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith⟩]

/-- GMC(θ) gives GMC(θ; ξ) for `ξ = xiQ θ`, since `Xξ/2 = X^{1-θ}/q` for large `X`. -/
theorem gmcxi_of_gmc {θ : ℝ} (hθ : 0 < θ) (h : GMC θ) : GMCxi θ (xiQ θ) := by
  refine ⟨h.1, xiQ_range θ, fun ε hε => ?_⟩
  obtain ⟨C, X0, hC⟩ := h.2 ε hε
  refine ⟨C, max X0 (4 ^ (1 / θ)), fun X hX q _ hq a ha T hT1 hT2 => ?_⟩
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have h4 : 4 ^ (1 / θ) ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) h4
  have hXθ : 4 ≤ X ^ θ := by
    have := Real.rpow_le_rpow (by positivity) h4 hθ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ.ne', Real.rpow_one] at this
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [xiQ_eq hq1 hXθ] at hT1
  apply hC X hX0 q hq a ha T _ hT2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hXθpos : 0 < X ^ θ := by positivity
  have e : X * (1 / (q * (X ^ θ / 2))) / 2 = X ^ (1 - θ) / q := by
    rw [Real.rpow_sub hXpos, Real.rpow_one]; field_simp
  rw [e] at hT1; exact hT1

/-- **Corollary 2**, p. 352, CONDITIONAL ON Theorem 4 only. -/
theorem corollary2_of_theorem4 (h4 : Theorem4) : Corollary2 := by
  intro θ hθ hθ2 hG ε hε
  obtain ⟨C, X0, hC⟩ := h4 θ hθ hθ2 (xiQ θ) (gmcxi_of_gmc hθ hG) ε hε
  refine ⟨2 * max C 0, max (max X0 (4 ^ (1 / θ))) 1, fun X hX q _ hq a ha η hη => ?_⟩
  have hX0 : X0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have h4' : 4 ^ (1 / θ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hXθ : 4 ≤ X ^ θ := by
    have := Real.rpow_le_rpow (by positivity) h4' hθ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ.ne', Real.rpow_one] at this
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hXθpos : 0 < X ^ θ := by positivity
  set Q := X ^ θ / 2 with hQ
  have hQpos : 0 < Q := by positivity
  have hqθ : (q : ℝ) ≤ X ^ θ := le_trans hq (by linarith)
  have hxi := xiQ_eq (θ := θ) hq1 hXθ
  have hb := hC X hX0 q hqθ a ha η (by rw [hxi]; exact hη)
  rw [hxi] at hb
  -- `qQ ≤ Q² ≤ X/4`
  have hqQ : (q : ℝ) * Q ≤ X := by
    have h1 : (q : ℝ) * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hq hQpos.le
    have h2 : Q * Q = X ^ (2 * θ) / 4 := by
      have e : X ^ (2 * θ) = (X ^ θ) ^ 2 := by
        rw [mul_comm, Real.rpow_mul hXpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [e, hQ]; ring
    have h3 : X ^ (2 * θ) ≤ X := by
      calc X ^ (2 * θ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    linarith
  set P := (q : ℝ) * Q with hP
  have hPpos : 0 < P := by positivity
  have hsP : 0 < P ^ (1 / 2 : ℝ) := by positivity
  -- `(X/P)^{1/2} = X^{1/2}/P^{1/2}`
  have hxi1 : X * (1 / P) = X / P := by ring
  rw [hxi1] at hb
  have hsplit : (X / P) ^ (1 / 2 : ℝ) = X ^ (1 / 2 : ℝ) / P ^ (1 / 2 : ℝ) :=
    Real.div_rpow hXpos.le hPpos.le _
  have hXe : X ^ (1 / 2 + ε) * X ^ (1 / 2 : ℝ) = X ^ (1 + ε) := by
    rw [← Real.rpow_add hXpos]; ring_nf
  have hPle : P ^ (1 / 2 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hPpos.le hqQ (by norm_num)
  have hterm1 : X ^ (1 / 2 + ε) ≤ X ^ (1 + ε) / P ^ (1 / 2 : ℝ) := by
    rw [le_div_iff₀ hsP, ← hXe]
    exact mul_le_mul_of_nonneg_left hPle (by positivity)
  have hterm2 : X ^ (1 / 2 + ε) * (X / P) ^ (1 / 2 : ℝ) = X ^ (1 + ε) / P ^ (1 / 2 : ℝ) := by
    rw [hsplit, ← hXe]; ring
  have hsum : X ^ (1 / 2 + ε) * (1 + (X / P) ^ (1 / 2 : ℝ)) ≤ 2 * (X ^ (1 + ε) / P ^ (1 / 2 : ℝ)) := by
    rw [mul_add, mul_one, hterm2]; linarith
  have hnn : 0 ≤ X ^ (1 / 2 + ε) * (1 + (X / P) ^ (1 / 2 : ℝ)) := by positivity
  calc ‖R X η q a‖ ≤ C * X ^ (1 / 2 + ε) * (1 + (X / P) ^ (1 / 2 : ℝ)) := hb
    _ ≤ max C 0 * (X ^ (1 / 2 + ε) * (1 + (X / P) ^ (1 / 2 : ℝ))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max C 0 * (2 * (X ^ (1 + ε) / P ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
    _ = 2 * max C 0 * X ^ (1 + ε) / P ^ (1 / 2 : ℝ) := by ring

end

open MeasureTheory

/-- P0071 page 352 display 6. On a measurable minor subset of one period,
the fourth moment is at most the supremum of the squared norm times the
second moment on the full period. -/
theorem minor_fourth_moment_le_sup (X : ℝ) (minor : Set ℝ) (hm : MeasurableSet minor)
    (hsub : minor ⊆ Set.Icc 0 1) :
    (∫ α in minor, ‖S X α‖ ^ 4) ≤
      sSup ((fun α => ‖S X α‖ ^ 2) '' minor) * (∫ α in (0 : ℝ)..1, ‖S X α‖ ^ 2) := by
  classical
  rcases minor.eq_empty_or_nonempty with h | h
  · subst minor
    simp
  let f : ℝ → ℝ := fun α => ‖S X α‖ ^ 2
  let M := sSup (f '' minor)
  change (∫ α in minor, ‖S X α‖ ^ 4) ≤ M * ∫ α in (0 : ℝ)..1, f α
  have hS : Continuous (S X) := by
    unfold S e
    fun_prop
  have hf : Continuous f := hS.norm.pow 2
  have hb : BddAbove (f '' minor) :=
    ((isCompact_Icc.image hf).bddAbove).mono (Set.image_mono hsub)
  have hM (α : ℝ) (ha : α ∈ minor) : f α ≤ M :=
    le_csSup hb (Set.mem_image_of_mem f ha)
  obtain ⟨a, ha⟩ := h
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hM a ha)
  have hi : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hf.continuousOn.integrableOn_Icc
  calc
    _ ≤ ∫ α in minor, M * f α := by
      apply MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun α => pow_nonneg (norm_nonneg _) 4)
        ((hi.mono_set hsub).const_mul M)
      filter_upwards [ae_restrict_mem hm] with α hα
      have hh := mul_le_mul_of_nonneg_right (hM α hα) (sq_nonneg ‖S X α‖)
      simpa only [f, ← pow_add, Nat.reduceAdd] using hh
    _ = M * ∫ α in minor, f α := MeasureTheory.integral_const_mul M _
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi (ae_of_all _ fun α => sq_nonneg _) (Filter.Eventually.of_forall hsub)) hM0



#print axioms minor_fourth_moment_le_sup

open Filter

/-- P0071 page 352 display 6. The minor arcs lie in one period and each
point has a Farey center of minor denominator within the stated width.
The fourth moment has the paper's exponent. CONDITIONAL ON Corollary 2. -/
theorem minor_fourth_moment_of_corollary2 (hCor : Corollary2) :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → GMC θ → ∀ ε : ℝ, 0 < ε →
      ∃ D X0 : ℝ, 0 ≤ D ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ minor : Set ℝ, MeasurableSet minor → minor ⊆ Set.Icc 0 1 →
          (∀ α ∈ minor, ∃ (q a : ℕ) (η : ℝ), 0 < q ∧ Nat.Coprime a q ∧
            (X ^ θ / 2) / Real.log X ^ 10 < q ∧ (q : ℝ) ≤ X ^ θ / 2 ∧
            |η| ≤ 1 / ((q : ℝ) * (X ^ θ / 2)) ∧ α = (a : ℝ) / q + η) →
          (∫ α in minor, ‖S X α‖ ^ 4) ≤ D * X ^ (3 - 2 * θ + ε) := by
  classical
  intro θ hθ hθ2 hG ε hε
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C, Xc, hC⟩ := hCor θ hθ hθ2 hG δ hδ
  obtain ⟨H, hH, hφ⟩ := Decomp545a.totient_ratio_le_rpow hδ
  obtain ⟨Xl, hL⟩ := Filter.eventually_atTop.1 ((Decomp545a.eventually_log_le_rpow hδ))
  have hlog10 : ∀ᶠ X : ℝ in Filter.atTop, Real.log X ^ 10 ≤ X ^ δ := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 10 hδ).bound (by norm_num : (0 : ℝ) < 1),
      Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hh : |Real.log X ^ 10| ≤ X ^ δ := by
      simpa only [Real.norm_eq_abs, one_mul, Real.rpow_ofNat,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _)] using hX
    exact (le_abs_self _).trans hh
  obtain ⟨Xp, hP⟩ := Filter.eventually_atTop.1 hlog10
  let B := 2 * (max 0 C + 3 * H)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨24 * B ^ 2, max 16 (max Xc (max Xl Xp)), by positivity, ?_⟩
  intro X hX minor hm hsub hminor
  have hh : 16 ≤ X ∧ Xc ≤ X ∧ Xl ≤ X ∧ Xp ≤ X := by simpa only [max_le_iff] using hX
  have hX0 : 0 < X := by linarith [hh.1]
  have hX1 : 1 ≤ X := by linarith [hh.1]
  have hLX : 0 < Real.log X := Real.log_pos (by linarith [hh.1])
  let Q := X ^ θ / 2
  have hQ0 : 0 < Q := by dsimp [Q]; positivity
  have hQX : Q ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show θ ≤ 1 by linarith)
    rw [Real.rpow_one] at h
    dsimp [Q]
    linarith
  have hTsum (η : ℝ) : ‖Tsum X η‖ ≤ 3 * X := by
    let s := Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊
    have hsub' : s ⊆ Finset.range (⌊2 * X⌋₊ + 1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    have he (x : ℝ) : ‖e x‖ = 1 := by
      unfold e
      rw [Complex.norm_exp]
      simp
    calc
      _ ≤ ∑ n ∈ s, ‖e ((n : ℝ) * η)‖ := norm_sum_le _ _
      _ = (s.card : ℝ) := by simp [he]
      _ ≤ (⌊2 * X⌋₊ : ℝ) + 1 := by
        have hcard := Finset.card_le_card hsub'
        rw [Finset.card_range] at hcard
        exact_mod_cast hcard
      _ ≤ _ := by linarith [Nat.floor_le (show 0 ≤ 2 * X by positivity)]
  have hpoint (α : ℝ) (hα : α ∈ minor) : ‖S X α‖ ≤ B * X ^ (1 - θ + 2 * δ) := by
    obtain ⟨q, a, η, hq, ha, hp, hqQ, hη, heα⟩ := hminor α hα
    let inst : NeZero q := ⟨Nat.ne_of_gt hq⟩
    change Q / Real.log X ^ 10 < (q : ℝ) at hp
    change (q : ℝ) ≤ Q at hqQ
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hφ0 : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hφX : (q : ℝ) / q.totient ≤ H * X ^ δ :=
      (hφ q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le (hqQ.trans hQX) hδ.le) hH)
    have hμ : ‖(muPhi q : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, muPhi, abs_div, abs_of_pos hφ0, ← Int.cast_abs]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))) hφ0.le
    have hInv : 1 / (q.totient : ℝ) ≤ H * X ^ δ / q := by
      apply (le_div_iff₀ hq0).2
      rwa [div_mul_eq_mul_div, one_mul]
    have hmain : ‖(muPhi q : ℂ) * Tsum X η‖ ≤ 3 * H * X ^ (1 + δ) / q := by
      rw [norm_mul]
      calc
        _ ≤ (H * X ^ δ / q) * (3 * X) :=
          mul_le_mul (hμ.trans hInv) (hTsum η) (norm_nonneg _) (by positivity)
        _ = _ := by rw [Real.rpow_add hX0, Real.rpow_one]; ring
    have hroot : (q : ℝ) ≤ (q * Q) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hq0.le (by positivity)).2
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hqQ hq0.le)
    have hR : ‖R X η q a‖ ≤ max 0 C * X ^ (1 + δ) / q := by
      refine (hC X hh.2.1 q hqQ a ha η hη).trans ?_
      calc
        _ ≤ (max 0 C * X ^ (1 + δ)) / (q * Q) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity))
            (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hq0 hroot
    have hi : (q : ℝ)⁻¹ ≤ Real.log X ^ 10 / Q := by
      have hb := (div_lt_iff₀ (pow_pos hLX _)).1 hp
      apply (le_div_iff₀ hQ0).2
      rw [inv_mul_eq_div, div_le_iff₀ hq0, mul_comm]
      exact hb.le
    rw [heα, show S X ((a : ℝ) / q + η) = R X η q a + (muPhi q : ℂ) * Tsum X η by
      unfold R
      ring]
    calc
      _ ≤ ‖R X η q a‖ + ‖(muPhi q : ℂ) * Tsum X η‖ := norm_add_le _ _
      _ ≤ (max 0 C + 3 * H) * X ^ (1 + δ) / q := by
        have hs := add_le_add hR hmain
        convert hs using 1; ring
      _ ≤ (max 0 C + 3 * H) * X ^ (1 + δ) * (X ^ δ / Q) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (hi.trans (div_le_div_of_nonneg_right (hP X hh.2.2.2) hQ0.le)) (by positivity)
      _ = _ := by
        have hpow : X ^ (1 + δ) * X ^ δ = X ^ (1 + 2 * δ) := by
          rw [← Real.rpow_add hX0]
          congr 1
          ring
        have he : 1 + 2 * δ - θ = 1 - θ + 2 * δ := by ring
        calc
          _ = (max 0 C + 3 * H) * (X ^ (1 + δ) * X ^ δ) / Q := by ring
          _ = B * (X ^ (1 + 2 * δ) / X ^ θ) := by rw [hpow]; dsimp [Q, B]; ring
          _ = _ := by rw [← Real.rpow_sub hX0, he]
  rcases minor.eq_empty_or_nonempty with he | he
  · subst minor
    simp only [MeasureTheory.setIntegral_empty]
    positivity
  have hsup : sSup ((fun α => ‖S X α‖ ^ 2) '' minor) ≤ (B * X ^ (1 - θ + 2 * δ)) ^ 2 := by
    apply csSup_le (he.image _)
    rintro _ ⟨α, hα, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint α hα) 2
  have hmass0 : 0 ≤ ∫ α in (0 : ℝ)..1, ‖S X α‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)
  calc
    _ ≤ _ := minor_fourth_moment_le_sup X minor hm hsub
    _ ≤ (B * X ^ (1 - θ + 2 * δ)) ^ 2 * (24 * X * Real.log X) :=
      mul_le_mul hsup (Decomp597a.leaf_S_squared_mass X hh.1) hmass0 (sq_nonneg _)
    _ ≤ (B * X ^ (1 - θ + 2 * δ)) ^ 2 * (24 * X * X ^ δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL X hh.2.2.1) (by positivity)) (sq_nonneg _)
    _ = (24 * B ^ 2) * X ^ (3 - 2 * θ + ε) := by
      have heps : 5 * δ = ε := by dsimp [δ]; ring
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1 - θ + 2 * δ)) 2, ← Real.rpow_mul hX0.le]
      have hbase : X ^ ((1 - θ + 2 * δ) * (2 : ℕ)) * X * X ^ δ = X ^ (3 - 2 * θ + ε) := by
        nth_rw 2 [← Real.rpow_one X]
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← heps]
        congr 1
        push_cast
        ring
      calc
        _ = (24 * B ^ 2) * (X ^ ((1 - θ + 2 * δ) * (2 : ℕ)) * X * X ^ δ) := by ring
        _ = _ := by rw [hbase]


#print axioms minor_fourth_moment_of_corollary2

/-- P0071 page 352 display 6 for the Farey minor arcs of the paper.
CONDITIONAL ON Corollary 2. -/
theorem farey_minor_fourth_moment_of_corollary2 (hCor : Corollary2) :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → GMC θ → ∀ ε : ℝ, 0 < ε →
      ∃ D X0 : ℝ, 0 ≤ D ∧ ∀ X : ℝ, X0 ≤ X →
        let Q := X ^ θ / 2
        let minor := Set.Icc (0 : ℝ) 1 ∩
          ⋃ r ∈ (Decomp597a.fareyPoints ⌊Q⌋₊).filter
            (fun r => 0 ≤ r ∧ r < 1 ∧ Decomp597a.cutoff X Q < (r.den : ℝ)),
            Set.Ioc
              (Decomp597a.mediant (Decomp597a.fareyPrev ⌊Q⌋₊ r) r : ℝ)
              (Decomp597a.mediant r (Decomp597a.fareyNext ⌊Q⌋₊ r) : ℝ)
        (∫ α in minor, ‖S X α‖ ^ 4) ≤ D * X ^ (3 - 2 * θ + ε) := by
  classical
  intro θ hθ hθ2 hG ε hε
  obtain ⟨D, X0, hD, hminor⟩ := minor_fourth_moment_of_corollary2 hCor θ hθ hθ2 hG ε hε
  refine ⟨D, max X0 (2 ^ (1 / θ)), hD, ?_⟩
  intro X hX Q minor
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hX)
  have hQ : 1 ≤ Q := by
    have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 ^ (1 / θ))
      ((le_max_right X0 _).trans hX) hθ.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ.ne', Real.rpow_one] at hpow
    dsimp [Q]
    linarith
  refine hminor X ((le_max_left _ _).trans hX) minor ?_ Set.inter_subset_left ?_
  · apply measurableSet_Icc.inter
    exact MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun _ => measurableSet_Ioc))
  · intro α hα
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hα.2
    obtain ⟨hr, hcell⟩ := Set.mem_iUnion.mp hr
    obtain ⟨hr, hr0, hr1, hden⟩ := Finset.mem_filter.mp hr
    have hq := (Nat.cast_le.mpr
      (LeanLab.HardyLittlewood1923.Decomp296Farey.fareyPoints_den_le hr)).trans
        (Nat.floor_le (show 0 ≤ Q by linarith))
    have hwide := Decomp597a.leaf_farey_cell_subset_band hQ hr hr0 hr1 hcell
    let a := r.num.toNat
    have hnum := Rat.num_nonneg.mpr hr0
    have ha0 : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum
    have ha : a = r.num.natAbs := by omega
    have hfrac : (r : ℝ) = (a : ℝ) / r.den := by
      rw [Rat.cast_def, ← ha0, Int.cast_natCast]
    refine ⟨r.den, a, α - r, r.den_pos, ha ▸ r.reduced, hden, hq, ?_, ?_⟩
    · exact abs_le.2 ⟨by linarith [hwide.1], by linarith [hwide.2]⟩
    · rw [← hfrac]
      ring

#print axioms farey_minor_fourth_moment_of_corollary2

end LeanLab.LanguascoPerelli1996

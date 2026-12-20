import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq
import LeanLab.Linnik1951.Burst1122LineShift
import LeanLab.PNTPort.ExplicitPsi1.Merom
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129

/-!
Knapowski 1962, page 177, the residues for display 8.1.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task752

open Complex Filter Set Topology
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

private theorem cpow_continuous (Y β : ℝ) (hY : 0 < Y) :
    Continuous (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))

/-- The residue at one in the shift giving display 8.1. -/
theorem knapowski_mellin_residue_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hχ : χ ≠ 1) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - 1) * knapMellin1129 χ β Y z) (𝓝[≠] 1)
      (𝓝 ((Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1)) := by
  have hG : ContinuousAt (fun z : ℂ => Gamma (z - β)) 1 := by
    apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
    intro n h
    have hr := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
  have hK := (cpow_continuous Y β hY).continuousAt (x := 1)
  have h := ((hK.continuousWithinAt.tendsto.mul hG.continuousWithinAt.tendsto).mul
    riemannZeta_residue_one).mul hL.continuousWithinAt.tendsto
  refine (show Tendsto (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z) *
      Gamma (z - β) * ((z - 1) * riemannZeta z) * χ.LFunction z)
    (𝓝[≠] 1) _ from by simpa only [mul_one] using h).congr' ?_
  exact Eventually.of_forall fun z => by unfold knapMellin1129; ring


private theorem tendsto_sub_punctured (p : ℂ) :
    Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [sub_ne_zero] using hz

private theorem gamma_rec_residue :
    Tendsto (fun w : ℂ => (w + 1) * Gamma w) (𝓝[≠] (-1)) (𝓝 (-1)) := by
  have htranslate : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    simpa only [sub_neg_eq_add] using tendsto_sub_punctured (-1)
  have hshift := tendsto_self_mul_Gamma_nhds_zero.comp htranslate
  have hden : Tendsto (fun w : ℂ => w) (𝓝[≠] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w : ℂ => (w + 1) * Gamma (w + 1) / w)
      (𝓝[≠] (-1)) (𝓝 ((1 : ℂ) / -1)) := hshift.div hden (by norm_num)
  rw [show (1 : ℂ) / -1 = -1 by norm_num] at hlim
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (-1), w ≠ 0 :=
    nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num))
  apply hlim.congr'
  filter_upwards [he] with w hw
  rw [Gamma_add_one w hw]
  field_simp

/-- The residue at beta minus one in the shift giving display 8.1. -/
theorem knapowski_mellin_residue_beta_sub_one {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - ((β : ℂ) - 1)) * knapMellin1129 χ β Y z)
      (𝓝[≠] ((β : ℂ) - 1))
      (𝓝 (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))) := by
  let p : ℂ := (β : ℂ) - 1
  have hp : p ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [p] at hr
    linarith
  have htranslate : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝[≠] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝 (p - (β : ℂ))) :=
        (tendsto_id.sub_const _).mono_left nhdsWithin_le_nhds
      rw [show p - (β : ℂ) = -1 by dsimp [p]; ring] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro he
      apply hz
      dsimp [p]
      linear_combination he
  have hG := gamma_rec_residue.comp htranslate
  have hZ : Tendsto riemannZeta (𝓝[≠] p) (𝓝 (riemannZeta p)) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] p) (𝓝 (χ.LFunction p)) :=
    (χ.differentiableAt_LFunction p (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := p)
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  have hpow : (Y : ℂ) ^ ((β : ℂ) - p) = (Y : ℂ) := by
    rw [show (β : ℂ) - p = 1 by dsimp [p]; ring, cpow_one]
  rw [hpow, mul_neg_one] at h
  refine h.congr' ?_
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, knapMellin1129]; ring


/-- At the real zero beta the Gamma pole cancels. -/
theorem knapowski_mellin_removable_beta {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (hzero : χ.LFunction (β : ℂ) = 0) :
    Tendsto (knapMellin1129 χ β Y) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * deriv χ.LFunction (β : ℂ))) := by
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hD := (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).hasDerivAt.tendsto_slope
  simp only [slope_fun_def_field, hzero, sub_zero] at hD
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hD
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 *
      riemannZeta (β : ℂ) * deriv χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z - (β : ℂ) ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
  simp only [Function.comp_apply, knapMellin1129]
  field_simp


/-- The crude modulus-to-the-three-halves bound is too weak at beta equal to three quarters. -/
theorem knapowski_crude_shift_power_too_weak (C X₀ : ℝ) :
    ∃ X : ℝ, max 1 X₀ ≤ X ∧
      C * X ^ (-(1 / 2 : ℝ)) <
        X ^ (3 / 2 : ℝ) * X ^ (-(3 / 2 : ℝ) * (3 / 4 + 1 / 2)) := by
  have h := (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ)))) (C + 1)
  obtain ⟨X, hX, hpow⟩ := ((eventually_ge_atTop (max 1 X₀)).and h).exists
  refine ⟨X, hX, ?_⟩
  have hXpos : 0 < X := one_pos.trans_le ((le_max_left _ _).trans hX)
  have heq : X ^ (3 / 2 : ℝ) * X ^ (-(3 / 2 : ℝ) * (3 / 4 + 1 / 2)) =
      X ^ (1 / 8 : ℝ) * X ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    norm_num
  rw [heq]
  exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) hpow)
    (Real.rpow_pos_of_pos hXpos _)


open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)

private theorem knap_mellin_meromorphic {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β Y : ℝ) (hY : 0 < Y) (p : ℂ) :
    MeromorphicAt (knapMellin1129 χ β Y) p := by
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  have hG : MeromorphicAt (fun z : ℂ => Complex.Gamma (z - β)) p :=
    (Meromorphic.Gamma (p - β)).comp_analyticAt (g := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).meromorphicAt.mul hG).mul (meromorphicAt_zeta p)).mul
    (((DirichletCharacter.differentiable_LFunction hχ).analyticAt p).meromorphicAt)

private theorem knap_mellin_analytic_off_candidates {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (p : ℂ) (hp : -1 / 2 ≤ p.re) (hp1 : p ≠ 1) (hpβ : p ≠ (β : ℂ))
    (hpβ1 : p ≠ (β : ℂ) - 1) : AnalyticAt ℂ (knapMellin1129 χ β Y) p := by
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  let U : Set ℂ := ({z : ℂ | -2 < z.re} ∩ {0}ᶜ) ∩ {-1}ᶜ
  have hopen : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton).inter isOpen_compl_singleton
  have hgp : p - (β : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (-2 : ℝ) < (p - (β : ℂ)).re
      simp only [sub_re, ofReal_re]
      linarith
    · exact sub_ne_zero.mpr hpβ
    · intro he
      apply hpβ1
      change p - (β : ℂ) = -1 at he
      linear_combination he
  have hgOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n hn
    have hr : -2 < z.re := hz.1.1
    have hnr := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hnr
    have hn₂ : (n : ℝ) < 2 := by linarith
    have hN : n < 2 := by exact_mod_cast hn₂
    interval_cases n
    · exact hz.1.2 (by simpa using hn)
    · exact hz.2 (by simpa using hn)
  have hG := (hgOn.analyticOnNhd hopen (p - β) hgp).comp
    (f := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).mul hG).mul (analyticAt_zeta hp1)).mul
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt p)

private theorem order_ge_neg_one_of_residue {f : ℂ → ℂ} {p c : ℂ}
    (hm : MeromorphicAt f p) (hL : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 c)) :
    (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hz : MeromorphicAt (fun z : ℂ => z - p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hz.mul hm)).mp ⟨c, hL⟩
  rw [meromorphicOrderAt_mul hz hm, meromorphicOrderAt_id_sub_const] at hord
  by_cases he : meromorphicOrderAt f p = ⊤
  · simp [he]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp he
    rw [← hk] at hord ⊢
    have hi : (0 : ℤ) ≤ 1 + k := by exact_mod_cast hord
    exact_mod_cast (show (-1 : ℤ) ≤ k by omega)

private theorem knapowski_mellin_residue_beta {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - (β : ℂ)) * knapMellin1129 χ β Y z) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) := by
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] (β : ℂ)) (𝓝 (χ.LFunction (β : ℂ))) :=
    (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 * riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' <| Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply, knapMellin1129]
  ring

/-- The normalized finite rectangle identity for the contour move in display 8.1. -/
theorem knapowski_mellin_finite_contour {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y T : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1) (hY : 0 < Y) (hT : 0 < T) :
    RectangleIntegral' (knapMellin1129 χ β Y) ⟨-1 / 2, -T⟩ ⟨2, T⟩ =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1 +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)) +
        (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)) := by
  classical
  let z : ℂ := ⟨-1 / 2, -T⟩
  let w : ℂ := ⟨2, T⟩
  let F := knapMellin1129 χ β Y
  let R := Rectangle z w
  let P : Finset ℂ := {1, (β : ℂ), (β : ℂ) - 1}
  have hzwRe : z.re ≤ w.re := by norm_num [z, w]
  have hzwIm : z.im ≤ w.im := by dsimp [z, w]; linarith
  have hmem (p : ℂ) : p ∈ P ↔ p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) := by
    simp [P]
  have hp_coordinates (p : ℂ) (hp : p ∈ P) : -1 / 2 < p.re ∧ p.re < 2 ∧ p.im = 0 := by
    rcases (hmem p).mp hp with rfl | rfl | rfl
    · norm_num
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
  have hPsub : (P : Set ℂ) ⊆ R := by
    intro p hp
    obtain ⟨hreL, hreR, him⟩ := hp_coordinates p hp
    change p ∈ Rectangle z w
    rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe, Set.uIcc_of_le hzwIm]
    simp only [z, w, Set.mem_Icc]
    exact ⟨⟨hreL.le, hreR.le⟩, by rw [him]; constructor <;> linarith⟩
  have hFa (p : ℂ) (hp : p ∈ R) (hnot : p ∉ P) : AnalyticAt ℂ F p := by
    have hre : -1 / 2 ≤ p.re := by
      change p ∈ Rectangle z w at hp
      rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe] at hp
      exact hp.1.1
    have hh := fun h : p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) => hnot ((hmem p).mpr h)
    exact knap_mellin_analytic_off_candidates χ hχ β Y hβ₁ hY p hre (fun e => hh (.inl e))
      (fun e => hh (.inr (.inl e))) (fun e => hh (.inr (.inr e)))
  have hFmerom : MeromorphicOn F R := fun p _ => knap_mellin_meromorphic χ hχ β Y hY p
  have hFpos (p : ℂ) (hp : p ∈ R) (hn : p ∉ P) : 0 ≤ meromorphicOrderAt F p := by
    have ha := hFa p hp hn
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg ha.meromorphicAt).mp
      ⟨F p, ha.continuousAt.continuousWithinAt.tendsto⟩
  have hres₁ := knapowski_mellin_residue_one χ β Y hχ hβ₁ hY
  have hresβ := knapowski_mellin_residue_beta χ β Y hβ₁ hY
  have hresβ₁ := knapowski_mellin_residue_beta_sub_one χ β Y hβ₁ hY
  have hsimple : HasSimplePolesOn F R := by
    intro p hp
    by_cases hPp : p ∈ P
    · rcases (hmem p).mp hPp with rfl | rfl | rfl
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hres₁
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ₁
    · have h01 : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
      exact h01.trans (hFpos _ hp hPp)
  have hpoles (p : ℂ) (hp : p ∈ R) (hneg : meromorphicOrderAt F p < 0) : p ∈ P := by
    by_contra hnot
    exact (not_lt_of_ge (hFpos p hp hnot)) hneg
  have hborder : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt F p < 0} := by
    rw [Set.disjoint_left]
    intro p hp hneg
    obtain ⟨hreL, hreR, him⟩ :=
      hp_coordinates p (hpoles p (rectangleBorder_subset_rectangle _ _ hp) hneg)
    rcases hp with ((hp | hp) | hp) | hp
    · have hn : p.im = -T := hp.2
      linarith
    · have hn : p.re = -1 / 2 := hp.1
      linarith
    · have hn : p.im = T := hp.2
      linarith
    · have hn : p.re = 2 := hp.1
      linarith
  have hfinite : (R ∩ {p | meromorphicOrderAt F p < 0}).Finite :=
    (P : Set ℂ).toFinite.subset (fun p hp => hpoles p hp.1 hp.2)
  have hS : R ∩ {p | meromorphicOrderAt F p < 0} =
      (P : Set ℂ) ∩ {p | meromorphicOrderAt F p < 0} := by
    ext p
    exact ⟨fun h => ⟨hpoles p h.1 h.2, h.2⟩, fun h => ⟨hPsub h.1, h.2⟩⟩
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn hzwRe hzwIm hFmerom hborder hfinite hsimple]
  rw [sumResiduesIn_inter_eq_of_set_eq hS (fun p hp hneg =>
    residue_eq_zero_of_not_pole_of_meromorphicAt (hFmerom p (hPsub hp)) (not_lt.mp hneg))]
  rw [sumResiduesIn, Finset.tsum_subtype' P (fun p => residue F p)]
  have hnβ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hn1 : (1 : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hn2 : (β : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have houter : (1 : ℂ) ∉ ({(β : ℂ), (β : ℂ) - 1} : Finset ℂ) := by
    simp [hnβ.symm, hn1]
  have hinner : (β : ℂ) ∉ ({(β : ℂ) - 1} : Finset ℂ) := by simpa only [Finset.mem_singleton] using hn2
  change ∑ p ∈ ({1, (β : ℂ), (β : ℂ) - 1} : Finset ℂ), residue F p = _
  rw [Finset.sum_insert houter, Finset.sum_insert hinner, Finset.sum_singleton]
  dsimp only [F]
  rw [residue_eq_of_tendsto hres₁, residue_eq_of_tendsto hresβ, residue_eq_of_tendsto hresβ₁]
  ring


open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

private theorem hurwitz_EM2_nonreal {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1)
    {s : ℂ} (hs : -1 < s.re) (hn : s.im ≠ 0) :
    hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + ((1 + α : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 + α : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 + α : ℝ) : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * ∫ u in Ioi (1 + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  let c : ℝ := if 0 < s.im then 1 else -1
  have hc₀ : c * c = 1 := by by_cases h : 0 < s.im <;> simp [c, h]
  let z₀ : ℂ := (2 : ℂ) + (c : ℂ) * I
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | 0 < c * z.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hUcv : Convex ℝ U := by
    apply (convex_halfSpace_re_gt (-1 : ℝ)).inter
    exact (convex_Ioi (0 : ℝ)).linear_preimage (c • Complex.imCLM.toLinearMap)
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change 0 < c * s.im
    by_cases hp : 0 < s.im
    · simp [c, hp]
    · have hm := lt_of_le_of_ne (le_of_not_gt hp) hn
      simpa [c, hp] using neg_pos.mpr hm
  have hz₀ : z₀ ∈ U := by
    refine ⟨by change (-1 : ℝ) < z₀.re; norm_num [z₀], ?_⟩
    change 0 < c * z₀.im
    simp [z₀, hc₀]
  have hnU (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro he
    have hh : 0 < c * z.im := hz.2
    rw [he, one_im, mul_zero] at hh
    exact (lt_irrefl 0) hh
  let f := fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z
  let g := fun z : ℂ =>
    (α : ℂ) ^ (-z) + ((1 + α : ℝ) : ℂ) ^ (1 - z) / (z - 1) +
      ((1 + α : ℝ) : ℂ) ^ (-z) / 2 + z * ((1 + α : ℝ) : ℂ) ^ (-z - 1) / 12 -
    z * (z + 1) / 2 * ∫ u in Ioi (1 + α),
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)
  have hF : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    exact (differentiableAt_hurwitzZeta _ (hnU z hz)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    have hzR : -1 < z.re := hz.1
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hnU z hz)
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hα1 : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hI := (_root_.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.EM2_shift_int_analyticOnNhd (α := α) (c := 1 + α) (by positivity) z hzR).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    dsimp [g]
    fun_prop (disch := first | exact Or.inl hα0 | exact Or.inl hα1 | assumption)
  have hev : f =ᶠ[𝓝 z₀] g := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by norm_num [z₀])
    filter_upwards [hmem] with z hz
    simpa only [f, g, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add,
      Complex.ofReal_add, Complex.ofReal_one] using _root_.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.hurwitzZeta_EM2_eq_of_one_lt_re ha ha₁ hz 1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hUcv.isPreconnected hz₀ hev hsU

private theorem hurwitz_strip_bound {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1) {s : ℂ}
    (hsl : -1 / 2 ≤ s.re) (hsu : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖hurwitzZeta (α : UnitAddCircle) s‖ ≤ (α ^ (-2 : ℝ) + 10) * (1 + |s.im|) ^ 2 := by
  have hn : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; norm_num at him
  rw [hurwitz_EM2_nonreal ha ha₁ (by linarith) hn]
  let c := 1 + α
  let u := 1 + |s.im|
  have hC : 1 ≤ c := by dsimp [c]; linarith
  have hC2 : c ≤ 2 := by dsimp [c]; linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hU2 : u ≤ u ^ 2 := by nlinarith
  have hU3 : 1 ≤ u ^ 2 := hu.trans hU2
  have hS : ‖s‖ ≤ 2 * u := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    have h := abs_le.2 (show -2 ≤ s.re ∧ s.re ≤ 2 from ⟨by linarith, hsu⟩)
    dsimp [u]
    linarith [abs_nonneg s.im]
  have hS1 : ‖s + 1‖ ≤ 3 * u := by
    calc
      _ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      _ ≤ _ := by linarith
  have hA : ‖(α : ℂ) ^ (-s)‖ ≤ α ^ (-2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, neg_re]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by linarith)
  have hpow (v : ℂ) (hv : v.re ≤ 2) : ‖(c : ℂ) ^ v‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hC)]
    calc
      _ ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hv
      _ = c ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2 - c by linarith) (show 0 ≤ c + 2 by linarith)]
  have hden : 1 ≤ ‖s - 1‖ := him.trans (by simpa using abs_im_le_norm (s - 1))
  have hB : ‖(c : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 4 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hpow _ (by simp; linarith))
  have hC₁ : ‖(c : ℂ) ^ (-s) / 2‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    norm_num
    exact hpow (-s) (by simp; linarith)
  have hD : ‖s * (c : ℂ) ^ (-s - 1) / 12‖ ≤ u := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    have hnorm := mul_le_mul hS (hpow (-s - 1) (by simp; linarith))
      (norm_nonneg _) (mul_nonneg (by norm_num) (by linarith))
    linarith
  let r := ∫ v in Ioi c,
    (((Int.fract (v - α)) ^ 2 - Int.fract (v - α) + 1 / 6 : ℝ) : ℂ) * (v : ℂ) ^ (-s - 2)
  have hr : ‖r‖ ≤ 1 / 3 := by
    refine (_root_.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.norm_EM2_shift_int_le (α := α) (zero_lt_one.trans_le hC) (by linarith : -1 < s.re)).trans ?_
    have hq : c ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < 6 * (s.re + 1))).mpr
    linarith
  have hE : ‖s * (s + 1) / 2 * r‖ ≤ u ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have h0 : 0 ≤ u := by linarith
    calc
      _ ≤ ((2 * u) * (3 * u) / 2) * (1 / 3) := by
        gcongr
      _ = _ := by ring
  change ‖(α : ℂ) ^ (-s) + (c : ℂ) ^ (1 - s) / (s - 1) +
    (c : ℂ) ^ (-s) / 2 + s * (c : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * r‖ ≤ (α ^ (-2 : ℝ) + 10) * u ^ 2
  calc
    _ ≤ α ^ (-2 : ℝ) + 4 + 2 + u + u ^ 2 := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC₁))
          hD)) hE)
    _ ≤ α ^ (-2 : ℝ) * u ^ 2 + 10 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hU3 (Real.rpow_nonneg ha.le (-2 : ℝ))]
    _ = _ := by ring

private theorem LFunction_strip_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  let H := fun a : ℕ => ((a : ℝ) / (m : ℝ)) ^ (-2 : ℝ) + 10
  let W := ∑ a ∈ Finset.Icc 1 m, H a
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by dsimp [H]; positivity
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  refine ⟨(m : ℝ) * W + 1, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  rw [_root_.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LFunction_eq_sum_Icc_hurwitzZeta, norm_mul]
  have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne m)), neg_re]
    calc
      _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = _ := Real.rpow_one _
  have hSum : ‖∑ a ∈ Finset.Icc 1 m, χ a *
      hurwitzZeta (((a : ℝ) / m : ℝ) : UnitAddCircle) s‖ ≤ W * (1 + |s.im|) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [show W = ∑ a ∈ Finset.Icc 1 m, H a from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have hα1 : (a : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (hurwitz_strip_bound (div_pos hα0 hmpos) ((div_le_one hmpos).mpr hα1) hs₀ hs₁ ht)
  calc
    _ ≤ (m : ℝ) * (W * (1 + |s.im|) ^ 2) :=
      mul_le_mul hpow hSum (norm_nonneg _) hmpos.le
    _ = ((m : ℝ) * W) * (1 + |s.im|) ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

private theorem gamma_strip_high_bound (z : ℂ) (hlo : -3 / 2 ≤ z.re) (hhi : z.re ≤ 3 / 2)
    (hIm : 1 ≤ |z.im|) :
    ‖Gamma z‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |z.im|) *
      Real.exp (-((π / 2) * |z.im|)) := by
  have hbase {w : ℂ} (hleft : 1 / 2 ≤ w.re) (hright : w.re ≤ 3 / 2) :
      ‖Gamma w‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |w.im|) *
        Real.exp (-((π / 2) * |w.im|)) := by
    have h1 := LeanLab.Linnik1951.gamma_absolute_decay442 w hleft hright
    have h2 : ‖w + 1‖ ≤ 3 * (1 + |w.im|) := by
      refine (norm_le_abs_re_add_abs_im (w + 1)).trans ?_
      simp only [add_re, one_re, add_im, one_im, add_zero,
        abs_of_nonneg (by linarith : 0 ≤ w.re + 1)]
      linarith [abs_nonneg w.im]
    calc
      _ ≤ _ := h1
      _ ≤ (Real.sqrt (2 * π) * (3 * (1 + |w.im|))) * Real.exp (-(π * |w.im| / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = _ := by rw [show -(π * |w.im| / 2) = -((π / 2) * |w.im|) by ring]; ring
  have hstep {w : ℂ} (hw : w.im = z.im) : ‖Gamma w‖ ≤ ‖Gamma (w + 1)‖ := by
    have hn : 1 ≤ ‖w‖ := hIm.trans (by rw [← hw]; exact abs_im_le_norm w)
    have hne : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hn)
    rw [Gamma_add_one w hne, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hn
  by_cases h : 1 / 2 ≤ z.re
  · exact hbase h hhi
  · by_cases h' : -1 / 2 ≤ z.re
    · exact (hstep rfl).trans (by
        have H := hbase (w := z + 1) (by simp; linarith) (by simp; linarith)
        simpa using H)
    · have H := hbase (w := z + 1 + 1) (by simp; linarith) (by simp; linarith)
      exact (hstep rfl).trans ((hstep (w := z + 1) (by simp)).trans (by simpa using H))

private theorem knapowski_mellin_quintic_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|))) := by
  obtain ⟨CL, hCL, hL⟩ := LFunction_strip_bound χ
  obtain ⟨CZ, hCZ, hZ⟩ := LFunction_strip_bound (1 : DirichletCharacter ℂ 1)
  let CY := Y ^ (-2 : ℝ) + Y ^ (2 : ℝ)
  let G := 3 * Real.sqrt (2 * π)
  have hCY : 0 < CY := by dsimp [CY]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨CY * G * CZ * CL, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  have hYpow : ‖(Y : ℂ) ^ ((β : ℂ) - s)‖ ≤ CY := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, Complex.sub_re, Complex.ofReal_re]
    by_cases h : Y ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hY h (by linarith : -2 ≤ β - s.re)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith : β - s.re ≤ 2)).trans
        (le_add_of_nonneg_left (by positivity))
  have hΓ : ‖Gamma (s - (β : ℂ))‖ ≤ G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|)) := by
    have hg := gamma_strip_high_bound (s - (β : ℂ)) (by simp; linarith) (by simp; linarith)
      (by simpa using ht)
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hg
  have hZ' : ‖riemannZeta s‖ ≤ CZ * (1 + |s.im|) ^ 2 := by simpa using hZ s hs₀ hs₁ ht
  rw [knapMellin1129, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ CY * (G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|))) *
        (CZ * (1 + |s.im|) ^ 2) * (CL * (1 + |s.im|) ^ 2) := by
      gcongr
      exact hL s hs₀ hs₁ ht
    _ = _ := by ring

open MeasureTheory
open scoped Real

private theorem decay_quintic_tendsto :
    Tendsto (fun T : ℝ => (1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) atTop (𝓝 0) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (π / 2) (by positivity)
  have he₂ : Tendsto (fun T : ℝ =>
      (2 : ℝ) ^ 5 * (T ^ (5 : ℝ) * Real.exp (-((π / 2) * T)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using he.const_mul ((2 : ℝ) ^ 5)
  apply squeeze_zero_norm' _ he₂
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hT0]
  calc
    _ ≤ (2 * T) ^ 5 * Real.exp (-((π / 2) * T)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

private theorem vertical_integrable_of_quintic_bound (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0 < C) (hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖f t‖ ≤ C * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hg : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))) :
    Integrable f := by
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (f := fun t : ℝ => ‖f t‖)
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hf.norm.continuousOn
  let D := max C (‖f v‖ / Real.exp (-(π / 2)))
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  apply (hg.const_mul D).mono' hf.aestronglyMeasurable
  filter_upwards with t
  change ‖f t‖ ≤ D * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))
  by_cases ht : 1 ≤ |t|
  · exact (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have htab : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hTm : Real.exp (-(π / 2)) ≤ Real.exp (-((π / 2) * |t|)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht))
        (show (0 : ℝ) ≤ π / 2 by positivity)
      linarith
    have htOne : 1 ≤ (1 + |t|) ^ 5 := one_le_pow₀ (by linarith [abs_nonneg t])
    have hLo := (div_le_iff₀ (Real.exp_pos (-(π / 2)))).1
      (le_max_right C (‖f v‖ / Real.exp (-(π / 2))))
    exact (hv htab).trans (hLo.trans
      (mul_le_mul_of_nonneg_left (hTm.trans (le_mul_of_one_le_left (Real.exp_pos _).le htOne)) hD))

private theorem knapowski_contour_of_growth {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1)
    (hY : 0 < Y) (hzero : χ.LFunction (β : ℂ) = 0)
    (hgInt : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hGrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|)))) :
    1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I) =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        - (Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I) := by
  obtain ⟨C, hC, hG⟩ := hGrowth
  let F := knapMellin1129 χ β Y
  let V := fun (σ t : ℝ) => F ((σ : ℂ) + (t : ℂ) * I)
  let H := fun T : ℝ => ∫ x : ℝ in -(1 / 2)..2, F ((x : ℂ) + (T : ℂ) * I)
  have hv (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) : Integrable (V σ) := by
    have hlo : -1 / 2 ≤ σ := hσ.elim (by intro he; rw [he]) (by intro he; rw [he]; norm_num)
    have hhi : σ ≤ 2 := hσ.elim (by intro he; rw [he]; norm_num) (by intro he; rw [he])
    have hContinuity : Continuous (V σ) := by
      apply continuous_iff_continuousAt.2
      intro t
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hs : s.re = σ := by simp [s]
      have hunique (x : ℝ) (hx₀ : -1 / 2 < x) (hx₁ : x < 2) : s ≠ (x : ℂ) := by
        intro he
        have hr : σ = x := by simpa only [hs, Complex.ofReal_re] using congrArg Complex.re he
        rcases hσ with h | h <;> linarith
      have hlast : s ≠ (β : ℂ) - 1 := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hunique (β - 1) (by linarith) (by linarith)
      have hl : ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) t := by fun_prop
      exact (knap_mellin_analytic_off_candidates χ hχ β Y hβ hY s (hs ▸ hlo)
        (by simpa using hunique 1 (by norm_num) (by norm_num))
        (hunique β (by linarith) (by linarith)) hlast).continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) hl
    apply vertical_integrable_of_quintic_bound (V σ) hContinuity C hC _ hgInt
    intro t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    simpa only [him] using hG ((σ : ℂ) + (t : ℂ) * I)
      (hre.symm ▸ hlo) (hre.symm ▸ hhi) (him.symm ▸ ht)
  have hH (T : ℝ) (hT : 1 ≤ |T|) :
      ‖H T‖ ≤ (5 / 2) * C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -(1 / 2 : ℝ)) (b := 2)
      (C := C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I)) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        simpa using hG ((x : ℂ) + (T : ℂ) * I) (by simp; simpa only [neg_div] using hx.1.le)
          (by simp; exact hx.2) (by simpa using hT))
    dsimp [H]
    convert h using 1
    norm_num
    ring
  have hM := decay_quintic_tendsto.const_mul ((5 / 2 : ℝ) * C)
  have hHT : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact hH T (hT.trans (le_abs_self _))
  have hHB : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [abs_neg] using hH (-T) (by rw [abs_neg]; exact hT.trans (le_abs_self _))
  have hV (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, V σ t) atTop (𝓝 (∫ t : ℝ, V σ t)) :=
    intervalIntegral_tendsto_integral (hv σ hσ) tendsto_neg_atTop_atBot tendsto_id
  have hR :
      Tendsto (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) atTop
        (𝓝 (1 / (2 * (π : ℂ) * I) *
          (I * (∫ t : ℝ, V 2 t) - I * (∫ t : ℝ, V (-1 / 2) t)))) := by
    have hd := (((hHB.sub hHT).add ((hV 2 (.inr rfl)).const_mul I)).sub
      ((hV (-1 / 2) (.inl rfl)).const_mul I)).const_mul (1 / (2 * (π : ℂ) * I))
    simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul,
      zero_sub, neg_zero, zero_add, H, V, neg_div] using hd
  let R := (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        + (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))
  have hRconst : (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) =ᶠ[atTop] (fun _ => R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [hzero, mul_zero, add_zero, R, F] using
      knapowski_mellin_finite_contour χ β Y T hχ hβ₀ hβ hY hT
  have heq := tendsto_nhds_unique hR (tendsto_const_nhds.congr' hRconst.symm)
  have hi : I ≠ 0 := I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let L := ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I)
  let U := ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I)
  have heq' : 1 / (2 * (π : ℂ) * I) * (I * U - I * L) = R := by
    dsimp only [R, V, F] at heq
    simpa only [U, L, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using heq
  change 1 / (2 * (π : ℂ)) * U = _ + 1 / (2 * (π : ℂ)) * L
  calc
    _ = (1 / (2 * (π : ℂ) * I)) * (I * U - I * L) + 1 / (2 * (π : ℂ)) * L := by
      field_simp
      ring
    _ = _ := by rw [heq']; dsimp [R]; ring

/-- Move the Mellin contour from real part two to minus one half as in display 8.1. -/
theorem leaf_d72_contour_shift_1129_proved : type_of% @leaf_d72_contour_shift_1129 := by
  intro m _ χ β Y hχ _ hβ₀ hβ hzero hY
  have hI := LeanLab.Linnik1951.Task519.quintic_exp_integrable_b1122x (π / 2) (by positivity)
  exact knapowski_contour_of_growth χ β Y hχ hβ₀ hβ hY hzero hI
    (knapowski_mellin_quintic_bound χ β Y hβ₀ hβ hY)

end LeanLab.ExceptionalSet.Task752

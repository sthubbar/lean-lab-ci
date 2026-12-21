/-
P0069 Baker Harman Pintz 1997, page 19.
Zero exclusion and uniqueness below the stated restricted height.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel
import LeanLab.PNTPort.StrongPNT.StrongPNT

namespace LeanLab.BHP1997.Task891
open Filter Asymptotics LeanLab.PNTPort.DirichletZF
open scoped Topology

/-- A low-height part of the page 19 zero exclusion for small moduli.
The classical zero-free region and Siegel's bound suffice up to exp of L
to the three quarters, where L is log x. -/
theorem no_nonprincipal_zero_low_height {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ L ^ B → ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      χ ≠ 1 → 1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re →
      |ρ.im| ≤ Real.exp (L ^ (3 / 4 : ℝ)) → χ.LFunction ρ ≠ 0 := by
  let e : ℝ := 1 / (2 * B)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨c, hc, hzero⟩ := zero_free_siegel e he
  let D : ℝ := c / (4 * ε)
  have hD : 0 < D := by dsimp [D]; positivity
  have hεD : ε * D = c / 4 := by dsimp [D]; field_simp
  have hconstant :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually_gt_atTop
      (Real.log (8 * Z) / D)
  have hlog :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).const_mul_left B).bound hD
  have hpower :
      ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 20 : ℝ)) < D :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually (eventually_lt_nhds hD)
  have hevent : ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧ Real.log (8 * Z) ≤ D * L ^ (4 / 5 : ℝ) ∧
      B * Real.log L ≤ D * L ^ (4 / 5 : ℝ) ∧ L ^ (3 / 4 : ℝ) ≤ D * L ^ (4 / 5 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hconstant, hlog, hpower]
      with L hL hCL hLL hPL
    have hL0 : 0 < L := zero_lt_one.trans_le hL
    have hLpos : 0 < L ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hL0 _
    refine ⟨hL, ?_, ?_, ?_⟩
    · exact (by simpa only [mul_comm] using (div_lt_iff₀ hD).mp hCL : _ < _).le
    · have hBl : 0 ≤ B * Real.log L := mul_nonneg hB.le (Real.log_nonneg hL)
      simpa only [Real.norm_of_nonneg hBl, Real.norm_of_nonneg hLpos.le] using hLL
    · have heq : L ^ (3 / 4 : ℝ) = L ^ (-(1 / 20 : ℝ)) * L ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hL0]
        norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_right hPL.le hLpos.le
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hevent
  refine ⟨L0, ?_⟩
  intro L hL q _ hq χ ρ hχ hβ ht hz
  obtain ⟨hL1, hConstant, hLog, hPower⟩ := hL0 L hL
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hZ : 0 < Z := zero_lt_one.trans_le one_le_Z
  have hExp : 1 ≤ Real.exp (L ^ (3 / 4 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hLpos.le _)
  have hBt_le : Bt q ρ.im ≤ 8 * Z * (L ^ B * Real.exp (L ^ (3 / 4 : ℝ))) := by
    have hShift : |ρ.im| + 3 ≤ 4 * Real.exp (L ^ (3 / 4 : ℝ)) := by linarith
    unfold Bt
    calc
      _ ≤ 2 * L ^ B * (4 * Real.exp (L ^ (3 / 4 : ℝ))) * Z := by gcongr
      _ = _ := by ring
  have hlogBt : Real.log (Bt q ρ.im) ≤ 3 * D * L ^ (4 / 5 : ℝ) := by
    have h := Real.log_le_log (zero_lt_one.trans (one_lt_Bt (N := q) ρ.im)) hBt_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hLpos _).ne' (Real.exp_ne_zero _),
      Real.log_rpow hLpos, Real.log_exp] at h
    linarith only [h, hConstant, hLog, hPower]
  have hqPow : (q : ℝ) ^ e ≤ L ^ (1 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow hqpos.le hq he.le).trans_eq ?_
    rw [← Real.rpow_mul hLpos.le]
    congr 1
    dsimp [e]
    field_simp
  have hqWidth : (q : ℝ) ^ e ≤ 3 * D * L ^ (4 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    linarith only [hqPow.trans h, hPower, mul_nonneg hD.le (Real.rpow_nonneg hLpos.le (4 / 5 : ℝ))]
  have hlt : ∀ v : ℝ, 0 < v → v ≤ 3 * D * L ^ (4 / 5 : ℝ) →
      ε / L ^ (4 / 5 : ℝ) < c / v := by
    intro v hv hvc
    apply (div_lt_div_iff₀ (Real.rpow_pos_of_pos hLpos _) hv).mpr
    calc
      ε * v ≤ ε * (3 * D * L ^ (4 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hvc hε.le
      _ = (3 / 4) * (c * L ^ (4 / 5 : ℝ)) := by
        calc
          _ = 3 * (ε * D) * L ^ (4 / 5 : ℝ) := by ring
          _ = _ := by rw [hεD]; ring
      _ < c * L ^ (4 / 5 : ℝ) := by
        have hp : 0 < c * L ^ (4 / 5 : ℝ) := by positivity
        linarith
  have htWidth := hlt _ (Real.log_pos (one_lt_Bt (N := q) ρ.im)) hlogBt
  have hsWidth : ε / L ^ (4 / 5 : ℝ) < c * (q : ℝ) ^ (-e) := by
    rw [Real.rpow_neg hqpos.le, ← div_eq_mul_inv]
    exact hlt _ (Real.rpow_pos_of_pos hqpos e) hqWidth
  have hstrict := lt_min htWidth hsWidth
  have hβmax := hzero q χ hχ ρ hz
  linarith

/-- The principal-character part of the page 19 strip at restricted height.
The Riemann zeta bound gives the strip uniformly for all moduli. -/
theorem no_principal_zero_low_height {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q] (ρ : ℂ),
      1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 →
      |ρ.im| ≤ Real.exp (L ^ (3 / 4 : ℝ)) →
      (1 : DirichletCharacter ℂ q).LFunction ρ ≠ 0 := by
  obtain ⟨σ, hσ, hbox⟩ := ZetaNoZerosInBox 2
  have hE : 0 < E := EinIoo.1
  have hsmall :
      ∀ᶠ L : ℝ in atTop, L ^ (-(4 / 5 : ℝ)) < min (1 / 2) (1 - σ) / ε :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually
      (eventually_lt_nhds (div_pos (lt_min (by norm_num) (sub_pos.mpr hσ)) hε))
  have hlarge : ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 20 : ℝ)) < E / ε :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (eventually_lt_nhds (div_pos hE hε))
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hsmall.and hlarge))
  refine ⟨L0, ?_⟩
  intro L hL q _ ρ hre hlt him
  obtain ⟨hL1, hsm, hlg⟩ := hL0 L hL
  have hL0pos : 0 < L := zero_lt_one.trans_le hL1
  have hw : ε / L ^ (4 / 5 : ℝ) < min (1 / 2) (1 - σ) := by
    rw [Real.rpow_neg hL0pos.le] at hsm
    simpa only [div_eq_mul_inv, mul_comm] using (lt_div_iff₀ hε).mp hsm
  have hρpos : 0 < ρ.re := by linarith [hw.trans_le (min_le_left _ _)]
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at hlt
  change DirichletCharacter.LFunctionTrivChar q ρ ≠ 0
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hρ1]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    apply sub_ne_zero.mpr
    intro heq
    have hpn := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpn.one_lt
    have hnorm : ‖(p : ℂ) ^ (-ρ)‖ < 1 := by
      rw [norm_cpow_neg hpn.ne_zero]
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hρpos)
    rw [← heq, norm_one] at hnorm
    exact (lt_irrefl 1) hnorm
  · by_cases hlow : |ρ.im| ≤ 2
    · have hreσ : σ ≤ ρ.re := by linarith [hw.trans_le (min_le_right _ _)]
      simpa only [Complex.re_add_im] using hbox ρ.im hlow ρ.re hreσ
    · intro hz
      have hlogpos : 0 < Real.log |ρ.im| := Real.log_pos (by linarith)
      have hlog : Real.log |ρ.im| ≤ L ^ (3 / 4 : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (by linarith) him
      have hratio :
          L ^ (3 / 4 : ℝ) / L ^ (4 / 5 : ℝ) = L ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_sub hL0pos]
        norm_num
      have hltwidth : ε / L ^ (4 / 5 : ℝ) < E / Real.log |ρ.im| := by
        apply (div_lt_div_iff₀ (Real.rpow_pos_of_pos hL0pos _) hlogpos).mpr
        apply (div_lt_iff₀ (Real.rpow_pos_of_pos hL0pos _)).mp
        calc
          ε * Real.log |ρ.im| / L ^ (4 / 5 : ℝ) ≤
              ε * L ^ (3 / 4 : ℝ) / L ^ (4 / 5 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hε.le) (by positivity)
          _ = ε * L ^ (-(1 / 20 : ℝ)) := by rw [mul_div_assoc, hratio]
          _ < E := by simpa only [mul_comm] using (lt_div_iff₀ hε).mp hlg
      have hzero := ZeroInequalitySpec ρ hz ρ.re rfl ρ.im rfl (by linarith)
      linarith

/-- The small-modulus zero exclusion used on page 19 at restricted height.
This covers both principal and nonprincipal characters. -/
theorem no_small_modulus_zero_low_height {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ L ^ B → ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 →
      |ρ.im| ≤ Real.exp (L ^ (3 / 4 : ℝ)) → χ.LFunction ρ ≠ 0 := by
  obtain ⟨Lp, hp⟩ := no_principal_zero_low_height hε
  obtain ⟨Ln, hn⟩ := no_nonprincipal_zero_low_height hε hB
  refine ⟨max Lp Ln, ?_⟩
  intro L hL q _ hq χ ρ hre hlt him
  by_cases hχ : χ = 1
  · subst χ
    exact hp L ((le_max_left _ _).trans hL) q ρ hre hlt him
  · exact hn L ((le_max_right _ _).trans hL) q hq χ ρ hχ hre him


/-- The page 19 exceptional character is unique when both modulus and
height are at most exp of L to the power three quarters. -/
theorem low_height_exceptional_character_unique {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (L ^ (3 / 4 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        χ₁.LFunction ρ₁ = 0 → 1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 →
        |ρ₁.im| ≤ Real.exp (L ^ (3 / 4 : ℝ)) →
        χ₂.LFunction ρ₂ = 0 → 1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 →
        |ρ₂.im| ≤ Real.exp (L ^ (3 / 4 : ℝ)) → χ₁ = χ₂ := by
  obtain ⟨Lp, hp⟩ := no_principal_zero_low_height hε
  obtain ⟨c, c', hc, _, hregion⟩ := zero_free_region_all
  let D := c / (4 * ε)
  have hD : 0 < D := by dsimp [D]; positivity
  have hεD : ε * D = c / 4 := by dsimp [D]; field_simp
  have hconstant :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually_gt_atTop
      (Real.log (8 * Z) / D)
  have hpower : ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 20 : ℝ)) < D :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually (eventually_lt_nhds hD)
  obtain ⟨Ls, hs⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hconstant.and hpower))
  refine ⟨max Lp Ls, ?_⟩
  intro L hL q _ hq χ₁ χ₂ ρ₁ ρ₂ hz₁ hre₁ hlt₁ ht₁ hz₂ hre₂ hlt₂ ht₂
  have hf : ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), χ.LFunction ρ = 0 →
      1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 →
      |ρ.im| ≤ Real.exp (L ^ (3 / 4 : ℝ)) → χ ≠ 1 := by
    intro χ ρ hz hre hlt ht he
    subst χ
    exact hp L ((le_max_left _ _).trans hL) q ρ hre hlt ht hz
  have hχ₁ := hf χ₁ ρ₁ hz₁ hre₁ hlt₁ ht₁
  have hχ₂ := hf χ₂ ρ₂ hz₂ hre₂ hlt₂ ht₂
  obtain ⟨hL1, hCS, hPS⟩ := hs L ((le_max_right _ _).trans hL)
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hZpos : 0 < Z := zero_lt_one.trans_le one_le_Z
  have hcp : Real.log (8 * Z) ≤ D * L ^ (4 / 5 : ℝ) := by
    exact (by simpa only [mul_comm] using (div_lt_iff₀ hD).mp hCS : _ < _).le
  have hpw : L ^ (3 / 4 : ℝ) ≤ D * L ^ (4 / 5 : ℝ) := by
    have heq : L ^ (3 / 4 : ℝ) = L ^ (-(1 / 20 : ℝ)) * L ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right hPS.le (by positivity)
  have hwidth (t : ℝ) (ht : |t| ≤ Real.exp (L ^ (3 / 4 : ℝ))) :
      ε / L ^ (4 / 5 : ℝ) < c / Real.log (Bt q t) := by
    have hExp : 1 ≤ Real.exp (L ^ (3 / 4 : ℝ)) :=
      Real.one_le_exp (Real.rpow_nonneg hLpos.le _)
    have hBt_le : Bt q t ≤ 8 * Z * (Real.exp (L ^ (3 / 4 : ℝ))) ^ 2 := by
      have hShift : |t| + 3 ≤ 4 * Real.exp (L ^ (3 / 4 : ℝ)) := by linarith
      unfold Bt
      calc
        _ ≤ 2 * Real.exp (L ^ (3 / 4 : ℝ)) * (4 * Real.exp (L ^ (3 / 4 : ℝ))) * Z := by
          gcongr
        _ = _ := by ring
    have hlogBound : Real.log (Bt q t) ≤ 3 * D * L ^ (4 / 5 : ℝ) := by
      have h := Real.log_le_log (zero_lt_one.trans (one_lt_Bt (N := q) t)) hBt_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_exp] at h
      linarith
    apply (div_lt_div_iff₀ (Real.rpow_pos_of_pos hLpos _)
      (Real.log_pos (one_lt_Bt (N := q) t))).mpr
    calc
      ε * Real.log (Bt q t) ≤ ε * (3 * D * L ^ (4 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogBound hε.le
      _ = (3 / 4) * (c * L ^ (4 / 5 : ℝ)) := by
        rw [show ε * (3 * D * L ^ (4 / 5 : ℝ)) =
          3 * (ε * D) * L ^ (4 / 5 : ℝ) by ring, hεD]
        ring
      _ < c * L ^ (4 / 5 : ℝ) := by
        have hpos : 0 < c * L ^ (4 / 5 : ℝ) := by positivity
        linarith
  have hex (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hχ : χ ≠ 1)
      (hz : χ.LFunction ρ = 0) (hre : 1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re)
      (ht : |ρ.im| ≤ Real.exp (L ^ (3 / 4 : ℝ))) :
      1 - c / Real.log (Bt q 0) ≤ ρ.re ∧ |ρ.im| ≤ c' / Real.log (Bt q 0) := by
    rcases (hregion q χ hχ).1 ρ hz with hb | hb
    · have := hwidth ρ.im ht
      exfalso
      linarith
    · exact hb
  obtain ⟨hr₁, hi₁⟩ := hex χ₁ ρ₁ hχ₁ hz₁ hre₁ ht₁
  obtain ⟨hr₂, hi₂⟩ := hex χ₂ ρ₂ hχ₂ hz₂ hre₂ ht₂
  exact ((hregion q χ₁ hχ₁).2 χ₂ hχ₂ ρ₁ ρ₂ hz₁ hz₂ hr₁ hi₁ hr₂ hi₂).1

/-- Prachar Chapter VIII page 295 Satz 6.2 restricts zeros in the page 19
strip to the real nonprincipal exception when the modulus is at most exp of
L to power two fifths. Conditional on the stated Prachar region. -/
theorem prachar_near_one_zero_is_real
    (hPrachar : ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 → χ.LFunction ρ = 0 →
      ρ.re ≤ 1 - a / max (Real.log q)
        (Real.log (|ρ.im| + 3) ^ (3 / 4 : ℝ) *
          Real.log (Real.log (|ρ.im| + 3)) ^ (3 / 4 : ℝ)) ∨
      (ρ.im = 0 ∧ χ ≠ 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (L ^ (2 / 5 : ℝ)) →
      ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), χ.LFunction ρ = 0 →
      1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ Real.exp L →
      ρ.im = 0 ∧ χ ≠ 1 := by
  obtain ⟨a, ha, hp⟩ := hPrachar
  let D := a / (4 * ε)
  have hD : 0 < D := by dsimp [D]; positivity
  have hεD : ε * D = a / 4 := by dsimp [D]; field_simp
  have hmod : ∀ᶠ L : ℝ in atTop, L ^ (-(2 / 5 : ℝ)) < D :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually (eventually_lt_nhds hD)
  obtain ⟨Lq, hLq⟩ := eventually_atTop.mp hmod
  obtain ⟨Lt, hLt⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (3 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)).bound hD)
  refine ⟨max (max Lq Lt) 2, ?_⟩
  intro L hL q _ hq χ ρ hz hre hlt him
  have hCommon : max Lq Lt ≤ L := (le_max_left _ _).trans hL
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at hlt
  rcases hp q χ ρ hρ1 hz with h | ⟨ht, hχ⟩
  · exfalso
    let U := Real.log (|ρ.im| + 3)
    let W := max (Real.log q) (U ^ (3 / 4 : ℝ) * Real.log U ^ (3 / 4 : ℝ))
    have hArg : 0 < |ρ.im| + 3 := by positivity
    have hU1 : 1 < U := by
      apply (Real.lt_log_iff_exp_lt hArg).mpr
      linarith [Real.exp_one_lt_d9, abs_nonneg ρ.im]
    have hU0 : 0 < U := zero_lt_one.trans hU1
    have hU : U ≤ 2 * L := by
      have hexp : 3 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      have hargBound : |ρ.im| + 3 ≤ 2 * Real.exp L := by linarith
      have hlogarg := Real.log_le_log hArg hargBound
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hlogarg
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hqL := hLq L ((le_max_left _ _).trans hCommon)
    have hlogq : Real.log q ≤ D * L ^ (4 / 5 : ℝ) := calc
      _ ≤ Real.log (Real.exp (L ^ (2 / 5 : ℝ))) := Real.log_le_log hqpos hq
      _ = L ^ (-(2 / 5 : ℝ)) * L ^ (4 / 5 : ℝ) := by
        rw [Real.log_exp, ← Real.rpow_add hL0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hqL.le (by positivity)
    have h2L : 1 ≤ 2 * L := by linarith
    have htL := hLt (2 * L) (by linarith [((le_max_right _ _).trans hCommon : Lt ≤ L)])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h2L) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * L) _)] at htL
    have htc : U ^ (3 / 4 : ℝ) * Real.log U ^ (3 / 4 : ℝ) ≤
        2 * D * L ^ (4 / 5 : ℝ) := calc
      _ ≤ (2 * L) ^ (3 / 4 : ℝ) * Real.log (2 * L) ^ (3 / 4 : ℝ) := by
        exact mul_le_mul
          (Real.rpow_le_rpow hU0.le hU (by norm_num))
          (Real.rpow_le_rpow (Real.log_nonneg hU1.le) (Real.log_le_log hU0 hU) (by norm_num))
          (Real.rpow_nonneg (Real.log_nonneg hU1.le) _) (by positivity)
      _ ≤ (2 * L) ^ (3 / 4 : ℝ) * (D * (2 * L) ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left htL (by positivity)
      _ = D * (2 * L) ^ (4 / 5 : ℝ) := by
        rw [← mul_left_comm, ← Real.rpow_add (by positivity : 0 < 2 * L)]
        norm_num
      _ = D * ((2 : ℝ) ^ (4 / 5 : ℝ) * L ^ (4 / 5 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hL0.le]
      _ ≤ _ := by
        have h24 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (4 / 5 : ℝ) ≤ 1)
        rw [Real.rpow_one] at h24
        calc
          _ ≤ D * (2 * L ^ (4 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h24 (by positivity)) hD.le
          _ = _ := by ring
    have hW0 : 0 < W := lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos hU0 _) (Real.rpow_pos_of_pos (Real.log_pos hU1) _))
      (le_max_right _ _)
    have hW : W ≤ 2 * D * L ^ (4 / 5 : ℝ) := by
      apply max_le _ htc
      have hpos : 0 ≤ D * L ^ (4 / 5 : ℝ) := by positivity
      linarith
    have hwidth : ε / L ^ (4 / 5 : ℝ) < a / W := by
      apply (div_lt_div_iff₀ (Real.rpow_pos_of_pos hL0 _) hW0).mpr
      calc
        ε * W ≤ ε * (2 * D * L ^ (4 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hW hε.le
        _ = (a * L ^ (4 / 5 : ℝ)) / 2 := by
          rw [show ε * (2 * D * L ^ (4 / 5 : ℝ)) = 2 * (ε * D) * L ^ (4 / 5 : ℝ) by ring,
            hεD]
          ring
        _ < a * L ^ (4 / 5 : ℝ) := by
          have hpos : 0 < a * L ^ (4 / 5 : ℝ) := by positivity
          linarith
    change ρ.re ≤ 1 - a / W at h
    linarith
  · exact ⟨ht, hχ⟩

/-- The full-height small-modulus exclusion on P0069 page 19.
Prachar Chapter VIII page 295 Satz 6.2 reduces the problem to the real exception.
Siegel's bound clears the real exception at polynomially bounded moduli.
Conditional on the stated Prachar region. -/
theorem small_modulus_zero_exclusion_of_prachar
    (hPrachar : ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 → χ.LFunction ρ = 0 →
      ρ.re ≤ 1 - a / max (Real.log q)
        (Real.log (|ρ.im| + 3) ^ (3 / 4 : ℝ) *
          Real.log (Real.log (|ρ.im| + 3)) ^ (3 / 4 : ℝ)) ∨
      (ρ.im = 0 ∧ χ ≠ 1))
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ L ^ B → ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 →
      |ρ.im| ≤ Real.exp L → χ.LFunction ρ ≠ 0 := by
  obtain ⟨La, ha⟩ := prachar_near_one_zero_is_real hPrachar hε
  obtain ⟨Lr, hr⟩ := no_nonprincipal_zero_low_height hε hB
  obtain ⟨Lq, hLq⟩ := eventually_atTop.mp
    (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_left B).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨max (max La Lr) (max Lq 1), ?_⟩
  intro L hL q _ hq χ ρ hre hlt ht hz
  have hLq' := hLq L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 := zero_lt_one.trans_le hL1
  rw [Real.norm_of_nonneg (mul_nonneg hB.le (Real.log_nonneg hL1)),
    Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), one_mul] at hLq'
  have hqexp : (q : ℝ) ≤ Real.exp (L ^ (2 / 5 : ℝ)) := by
    refine hq.trans ?_
    rw [Real.rpow_def_of_pos hL0, mul_comm]
    exact Real.exp_le_exp.mpr hLq'
  have hLa : La ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLr : Lr ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  obtain ⟨hreal, hχ⟩ := ha L hLa q hqexp χ ρ hz hre hlt ht
  exact hr L hLr q hq χ ρ hχ hre (by simpa only [hreal, abs_zero] using (Real.exp_pos _).le) hz


/-- The Landau Page comparison for real nonprincipal zeros in the page 19
strip when the modulus is at most exp of L to power two fifths. -/
theorem moderate_modulus_real_exception_unique {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (L ^ (2 / 5 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁.LFunction ρ₁ = 0 → χ₂.LFunction ρ₂ = 0 →
        1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ₁.re → 1 - ε / L ^ (4 / 5 : ℝ) ≤ ρ₂.re →
        ρ₁.im = 0 → ρ₂.im = 0 → χ₁ = χ₂ := by
  obtain ⟨c, hc, _, hexc⟩ := one_exceptional
  let D := c / (4 * ε)
  have hD : 0 < D := by dsimp [D]; positivity
  have hεD : ε * D = c / 4 := by dsimp [D]; field_simp
  have hconstant :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually_gt_atTop
      (Real.log (6 * Z) / D)
  have hpower : ∀ᶠ L : ℝ in atTop, L ^ (-(2 / 5 : ℝ)) < D :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually (eventually_lt_nhds hD)
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℝ)).and (hconstant.and hpower))
  refine ⟨L0, ?_⟩
  intro L hL q _ hq χ₁ χ₂ ρ₁ ρ₂ hχ₁ hχ₂ hz₁ hz₂ hre₁ hre₂ him₁ him₂
  obtain ⟨hLpos, hCS, hPS⟩ := hL0 L hL
  have hZ : 0 < Z := zero_lt_one.trans_le one_le_Z
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcp : Real.log (6 * Z) ≤ D * L ^ (4 / 5 : ℝ) := by
    exact (by simpa only [mul_comm] using (div_lt_iff₀ hD).mp hCS : _ < _).le
  have hpw : L ^ (2 / 5 : ℝ) ≤ D * L ^ (4 / 5 : ℝ) := calc
    _ = L ^ (-(2 / 5 : ℝ)) * L ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hPS.le (by positivity)
  have hlogq := Real.log_le_log hqpos hq
  rw [Real.log_exp] at hlogq
  have hlogBt : Real.log (Bt q 0) ≤ 2 * D * L ^ (4 / 5 : ℝ) := by
    rw [show Bt q 0 = (6 * Z) * (q : ℝ) by simp [Bt]; ring,
      Real.log_mul (by positivity) hqpos.ne']
    linarith only [hcp, hpw, hlogq]
  have hBtpos : 0 < Real.log (Bt q 0) := Real.log_pos (one_lt_Bt (N := q) 0)
  have hwidth : ε / L ^ (4 / 5 : ℝ) ≤ c / Real.log (Bt q 0) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) hBtpos).mpr
    calc
      ε * Real.log (Bt q 0) ≤ ε * (2 * D * L ^ (4 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogBt hε.le
      _ = c * L ^ (4 / 5 : ℝ) / 2 := by
        rw [show ε * (2 * D * L ^ (4 / 5 : ℝ)) = 2 * (ε * D) * L ^ (4 / 5 : ℝ) by ring, hεD]
        ring
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  exact hexc q χ₁ χ₂ hχ₁ hχ₂ ρ₁ ρ₂ hz₁ hz₂ (by linarith)
    (by rw [him₁, abs_zero]; positivity) (by linarith)
    (by rw [him₂, abs_zero]; positivity)

end LeanLab.BHP1997.Task891

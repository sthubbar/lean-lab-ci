/-
Split unit for `leaf_nonmaximal_exceptional_summand_decay` of
LeanLab/Linnik/Decomp498a.lean. This file adds new declarations only: no existing
statement is edited, and the parent keeps its sorry.

Source: Gallagher 1975 Invent. Math. 29 p.131 display 14 and the paragraph after it,
"it follows by the method of [10, Section 7]", where [10] is Gallagher 1970 Invent. Math. 11
329-339, and there p.336 to 337 display 27, the Deuring-Heilbronn widening of the zero free
region 26 in the presence of an exceptional zero.

Route. In the nonmaximal case the character has two real zeros gamma < gamma' in the lab's
fixed strip of width exceptionalStrip. Display 27 of Gallagher 1970 forces every zero of
that character other than a zero in the strip to lie left of 1 - delta / log T, for a fixed
delta depending on the strip width. Then
1. the corrected coefficient splits as the uncorrected coefficient plus the exceptional main
   coefficient of gamma, because gamma is a zero;
2. the uncorrected single summand is bounded as in the nonexceptional case of display 14;
3. the exceptional main coefficient of gamma, with gamma left of 1 - delta / log T, has a
   window norm with the same exponential saving;
4. Minkowski's inequality on the window norm adds the two bounds.
Steps 1 and 4 and the case analysis are proved here; the three LEAF theorems carry the rest.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Linnik.Decomp498a
import LeanLab.ExceptionalSet.DeuringHeilbronnSplit1129

set_option maxHeartbeats 800000

namespace LeanLab.Linnik.Decomp486c

open Finset MeasureTheory Filter
open scoped Classical
open LeanLab.Linnik.Decomp466a LeanLab.Linnik.Decomp482a LeanLab.Linnik.Decomp482b
open LeanLab.Linnik.Decomp1532b (excSet)

/-- LEAF: Deuring-Heilbronn repulsion, Gallagher 1970 Invent. Math. 11 p.336 to 337 display 27.
Class: HARD.
Display 27 widens the zero free region 26 and is cited by Gallagher 1975 p.131 after display 14 as
"the method of [10, Section 7]" and "an even stronger bound". If a primitive L function of
conductor at most T has a zero in the rectangle of width exceptionalStrip over log T and
height T, then every other zero in that height range lies left of 1 - delta over log T, for
a fixed positive delta depending only on the strip width. In the source: a zero right of
1 - delta / log T with delta small is the exceptional zero 1 - delta of display 26, and
display 27 then pushes every other zero left of 1 - c2 log of e c1 over delta log T, which is
left of the strip once delta is small. -/
theorem leaf_deuring_heilbronn_other_zero :
    ∃ δ T₀ : ℝ, 0 < δ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)), χ.IsPrimitive → (q : ℝ) + 1 ≤ T →
        ∀ ρ₁ ρ₂ : ℂ, χ.LFunction ρ₁ = 0 → χ.LFunction ρ₂ = 0 → ρ₁ ≠ ρ₂ →
          |ρ₁.im| ≤ T → |ρ₂.im| ≤ T → 1 - exceptionalStrip / Real.log T ≤ ρ₂.re →
          ρ₁.re < 1 - δ / Real.log T := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hDH⟩ :=
    LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129.deuring_heilbronn_gallagher27_1129
  have hE : 0 < exceptionalStrip := LeanLab.Linnik.Decomp466a.exceptionalStrip_pos
  let D : ℝ := Real.exp 1 * c₁ * Real.exp (-(2 * exceptionalStrip / c₂))
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  let δ : ℝ := min (min c₁ exceptionalStrip) D / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min (lt_min hc₁ hE) hDpos) (by norm_num)
  have hδc₁ : δ < c₁ := by
    have h1 : min (min c₁ exceptionalStrip) D ≤ c₁ :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp [δ]
    linarith
  have hδE : δ < exceptionalStrip := by
    have h1 : min (min c₁ exceptionalStrip) D ≤ exceptionalStrip :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp [δ]
    linarith
  have hδD : δ < D := by
    have h1 : min (min c₁ exceptionalStrip) D ≤ D := min_le_right _ _
    dsimp [δ]
    linarith
  refine ⟨δ, max 2 (Real.exp exceptionalStrip + 1), hδpos, ?_⟩
  intro T hT q χ hp hq ρ₁ ρ₂ hz₁ hz₂ hne him₁ him₂ hlo₂
  have hT2 : 2 ≤ T := le_trans (le_max_left _ _) hT
  have hTexp : Real.exp exceptionalStrip < T := by
    have h := le_trans (le_max_right _ _) hT
    linarith
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith : 1 < T)
  have hEltlog : exceptionalStrip < Real.log T :=
    (Real.lt_log_iff_exp_lt hTpos).mpr hTexp
  let br := Classical.choose LeanLab.Linnik.Decomp1532b.page_real
  have hEbr : exceptionalStrip ≤ br := (min_le_right _ _).trans (min_le_left _ _)
  have hpage := (Classical.choose_spec LeanLab.Linnik.Decomp1532b.page_real).2
  have hxE : (⟨q, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) ∈
      LeanLab.Linnik.Decomp1532b.excSet exceptionalStrip T := by
    refine ⟨?_, hp, ρ₂, hz₂, hlo₂, him₂⟩
    simpa using hq
  have hxbr := LeanLab.Linnik.Decomp1532b.excSet_mono hEbr hT2 hxE
  have him₂0 : ρ₂.im = 0 := by
    refine (hpage T hT2 ⟨q, χ⟩ hxbr).2 ρ₂ hz₂ ?_ him₂
    have hdiv : exceptionalStrip / Real.log T ≤ br / Real.log T :=
      div_le_div_of_nonneg_right hEbr hlogT.le
    linarith
  have hρ₂eq : ρ₂ = ((ρ₂.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him₂0]
  have hχne : χ ≠ 1 := by
    intro hχ1
    have hq0 : q = 0 := by
      have h := hp
      rw [DirichletCharacter.IsPrimitive, hχ1, DirichletCharacter.conductor_one] at h
      omega
    subst q
    have hz2' : riemannZeta ρ₂ = 0 := by
      simpa [DirichletCharacter.LFunction_modOne_eq] using hz₂
    have hβz : riemannZeta (ρ₂.re : ℂ) = 0 := by
      rw [← hρ₂eq]
      exact hz2'
    have hβpos : 0 < ρ₂.re := by
      have h1 : exceptionalStrip / Real.log T < 1 := (div_lt_one hlogT).mpr hEltlog
      linarith
    have hβlt1 : ρ₂.re < 1 := by
      by_contra hge
      push_neg at hge
      exact riemannZeta_ne_zero_of_one_le_re (s := ((ρ₂.re : ℝ) : ℂ))
        (by simpa using hge) hβz
    have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hβpos hβlt1).2
    simp [hβz] at hneg
  by_contra hcon
  push_neg at hcon
  have hρ₁E : 1 - exceptionalStrip / Real.log T ≤ ρ₁.re := by
    have hdiv : δ / Real.log T ≤ exceptionalStrip / Real.log T :=
      div_le_div_of_nonneg_right (le_of_lt hδE) hlogT.le
    linarith
  have hx₁E : (⟨q, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) ∈
      LeanLab.Linnik.Decomp1532b.excSet exceptionalStrip T := by
    refine ⟨?_, hp, ρ₁, hz₁, hρ₁E, him₁⟩
    simpa using hq
  have hx₁br := LeanLab.Linnik.Decomp1532b.excSet_mono hEbr hT2 hx₁E
  have him₁0 : ρ₁.im = 0 := by
    refine (hpage T hT2 ⟨q, χ⟩ hx₁br).2 ρ₁ hz₁ ?_ him₁
    have hdiv : exceptionalStrip / Real.log T ≤ br / Real.log T :=
      div_le_div_of_nonneg_right hEbr hlogT.le
    linarith
  have hρ₁eq : ρ₁ = ((ρ₁.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him₁0]
  set β₁ : ℝ := ρ₁.re with hβ₁def
  set β₂ : ℝ := ρ₂.re with hβ₂def
  have hρ₁eq' : ρ₁ = (β₁ : ℂ) := hρ₁eq
  have hρ₂eq' : ρ₂ = (β₂ : ℂ) := hρ₂eq
  have hβ₁ge : 1 - δ / Real.log T ≤ β₁ := hcon
  have hβne : β₁ ≠ β₂ := by
    intro hb
    apply hne
    rw [hρ₁eq', hρ₂eq', hb]
  have hz₁' : χ.LFunction (β₁ : ℂ) = 0 := by
    rw [← hρ₁eq']
    exact hz₁
  have hβ₁lt1 : β₁ < 1 := by
    by_contra hge
    push_neg at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne)
      (by simpa using hge) hz₁'
  have hβ₁c₁ : 1 - c₁ / Real.log T < β₁ := by
    have hlt : δ / Real.log T < c₁ / Real.log T :=
      div_lt_div_of_pos_right hδc₁ hlogT
    linarith
  have hDHres := hDH T hT2 (q + 1) (inferInstance : NeZero (q + 1)) χ β₁
    (by simpa using hq) hp hχne hβ₁c₁ hβ₁lt1 hz₁'
  have hbound : ρ₂.re ≤ 1 - c₂ / Real.log T *
      Real.log (Real.exp 1 * c₁ / ((1 - β₁) * Real.log T)) := by
    refine hDHres.2 (q + 1) (inferInstance : NeZero (q + 1)) χ (by simpa using hq) hp
      ρ₂ hz₂ him₂ ?_
    intro hexc
    have h2 : ρ₂ = (β₁ : ℂ) := hexc.2.2
    exact hne (hρ₁eq'.trans h2.symm)
  have hden_le : (1 - β₁) * Real.log T ≤ D := by
    have h1 : 1 - β₁ ≤ δ / Real.log T := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hlogT.le
    have h2 : (δ / Real.log T) * Real.log T = δ := div_mul_cancel₀ δ hlogT.ne'
    rw [h2] at hmul
    exact hmul.trans (le_of_lt hδD)
  have hdenpos : 0 < (1 - β₁) * Real.log T := mul_pos (by linarith) hlogT
  have hApos : 0 < Real.exp 1 * c₁ := by positivity
  have hratio : Real.exp 1 * c₁ / D = Real.exp (2 * exceptionalStrip / c₂) := by
    dsimp [D]
    have hAne : (Real.exp 1 * c₁) ≠ 0 := ne_of_gt hApos
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hAne, one_mul]
    rw [Real.exp_neg, inv_inv]
  have hge_ratio : Real.exp (2 * exceptionalStrip / c₂) ≤
      Real.exp 1 * c₁ / ((1 - β₁) * Real.log T) := by
    rw [← hratio]
    exact div_le_div_of_nonneg_left hApos.le hdenpos hden_le
  have hlog_low : 2 * exceptionalStrip / c₂ ≤
      Real.log (Real.exp 1 * c₁ / ((1 - β₁) * Real.log T)) := by
    have hle := Real.log_le_log (Real.exp_pos (2 * exceptionalStrip / c₂)) hge_ratio
    simpa using hle
  have hlog_gt : exceptionalStrip <
      c₂ * Real.log (Real.exp 1 * c₁ / ((1 - β₁) * Real.log T)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_low hc₂.le
    have h2 : c₂ * (2 * exceptionalStrip / c₂) = 2 * exceptionalStrip := by
      field_simp
    rw [h2] at hmul
    linarith
  have hbound' : ρ₂.re ≤ 1 -
      (c₂ * Real.log (Real.exp 1 * c₁ / ((1 - β₁) * Real.log T))) / Real.log T := by
    have h := hbound
    rw [div_mul_eq_mul_div] at h
    exact h
  have hlt : 1 - (c₂ * Real.log (Real.exp 1 * c₁ / ((1 - β₁) * Real.log T))) /
        Real.log T < 1 - exceptionalStrip / Real.log T := by
    have hdiv : exceptionalStrip / Real.log T <
        (c₂ * Real.log (Real.exp 1 * c₁ / ((1 - β₁) * Real.log T))) / Real.log T :=
      div_lt_div_of_pos_right hlog_gt hlogT
    linarith
  linarith

private lemma nmx_sigma_fst {k q : ℕ} {ψ : DirichletCharacter ℂ (k + 1)}
    {χ : DirichletCharacter ℂ (q + 1)}
    (h : (⟨k, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) = ⟨q, χ⟩) : k = q := by
  cases h
  rfl

private lemma nmx_sigma_lf {k q : ℕ} {ψ : DirichletCharacter ℂ (k + 1)}
    {χ : DirichletCharacter ℂ (q + 1)}
    (h : (⟨k, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) = ⟨q, χ⟩) (ρ : ℂ) :
    ψ.LFunction ρ = χ.LFunction ρ := by
  cases h
  rfl

private lemma nmx_sigma_char {q : ℕ} {ψ χ : DirichletCharacter ℂ (q + 1)}
    (h : (⟨q, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) = ⟨q, χ⟩) : ψ = χ := by
  cases h
  rfl

/-- LEAF: single summand of the nonexceptional case, Gallagher 1975 p.131 display 14.
Class: MEDIUM.
Gallagher 1975 Invent. Math. 29 p.131 display 14. For a primitive character of conductor at most P = N^θ carrying a real zero in the fixed
strip at height T = P^5, and with no zero right of 1 - delta / log T up to height T, the
uncorrected single summand of display 14 is at most C exp of minus c over theta times
sqrt N over log N. Intended proof: by `Decomp1532b.page_subsingleton` at the strip width,
no other primitive character of conductor at most T has a zero in the strip, so the gap
hypothesis of `ExplicitFormula.mean_decay_nonexceptional` holds at width min delta
exceptionalStrip for every conductor at most P; take the single summand of that proved sum. -/
theorem leaf_single_summand_nonexceptional (δ : ℝ) (hδ : 0 < δ) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) (γ : ℝ),
          χ.IsPrimitive → (q : ℝ) + 1 ≤ (N : ℝ) ^ θ → χ.LFunction (γ : ℂ) = 0 →
          1 - exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5) ≤ γ →
          (∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≤ ((N : ℝ) ^ θ) ^ 5 →
            ρ.re < 1 - δ / Real.log (((N : ℝ) ^ θ) ^ 5)) →
          Real.pi / (2 * gallagherLength N θ) *
              Real.sqrt (∑ m ∈ range (N + 1 + gallagherLength N θ),
                ‖LeanLab.PNTPort.Gallagher.win (correctedCoefficient χ 0 0) (N + 1)
                  (gallagherLength N θ) m‖ ^ 2)
            ≤ C * Real.exp (-c / θ) * (Real.sqrt N / Real.log N) := by

  classical
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hWb⟩ := LeanLab.Linnik.ExplicitFormula.window_corr_bound
  obtain ⟨c₂, C₂, θ₂, hc₂, hC₂, hθ₂, hZb⟩ :=
    LeanLab.Linnik.ExplicitFormula.zero_sum_density_layer δ hδ
  refine ⟨c₂, 4 * Real.pi * C₁ * (C₂ + 2) + 1, min (min θ₁ θ₂) (1 / 11), hc₂,
    by positivity, lt_min (lt_min hθ₁ hθ₂) (by norm_num),
    (min_le_right _ _).trans (by norm_num), ?_⟩
  intro θ hθ hθle
  have hθa : θ ≤ θ₁ := hθle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθb : θ ≤ θ₂ := hθle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθc : θ ≤ 1 / 11 := hθle.trans (min_le_right _ _)
  obtain ⟨NW, hNW⟩ := hWb θ hθ hθa
  obtain ⟨NZ, hNZ⟩ := hZb θ hθ hθb
  refine ⟨max (max NW NZ) (max 4 ⌈Real.exp (c₂ / θ ^ 2)⌉₊), ?_⟩
  intro N hN q χ γ hp hq hz hlo hgap
  have hNW' : NW ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNZ' : NZ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : (4 : ℝ) ≤ N := by
    have : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    exact_mod_cast this
  have hNe : Real.exp (c₂ / θ ^ 2) ≤ N := by
    have : ⌈Real.exp (c₂ / θ ^ 2)⌉₊ ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlogc : c₂ / θ ^ 2 ≤ Real.log N := (Real.le_log_iff_exp_le hN0).mpr hNe
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  set P := (N : ℝ) ^ θ with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 hθ.le
  have hP0 : 0 < P := by linarith
  have hPs : P ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsN : 2 ≤ Real.sqrt N := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN4
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hx : 1 ≤ (N : ℝ) / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  set X := (N : ℝ) / P ^ 8 with hXdef
  have hP11 : P ^ 11 ≤ N := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * ((11 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
      _ = N := Real.rpow_one _
  have hX3 : P ^ 3 ≤ X := by
    rw [hXdef, le_div_iff₀ (by positivity)]
    calc P ^ 3 * P ^ 8 = P ^ 11 := by ring
      _ ≤ (N : ℝ) := hP11
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX3
  have hXinv : X⁻¹ ≤ P⁻¹ ^ 3 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hX3
  have hPe : P⁻¹ ≤ Real.exp (-c₂ / θ) := by
    rw [hPdef, Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hc : c₂ / θ ≤ Real.log N * θ := by
      have h1 : c₂ / θ = θ * (c₂ / θ ^ 2) := by field_simp
      rw [h1, mul_comm (Real.log N)]
      exact mul_le_mul_of_nonneg_left hlogc hθ.le
    rw [neg_div]; linarith
  have hL1 : 1 ≤ gallagherLength N θ := by
    rw [gallagherLength]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr (by linarith)))
  have hqfloor : q < ⌊P⌋₊ := by
    have h1 : q + 1 ≤ ⌊P⌋₊ := (Nat.le_floor_iff hP0.le).mpr (by push_cast; exact hq)
    omega
  set W : ℝ := ∑ ρ ∈ LeanLab.Linnik.ExplicitFormula.zerosTo χ (P ^ 10),
      (LeanLab.Linnik.ExplicitFormula.mult χ ρ : ℝ) * X ^ (ρ.re - 1) + P⁻¹ ^ 3 with hWdef
  have hW0 : 0 ≤ W := by
    rw [hWdef]
    exact add_nonneg (sum_nonneg fun ρ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hX0.le _)) (by positivity)
  have hB0 : 0 ≤ C₁ * ((N : ℝ) / P) / Real.log N * W := by
    have h1 : (0 : ℝ) ≤ C₁ * ((N : ℝ) / P) / Real.log N := by positivity
    exact mul_nonneg h1 hW0
  have hwin : ∀ a b : ℕ, b ≤ a → a ≤ N → ((a : ℝ) - b) ≤ (N : ℝ) / (2 * P) →
      ‖∑ n ∈ Ioc b a, LeanLab.Linnik.ExplicitFormula.corrCoef χ 0 0 n‖ ≤
        C₁ * ((N : ℝ) / P) / Real.log N * W := by
    intro a b hba haN hab
    have hk0 : ¬ (q + 1 = 0) := by omega
    have h := hNW N hNW' q hqfloor χ hp 0 0 (fun hc => absurd hc.1 hk0) a b hba (by omega) hab
    simpa [hk0, W] using h
  have hsqb := LeanLab.Linnik.ExplicitFormula.asm_win_sq_sum_le
    (LeanLab.Linnik.ExplicitFormula.corrCoef χ 0 0)
    (LeanLab.Linnik.ExplicitFormula.asm_corrCoef_zero χ 0 0) N (gallagherLength N θ) hL1 hB0
    (fun b a hba haN hab => by
      apply hwin a b hba haN
      rw [← Nat.cast_sub hba]
      calc ((a - b : ℕ) : ℝ) ≤ ((gallagherLength N θ : ℕ) : ℝ) := by exact_mod_cast hab
        _ ≤ _ := Nat.floor_le (by positivity))
  have hfac := LeanLab.Linnik.ExplicitFormula.asm_norm_factor_le hN4 hP1 hx
  have hD : 0 ≤ C₁ * W / Real.log N := by
    exact div_nonneg (mul_nonneg hC₁ hW0) hlog.le
  have hstep : Real.pi / (2 * (gallagherLength N θ : ℝ)) *
      Real.sqrt (∑ m ∈ range (N + 1 + gallagherLength N θ),
        ‖LeanLab.PNTPort.Gallagher.win (LeanLab.Linnik.ExplicitFormula.corrCoef χ 0 0)
          (N + 1) (gallagherLength N θ) m‖ ^ 2)
      ≤ 4 * Real.pi * Real.sqrt N * (C₁ * W / Real.log N) := by
    calc Real.pi / (2 * (gallagherLength N θ : ℝ)) *
        Real.sqrt (∑ m ∈ range (N + 1 + gallagherLength N θ),
          ‖LeanLab.PNTPort.Gallagher.win (LeanLab.Linnik.ExplicitFormula.corrCoef χ 0 0)
            (N + 1) (gallagherLength N θ) m‖ ^ 2)
        ≤ Real.pi / (2 * (gallagherLength N θ : ℝ)) *
            Real.sqrt (((N : ℝ) + 1 + (gallagherLength N θ : ℝ)) *
              (C₁ * ((N : ℝ) / P) / Real.log N * W) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsqb) (by positivity)
      _ = (Real.pi / (2 * (gallagherLength N θ : ℝ)) *
              Real.sqrt ((N : ℝ) + 1 + (gallagherLength N θ : ℝ)) * ((N : ℝ) / P)) *
            (C₁ * W / Real.log N) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]
          ring
      _ ≤ (4 * Real.pi * Real.sqrt N) * (C₁ * W / Real.log N) :=
          mul_le_mul_of_nonneg_right hfac hD
      _ = 4 * Real.pi * Real.sqrt N * (C₁ * W / Real.log N) := by ring
  -- bound the weight
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k ψ =>
    if (⟨k, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) = ⟨q, χ⟩
      then (LeanLab.Linnik.ExplicitFormula.zerosTo ψ (P ^ 10)).filter (fun ρ => 0 < ρ.re) else ∅
  have hS : ∀ k ψ ρ, ρ ∈ S k ψ → ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ P ^ 10 ∧ (|ρ.im| ≤ P ^ 5 → ρ.re < 1 - δ / Real.log (P ^ 5)) := by
    intro k ψ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hc
    · obtain ⟨hρz, hre⟩ := mem_filter.mp hρ
      obtain ⟨⟨hz', _, hne⟩, him⟩ := LeanLab.Linnik.ExplicitFormula.asm_mem_zerosTo hρz
      refine ⟨hz', hre, ?_, him, fun h5 => ?_⟩
      · by_contra h1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne)
          (not_lt.mp h1) hz'
      · exact hgap ρ (by rw [← nmx_sigma_lf hc ρ]; exact hz') h5
    · simp at hρ
  have hZs := hNZ N hNZ' S hS
  have hZeq : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        ∑ ρ ∈ S k ψ, (LeanLab.Linnik.ExplicitFormula.mult ψ ρ : ℝ) * X ^ (ρ.re - 1)
      = ∑ ρ ∈ (LeanLab.Linnik.ExplicitFormula.zerosTo χ (P ^ 10)).filter (fun ρ => 0 < ρ.re),
          (LeanLab.Linnik.ExplicitFormula.mult χ ρ : ℝ) * X ^ (ρ.re - 1) := by
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single χ]
      · simp only [S]
        simp
      · intro ψ hψm hne
        have hnx : ¬ ((⟨q, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) = ⟨q, χ⟩) := by
          intro hh
          exact hne (nmx_sigma_char hh)
        simp only [S]
        rw [if_neg hnx]
        simp
      · intro hqnot
        exact absurd (mem_filter.mpr ⟨mem_univ χ, hp⟩) hqnot
    · intro k hk hne
      refine Finset.sum_eq_zero fun ψ _ => ?_
      have hnx : ¬ ((⟨k, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ (n + 1)) = ⟨q, χ⟩) := by
        intro hh
        exact hne (nmx_sigma_fst hh)
      simp only [S]
      rw [if_neg hnx]
      simp
    · intro hqnot
      exact absurd (mem_range.mpr hqfloor) hqnot
  rw [hZeq] at hZs
  have hZsplit := LeanLab.Linnik.ExplicitFormula.asm_zsum_split hp (P ^ 10) X hX0
    (fun ρ => (LeanLab.Linnik.ExplicitFormula.mult χ ρ : ℝ))
    (fun ρ => Nat.cast_nonneg _) (fun ρ => le_rfl)
  have hPinv1 : P⁻¹ ≤ 1 := by
    have h := inv_anti₀ (show (0 : ℝ) < 1 by norm_num) hP1
    simpa using h
  have hP3 : P⁻¹ ^ 3 ≤ Real.exp (-c₂ / θ) := by
    calc P⁻¹ ^ 3 ≤ P⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) hPinv1 (by norm_num)
      _ = P⁻¹ := pow_one _
      _ ≤ Real.exp (-c₂ / θ) := hPe
  have hXinv' : X⁻¹ ≤ Real.exp (-c₂ / θ) := hXinv.trans hP3
  have hWle : W ≤ (C₂ + 2) * Real.exp (-c₂ / θ) := by
    have h1 : (∑ ρ ∈ LeanLab.Linnik.ExplicitFormula.zerosTo χ (P ^ 10),
        (LeanLab.Linnik.ExplicitFormula.mult χ ρ : ℝ) * X ^ (ρ.re - 1)) ≤
        C₂ * Real.exp (-c₂ / θ) + Real.exp (-c₂ / θ) := by
      linarith [hZsplit, hZs, hXinv']
    rw [hWdef]
    linarith [h1, hP3]
  have hE : 0 ≤ Real.exp (-c₂ / θ) * (Real.sqrt N / Real.log N) := by positivity
  have hstep2 : 4 * Real.pi * Real.sqrt N * (C₁ * W / Real.log N) ≤
      4 * Real.pi * C₁ * (C₂ + 2) * (Real.exp (-c₂ / θ) * (Real.sqrt N / Real.log N)) := by
    have hD1 : 0 ≤ 4 * Real.pi * Real.sqrt N * (C₁ / Real.log N) := by positivity
    calc 4 * Real.pi * Real.sqrt N * (C₁ * W / Real.log N)
        = (4 * Real.pi * Real.sqrt N * (C₁ / Real.log N)) * W := by ring
      _ ≤ (4 * Real.pi * Real.sqrt N * (C₁ / Real.log N)) * ((C₂ + 2) * Real.exp (-c₂ / θ)) :=
          mul_le_mul_of_nonneg_left hWle hD1
      _ = 4 * Real.pi * C₁ * (C₂ + 2) * (Real.exp (-c₂ / θ) * (Real.sqrt N / Real.log N)) := by
          ring
  refine (hstep.trans hstep2).trans ?_
  calc 4 * Real.pi * C₁ * (C₂ + 2) * (Real.exp (-c₂ / θ) * (Real.sqrt N / Real.log N))
      ≤ (4 * Real.pi * C₁ * (C₂ + 2) + 1) *
          (Real.exp (-c₂ / θ) * (Real.sqrt N / Real.log N)) :=
        mul_le_mul_of_nonneg_right (by linarith) hE
    _ = _ := by ring

private lemma nmx_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hy
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

private lemma nmx_sum_le_card_mul {s : Finset ℕ} {g : ℕ → ℝ} {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ n ∈ s, g n ≤ B) : ∑ n ∈ s, g n ≤ (s.card : ℝ) * B := by
  calc ∑ n ∈ s, g n ≤ ∑ _n ∈ s, B := sum_le_sum h
    _ = (s.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]

private lemma nmx_rpow_neg_log_le {a : ℝ} (ha : 0 < a) {K : ℝ} (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, M ≤ x → x ^ (-a) * Real.log x ≤ K := by
  have hA : 0 < 2 / (a * K) := by positivity
  refine ⟨max 1 ((2 / (a * K)) ^ (2 / a)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hM : (2 / (a * K)) ^ (2 / a) ≤ x := le_trans (le_max_right _ _) hx
  have hlog : Real.log x ≤ x ^ (a / 2) / (a / 2) := Real.log_le_rpow_div hx0.le (by linarith)
  have hxpow : 2 / (a * K) ≤ x ^ (a / 2) := by
    have h1 : ((2 / (a * K)) ^ (2 / a)) ^ (a / 2) ≤ x ^ (a / 2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) hM (by linarith)
    rw [← Real.rpow_mul hA.le, show (2 / a) * (a / 2) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hx1' : x ^ (-a) * x ^ (a / 2) = x ^ (-(a / 2)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc x ^ (-a) * Real.log x ≤ x ^ (-a) * (x ^ (a / 2) / (a / 2)) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = (x ^ (-a) * x ^ (a / 2)) / (a / 2) := by ring
    _ = x ^ (-(a / 2)) / (a / 2) := by rw [hx1']
    _ = (2 / a) / x ^ (a / 2) := by
        rw [Real.rpow_neg hx0.le]
        field_simp
    _ ≤ K := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
        calc 2 / a = K * (2 / (a * K)) := by field_simp
          _ ≤ K * x ^ (a / 2) := mul_le_mul_of_nonneg_left hxpow hK.le

/-- LEAF: window bound for the main polynomial T tilde, Gallagher 1975 p.131 after display 14.
Class: MEDIUM.
Gallagher 1975 Invent. Math. 29 p.131, the bound on T tilde of a real zero with the saving of
display 14. If gamma lies left of 1 - delta / log T with
T = P^5 and P = N^θ, the Gallagher window norm of the coefficients m^(gamma - 1) / log m,
1 < m, is at most C exp of minus c over theta times sqrt N over log N. Elementary: windows
inside m at least sqrt N have terms at most exp of minus delta over 10 theta, and the
windows meeting m below sqrt N number at most sqrt N + L and cost N^(-θ/2) log N relatively. -/
theorem leaf_exceptional_main_window (δ : ℝ) (hδ : 0 < δ) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ γ : ℝ, γ < 1 - δ / Real.log (((N : ℝ) ^ θ) ^ 5) →
          Real.pi / (2 * gallagherLength N θ) *
              Real.sqrt (∑ m ∈ range (N + 1 + gallagherLength N θ),
                ‖LeanLab.PNTPort.Gallagher.win
                  (fun m : ℕ => if 1 < m then (((m : ℝ) ^ (γ - 1) / Real.log m : ℝ) : ℂ) else 0)
                  (N + 1) (gallagherLength N θ) m‖ ^ 2)
            ≤ C * Real.exp (-c / θ) * (Real.sqrt N / Real.log N) := by

  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnorm : ∀ x : ℝ, ‖((x : ℝ) : ℂ)‖ = |x| := fun x => by simp
  refine ⟨δ / 10, 2 * Real.pi + Real.pi / (2 * Real.log 2) + Real.pi / Real.log 2 + 1, 1 / 2,
    by positivity, by positivity, by norm_num, le_rfl, ?_⟩
  intro θ hθ hθle
  obtain ⟨M₁, hM₁pos, hM₁⟩ :=
    nmx_rpow_neg_log_le (a := θ / 2) (by linarith)
      (K := 2 * Real.log 2 / Real.pi * Real.exp (-(δ / 10) / θ)) (by positivity)
  obtain ⟨M₂, hM₂pos, hM₂⟩ :=
    nmx_rpow_neg_log_le (a := 1 / 4) (by norm_num)
      (K := Real.log 2 / Real.pi * Real.exp (-(δ / 10) / θ)) (by positivity)
  refine ⟨max (max ⌈M₁⌉₊ ⌈M₂⌉₊) 16, ?_⟩
  intro N hN γ hγ
  have hN1 : ⌈M₁⌉₊ ≤ N :=
    (le_max_left ⌈M₁⌉₊ ⌈M₂⌉₊).trans ((le_max_left (max ⌈M₁⌉₊ ⌈M₂⌉₊) 16).trans hN)
  have hN2 : ⌈M₂⌉₊ ≤ N :=
    (le_max_right ⌈M₁⌉₊ ⌈M₂⌉₊).trans ((le_max_left (max ⌈M₁⌉₊ ⌈M₂⌉₊) 16).trans hN)
  have hN16 : 16 ≤ N := (le_max_right (max ⌈M₁⌉₊ ⌈M₂⌉₊) 16).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hM1N : M₁ ≤ (N : ℝ) := le_trans (Nat.le_ceil M₁) (by exact_mod_cast hN1)
  have hM2N : M₂ ≤ (N : ℝ) := le_trans (Nat.le_ceil M₂) (by exact_mod_cast hN2)
  -- the two asymptotic inputs
  have hfactA : Real.pi / (2 * Real.log 2) * ((N : ℝ) ^ (-(θ / 2)) * Real.log N)
      ≤ Real.exp (-(δ / 10) / θ) := by
    calc Real.pi / (2 * Real.log 2) * ((N : ℝ) ^ (-(θ / 2)) * Real.log N)
        ≤ Real.pi / (2 * Real.log 2) * (2 * Real.log 2 / Real.pi * Real.exp (-(δ / 10) / θ)) :=
          mul_le_mul_of_nonneg_left (hM₁ N hM1N) (by positivity)
      _ = Real.exp (-(δ / 10) / θ) := by field_simp
  have hfactB : Real.pi / Real.log 2 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log N)
      ≤ Real.exp (-(δ / 10) / θ) := by
    calc Real.pi / Real.log 2 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log N)
        ≤ Real.pi / Real.log 2 * (Real.log 2 / Real.pi * Real.exp (-(δ / 10) / θ)) :=
          mul_le_mul_of_nonneg_left (hM₂ N hM2N) (by positivity)
      _ = Real.exp (-(δ / 10) / θ) := by field_simp
  -- basic facts about P and L
  set P : ℝ := (N : ℝ) ^ θ with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) hθ.le
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hsN4 : (4 : ℝ) ≤ Real.sqrt N := by
    have h : Real.sqrt 16 ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hN16)
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h
  have hPs : P ≤ Real.sqrt N := by
    rw [hPdef, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθle
  have hx2 : 2 ≤ (N : ℝ) / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
    nlinarith [hsN4, hPs, hsq]
  set L : ℕ := gallagherLength N θ with hLdef
  have hx1' : (1 : ℝ) ≤ (N : ℝ) / (2 * P) := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, gallagherLength]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr hx1'))
  have hLup : (L : ℝ) ≤ (N : ℝ) / (2 * P) := by
    rw [hLdef, gallagherLength]
    exact Nat.floor_le (by linarith)
  have hLlow : (N : ℝ) / (4 * P) ≤ (L : ℝ) := by
    have h1 : (N : ℝ) / (2 * P) < (L : ℝ) + 1 := by
      rw [hLdef, gallagherLength]
      exact Nat.lt_floor_add_one _
    have hx4 : ((N : ℝ) / (2 * P)) / 2 = (N : ℝ) / (4 * P) := by
      rw [div_div]
      ring_nf
    rw [← hx4]
    linarith
  -- the coefficient sequence
  set f : ℕ → ℂ := fun m => if 1 < m then (((m : ℝ) ^ (γ - 1) / Real.log m : ℝ) : ℂ) else 0
    with hfdef
  have hf0 : f 0 = 0 := by simp [hfdef]
  have hγ1 : γ - 1 < -(δ / (5 * θ * Real.log N)) := by
    have h := hγ
    have hlogTeq : Real.log (((N : ℝ) ^ θ) ^ 5) = 5 * θ * Real.log N := by
      rw [Real.log_pow, Real.log_rpow hNpos]
      ring
    rw [hlogTeq] at h
    have hpos : 0 < 5 * θ * Real.log N := by positivity
    have hd : 0 < δ / (5 * θ * Real.log N) := div_pos hδ hpos
    linarith
  -- uniform pointwise bound
  have hfa : ∀ n : ℕ, ‖f n‖ ≤ 1 / Real.log 2 := by
    intro n
    show ‖(if 1 < n then (((n : ℝ) ^ (γ - 1) / Real.log n : ℝ) : ℂ) else 0)‖ ≤ 1 / Real.log 2
    by_cases hn : 1 < n
    · rw [if_pos hn, hnorm]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hn)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hden : 0 < δ / (5 * θ * Real.log N) := by positivity
      have hrp : (n : ℝ) ^ (γ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have hrp0 : (0 : ℝ) ≤ (n : ℝ) ^ (γ - 1) := Real.rpow_nonneg (by positivity) _
      rw [abs_of_nonneg (div_nonneg hrp0 hlogn.le)]
      exact div_le_div₀ (by norm_num) hrp hlog2 (Real.log_le_log (by norm_num) hn2)
    · rw [if_neg hn, norm_zero]
      exact div_nonneg zero_le_one hlog2.le
  -- bound in the good range
  have hfb : ∀ n : ℕ, Real.sqrt N ≤ (n : ℝ) →
      ‖f n‖ ≤ 2 * Real.exp (-(δ / 10) / θ) / Real.log N := by
    intro n hn
    show ‖(if 1 < n then (((n : ℝ) ^ (γ - 1) / Real.log n : ℝ) : ℂ) else 0)‖
      ≤ 2 * Real.exp (-(δ / 10) / θ) / Real.log N
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := le_trans hsN4 hn
    have hn1 : 1 < n := by exact_mod_cast (by linarith : (1 : ℝ) < (n : ℝ))
    rw [if_pos hn1, hnorm]
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hrp0 : (0 : ℝ) ≤ (n : ℝ) ^ (γ - 1) := Real.rpow_nonneg (by positivity) _
    have hlogn2 : (1 / 2) * Real.log N ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (Real.sqrt N) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn
      rw [Real.log_sqrt hNpos.le] at h1
      linarith
    have hlognpos : 0 < (1 / 2) * Real.log N := by linarith
    have hexp : (n : ℝ) ^ (γ - 1) ≤ Real.exp (-(δ / 10) / θ) := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log (n : ℝ) * (γ - 1)
          < Real.log (n : ℝ) * (-(δ / (5 * θ * Real.log N))) :=
        mul_lt_mul_of_pos_left hγ1 hlogn
      have h2 : Real.log (n : ℝ) * (-(δ / (5 * θ * Real.log N)))
          = -(δ / (5 * θ)) * (Real.log (n : ℝ) / Real.log N) := by
        field_simp
      have h3 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) / Real.log N := by
        rw [le_div_iff₀ hlogN]
        linarith
      have h4 : -(δ / (5 * θ)) * (Real.log (n : ℝ) / Real.log N) ≤ -(δ / (5 * θ)) * (1 / 2) := by
        have hneg : -(δ / (5 * θ)) ≤ 0 := by
          have : 0 < δ / (5 * θ) := by positivity
          linarith
        exact mul_le_mul_of_nonpos_left h3 hneg
      have h5 : -(δ / (5 * θ)) * (1 / 2) = -(δ / 10) / θ := by
        field_simp
        ring
      refine le_of_lt ?_
      calc Real.log (n : ℝ) * (γ - 1)
          < Real.log (n : ℝ) * (-(δ / (5 * θ * Real.log N))) := h1
        _ = -(δ / (5 * θ)) * (Real.log (n : ℝ) / Real.log N) := h2
        _ ≤ -(δ / (5 * θ)) * (1 / 2) := h4
        _ = -(δ / 10) / θ := h5
    rw [abs_of_nonneg (div_nonneg hrp0 hlogn.le)]
    refine (div_le_div₀ (Real.exp_pos _).le hexp hlognpos hlogn2).trans (le_of_eq ?_)
    rw [show Real.exp (-(δ / 10) / θ) / ((1 / 2) * Real.log N)
        = 2 * Real.exp (-(δ / 10) / θ) / Real.log N by
      field_simp]
  set B : ℝ := 2 * Real.exp (-(δ / 10) / θ) / Real.log N with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  -- the window is an interval sum with at most L terms
  have hwin_eq : ∀ m : ℕ, LeanLab.PNTPort.Gallagher.win f (N + 1) L m =
      (if L ≤ m then (0 : ℂ) else f 0) + ∑ n ∈ Ioc (m - L) (min m N), f n :=
    fun m => LeanLab.Linnik.ExplicitFormula.win_eq_Ioc f N L m hL1
  have hcard : ∀ m : ℕ, (Ioc (m - L) (min m N)).card ≤ L := by
    intro m
    calc (Ioc (m - L) (min m N)).card ≤ (Ioc (m - L) m).card :=
          card_le_card (fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
            ((mem_Ioc.mp hn).2).trans (min_le_left m N)⟩)
      _ = m - (m - L) := by simp
      _ ≤ L := by omega
  have hwin_unif : ∀ m : ℕ, ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ≤ L * (1 / Real.log 2) := by
    intro m
    have hsum : ‖∑ n ∈ Ioc (m - L) (min m N), f n‖ ≤ (L : ℝ) * (1 / Real.log 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (nmx_sum_le_card_mul (s := Ioc (m - L) (min m N)) (g := fun n => ‖f n‖)
        (B := 1 / Real.log 2) (by positivity) (fun n _ => hfa n)).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m) (by positivity)
    rw [hwin_eq m]
    split_ifs with hc
    · simpa using hsum
    · simpa [hf0] using hsum
  -- bad/good split threshold
  set Mbad : ℕ := L + ⌊Real.sqrt N⌋₊ + 1 with hMbaddef
  have hwin_good : ∀ m : ℕ, Mbad ≤ m →
      ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ≤ L * B := by
    intro m hm
    have hsum : ‖∑ n ∈ Ioc (m - L) (min m N), f n‖ ≤ (L : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      refine (nmx_sum_le_card_mul (s := Ioc (m - L) (min m N)) (g := fun n => ‖f n‖)
        (B := B) hB0 (fun n hmem => ?_)).trans ?_
      · apply hfb n
        have h1 : m - L < n := (mem_Ioc.mp hmem).1
        have h2 : ⌊Real.sqrt N⌋₊ < n := by
          have hm3 : L + ⌊Real.sqrt N⌋₊ + 1 ≤ m := by rw [← hMbaddef]; exact hm
          omega
        have h3 : (Real.sqrt N) < (⌊Real.sqrt N⌋₊ : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (Real.sqrt N)
          linarith
        have h4 : ((⌊Real.sqrt N⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast (by omega : ⌊Real.sqrt N⌋₊ + 1 ≤ n)
        linarith
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m) hB0
    rw [hwin_eq m]
    split_ifs with hc
    · simpa using hsum
    · simpa [hf0] using hsum
  have hbad_card : ((range (N + 1 + L)).filter (fun m => m < Mbad)).card ≤ Mbad := by
    calc _ ≤ (range Mbad).card := card_le_card (fun m hm => mem_range.mpr (mem_filter.mp hm).2)
      _ = Mbad := card_range Mbad
  have hpart1 : ∑ m ∈ (range (N + 1 + L)).filter (fun m => m < Mbad),
      ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ^ 2 ≤ (Mbad : ℝ) * (L * (1 / Real.log 2)) ^ 2 := by
    have hB1 : 0 ≤ (L * (1 / Real.log 2)) ^ 2 := by positivity
    refine (nmx_sum_le_card_mul hB1 (fun m _ => ?_)).trans ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (hwin_unif m) 2
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) hB1
  have hpart2 : ∑ m ∈ (range (N + 1 + L)).filter (fun m => ¬ m < Mbad),
      ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ^ 2 ≤ ((N + 1 + L : ℕ) : ℝ) * (L * B) ^ 2 := by
    have hB2 : 0 ≤ (L * B) ^ 2 := by positivity
    refine (nmx_sum_le_card_mul hB2 (fun m hm => ?_)).trans ?_
    · have hm2 : L + ⌊Real.sqrt N⌋₊ + 1 ≤ m := by
        rw [← hMbaddef]
        exact not_lt.mp (mem_filter.mp hm).2
      exact pow_le_pow_left₀ (norm_nonneg _) (hwin_good m hm2) 2
    · have hc1 : ((range (N + 1 + L)).filter (fun m => ¬ m < Mbad)).card
          ≤ (range (N + 1 + L)).card := card_filter_le _ _
      have hc2 : (range (N + 1 + L)).card = N + 1 + L := card_range _
      have hc : ((((range (N + 1 + L)).filter (fun m => ¬ m < Mbad)).card : ℕ) : ℝ)
          ≤ ((N + 1 + L : ℕ) : ℝ) := by
        calc (((range (N + 1 + L)).filter (fun m => ¬ m < Mbad)).card : ℝ)
            ≤ ((range (N + 1 + L)).card : ℝ) := by exact_mod_cast hc1
          _ = ((N + 1 + L : ℕ) : ℝ) := by rw [hc2]
      exact mul_le_mul_of_nonneg_right hc hB2
  have htotal : ∑ m ∈ range (N + 1 + L),
      ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ^ 2
      ≤ (Mbad : ℝ) * (L * (1 / Real.log 2)) ^ 2 + ((N + 1 + L : ℕ) : ℝ) * (L * B) ^ 2 := by
    rw [← sum_filter_add_sum_filter_not (range (N + 1 + L)) (fun m => m < Mbad)
      (f := fun m => ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ^ 2)]
    exact add_le_add hpart1 hpart2
  have hsqrtsum : Real.sqrt (∑ m ∈ range (N + 1 + L),
      ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ^ 2)
      ≤ Real.sqrt (Mbad : ℝ) * (L * (1 / Real.log 2)) + Real.sqrt ((N + 1 + L : ℕ) : ℝ) * (L * B) := by
    refine (Real.sqrt_le_sqrt htotal).trans ?_
    refine (nmx_sqrt_add_le (by positivity) (by positivity)).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hmain : Real.pi / (2 * (L : ℝ)) * Real.sqrt (∑ m ∈ range (N + 1 + L),
        ‖LeanLab.PNTPort.Gallagher.win f (N + 1) L m‖ ^ 2)
      ≤ (Real.pi / (2 * Real.log 2)) * Real.sqrt (Mbad : ℝ)
        + (Real.pi / 2) * Real.sqrt ((N + 1 + L : ℕ) : ℝ) * B := by
    refine (mul_le_mul_of_nonneg_left hsqrtsum (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- squareroot comparison for the good part
  have hNL : ((N + 1 + L : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have hLN : (L : ℝ) ≤ (N : ℝ) := by
      refine hLup.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hP1]
    push_cast
    linarith
  have hs_lab : Real.sqrt ((N + 1 + L : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNL
    have h4 : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt N := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rwa [h4] at h
  have hterm1 : (Real.pi / 2) * Real.sqrt ((N + 1 + L : ℕ) : ℝ) * B
      ≤ 2 * Real.pi * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by
    have hexp0 : 0 < Real.exp (-(δ / 10) / θ) := Real.exp_pos _
    rw [hBdef]
    have h2 : Real.sqrt ((N + 1 + L : ℕ) : ℝ) * Real.exp (-(δ / 10) / θ) / Real.log N
        ≤ (2 * Real.sqrt N) * Real.exp (-(δ / 10) / θ) / Real.log N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs_lab hexp0.le) hlogN.le
    calc (Real.pi / 2) * Real.sqrt ((N + 1 + L : ℕ) : ℝ) * (2 * Real.exp (-(δ / 10) / θ) / Real.log N)
        = Real.pi * (Real.sqrt ((N + 1 + L : ℕ) : ℝ) * Real.exp (-(δ / 10) / θ) / Real.log N) := by
          ring
      _ ≤ Real.pi * ((2 * Real.sqrt N) * Real.exp (-(δ / 10) / θ) / Real.log N) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Real.pi * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by ring
  -- the bad part
  have hMbad_le : (Mbad : ℝ) ≤ (L : ℝ) + (Real.sqrt N + 2) := by
    have hfl : ((⌊Real.sqrt N⌋₊ : ℕ) : ℝ) ≤ Real.sqrt N := Nat.floor_le (by positivity)
    rw [hMbaddef]
    push_cast
    linarith
  have hsqrtsN : Real.sqrt (Real.sqrt N + 2) ≤ 2 * Real.sqrt (Real.sqrt N) := by
    have hs : Real.sqrt N + 2 ≤ 4 * Real.sqrt N := by linarith [hsN4]
    refine (Real.sqrt_le_sqrt hs).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrtM : Real.sqrt (Mbad : ℝ) ≤ Real.sqrt (L : ℝ) + 2 * Real.sqrt (Real.sqrt N) := by
    refine (Real.sqrt_le_sqrt hMbad_le).trans ?_
    have h := nmx_sqrt_add_le (x := (L : ℝ)) (y := Real.sqrt N + 2) (by positivity) (by positivity)
    linarith [h, hsqrtsN]
  have hLNP : (L : ℝ) ≤ (N : ℝ) / P := by
    refine hLup.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hP0]
  have hsqrtL : Real.sqrt (L : ℝ) ≤ Real.sqrt N * (N : ℝ) ^ (-(θ / 2)) := by
    have hsq : Real.sqrt (L : ℝ) ≤ (N : ℝ) ^ ((1 - θ) / 2) := by
      refine (Real.sqrt_le_sqrt hLNP).trans (le_of_eq ?_)
      have h1 : (N : ℝ) / P = (N : ℝ) ^ (1 - θ) := by
        rw [hPdef, Real.rpow_sub hNpos 1 θ, Real.rpow_one]
      rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      rw [show (1 - θ) * (1 / 2) = (1 - θ) / 2 by ring]
    have hsq2 : (N : ℝ) ^ ((1 - θ) / 2) = Real.sqrt N * (N : ℝ) ^ (-(θ / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
      rw [show 1 / 2 + -(θ / 2) = (1 - θ) / 2 by ring]
    rw [hsq2] at hsq
    exact hsq
  have hpi1 : 1 ≤ Real.pi / (2 * Real.log 2) := by
    have h1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hpi2 : 1 ≤ Real.pi / Real.log 2 := by
    have h1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [le_div_iff₀ hlog2]
    nlinarith [Real.pi_gt_three]
  have hterm2a : (Real.pi / (2 * Real.log 2)) * Real.sqrt (L : ℝ)
      ≤ (Real.pi / (2 * Real.log 2)) * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by
    have hlogNne : Real.log N ≠ 0 := ne_of_gt hlogN
    have h1 : (Real.pi / (2 * Real.log 2)) * (Real.sqrt N * (N : ℝ) ^ (-(θ / 2)))
        = ((Real.pi / (2 * Real.log 2)) * ((N : ℝ) ^ (-(θ / 2)) * Real.log N)) *
            (Real.sqrt N / Real.log N) := by
      field_simp
    have h3 : Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N)
        ≤ (Real.pi / (2 * Real.log 2)) * Real.exp (-(δ / 10) / θ) *
            (Real.sqrt N / Real.log N) := by
      rw [show (Real.pi / (2 * Real.log 2)) * Real.exp (-(δ / 10) / θ) *
          (Real.sqrt N / Real.log N)
          = (Real.pi / (2 * Real.log 2)) *
            (Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N)) by ring]
      exact le_mul_of_one_le_left (by positivity) hpi1
    calc (Real.pi / (2 * Real.log 2)) * Real.sqrt (L : ℝ)
        ≤ (Real.pi / (2 * Real.log 2)) * (Real.sqrt N * (N : ℝ) ^ (-(θ / 2))) :=
          mul_le_mul_of_nonneg_left hsqrtL (by positivity)
      _ = ((Real.pi / (2 * Real.log 2)) * ((N : ℝ) ^ (-(θ / 2)) * Real.log N)) *
            (Real.sqrt N / Real.log N) := h1
      _ ≤ Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) :=
          mul_le_mul_of_nonneg_right hfactA (by positivity)
      _ ≤ (Real.pi / (2 * Real.log 2)) * Real.exp (-(δ / 10) / θ) *
            (Real.sqrt N / Real.log N) := h3
  have hA14 : Real.sqrt (Real.sqrt N) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    norm_num
  have hB14 : Real.sqrt N * (N : ℝ) ^ (-(1 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    norm_num
  have hterm2b : (Real.pi / (2 * Real.log 2)) * (2 * Real.sqrt (Real.sqrt N))
      ≤ (Real.pi / Real.log 2) * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by
    have hlogNne : Real.log N ≠ 0 := ne_of_gt hlogN
    have h1 : (Real.pi / (2 * Real.log 2)) * (2 * Real.sqrt (Real.sqrt N))
        = (Real.pi / Real.log 2) * (Real.sqrt N * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
      rw [hA14, ← hB14]
      ring
    have h2 : (Real.pi / Real.log 2) * (Real.sqrt N * (N : ℝ) ^ (-(1 / 4 : ℝ)))
        = ((Real.pi / Real.log 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log N)) *
            (Real.sqrt N / Real.log N) := by
      field_simp
    have h3 : Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N)
        ≤ (Real.pi / Real.log 2) * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by
      rw [show (Real.pi / Real.log 2) * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N)
          = (Real.pi / Real.log 2) *
            (Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N)) by ring]
      exact le_mul_of_one_le_left (by positivity) hpi2
    calc (Real.pi / (2 * Real.log 2)) * (2 * Real.sqrt (Real.sqrt N))
        = (Real.pi / Real.log 2) * (Real.sqrt N * (N : ℝ) ^ (-(1 / 4 : ℝ))) := h1
      _ = ((Real.pi / Real.log 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log N)) *
            (Real.sqrt N / Real.log N) := h2
      _ ≤ Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) :=
          mul_le_mul_of_nonneg_right hfactB (by positivity)
      _ ≤ (Real.pi / Real.log 2) * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := h3
  have hcomb : (Real.pi / (2 * Real.log 2)) * Real.sqrt (Mbad : ℝ)
      + (Real.pi / 2) * Real.sqrt ((N + 1 + L : ℕ) : ℝ) * B
      ≤ (Real.pi / (2 * Real.log 2)) * Real.sqrt (L : ℝ)
        + (Real.pi / (2 * Real.log 2)) * (2 * Real.sqrt (Real.sqrt N))
        + 2 * Real.pi * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by
    have h1 : (Real.pi / (2 * Real.log 2)) * Real.sqrt (Mbad : ℝ)
        ≤ (Real.pi / (2 * Real.log 2)) * (Real.sqrt (L : ℝ) + 2 * Real.sqrt (Real.sqrt N)) :=
      mul_le_mul_of_nonneg_left hsqrtM (by positivity)
    linarith [h1, hterm1]
  have hfinal : (Real.pi / (2 * Real.log 2)) * Real.sqrt (L : ℝ)
      + (Real.pi / (2 * Real.log 2)) * (2 * Real.sqrt (Real.sqrt N))
      + 2 * Real.pi * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N)
      ≤ (2 * Real.pi + Real.pi / (2 * Real.log 2) + Real.pi / Real.log 2 + 1)
        * Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by
    have hE : 0 ≤ Real.exp (-(δ / 10) / θ) * (Real.sqrt N / Real.log N) := by positivity
    linarith [hterm2a, hterm2b]
  exact hmain.trans (hcomb.trans hfinal)

/-! ### Proved helpers -/

/-- Minkowski's inequality for a finite sum of squared complex norms. -/
private lemma nmx_sqrt_sum_norm_add_sq_le (s : Finset ℕ) (a b : ℕ → ℂ) :
    Real.sqrt (∑ m ∈ s, ‖a m + b m‖ ^ 2) ≤
      Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) + Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2) := by
  have hA : 0 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 := sum_nonneg fun m _ => sq_nonneg _
  have hB : 0 ≤ ∑ m ∈ s, ‖b m‖ ^ 2 := sum_nonneg fun m _ => sq_nonneg _
  have hcs : (∑ m ∈ s, ‖a m‖ * ‖b m‖) ^ 2 ≤
      (∑ m ∈ s, ‖a m‖ ^ 2) * ∑ m ∈ s, ‖b m‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq s _ _
  have hcs' : ∑ m ∈ s, ‖a m‖ * ‖b m‖ ≤
      Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) * Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  have hpt : ∑ m ∈ s, ‖a m + b m‖ ^ 2 ≤
      ∑ m ∈ s, ‖a m‖ ^ 2 + 2 * ∑ m ∈ s, ‖a m‖ * ‖b m‖ + ∑ m ∈ s, ‖b m‖ ^ 2 := by
    calc ∑ m ∈ s, ‖a m + b m‖ ^ 2
        ≤ ∑ m ∈ s, (‖a m‖ ^ 2 + 2 * (‖a m‖ * ‖b m‖) + ‖b m‖ ^ 2) := by
          apply sum_le_sum
          intro m _
          have h := norm_add_le (a m) (b m)
          have h0 := norm_nonneg (a m + b m)
          nlinarith [norm_nonneg (a m), norm_nonneg (b m)]
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hsq : ∑ m ∈ s, ‖a m‖ ^ 2 + 2 * ∑ m ∈ s, ‖a m‖ * ‖b m‖ + ∑ m ∈ s, ‖b m‖ ^ 2 ≤
      (Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) + Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2)) ^ 2 := by
    have e1 := Real.sq_sqrt hA
    have e2 := Real.sq_sqrt hB
    nlinarith
  calc Real.sqrt (∑ m ∈ s, ‖a m + b m‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) + Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt (hpt.trans hsq)
    _ = _ := Real.sqrt_sq (by positivity)

/-- The Gallagher window is additive in the coefficient sequence. -/
private lemma nmx_win_add (f g : ℕ → ℂ) (N L m : ℕ) :
    LeanLab.PNTPort.Gallagher.win (fun n => f n + g n) N L m =
      LeanLab.PNTPort.Gallagher.win f N L m + LeanLab.PNTPort.Gallagher.win g N L m := by
  unfold LeanLab.PNTPort.Gallagher.win
  rw [sum_add_distrib]

/-- Gallagher 1975 p.131: at a zero gamma, the corrected coefficient at conductor q + 1 is
the uncorrected coefficient plus the exceptional main coefficient of gamma. -/
private lemma nmx_correctedCoefficient_split {q : ℕ} (χ : DirichletCharacter ℂ (q + 1))
    (γ : ℝ) (hz : χ.LFunction (γ : ℂ) = 0) :
    correctedCoefficient χ (q + 1) γ = fun m => correctedCoefficient χ 0 0 m +
      (if 1 < m then (((m : ℝ) ^ (γ - 1) / Real.log m : ℝ) : ℂ) else 0) := by
  funext m
  unfold correctedCoefficient
  have h0 : ¬ (q + 1 = 0 ∧ χ.LFunction ((0 : ℝ) : ℂ) = 0) := fun h => Nat.succ_ne_zero q h.1
  rw [_root_.if_pos (show q + 1 = q + 1 ∧ χ.LFunction (γ : ℂ) = 0 from ⟨rfl, hz⟩),
    _root_.if_neg h0, add_zero]

/-- Adding two exponentially decaying bounds at a common rate. -/
private lemma nmx_add_two_exponential_bounds {E₁ E₂ c c₁ c₂ C₁ C₂ θ s : ℝ} (hθ : 0 < θ)
    (hs : 0 ≤ s) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc₁ : c ≤ c₁) (hc₂ : c ≤ c₂)
    (h₁ : E₁ ≤ C₁ * Real.exp (-c₁ / θ) * s)
    (h₂ : E₂ ≤ C₂ * Real.exp (-c₂ / θ) * s) :
    E₁ + E₂ ≤ (C₁ + C₂) * Real.exp (-c / θ) * s := by
  have hexp₁ : Real.exp (-c₁ / θ) ≤ Real.exp (-c / θ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hθ.le)
  have hexp₂ : Real.exp (-c₂ / θ) ≤ Real.exp (-c / θ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hθ.le)
  have h₁' : E₁ ≤ C₁ * Real.exp (-c / θ) * s :=
    h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp₁ hC₁) hs)
  have h₂' : E₂ ≤ C₂ * Real.exp (-c / θ) * s :=
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp₂ hC₂) hs)
  have hsplit : C₁ * Real.exp (-c / θ) * s + C₂ * Real.exp (-c / θ) * s
      = (C₁ + C₂) * Real.exp (-c / θ) * s := by ring
  linarith

/-! ### Assembly -/

/-- The parent statement `leaf_nonmaximal_exceptional_summand_decay` of
LeanLab/Linnik/Decomp498a.lean, same statement text, proved from the three leaves above.
The parent theorem is neither used nor restated as a hypothesis. -/
theorem leaf_nonmaximal_exceptional_summand_decay_split :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) (γ : ℝ),
          χ.IsPrimitive → (q : ℝ) + 1 ≤ (N : ℝ) ^ θ → χ.LFunction (γ : ℂ) = 0 →
          1 - exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5) ≤ γ → γ < 1 →
          (∃ γ' : ℝ, χ.LFunction (γ' : ℂ) = 0 ∧
            1 - exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5) ≤ γ' ∧ γ' < 1 ∧ γ < γ') →
          Real.pi / (2 * gallagherLength N θ) *
              Real.sqrt (∑ m ∈ range (N + 1 + gallagherLength N θ),
                ‖LeanLab.PNTPort.Gallagher.win (correctedCoefficient χ (q + 1) γ) (N + 1)
                  (gallagherLength N θ) m‖ ^ 2)
            ≤ C * Real.exp (-c / θ) * (Real.sqrt N / Real.log N) := by
  obtain ⟨δ, T₀, hδ, hDH⟩ := leaf_deuring_heilbronn_other_zero
  obtain ⟨c₁, C₁, θ₁, hc₁, hC₁, hθ₁, hθ₁2, hB⟩ := leaf_single_summand_nonexceptional δ hδ
  obtain ⟨c₂, C₂, θ₂, hc₂, hC₂, hθ₂, hθ₂2, hE⟩ := leaf_exceptional_main_window δ hδ
  refine ⟨min c₁ c₂, C₁ + C₂, min θ₁ θ₂, lt_min hc₁ hc₂, by linarith, lt_min hθ₁ hθ₂,
    (min_le_left _ _).trans hθ₁2, fun θ hθ hθle => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hB θ hθ (hθle.trans (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hE θ hθ (hθle.trans (min_le_right _ _))
  have hev : ∀ᶠ N : ℕ in atTop, max T₀ 2 ≤ (N : ℝ) ^ θ :=
    ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N hN q χ γ hp hq hz hlo hlt hmore => ?_⟩
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3' : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  set P := (N : ℝ) ^ θ with hPdef
  have hPm : max T₀ 2 ≤ P := hN₃ N hN3'
  have hP1 : 1 ≤ P := by linarith [le_max_right T₀ 2]
  have hPT : P ≤ P ^ 5 := le_self_pow₀ hP1 (by norm_num)
  have hT₀ : T₀ ≤ P ^ 5 := (le_max_left T₀ 2).trans (hPm.trans hPT)
  have hqT : (q : ℝ) + 1 ≤ P ^ 5 := hq.trans hPT
  obtain ⟨γ', hz', hlo', hlt', hγγ'⟩ := hmore
  have hne : ((γ' : ℝ) : ℂ) ≠ ((γ : ℝ) : ℂ) := by
    intro h
    have := Complex.ofReal_inj.mp h
    linarith
  have hγ'gap : γ' < 1 - δ / Real.log (P ^ 5) := by
    have h := hDH (P ^ 5) hT₀ q χ hp hqT (γ' : ℂ) (γ : ℂ) hz' hz hne
      (by simp only [Complex.ofReal_im, abs_zero]; positivity)
      (by simp only [Complex.ofReal_im, abs_zero]; positivity)
      (by simpa only [Complex.ofReal_re] using hlo)
    simpa only [Complex.ofReal_re] using h
  have hγgap : γ < 1 - δ / Real.log (P ^ 5) := hγγ'.trans hγ'gap
  have hgap : ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≤ P ^ 5 →
      ρ.re < 1 - δ / Real.log (P ^ 5) := by
    intro ρ hρ him
    by_cases hργ : ρ = (γ : ℂ)
    · subst hργ
      simpa only [Complex.ofReal_re] using hγgap
    · exact hDH (P ^ 5) hT₀ q χ hp hqT ρ (γ : ℂ) hρ hz hργ him
        (by simp only [Complex.ofReal_im, abs_zero]; positivity)
        (by simpa only [Complex.ofReal_re] using hlo)
  have hb₁ := hN₁ N hN1' q χ γ hp hq hz hlo hgap
  have hb₂ := hN₂ N hN2' γ hγgap
  rw [nmx_correctedCoefficient_split χ γ hz]
  simp_rw [nmx_win_add]
  have hpi : 0 ≤ Real.pi / (2 * (gallagherLength N θ : ℝ)) := by positivity
  have hs : (0 : ℝ) ≤ Real.sqrt N / Real.log N :=
    div_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  refine (mul_le_mul_of_nonneg_left (nmx_sqrt_sum_norm_add_sq_le _ _ _) hpi).trans ?_
  rw [mul_add]
  exact nmx_add_two_exponential_bounds hθ hs hC₁.le hC₂.le (min_le_left _ _)
    (min_le_right _ _) hb₁ hb₂

end LeanLab.Linnik.Decomp486c

#print axioms LeanLab.Linnik.Decomp486c.leaf_nonmaximal_exceptional_summand_decay_split

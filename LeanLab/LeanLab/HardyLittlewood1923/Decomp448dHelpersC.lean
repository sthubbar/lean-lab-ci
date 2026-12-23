import LeanLab.HardyLittlewood1923.Decomp448dHelpersA2

namespace LeanLab.HardyLittlewood1923.Decomp448d
open Complex Real Set Filter MeasureTheory
open LeanLab.HardyLittlewood1923.U1438
open LeanLab.HardyLittlewood1923.Decomp276a
open LeanLab.HardyLittlewood1923.Decomp415c
set_option maxRecDepth 100000

set_option maxHeartbeats 500000 in
theorem logDeriv_good_height_k7q2 {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64) :
    ∃ CH : ℝ, 0 < CH ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (τ η σ : ℝ), 0 < η → η ≤ 1 / 2 →
      (∀ ρ : ℂ, U1479.IsNTZero χ ρ →
        η ≤ ‖((σ : ℂ) + τ * I) - ρ‖) →
      1 / 5 ≤ σ → σ ≤ (1 + Θ) / 2 →
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + τ * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + τ * I)‖ ≤
        CH * (1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
  have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hZp := LeanLab.PNTPort.DirichletZF.Z_pos
  have hKbase_ex : ∃ x : ℝ, x =
    16 * (22 / 25 : ℝ) ^ 2 / (22 / 25 - 87 / 100) ^ 3 +
      1 / (((9 / 10 : ℝ) ^ 2 / (89 / 100) - 89 / 100) *
        Real.log ((9 / 10 : ℝ) / (89 / 100))) := ⟨_, rfl⟩
  obtain ⟨Kbase, hKbdef⟩ := hKbase_ex
  have hKexpr_ex : ∃ x : ℝ, x = Kbase + 1 / Real.log ((9 / 10 : ℝ) / (22 / 25)) := ⟨_, rfl⟩
  obtain ⟨Kexpr, hKedef⟩ := hKexpr_ex
  have hlogRpos : 0 < Real.log ((9 / 10 : ℝ) / (22 / 25)) := by
    apply Real.log_pos; norm_num
  have hKpos : 0 < Kexpr := by
    rw [hKedef, hKbdef]
    have h1 : 0 < Real.log ((9 / 10 : ℝ) / (89 / 100)) := by
      apply Real.log_pos; norm_num
    have h3 : (0 : ℝ) < (9 / 10 : ℝ) ^ 2 / (89 / 100) - 89 / 100 := by norm_num
    have h4 : (0 : ℝ) < (22 / 25 : ℝ) - 87 / 100 := by norm_num
    positivity
  have hCH_ex : ∃ x : ℝ, x = (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) := ⟨_, rfl⟩
  obtain ⟨CH, hCHdef⟩ := hCH_ex
  have hCHpos : 0 < CH := by
    rw [hCHdef]
    have h1 : 0 < 3 + 60 * LeanLab.PNTPort.DirichletZF.Z := by positivity
    positivity
  refine ⟨CH, hCHpos, ?_⟩
  intro q _ χ hχ τ η σ hη0 hηle hgood hσ1 hσ2
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hσlt1 : σ < 1 := by linarith [hΘ1, hσ2]
  have hσgt0 : 0 < σ := by linarith [hσ1]
  have hlogt1 : 1 ≤ Real.log (|τ| + 4) := by
    exact (U1463.one_le_log_of_three (n := 3) (by norm_num)).trans
      (Real.log_le_log (by norm_num) (three_le_abs_add_four_k7q2 τ))
  have hSge1 : (1 : ℝ) ≤ 1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) := by
    have hlogq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    linarith
  have hdist_cen : ∀ σ' : ℝ, 1 / 5 ≤ σ' → σ' ≤ (1 + Θ) / 2 →
      ‖((σ' : ℂ) + τ * I) - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤
        (3 / 2 : ℝ) * (87 / 100) := by
    intro σ' h1 h2
    have he : ((σ' : ℂ) + τ * I) - LeanLab.PNTPort.DirichletZF.U1482.cen τ =
        ((σ' - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [LeanLab.PNTPort.DirichletZF.U1482.cen] <;> ring
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    have ha : |σ' - 3 / 2| ≤ 3 / 2 - 1 / 5 := by
      rw [abs_le]; constructor <;> linarith [h1, h2, hΘ1]
    have hb : (3 / 2 - 1 / 5 : ℝ) ≤ (3 / 2 : ℝ) * (87 / 100) := by norm_num
    exact ha.trans hb
  have hlogbound_nonprincipal : ∀ q' : ℕ, 1 ≤ q' →
      Real.log (20 * (q' : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) ≤
        (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
          (1 + Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4)) := by
    intro q' hq'1
    have hq'0 : (0 : ℝ) < q' := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : q' ≠ 0))
    have hq'le : (q' : ℝ) ≤ (q' : ℝ) + 1 := by linarith
    have hlogq : Real.log (q' : ℝ) ≤ Real.log ((q' : ℝ) + 1) :=
      Real.log_le_log hq'0 hq'le
    have hlogt : Real.log (|τ| + 3) ≤ Real.log (|τ| + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogZ : Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) ≤
        20 * LeanLab.PNTPort.DirichletZF.Z := Real.log_le_self (by positivity)
    have hargpos : 0 < 20 * (q' : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z := by
      have hτ3 : 0 < |τ| + 3 := add_pos_of_nonneg_of_pos (abs_nonneg τ) (by norm_num)
      positivity
    have hlogt3pos : 0 < |τ| + 3 := add_pos_of_nonneg_of_pos (abs_nonneg τ) (by norm_num)
    calc
      Real.log (20 * (q' : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z)
          = Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) +
            Real.log (q' : ℝ) + Real.log (|τ| + 3) := by
            have harg : 20 * (q' : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z =
                (20 * LeanLab.PNTPort.DirichletZF.Z) * (q' : ℝ) * (|τ| + 3) := by ring
            rw [harg]
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) hq'0.ne']
      _ ≤ 20 * LeanLab.PNTPort.DirichletZF.Z + Real.log ((q' : ℝ) + 1) +
            Real.log (|τ| + 4) := by linarith
      _ ≤ (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
            (1 + Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4)) := by
            have hSq : 0 ≤ Real.log ((q' : ℝ) + 1) := Real.log_nonneg (by linarith)
            have hSt : 1 ≤ Real.log (|τ| + 4) := hlogt1
            have hS1 : (1 : ℝ) ≤ 1 + Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4) := by linarith
            have hZpos := hZp
            have hlogt0 : 0 ≤ Real.log (|τ| + 4) := by linarith [hlogt1]
            have hT0 : 0 ≤ Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4) := by
              linarith [hS1]
            have hZpos := hZp
            have he : (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
                  (1 + Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4)) =
                20 * LeanLab.PNTPort.DirichletZF.Z +
                  Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4) +
                  (1 + 20 * LeanLab.PNTPort.DirichletZF.Z *
                    (Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4))) := by ring
            rw [he]
            have hprod0 : 0 ≤ 20 * LeanLab.PNTPort.DirichletZF.Z *
                (Real.log ((q' : ℝ) + 1) + Real.log (|τ| + 4)) :=
              mul_nonneg (by have := hZp; linarith) hT0
            linarith
  have hlogbound_principal :
      Real.log (60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) ≤
        (60 * LeanLab.PNTPort.DirichletZF.Z + 2) *
          (1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4)) := by
    have hlogZ : Real.log (60 * LeanLab.PNTPort.DirichletZF.Z) ≤
        60 * LeanLab.PNTPort.DirichletZF.Z := Real.log_le_self (by positivity)
    have hargpos : 0 < 60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z := by positivity
    calc
      Real.log (60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z)
          = Real.log (60 * LeanLab.PNTPort.DirichletZF.Z) +
            2 * Real.log (|τ| + 4) := by
            rw [show 60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z =
              (60 * LeanLab.PNTPort.DirichletZF.Z) * (|τ| + 4) ^ 2 by ring]
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            norm_num
      _ ≤ 60 * LeanLab.PNTPort.DirichletZF.Z + 2 * Real.log (|τ| + 4) := by linarith
      _ ≤ (60 * LeanLab.PNTPort.DirichletZF.Z + 2) *
            (1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4)) := by
            have hlogt : 1 ≤ Real.log (|τ| + 4) := hlogt1
            have hlog2 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 1) :=
              Real.log_nonneg (by norm_num)
            have hS : (1 : ℝ) ≤ 1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4) := by
              linarith
            have hZpos := hZp
            have hlogt0 : 0 ≤ Real.log (|τ| + 4) := by linarith [hlogt1]
            have hT0 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4) := by
              linarith [hlog2, hlogt0]
            have hZpos := hZp
            have he : (60 * LeanLab.PNTPort.DirichletZF.Z + 2) *
                  (1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4)) =
                60 * LeanLab.PNTPort.DirichletZF.Z + 2 * Real.log (|τ| + 4) +
                  (2 + 60 * LeanLab.PNTPort.DirichletZF.Z *
                      (Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4)) +
                    2 * Real.log (((1 : ℕ) : ℝ) + 1)) := by ring
            rw [he]
            have hprod0 : 0 ≤ 60 * LeanLab.PNTPort.DirichletZF.Z *
                (Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4)) :=
              mul_nonneg (by have := hZp; linarith) hT0
            linarith
  by_cases hq : q = 1
  · subst q
    have hχone : χ = 1 := (primitive_level_one_iff_k7q2 hχ).mp rfl
    subst χ
    simp only [DirichletCharacter.LFunction_modOne_eq]
    set hs : ℂ := (σ : ℂ) + τ * I with hsdef
    have hs1 : hs ≠ 1 := by
      intro h
      have hre := congr_arg Complex.re h
      have hsre : hs.re = σ := by simp [hs]
      rw [hsre] at hre
      norm_num at hre
      linarith
    have hζ : riemannZeta hs ≠ 0 := by
      intro hzero
      have hLzero : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) hs = 0 := by
        rw [DirichletCharacter.LFunction_modOne_eq]; exact hzero
      have hρ : U1479.IsNTZero (1 : DirichletCharacter ℂ 1) hs := by
        refine ⟨hLzero, by simp [hs]; linarith, by simp [hs]; linarith⟩
      have hg := hgood hs hρ
      simp [hs] at hg
      linarith
    rw [U1503.logDeriv_zeta_eq hs1 hζ]
    have hgzs : LeanLab.PNTPort.DirichletZF.U1482.gZ hs ≠ 0 := by
      intro hzero
      rw [LeanLab.PNTPort.DirichletZF.U1482.gZ_of_ne hs1] at hzero
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (sub_ne_zero.mpr hs1)
      · exact hζ h
    have hgd : Differentiable ℂ LeanLab.PNTPort.DirichletZF.U1482.gZ :=
      fun x => (LeanLab.PNTPort.DirichletZF.U1482.gZ_analyticAt x).differentiableAt
    have hbc := bc_wide_general_k7q2 (f := LeanLab.PNTPort.DirichletZF.U1482.gZ) hgd
      (c := LeanLab.PNTPort.DirichletZF.U1482.cen τ)
      (a := 1 / (2 * LeanLab.PNTPort.DirichletZF.Z)) (M := 30 * (|τ| + 4) ^ 2)
      (by positivity)
      (lam := (3 / 2 : ℝ)) (r' := (87 / 100 : ℝ)) (r := (22 / 25 : ℝ))
      (R' := (89 / 100 : ℝ)) (R := (9 / 10 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by
        rw [LeanLab.PNTPort.DirichletZF.U1482.gZ_of_ne
          (LeanLab.PNTPort.DirichletZF.U1482.cen_ne_one τ), norm_mul]
        have h1 : 1 / 2 ≤ ‖LeanLab.PNTPort.DirichletZF.U1482.cen τ - 1‖ := by
          have := Complex.abs_re_le_norm (LeanLab.PNTPort.DirichletZF.U1482.cen τ - 1)
          have e : (LeanLab.PNTPort.DirichletZF.U1482.cen τ - 1).re = 1 / 2 := by
            norm_num [LeanLab.PNTPort.DirichletZF.U1482.cen]
          rw [e] at this
          rwa [abs_of_pos (by norm_num)] at this
        have h2 := LeanLab.PNTPort.DirichletZF.U1482.norm_zeta_cen_ge τ
        have hmul := mul_le_mul h1 h2 (by positivity) (by linarith)
        have heq : 1 / (2 * LeanLab.PNTPort.DirichletZF.Z) =
            (1 / 2) * (1 / LeanLab.PNTPort.DirichletZF.Z) := by ring
        rw [heq]
        exact hmul
      )
      (by
        intro z hz
        have hz' : ‖z - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 27 / 20 := by
          have heq : (3 / 2 : ℝ) * (9 / 10) = 27 / 20 := by norm_num
          linarith
        obtain ⟨hre, hnorm⟩ := wide_disc_bounds_135_k7q2 hz'
        rcases eq_or_ne z 1 with rfl | h1
        · rw [LeanLab.PNTPort.DirichletZF.U1482.gZ_one, norm_one]
          have h0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
          have h4 : (4 : ℝ) ≤ |τ| + 4 := by
            calc (4 : ℝ) ≤ 4 + |τ| := le_add_of_nonneg_right h0
              _ = |τ| + 4 := by ring
          have h16 : (16 : ℝ) ≤ (|τ| + 4) ^ 2 := by
            calc (16 : ℝ) = 4 * 4 := by norm_num
              _ ≤ (|τ| + 4) * (|τ| + 4) := mul_le_mul h4 h4 (by norm_num) (by linarith)
              _ = (|τ| + 4) ^ 2 := by ring
          linarith [h16]
        have hre0 : 0 < z.re := by linarith
        have hz1 : ‖z - 1‖ ≤ |τ| + 4 := by
          have := norm_sub_le z 1
          rw [norm_one] at this
          linarith
        have hq : ‖z‖ * ‖z - 1‖ / z.re ≤ 20 * ((|τ| + 3) * (|τ| + 4)) := by
          rw [div_le_iff₀ hre0]
          have h0 : ‖z‖ * ‖z - 1‖ ≤ (|τ| + 3) * (|τ| + 4) :=
            mul_le_mul hnorm hz1 (norm_nonneg _)
              (add_nonneg (abs_nonneg τ) (by norm_num : (0 : ℝ) ≤ 3))
          have h20 : 1 ≤ 20 * z.re := by linarith
          have hp : 0 ≤ (|τ| + 3) * (|τ| + 4) :=
            mul_nonneg (add_nonneg (abs_nonneg τ) (by norm_num : (0 : ℝ) ≤ 3))
              (add_nonneg (abs_nonneg τ) (by norm_num : (0 : ℝ) ≤ 4))
          calc
            ‖z‖ * ‖z - 1‖ ≤ (|τ| + 3) * (|τ| + 4) * 1 := by linarith
            _ ≤ (|τ| + 3) * (|τ| + 4) * (20 * z.re) :=
              mul_le_mul_of_nonneg_left h20 hp
            _ = 20 * ((|τ| + 3) * (|τ| + 4)) * z.re := by ring
        calc
          ‖LeanLab.PNTPort.DirichletZF.U1482.gZ z‖
              ≤ ‖z - 1‖ + 1 + ‖z‖ * ‖z - 1‖ / z.re :=
                LeanLab.PNTPort.DirichletZF.U1482.norm_gZ_le hre0 h1
          _ ≤ (|τ| + 4) + 1 + 20 * ((|τ| + 3) * (|τ| + 4)) := by linarith
          _ ≤ 30 * (|τ| + 4) ^ 2 := by
            have he1 : (|τ| + 4) + 1 + 20 * ((|τ| + 3) * (|τ| + 4)) =
                20 * |τ| ^ 2 + 141 * |τ| + 245 := by ring
            have he2 : 30 * (|τ| + 4) ^ 2 =
                30 * |τ| ^ 2 + 240 * |τ| + 480 := by ring
            rw [he1, he2]
            have ht0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
            have ha : 0 ≤ 10 * |τ| ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
            have hb : 0 ≤ 99 * |τ| := mul_nonneg (by norm_num) ht0
            linarith
      )
      (by
        have h1 : 1 / (2 * LeanLab.PNTPort.DirichletZF.Z) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hZ := LeanLab.PNTPort.DirichletZF.one_le_Z
          linarith
        have h2 : (480 : ℝ) ≤ 30 * (|τ| + 4) ^ 2 := by
          have ht0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
          have h4 : (4 : ℝ) ≤ |τ| + 4 := by
            calc (4 : ℝ) ≤ 4 + |τ| := le_add_of_nonneg_right ht0
              _ = |τ| + 4 := by ring
          have h16 : (16 : ℝ) ≤ (|τ| + 4) ^ 2 := by
            calc (16 : ℝ) = 4 * 4 := by norm_num
              _ ≤ (|τ| + 4) * (|τ| + 4) := mul_le_mul h4 h4 (by norm_num) (by linarith)
              _ = (|τ| + 4) ^ 2 := by ring
          linarith [h16]
        linarith)
      (hdist_cen σ hσ1 hσ2) hgzs hη0
      (by
        intro ρ hρzero hρdisc
        have hdisc' : ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 33 / 25 := by
          have heq : (3 / 2 : ℝ) * (22 / 25) = 33 / 25 := by norm_num
          linarith
        have his := gZ_zero_disc_isNTZero_k7q2 hρzero hdisc'
        exact hgood ρ his)
    have hMa : (30 * (|τ| + 4) ^ 2) / (1 / (2 * LeanLab.PNTPort.DirichletZF.Z)) =
        60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z := by
      field_simp [LeanLab.PNTPort.DirichletZF.Z_pos.ne']
      ring
    rw [hMa] at hbc
    have hcoef : Kbase + 1 / (Real.log ((9 / 10 : ℝ) / (22 / 25)) * η) ≤
        Kexpr * (1 / η) := by
      have hinv : (1 : ℝ) ≤ 1 / η := by
        have := one_le_inv₀ hη0
        exact (by simpa [one_div] using this.mpr (by linarith [hηle]))
      have hKb0 : 0 ≤ Kbase := by
        rw [hKbdef]
        have h1 : 0 < Real.log ((9 / 10 : ℝ) / (89 / 100)) := by apply Real.log_pos; norm_num
        have h3 : (0 : ℝ) < (9 / 10 : ℝ) ^ 2 / (89 / 100) - 89 / 100 := by norm_num
        have h4 : (0 : ℝ) < (22 / 25 : ℝ) - 87 / 100 := by norm_num
        positivity
      have heq : Kbase + 1 / (Real.log ((9 / 10 : ℝ) / (22 / 25)) * η) =
          Kbase + (1 / Real.log ((9 / 10 : ℝ) / (22 / 25))) * (1 / η) := by
        field_simp
      rw [heq, hKedef]
      have hKble : Kbase ≤ Kbase * (1 / η) := by
        have := mul_le_mul_of_nonneg_left hinv hKb0
        simpa using this
      have hprod : Kbase * (1 / η) +
          (1 / Real.log ((9 / 10 : ℝ) / (22 / 25))) * (1 / η) =
          (Kbase + 1 / Real.log ((9 / 10 : ℝ) / (22 / 25))) * (1 / η) := by ring
      linarith
    have hbc' : ‖deriv LeanLab.PNTPort.DirichletZF.U1482.gZ hs /
        LeanLab.PNTPort.DirichletZF.U1482.gZ hs‖ ≤
        Kexpr * (1 / η) *
          Real.log (60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) := by
      have hlogarg : (1 : ℝ) ≤ 60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z := by
        have hZ := LeanLab.PNTPort.DirichletZF.one_le_Z
        have ht0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
        have h4 : (1 : ℝ) ≤ |τ| + 4 := by
          calc (1 : ℝ) ≤ 4 := by norm_num
            _ ≤ 4 + |τ| := le_add_of_nonneg_right ht0
            _ = |τ| + 4 := by ring
        have hτ4 : (1 : ℝ) ≤ (|τ| + 4) ^ 2 := by
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (|τ| + 4) * (|τ| + 4) := mul_le_mul h4 h4 (by norm_num) (by linarith)
            _ = (|τ| + 4) ^ 2 := by ring
        have hprod : (1 : ℝ) ≤ (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z := by
          have := mul_le_mul hτ4 hZ (by norm_num) (by linarith)
          simpa using this
        have hA0 : (1 : ℝ) ≤ 60 * ((|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) := by
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ 60 * ((|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) :=
                mul_le_mul (by norm_num) hprod (by norm_num) (by linarith)
        calc (1 : ℝ) ≤ 60 * ((|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) := hA0
          _ = 60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z := by ring
      have hlogpos : 0 ≤ Real.log (60 * (|τ| + 4) ^ 2 *
          LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg hlogarg
      have hh := mul_le_mul_of_nonneg_right hcoef hlogpos
      have hbc'' : ‖deriv LeanLab.PNTPort.DirichletZF.U1482.gZ hs /
          LeanLab.PNTPort.DirichletZF.U1482.gZ hs‖ ≤
          (Kbase + 1 / (Real.log ((9 / 10 : ℝ) / (22 / 25)) * η)) *
            Real.log (60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) := by
        simpa [hKbdef, hKedef] using hbc
      exact hbc''.trans hh
    have hinv1 : ‖(1 : ℂ) / (hs - 1)‖ ≤ 8 := by
      have hn : (1 / 8 : ℝ) ≤ ‖hs - 1‖ := by
        have := Complex.abs_re_le_norm (hs - 1)
        have hre : (hs - 1).re = σ - 1 := by simp [hs]
        rw [hre] at this
        have hσle : σ - 1 ≤ -17 / 128 := by linarith [hσ2, hΘ1]
        have habs : |σ - 1| = 1 - σ := by
          rw [abs_of_nonpos (by linarith [hσ2, hΘ1])]; ring
        rw [habs] at this
        linarith
      rw [norm_div, norm_one]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) hn
      have : (1 / 8 : ℝ)⁻¹ = 8 := by norm_num
      simpa [this] using hinv
    have htri : ‖deriv LeanLab.PNTPort.DirichletZF.U1482.gZ hs /
          LeanLab.PNTPort.DirichletZF.U1482.gZ hs - 1 / (hs - 1)‖ ≤
        Kexpr * (1 / η) *
          Real.log (60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) + 8 := by
      calc
        _ ≤ ‖deriv LeanLab.PNTPort.DirichletZF.U1482.gZ hs /
              LeanLab.PNTPort.DirichletZF.U1482.gZ hs‖ + ‖(1 : ℂ) / (hs - 1)‖ :=
            norm_sub_le _ _
        _ ≤ _ := add_le_add hbc' hinv1
    have hlogS := hlogbound_principal
    have hSpos : 0 ≤ 1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4) := by
      linarith [hSge1]
    have hinvη1 : (1 : ℝ) ≤ 1 / η := (by simpa [one_div] using (one_le_inv₀ hη0).mpr (by linarith [hηle]))
    have hS_ex : ∃ x : ℝ, x = 1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4) := ⟨_, rfl⟩
    obtain ⟨S, hSdef⟩ := hS_ex
    have hS1 : (1 : ℝ) ≤ S := by
      rw [hSdef]
      have hlogt := hlogt1
      have hlog2 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 1) :=
        Real.log_nonneg (by norm_num)
      linarith
    have hAZS : (1 : ℝ) ≤ (1 / η) * S := by
      have := mul_le_mul hinvη1 hS1 (by norm_num) (by linarith)
      simpa using this
    calc
      ‖deriv LeanLab.PNTPort.DirichletZF.U1482.gZ hs /
          LeanLab.PNTPort.DirichletZF.U1482.gZ hs - 1 / (hs - 1)‖
          ≤ Kexpr * (1 / η) *
              Real.log (60 * (|τ| + 4) ^ 2 * LeanLab.PNTPort.DirichletZF.Z) + 8 := htri
      _ ≤ Kexpr * (1 / η) *
            ((60 * LeanLab.PNTPort.DirichletZF.Z + 2) * S) + 8 := by
          rw [hSdef]
          have h1 := mul_le_mul_of_nonneg_left hlogS
            (by positivity : 0 ≤ Kexpr * (1 / η))
          simpa [add_comm] using add_le_add_right h1 8
      _ ≤ (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) * (1 / η) * S := by
          have hZ := LeanLab.PNTPort.DirichletZF.Z_pos
          have hA0 : 0 ≤ 1 / η := by positivity
          have hS0 : 0 ≤ S := by linarith
          have hKZ0 : 0 ≤ Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) := by positivity
          have hstep : Kexpr * (1 / η) *
                ((60 * LeanLab.PNTPort.DirichletZF.Z + 2) * S) =
              (Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2)) * ((1 / η) * S) := by ring
          rw [hstep]
          have hplus : Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) * ((1 / η) * S) + 8 ≤
              (Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) + 8) *
                ((1 / η) * S) := by
            have h8 : 8 ≤ 8 * ((1 / η) * S) := by
              have := mul_le_mul_of_nonneg_left hAZS (by norm_num : (0 : ℝ) ≤ 8)
              simpa using this
            calc
              Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) * ((1 / η) * S) + 8
                  ≤ Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) * ((1 / η) * S) +
                      8 * ((1 / η) * S) := by linarith
              _ = (Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) + 8) *
                    ((1 / η) * S) := by ring
          have hcoefle : Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) + 8 ≤
              (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) := by
            have he : (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) =
                Kexpr * (60 * LeanLab.PNTPort.DirichletZF.Z + 2) + 8 +
                  (Kexpr + 60 * LeanLab.PNTPort.DirichletZF.Z - 5) := by ring
            rw [he]
            have hZ1 : (1 : ℝ) ≤ LeanLab.PNTPort.DirichletZF.Z :=
              LeanLab.PNTPort.DirichletZF.one_le_Z
            linarith [hKpos, hZ1]
          have hprod : 0 ≤ (1 / η) * S := by positivity
          have hlast := mul_le_mul_of_nonneg_right hcoefle hprod
          have hfin := hplus.trans hlast
          simpa [mul_assoc] using hfin
      _ = CH * (1 / η) *
            (1 + Real.log (((1 : ℕ) : ℝ) + 1) + Real.log (|τ| + 4)) := by
          rw [hCHdef, hSdef]
  · have hχ1 : χ ≠ 1 := U1503.ne_one_of_primitive hχ hq
    set hs : ℂ := (σ : ℂ) + τ * I with hsdef
    have hLs : DirichletCharacter.LFunction χ hs ≠ 0 := by
      intro hzero
      have hρ : U1479.IsNTZero χ hs := by
        refine ⟨hzero, by simp [hs]; linarith, by simp [hs]; linarith⟩
      have hg := hgood hs hρ
      simp [hs] at hg
      linarith
    have hfd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ1
    have hbc := bc_wide_general_k7q2 (f := DirichletCharacter.LFunction χ) hfd
      (c := LeanLab.PNTPort.DirichletZF.U1482.cen τ)
      (a := 1 / LeanLab.PNTPort.DirichletZF.Z) (M := 20 * (q : ℝ) * (|τ| + 3))
      (by positivity)
      (lam := (3 / 2 : ℝ)) (r' := (87 / 100 : ℝ)) (r := (22 / 25 : ℝ))
      (R' := (89 / 100 : ℝ)) (R := (9 / 10 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (LeanLab.PNTPort.DirichletZF.norm_LFunction_ge χ τ)
      (by
        intro z hz
        have hz' : ‖z - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 27 / 20 := by
          have heq : (3 / 2 : ℝ) * (9 / 10) = 27 / 20 := by norm_num
          linarith
        obtain ⟨hre, hnorm⟩ := wide_disc_bounds_135_k7q2 hz'
        have hzre : 0 < z.re := by linarith
        have h1 : ‖DirichletCharacter.LFunction χ z‖ ≤ (q : ℝ) * ‖z‖ / z.re :=
          LeanLab.PNTPort.DirichletZF.norm_LFunction_le hχ1 hzre
        have hinv : z.re⁻¹ ≤ 20 / 3 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 20) hre
          simpa using this
        have hqnonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        have hbound : (q : ℝ) * ‖z‖ / z.re ≤ (20 / 3) * ((q : ℝ) * (|τ| + 3)) := by
          rw [div_eq_mul_inv]
          have hmul := mul_le_mul_of_nonneg_left hnorm hqnonneg
          have hmul2 := mul_le_mul hmul hinv (inv_nonneg.mpr hzre.le) (by positivity)
          calc
            (q : ℝ) * ‖z‖ * z.re⁻¹ ≤ (q : ℝ) * (|τ| + 3) * (20 / 3) := hmul2
            _ = (20 / 3) * ((q : ℝ) * (|τ| + 3)) := by ring
        have hA0 : 0 ≤ (q : ℝ) * (|τ| + 3) := by positivity
        calc
          ‖DirichletCharacter.LFunction χ z‖ ≤ (q : ℝ) * ‖z‖ / z.re := h1
          _ ≤ (20 / 3) * ((q : ℝ) * (|τ| + 3)) := hbound
          _ ≤ 20 * ((q : ℝ) * (|τ| + 3)) := by linarith [hA0]
          _ = 20 * (q : ℝ) * (|τ| + 3) := by ring
      )
      (by
        have h1 : 1 / LeanLab.PNTPort.DirichletZF.Z ≤ 1 := by
          rw [div_le_one LeanLab.PNTPort.DirichletZF.Z_pos]; exact hZ1
        have h2 : (60 : ℝ) ≤ 20 * (q : ℝ) * (|τ| + 3) := by
          have ht : (0 : ℝ) ≤ |τ| := abs_nonneg τ
          have h3 : (3 : ℝ) ≤ |τ| + 3 := by
            calc (3 : ℝ) ≤ 3 + |τ| := le_add_of_nonneg_right ht
              _ = |τ| + 3 := by ring
          have hprod : (3 : ℝ) ≤ (q : ℝ) * (|τ| + 3) := by
            calc (3 : ℝ) = 1 * 3 := by norm_num
              _ ≤ (q : ℝ) * (|τ| + 3) := mul_le_mul hq0 h3 (by norm_num) (by linarith [hq0])
          have hmul : 20 * 3 ≤ 20 * ((q : ℝ) * (|τ| + 3)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 20)
          calc (60 : ℝ) = 20 * 3 := by norm_num
            _ ≤ 20 * ((q : ℝ) * (|τ| + 3)) := hmul
            _ = 20 * (q : ℝ) * (|τ| + 3) := by ring
        linarith)
      (hdist_cen σ hσ1 hσ2) hLs hη0
      (by
        intro ρ hρzero hρdisc
        have hdisc' : ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 33 / 25 := by
          have heq : (3 / 2 : ℝ) * (22 / 25) = 33 / 25 := by norm_num
          linarith
        have his := L_zero_disc_isNTZero_k7q2 hχ1 hρzero hdisc'
        simpa [hs] using hgood ρ his)
    have hMa : (20 * (q : ℝ) * (|τ| + 3)) / (1 / LeanLab.PNTPort.DirichletZF.Z) =
        20 * (q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z := by
      field_simp [LeanLab.PNTPort.DirichletZF.Z_pos.ne']
    rw [hMa] at hbc
    have hcoef : Kbase + 1 / (Real.log ((9 / 10 : ℝ) / (22 / 25)) * η) ≤
        Kexpr * (1 / η) := by
      have hinv : (1 : ℝ) ≤ 1 / η := (by simpa [one_div] using (one_le_inv₀ hη0).mpr (by linarith [hηle]))
      have hKb0 : 0 ≤ Kbase := by
        rw [hKbdef]
        have h1 : 0 < Real.log ((9 / 10 : ℝ) / (89 / 100)) := by apply Real.log_pos; norm_num
        have h3 : (0 : ℝ) < (9 / 10 : ℝ) ^ 2 / (89 / 100) - 89 / 100 := by norm_num
        have h4 : (0 : ℝ) < (22 / 25 : ℝ) - 87 / 100 := by norm_num
        positivity
      have heq : Kbase + 1 / (Real.log ((9 / 10 : ℝ) / (22 / 25)) * η) =
          Kbase + (1 / Real.log ((9 / 10 : ℝ) / (22 / 25))) * (1 / η) := by
        field_simp
      rw [heq, hKedef]
      have hKble : Kbase ≤ Kbase * (1 / η) := by
        have := mul_le_mul_of_nonneg_left hinv hKb0
        simpa using this
      have hprod : Kbase * (1 / η) +
          (1 / Real.log ((9 / 10 : ℝ) / (22 / 25))) * (1 / η) =
          (Kbase + 1 / Real.log ((9 / 10 : ℝ) / (22 / 25))) * (1 / η) := by ring
      linarith
    have hlogarg := hlogbound_nonprincipal q hq1
    have hbc' : ‖deriv (DirichletCharacter.LFunction χ) hs /
        DirichletCharacter.LFunction χ hs‖ ≤
        Kexpr * (1 / η) *
          Real.log (20 * (q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) := by
      -- log version
      have hbc'' : ‖deriv (DirichletCharacter.LFunction χ) hs /
          DirichletCharacter.LFunction χ hs‖ ≤
          (Kbase + 1 / (Real.log ((9 / 10 : ℝ) / (22 / 25)) * η)) *
            Real.log (20 * (q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) := by
        simpa [hKbdef, hKedef] using hbc
      have hlogpos : 0 ≤ Real.log (20 * (q : ℝ) * (|τ| + 3) *
          LeanLab.PNTPort.DirichletZF.Z) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ 20 * (q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z := by
          have hZ := LeanLab.PNTPort.DirichletZF.one_le_Z
          have hq' : (1 : ℝ) ≤ (q : ℝ) := hq0
          have hr0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
          have hτ3 : (1 : ℝ) ≤ |τ| + 3 := by
            calc (1 : ℝ) ≤ 3 := by norm_num
              _ ≤ 3 + |τ| := le_add_of_nonneg_right hr0
              _ = |τ| + 3 := by ring
          have hB : (1 : ℝ) ≤ (q : ℝ) * (|τ| + 3) := by
            have := mul_le_mul hq' hτ3 (by norm_num) (by linarith)
            simpa using this
          have hC : (1 : ℝ) ≤ (q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z := by
            have := mul_le_mul hB hZ (by norm_num) (by linarith)
            simpa using this
          have hA : (1 : ℝ) ≤ 20 * ((q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) := by
            calc (1 : ℝ) = 1 * 1 := by norm_num
              _ ≤ 20 * ((q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) :=
                  mul_le_mul (by norm_num) hC (by norm_num) (by linarith)
          calc (1 : ℝ) ≤ 20 * ((q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) := hA
            _ = 20 * (q : ℝ) * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z := by ring
        linarith
      exact hbc''.trans (mul_le_mul_of_nonneg_right hcoef hlogpos)
    calc
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + τ * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + τ * I)‖
          = ‖deriv (DirichletCharacter.LFunction χ) hs /
              DirichletCharacter.LFunction χ hs‖ := by simp [hs]
      _ ≤ Kexpr * (1 / η) *
            ((1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
              (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) := by
          exact hbc'.trans (mul_le_mul_of_nonneg_left (hlogbound_nonprincipal q hq1)
            (by positivity : 0 ≤ Kexpr * (1 / η)))
      _ ≤ CH * (1 / η) *
            (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
          rw [hCHdef]
          have hSpos : 0 ≤ 1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) := by
            have hlogq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
            linarith
          have hcoef2 : Kexpr * (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) ≤
              (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) := by
            have hZ := LeanLab.PNTPort.DirichletZF.Z_pos
            have he : (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) =
                Kexpr * (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) +
                  (2 * Kexpr + 40 * Kexpr * LeanLab.PNTPort.DirichletZF.Z + 3 +
                    60 * LeanLab.PNTPort.DirichletZF.Z) := by ring
            rw [he]
            have hKZ0 : 0 ≤ Kexpr * LeanLab.PNTPort.DirichletZF.Z :=
              mul_nonneg hKpos.le hZ.le
            linarith [hKpos, hZ, hKZ0]
          have h2 : Kexpr * (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
                ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) ≤
              ((Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z)) *
                ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) := by
            have hA := mul_le_mul_of_nonneg_left hcoef2
              (by positivity : 0 ≤ (1 / η) *
                (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)))
            calc
              Kexpr * (1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
                    ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)))
                  = ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) *
                      (Kexpr * (1 + 20 * LeanLab.PNTPort.DirichletZF.Z)) := by ring
              _ ≤ ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) *
                      ((Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z)) := hA
              _ = ((Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z)) *
                    ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) := by ring
          calc
            Kexpr * (1 / η) * ((1 + 20 * LeanLab.PNTPort.DirichletZF.Z) *
                (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)))
                = (Kexpr * (1 + 20 * LeanLab.PNTPort.DirichletZF.Z)) *
                    ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) := by ring
            _ ≤ ((Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z)) *
                    ((1 / η) * (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) := h2
            _ = (Kexpr + 1) * (3 + 60 * LeanLab.PNTPort.DirichletZF.Z) * (1 / η) *
                    (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by ring

end LeanLab.HardyLittlewood1923.Decomp448d

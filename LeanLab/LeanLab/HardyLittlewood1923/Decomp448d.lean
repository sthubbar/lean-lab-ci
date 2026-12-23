import LeanLab.HardyLittlewood1923.Decomp415c
import LeanLab.HardyLittlewood1923.Decomp448dHelpersB
import LeanLab.HardyLittlewood1923.Decomp354h
import LeanLab.HardyLittlewood1923.Inducing448

/-!
AI wrote this Lean code for CODEX task448.
P0004 pages 19 and 20 equations 2.825 to 2.834.
Goldbach is OPEN.
-/
namespace LeanLab.HardyLittlewood1923.Decomp448d
open Complex Real Set Filter MeasureTheory
open LeanLab.HardyLittlewood1923.U1438
open LeanLab.HardyLittlewood1923.Decomp276a
open LeanLab.HardyLittlewood1923.Decomp415c


private theorem residue_sum_le_k7q2 {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    {A : ℝ} (hA : 0 ≤ A)
    (hZ : LeanLab.HardyLittlewood1923.U1473.NoZerosRightPrim Θ)
    (hcount : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ t : ℝ, 0 ≤ t → ∀ s : Finset ℂ,
        (∀ ρ ∈ s, U1479.IsNTZero χ ρ ∧ t ≤ |ρ.im| ∧ |ρ.im| ≤ t + 1) →
          ∑ ρ ∈ s, U1479.mult χ ρ ≤ A * Real.log ((q : ℝ) * (t + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (z : ℂ), 0 < z.re → ‖z‖ ≤ 7 → ∀ (s : Finset ℂ),
      (∀ ρ ∈ s, U1479.IsNTZero χ ρ) →
      ∑ ρ ∈ s, ‖-(U1479.mult χ ρ : ℂ) *
          (Complex.Gamma ρ * z ^ (-ρ))‖ ≤
        C * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-Θ) *
          (π / 2 - |Complex.arg z|) ^ (-Θ - 1 / 2) *
          Real.log (1 / (π / 2 - |Complex.arg z|) + 2) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨CG, hCGpos, hCG⟩ := gamma_kernel_twentieth_k7q2
  refine ⟨CG * 7 * (10000 * max A 1) * (2 / Real.log 2), by positivity, ?_⟩
  intro q _ χ hχ z hz hzle s hs
  set δ : ℝ := π / 2 - |Complex.arg z| with hδdef
  have hδ0 : 0 < δ := Task52.kernel_decay_pos hz
  have hδle : δ ≤ π / 2 := by
    have := abs_nonneg (Complex.arg z)
    rw [hδdef]; linarith
  have hδ2 : δ ≤ 2 := by
    have hpi := Real.pi_lt_four
    linarith
  have hpt : ∀ ρ ∈ s, ‖-(U1479.mult χ ρ : ℂ) *
      (Complex.Gamma ρ * z ^ (-ρ))‖ ≤
      CG * 7 * ‖z‖ ^ (-Θ) *
        (U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
          Real.exp (-(δ * |ρ.im|))) := by
    intro ρ hρs
    have hIs := hs ρ hρs
    have hb := U1479.zero_re_bounds hZ hχ hIs
    have hβ0 : 0 ≤ ρ.re := by linarith [hb.2, hΘ1]
    have hβΘ : ρ.re ≤ Θ := hb.1
    have hβlow : 1 / 5 ≤ ρ.re := by linarith [hb.2, hΘ1]
    have hβup : ρ.re ≤ 3 / 2 := by linarith [hΘ1]
    have hkg := hCG z ρ hz hβlow hβup
    have hGam : ‖Complex.Gamma ρ * z ^ (-ρ)‖ ≤
        CG * ‖z‖ ^ (-ρ.re) * (1 + |ρ.im|) ^ (ρ.re - 1 / 2) *
          Real.exp (-(δ * |ρ.im|)) := by
      rw [hδdef]
      simpa [mul_assoc] using hkg
    have hzpow := rpow_neg_le_const_rpow_neg_k7q2 hz hzle hβ0 hβΘ (by linarith [hΘ1])
    have hpowim : (1 + |ρ.im|) ^ (ρ.re - 1 / 2) ≤
        (1 + |ρ.im|) ^ (Θ - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ρ.im]) (by linarith)
    have hm := U1479.mult_nonneg χ ρ
    have hresnorm : ‖-(U1479.mult χ ρ : ℂ) *
        (Complex.Gamma ρ * z ^ (-ρ))‖ =
        U1479.mult χ ρ * ‖Complex.Gamma ρ * z ^ (-ρ)‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hm]
    rw [hresnorm]
    have h1 : U1479.mult χ ρ * ‖Complex.Gamma ρ * z ^ (-ρ)‖ ≤
        U1479.mult χ ρ * (CG * ‖z‖ ^ (-ρ.re) * (1 + |ρ.im|) ^ (ρ.re - 1 / 2) *
          Real.exp (-(δ * |ρ.im|))) :=
      mul_le_mul_of_nonneg_left hGam hm
    have hstep1 : CG * ‖z‖ ^ (-ρ.re) * (1 + |ρ.im|) ^ (ρ.re - 1 / 2) ≤
        CG * (7 * ‖z‖ ^ (-Θ)) * (1 + |ρ.im|) ^ (Θ - 1 / 2) := by
      have hzpow0 : 0 ≤ ‖z‖ ^ (-ρ.re) := Real.rpow_nonneg (norm_nonneg _) _
      have hCGle : 0 ≤ CG := hCGpos.le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hzpow hCGle
      · exact hpowim
      · exact Real.rpow_nonneg (by linarith [abs_nonneg ρ.im]) _
      · exact mul_nonneg hCGle (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))
    have h2 : U1479.mult χ ρ *
          (CG * ‖z‖ ^ (-ρ.re) * (1 + |ρ.im|) ^ (ρ.re - 1 / 2) *
            Real.exp (-(δ * |ρ.im|))) ≤
        CG * 7 * ‖z‖ ^ (-Θ) *
          (U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
            Real.exp (-(δ * |ρ.im|))) := by
      have hposm : 0 ≤ U1479.mult χ ρ := hm
      have hposs : 0 ≤ Real.exp (-(δ * |ρ.im|)) := Real.exp_nonneg _
      calc
        U1479.mult χ ρ * (CG * ‖z‖ ^ (-ρ.re) *
              (1 + |ρ.im|) ^ (ρ.re - 1 / 2) * Real.exp (-(δ * |ρ.im|)))
            = (CG * ‖z‖ ^ (-ρ.re) * (1 + |ρ.im|) ^ (ρ.re - 1 / 2)) *
                U1479.mult χ ρ * Real.exp (-(δ * |ρ.im|)) := by ring
        _ ≤ (CG * (7 * ‖z‖ ^ (-Θ)) * (1 + |ρ.im|) ^ (Θ - 1 / 2)) *
                U1479.mult χ ρ * Real.exp (-(δ * |ρ.im|)) := by
            gcongr
        _ = CG * 7 * ‖z‖ ^ (-Θ) *
              (U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
                Real.exp (-(δ * |ρ.im|))) := by ring
    exact h1.trans h2
  have hsum_le : ∑ ρ ∈ s, ‖-(U1479.mult χ ρ : ℂ) *
        (Complex.Gamma ρ * z ^ (-ρ))‖ ≤
      CG * 7 * ‖z‖ ^ (-Θ) *
        ∑ ρ ∈ s, U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
          Real.exp (-(δ * |ρ.im|)) := by
    calc
      ∑ ρ ∈ s, ‖-(U1479.mult χ ρ : ℂ) *
          (Complex.Gamma ρ * z ^ (-ρ))‖
          ≤ ∑ ρ ∈ s, CG * 7 * ‖z‖ ^ (-Θ) *
              (U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
                Real.exp (-(δ * |ρ.im|))) := Finset.sum_le_sum hpt
      _ = _ := by rw [← Finset.mul_sum]
  have hzero := zero_sum_le_k7q2 hΘ0 hΘ1 hA (hcount q χ hχ) hδ0 hδ2 s hs
  have hδpow0 : 0 ≤ δ ^ (-(Θ + 1 / 2)) := Real.rpow_nonneg hδ0.le _
  have hLpos : 0 < Real.log (1 / δ + 2) := by
    apply Real.log_pos
    have : 0 < 1 / δ := one_div_pos.mpr hδ0
    linarith
  have hLge_log2 : Real.log 2 ≤ Real.log (1 / δ + 2) := by
    apply Real.log_le_log (by norm_num)
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ0
    linarith
  have hqlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) + 1) := by
    apply Real.log_le_log (by norm_num)
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q) : 1 ≤ q)
    linarith
  have hqlog_pos : 0 < Real.log ((q : ℝ) + 1) := hlog2pos.trans_le hqlog_ge
  have hsum_abs : Real.log ((q : ℝ) + 1) +
      Real.log (1 / δ + 2) ≤
      (2 / Real.log 2) * (Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2)) := by
    have hmul1 : Real.log ((q : ℝ) + 1) * Real.log 2 ≤
        Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2) :=
      mul_le_mul_of_nonneg_left hLge_log2 hqlog_pos.le
    have hmul2 : Real.log 2 * Real.log (1 / δ + 2) ≤
        Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2) :=
      mul_le_mul_of_nonneg_right hqlog_ge hLpos.le
    rw [show (2 / Real.log 2) *
        (Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2)) =
        (2 * (Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2))) /
          Real.log 2 by ring]
    rw [le_div_iff₀ hlog2pos]
    nlinarith
  calc
    ∑ ρ ∈ s, ‖-(U1479.mult χ ρ : ℂ) *
        (Complex.Gamma ρ * z ^ (-ρ))‖
        ≤ CG * 7 * ‖z‖ ^ (-Θ) *
          ∑ ρ ∈ s, U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
            Real.exp (-(δ * |ρ.im|)) := hsum_le
    _ ≤ CG * 7 * ‖z‖ ^ (-Θ) *
          ((10000 * max A 1) * δ ^ (-(Θ + 1 / 2)) *
            (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2))) := by
          apply mul_le_mul_of_nonneg_left hzero
          have : 0 ≤ ‖z‖ ^ (-Θ) := Real.rpow_nonneg (norm_nonneg _) _
          positivity
    _ ≤ CG * 7 * ‖z‖ ^ (-Θ) *
          ((10000 * max A 1) * δ ^ (-(Θ + 1 / 2)) *
            ((2 / Real.log 2) *
              (Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2)))) := by
          have hfac : 0 ≤ CG * 7 * ‖z‖ ^ (-Θ) *
              (10000 * max A 1 * δ ^ (-(Θ + 1 / 2))) := by
            have : 0 ≤ ‖z‖ ^ (-Θ) := Real.rpow_nonneg (norm_nonneg _) _
            positivity
          have h := mul_le_mul_of_nonneg_left hsum_abs hfac
          calc
            CG * 7 * ‖z‖ ^ (-Θ) *
              ((10000 * max A 1) * δ ^ (-(Θ + 1 / 2)) *
                (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2)))
                = (CG * 7 * ‖z‖ ^ (-Θ) *
                    (10000 * max A 1 * δ ^ (-(Θ + 1 / 2)))) *
                    (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2)) := by ring
            _ ≤ (CG * 7 * ‖z‖ ^ (-Θ) *
                    (10000 * max A 1 * δ ^ (-(Θ + 1 / 2)))) *
                    ((2 / Real.log 2) *
                      (Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2))) := h
            _ = CG * 7 * ‖z‖ ^ (-Θ) *
                  ((10000 * max A 1) * δ ^ (-(Θ + 1 / 2)) *
                    ((2 / Real.log 2) *
                      (Real.log ((q : ℝ) + 1) * Real.log (1 / δ + 2)))) := by ring
    _ = CG * 7 * (10000 * max A 1) * (2 / Real.log 2) *
          Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-Θ) * δ ^ (-(Θ + 1 / 2)) *
          Real.log (1 / δ + 2) := by ring
    _ = _ := by
      rw [hδdef]
      have hexp : -(Θ + 1 / 2) = -Θ - 1 / 2 := by ring
      rw [hexp]

private theorem primitive_character_bound_k7q2 {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ)
    (hΘ1 : Θ < 47 / 64) (hZ : NoZerosRight Θ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ q : ℕ, 1 ≤ q → q ≤ Nat.sqrt n → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → ∀ θ : ℝ, |θ| ≤ 2 * π →
        ‖characterError n q χ θ‖ ≤
          C * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) ^ A := by
  obtain ⟨A0, hA0, hcount0⟩ := U1482.zeroCountUnit
  have hcount_all : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ t : ℝ, 0 ≤ t → ∀ s : Finset ℂ,
        (∀ ρ ∈ s, U1479.IsNTZero χ ρ ∧ t ≤ |ρ.im| ∧ |ρ.im| ≤ t + 1) →
          ∑ ρ ∈ s, U1479.mult χ ρ ≤ A0 * Real.log ((q : ℝ) * (t + 2)) := by
    intro q _ χ hχ t ht s hs
    exact (hcount0 q χ hχ t ht).2 s hs
  obtain ⟨Cres, hCrespos, hresidue⟩ :=
    residue_sum_le_k7q2 hΘ0 hΘ1 hA0 (U1473.noZerosRightPrim_of hZ) hcount_all
  obtain ⟨Cv, hCvpos, hvert⟩ :=
    vertical_integral_le_k7q2 hΘ0 hΘ1 (U1473.noZerosRightPrim_of hZ)
  set C : ℝ := Cres + Cv + 2 / Real.log 2 with hCdef
  have hCnonneg : 0 ≤ C := by rw [hCdef]; positivity
  refine ⟨1, C, hCnonneg, fun n hn q hq hqN χ hχ θ hθ => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  have hcount_q := hcount_all q χ hχ
  have hnpos : 0 < n := by omega
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hZprim : U1473.NoZerosRightPrim Θ := U1473.noZerosRightPrim_of hZ
  let z : ℂ := Decomp276b.localY n θ
  have hzre : 0 < z.re := by dsimp [z]; exact localY_pos_re_k7q2 hnpos θ
  have hznorm : ‖z‖ ≤ 7 := by
    dsimp [z]
    have h := localY_norm_le_k7q2 hn hθ
    have hp := Real.pi_lt_d2
    linarith
  set σ0 : ℝ := (1 + Θ) / 2 with hσ0def
  have hσ0gt : Θ < σ0 := by rw [hσ0def]; linarith [hΘ1]
  have hσ0ge : (1 : ℝ) / 2 ≤ σ0 := by rw [hσ0def]; linarith [hΘ0]
  have hσ0lt : σ0 < 1 := by rw [hσ0def]; linarith [hΘ1]
  let K : ℂ → ℂ := Task52.weightedKernel χ z
  have hshift : characterError n q χ θ = (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ, K ((σ0 : ℂ) + t * I)) := by
    rw [characterError_eq_weighted_k7q2 hχ θ]
    exact Task52.weightedSum_shift_primitive hZprim hχ hσ0gt hσ0ge hσ0lt hzre
  have hchoose : ∀ j : ℕ, ∃ T : ℝ, (j : ℝ) + 1 ≤ T ∧ T ≤ (j : ℝ) + 2 ∧
      ∀ ρ : ℂ, U1479.IsNTZero χ ρ →
        1 / (8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2) ≤
          |T - (|ρ.im|)| := by
    intro j
    have h := exists_good_height_k7q2 hχ hA0 hcount_q (j + 1) (by omega)
    obtain ⟨T, hT1, hT2, hT3⟩ := h
    refine ⟨T, ?_, ?_, hT3⟩
    · simpa using hT1
    · have hT2' := hT2; push_cast at hT2'; linarith
  choose T hT using hchoose
  let η : ℕ → ℝ := fun j =>
    1 / (8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2)
  have hTlow : ∀ j : ℕ, (j : ℝ) + 1 ≤ T j := fun j => (hT j).1
  have hTup : ∀ j : ℕ, T j ≤ (j : ℝ) + 2 := fun j => (hT j).2.1
  have hTsep : ∀ j : ℕ, ∀ ρ : ℂ, U1479.IsNTZero χ ρ → η j ≤ |T j - (|ρ.im|)| :=
    fun j ρ hρ => (hT j).2.2 ρ hρ
  have hTpos : ∀ j : ℕ, 0 < T j := by
    intro j; have := hTlow j; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hηpos : ∀ j : ℕ, 0 < η j := by
    intro j
    dsimp [η]
    have hlogpos : 0 < Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) := by
      apply Real.log_pos
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h6 : (6 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 5) := by push_cast; linarith
      have hmul : (1 : ℝ) * 6 ≤ (q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5) :=
        mul_le_mul hq0 h6 (by norm_num) (by positivity)
      linarith
    positivity
  have hηle : ∀ j : ℕ, η j ≤ 1 / 2 := by
    intro j
    dsimp [η]
    have hlogpos : 0 < Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) := by
      apply Real.log_pos
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h6 : (6 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 5) := by push_cast; linarith
      have hmul : (1 : ℝ) * 6 ≤ (q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5) :=
        mul_le_mul hq0 h6 (by norm_num) (by positivity)
      linarith
    have hDpos : 0 < 8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2 := by
      positivity
    rw [div_le_iff₀ hDpos]
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) := hlogpos.le
    have hprod : 0 ≤ A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) :=
      mul_nonneg hA0 hlog0
    have hrew : (1 / 2) * (8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2) =
        4 * (A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5))) + 1 := by ring
    rw [hrew]
    linarith [hprod]
  let B : ℝ := 8 * A0 * (7 + Real.log ((q : ℝ) + 1)) + 2
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have hlogq1 : 0 ≤ Real.log ((q : ℝ) + 1) := by
      apply Real.log_nonneg
      have hqnat : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have h1 : 0 ≤ 8 * A0 * (7 + Real.log ((q : ℝ) + 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith)
    linarith
  have hηbig : ∀ j : ℕ, 1 / η j ≤ B * ((j : ℝ) + 1) := by
    intro j
    have hlogpos : 0 < Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) := by
      apply Real.log_pos
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h6 : (6 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 5) := by push_cast; linarith
      have hmul : (1 : ℝ) * 6 ≤ (q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5) :=
        mul_le_mul hq0 h6 (by norm_num) (by positivity)
      linarith
    have hDpos : 0 < 8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2 := by
      positivity
    have hinv : 1 / η j =
        8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2 := by
      dsimp [η]; field_simp [hDpos.ne']
    rw [hinv]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hlogmul : Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) =
        Real.log (q : ℝ) + Real.log ((j : ℝ) + 6) := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
      have hj6 : (0 : ℝ) < (j : ℝ) + 6 := by linarith
      have hcast : (((j + 1 : ℕ) : ℝ) + 5) = (j : ℝ) + 6 := by push_cast; ring
      rw [hcast]
      exact Real.log_mul hqpos.ne' hj6.ne'
    have hlogq : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) (by linarith)
    have hlogj : Real.log ((j : ℝ) + 6) ≤ (j : ℝ) + 6 :=
      Real.log_le_self (by linarith)
    have hj6le : (j : ℝ) + 6 ≤ 7 * ((j : ℝ) + 1) := by linarith
    have hlogq_nonneg : 0 ≤ Real.log ((q : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hlogqle : Real.log ((q : ℝ) + 1) ≤
        Real.log ((q : ℝ) + 1) * ((j : ℝ) + 1) := by
      have hprodL : 0 ≤ Real.log ((q : ℝ) + 1) * (j : ℝ) :=
        mul_nonneg hlogq_nonneg (Nat.cast_nonneg j)
      have hrew : Real.log ((q : ℝ) + 1) * ((j : ℝ) + 1) =
          Real.log ((q : ℝ) + 1) * (j : ℝ) + Real.log ((q : ℝ) + 1) := by ring
      rw [hrew]
      linarith [hprodL]
    have hlogbound : Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) ≤
        (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) := by
      rw [hlogmul]
      have hrew : (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) =
          7 * ((j : ℝ) + 1) + Real.log ((q : ℝ) + 1) * ((j : ℝ) + 1) := by ring
      rw [hrew]
      linarith [hlogq, hlogj, hj6le, hlogqle]
    have hmul := mul_le_mul_of_nonneg_left hlogbound hA0
    have h2 : (2 : ℝ) ≤ 2 * ((j : ℝ) + 1) := by linarith
    calc
      8 * A0 * Real.log ((q : ℝ) * (((j + 1 : ℕ) : ℝ) + 5)) + 2
          ≤ 8 * A0 * ((7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1)) +
              2 * ((j : ℝ) + 1) := by linarith [hmul, h2]
      _ = B * ((j : ℝ) + 1) := by dsimp only [B]; ring
  have hhor := horizontal_HIntegral_tendsto_zero_k7q2 hΘ0 hΘ1 hχ hzre hznorm hB0
    hTlow hTup hηpos hηle hTsep hηbig
  obtain ⟨hHtop, hHbot⟩ := hhor
  have hint_sigma : Integrable (fun t : ℝ => K ((σ0 : ℂ) + t * I)) :=
    Task52.weightedKernel_integrable hZprim hχ hσ0gt hσ0ge (by linarith [hΘ1])
      (by intro h; linarith [hσ0lt]) hzre
  have hconv_sigma : Tendsto (fun T : ℝ => ∫ t in (-T)..T, K ((σ0 : ℂ) + t * I))
      atTop (nhds (∫ t : ℝ, K ((σ0 : ℂ) + t * I))) :=
    intervalIntegral_tendsto_integral hint_sigma tendsto_neg_atTop_atBot tendsto_id
  have hT_atTop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun j => by have := hTlow j; linarith) tendsto_natCast_atTop_atTop
  have htail_tend : Tendsto (fun j : ℕ =>
      (∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
        ∫ t in (-(T j))..(T j), K ((σ0 : ℂ) + t * I)) atTop (nhds 0) := by
    have hc := hconv_sigma.comp hT_atTop
    have hconst : Tendsto (fun _ : ℕ => (∫ t : ℝ, K ((σ0 : ℂ) + t * I))) atTop
        (nhds (∫ t : ℝ, K ((σ0 : ℂ) + t * I))) := tendsto_const_nhds
    simpa using hconst.sub hc
  have hΔH : Tendsto (fun j : ℕ =>
      HIntegral K (1 / 5) σ0 (T j) - HIntegral K (1 / 5) σ0 (-(T j)))
      atTop (nhds 0) := by
    simpa using hHtop.sub hHbot
  have hBterm_tend : Tendsto (fun j : ℕ => (1 / (2 * (π : ℂ) * I)) *
      (HIntegral K (1 / 5) σ0 (T j) - HIntegral K (1 / 5) σ0 (-(T j))))
      atTop (nhds 0) := by
    simpa using hΔH.const_mul (1 / (2 * (π : ℂ) * I))
  have htailterm_tend : Tendsto (fun j : ℕ => (1 / (2 * (π : ℂ))) *
      ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
        ∫ t in (-(T j))..(T j), K ((σ0 : ℂ) + t * I))) atTop (nhds 0) := by
    simpa using htail_tend.const_mul (1 / (2 * (π : ℂ)))
  have hev1 : ∀ᶠ j : ℕ in atTop, ‖(1 / (2 * (π : ℂ) * I)) *
      (HIntegral K (1 / 5) σ0 (T j) - HIntegral K (1 / 5) σ0 (-(T j)))‖ < 1 := by
    have hnorm : Tendsto (fun j : ℕ => ‖(1 / (2 * (π : ℂ) * I)) *
        (HIntegral K (1 / 5) σ0 (T j) - HIntegral K (1 / 5) σ0 (-(T j)))‖)
        atTop (nhds 0) := by
      simpa using hBterm_tend.norm
    simpa using hnorm.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  have hev2 : ∀ᶠ j : ℕ in atTop, ‖(1 / (2 * (π : ℂ))) *
      ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
        ∫ t in (-(T j))..(T j), K ((σ0 : ℂ) + t * I))‖ < 1 := by
    have hnorm : Tendsto (fun j : ℕ => ‖(1 / (2 * (π : ℂ))) *
        ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
          ∫ t in (-(T j))..(T j), K ((σ0 : ℂ) + t * I))‖)
        atTop (nhds 0) := by
      simpa using htailterm_tend.norm
    simpa using hnorm.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  obtain ⟨j0, hj01, hj02⟩ := (hev1.and hev2).exists
  have hTpos0 : 0 < T j0 := hTpos j0
  obtain ⟨S0, hS0⟩ := U1479.exists_zero_finset U1482.zeroCountUnit hχ (T := T j0)
    (le_of_lt hTpos0)
  have hsep0 : ∀ ρ : ℂ, U1479.IsNTZero χ ρ → 0 < |T j0 - (|ρ.im|)| :=
    fun ρ hρ => lt_of_lt_of_le (hηpos j0) (hTsep j0 ρ hρ)
  have hrect0 := weightedKernel_rectangle_residues_k7q2 hΘ0 hΘ1 hZ hχ hzre
    hTpos0 hsep0 hS0
  have hexp := rect_edges_k7q2 K Θ (T j0)
  let R : ℂ := ∑ ρ ∈ S0, -((U1479.mult χ ρ : ℂ) *
    (Complex.Gamma ρ * z ^ (-ρ)))
  have hEq : (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)) -
      (1 / (2 * (π : ℂ) * I)) *
        (HIntegral K (1 / 5) σ0 (T j0) - HIntegral K (1 / 5) σ0 (-(T j0))) = R := by
    rw [hσ0def]
    rw [← hexp]
    exact hrect0
  have hfirst : (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)) =
      R + (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)) +
      (1 / (2 * (π : ℂ) * I)) *
        (HIntegral K (1 / 5) σ0 (T j0) - HIntegral K (1 / 5) σ0 (-(T j0))) := by
    linear_combination hEq
  have hid : characterError n q χ θ = R +
      (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)) +
      (1 / (2 * (π : ℂ) * I)) *
        (HIntegral K (1 / 5) σ0 (T j0) - HIntegral K (1 / 5) σ0 (-(T j0))) +
      (1 / (2 * (π : ℂ))) *
        ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
          ∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)) := by
    rw [hshift]
    calc
      (1 / (2 * (π : ℂ))) * (∫ t : ℝ, K ((σ0 : ℂ) + t * I))
          = (1 / (2 * (π : ℂ))) *
              (∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)) +
            (1 / (2 * (π : ℂ))) *
              ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
                ∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)) := by ring
      _ = R + (1 / (2 * (π : ℂ))) *
            (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)) +
          (1 / (2 * (π : ℂ) * I)) *
            (HIntegral K (1 / 5) σ0 (T j0) - HIntegral K (1 / 5) σ0 (-(T j0))) +
          (1 / (2 * (π : ℂ))) *
            ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
              ∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)) := by
        rw [hfirst]
  have hres_bound : ‖R‖ ≤ Cres * Real.log ((q : ℝ) + 1) *
      characterEnvelope Θ n θ := by
    dsimp only [R]
    have hsum := hresidue q χ hχ z hzre hznorm S0 (fun ρ hρ => ((hS0 ρ).mp hρ).1)
    have hsum' : Cres * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-Θ) *
        (π / 2 - |Complex.arg z|) ^ (-Θ - 1 / 2) *
          Real.log (1 / (π / 2 - |Complex.arg z|) + 2) =
        Cres * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by
      simp only [characterEnvelope]
      dsimp only [z, Decomp276c.angularGap]
      ring
    refine (norm_sum_le _ _).trans ?_
    rw [← hsum']
    simpa only [neg_mul] using hsum
  have hvert0 := hvert q χ hχ n hn θ hθ
  have hJ1_bound : ‖∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)‖ ≤
      Cv * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by
    have hslice := interval_integral_norm_le_full_k7q2
      (f := fun t : ℝ => K ((1 / 5 : ℂ) + t * I)) hvert0.1
      (a := -(T j0)) (b := T j0) (by linarith [hTpos0])
    exact hslice.trans hvert0.2
  have hA_le : ‖(1 / (2 * (π : ℂ)))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simpa using U1503.one_div_two_pi_le
  have hchar_bound : ‖characterError n q χ θ‖ ≤
      (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ + 2 := by
    rw [hid]
    have htri := norm_add_le (R + (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)) +
        (1 / (2 * (π : ℂ) * I)) *
          (HIntegral K (1 / 5) σ0 (T j0) - HIntegral K (1 / 5) σ0 (-(T j0))))
      ((1 / (2 * (π : ℂ))) *
        ((∫ t : ℝ, K ((σ0 : ℂ) + t * I)) -
          ∫ t in (-(T j0))..(T j0), K ((σ0 : ℂ) + t * I)))
    have htri1 := norm_add_le (R + (1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)))
      ((1 / (2 * (π : ℂ) * I)) *
        (HIntegral K (1 / 5) σ0 (T j0) - HIntegral K (1 / 5) σ0 (-(T j0))))
    have htri2 := norm_add_le R ((1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)))
    have h1 : ‖(1 / (2 * (π : ℂ))) *
        (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I))‖ ≤
          Cv * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by
      calc _ ≤ ‖(1 / (2 * (π : ℂ)))‖ *
            ‖∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I)‖ := norm_mul_le _ _
        _ ≤ 1 * (Cv * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ) :=
            mul_le_mul hA_le hJ1_bound (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have hnonneg_env : 0 ≤ characterEnvelope Θ n θ :=
      characterEnvelope_nonneg Θ hnpos θ
    have hlogq0 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hsum1 : Cres * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ +
        Cv * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ =
        (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by ring
    have hsum_ineq :
        ‖R‖ + ‖(1 / (2 * (π : ℂ))) *
          (∫ t in (-(T j0))..(T j0), K ((1 / 5 : ℂ) + t * I))‖ ≤
        (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by
      rw [← hsum1]; linarith [hres_bound, h1]
    linarith [htri, htri1, htri2, hsum_ineq, hj01, hj02]
  calc
    ‖characterError n q χ θ‖
        ≤ (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ + 2 :=
          hchar_bound
    _ ≤ C * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
          Real.log ((q : ℝ) + 1) ^ 1 := by
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogge : Real.log 2 ≤ Real.log ((q : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog0 : 0 ≤ Real.log ((q : ℝ) + 1) := hlog2pos.le.trans hlogge
      have he0 : 0 ≤ characterEnvelope Θ n θ := characterEnvelope_nonneg Θ hnpos θ
      have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      have hRge1 : (1 : ℝ) ≤ (q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ := by
        linarith [hq0, hs0, he0]
      have hE_le : characterEnvelope Θ n θ ≤
          (q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ := by linarith
      have h1 : (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ ≤
          (Cres + Cv) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) := by
        have hpos : 0 ≤ (Cres + Cv) * Real.log ((q : ℝ) + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hE_le hpos
        calc
          (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ
              ≤ (Cres + Cv) * Real.log ((q : ℝ) + 1) *
                  ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) := hmul
          _ = (Cres + Cv) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
                Real.log ((q : ℝ) + 1) := by ring
      have h2 : (2 : ℝ) ≤ (2 / Real.log 2) *
          ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) := by
        have hmul1 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log ((q : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2pos]
          linarith [hlogge]
        have hmul2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log ((q : ℝ) + 1) := hmul1
        have hpos2 : 0 ≤ (2 / Real.log 2) * Real.log ((q : ℝ) + 1) := by positivity
        calc (2 : ℝ) ≤ (2 / Real.log 2) * Real.log ((q : ℝ) + 1) := hmul2
          _ ≤ ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
                ((2 / Real.log 2) * Real.log ((q : ℝ) + 1)) := by
              exact le_mul_of_one_le_left hpos2 hRge1
          _ = _ := by ring
      rw [pow_one, hCdef]
      have hsum := add_le_add h1 h2
      have hrew : (Cres + Cv) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) +
          (2 / Real.log 2) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) =
          (Cres + Cv + 2 / Real.log 2) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) := by ring
      calc
        (Cres + Cv) * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ + 2
            ≤ (Cres + Cv) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
                Real.log ((q : ℝ) + 1) +
              (2 / Real.log 2) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
                Real.log ((q : ℝ) + 1) := hsum
        _ = (Cres + Cv + 2 / Real.log 2) * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
              Real.log ((q : ℝ) + 1) := hrew

/-- LEAF. P0004 pages 19 and 20 equations 2.825, 2.826 and 2.832.
For a primitive character the strip zero sum gives the angular envelope.
The principal residue is already subtracted in characterError.
There are no imprimitive Euler factors or additive Gauss averages here. -/
theorem primitive_character_bound {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    (hZ : NoZerosRight Θ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ q : ℕ, 1 ≤ q → q ≤ Nat.sqrt n → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → ∀ θ : ℝ, |θ| ≤ 2 * π →
        ‖characterError n q χ θ‖ ≤
          C * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) ^ A := by
  exact primitive_character_bound_k7q2 hΘ0 hΘ1 hZ

/-- LEAF. P0004 page 20 equation 2.833 and the imprimitive product on page 10.
The inducing primitive series differs only at prime powers dividing the level.
Their smoothed mass costs square root n times a power of log of q plus one.
This correction uses no zero free hypothesis and has no angular zero envelope. -/
theorem inducing_character_correction :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ θ : ℝ,
        ‖characterError n q χ θ -
          characterError n χ.conductor χ.primitiveCharacter θ‖ ≤
            C * Real.sqrt n * Real.log ((q : ℝ) + 1) ^ A := by
  exact Inducing448.inducing_character_correction

/-- P0004 page 21 after equation 2.834.
A common logarithmic power absorbs two levels and their two exponents. -/
theorem log_level_power_le {d q : ℕ} (hd : 1 ≤ d) (hdq : d ≤ q) (A B : ℕ) :
    Real.log ((d : ℝ) + 1) ^ A ≤
      (Real.log 2)⁻¹ ^ (A + B) * Real.log ((q : ℝ) + 1) ^ (A + B) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdlog : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d + 1))
  have hqlog : Real.log 2 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ q + 1))
  have hlog : Real.log ((d : ℝ) + 1) ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_right hdq 1))
  have hsmall : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hs : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ h2).mpr hsmall
  have hp : 1 ≤ (Real.log 2)⁻¹ * Real.log ((q : ℝ) + 1) := by
    rw [← div_eq_inv_mul]
    exact (one_le_div h2).mpr hqlog
  calc
    _ ≤ Real.log ((q : ℝ) + 1) ^ A := pow_le_pow_left₀ hdlog hlog A
    _ ≤ ((Real.log 2)⁻¹ * Real.log ((q : ℝ) + 1)) ^ A := by
      exact pow_le_pow_left₀ (h2.le.trans hqlog)
        (le_mul_of_one_le_left (h2.le.trans hqlog) hs) A
    _ ≤ ((Real.log 2)⁻¹ * Real.log ((q : ℝ) + 1)) ^ (A + B) :=
      pow_le_pow_right₀ hp (by omega)
    _ = _ := by rw [mul_pow]

/-- P0004 pages 19 to 21 equations 2.825 to 2.834.
The exact sealed one character target follows from its primitive case and inducing correction.
CONDITIONAL only on primitive_character_bound. The inducing correction is proved. -/
theorem weighted_character_bound {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    (hZ : NoZerosRight Θ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ q : ℕ, 1 ≤ q → q ≤ Nat.sqrt n → ∀ p : ℕ, p < q → p.Coprime q →
      ∀ θ : ℝ, θ ∈ Set.Icc (arcLeft (Nat.sqrt n) p q) (arcRight (Nat.sqrt n) p q) →
        ∀ χ : DirichletCharacter ℂ q,
          ‖characterError n q χ θ‖ ≤
            C * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
              Real.log ((q : ℝ) + 1) ^ A := by
  obtain ⟨A, C, hC, hc⟩ := primitive_character_bound hΘ0 hΘ1 hZ
  obtain ⟨B, D, hD, hd⟩ := inducing_character_correction
  obtain ⟨W, _, hw⟩ := Decomp354h.farey_upper_width
  refine ⟨A + B, (C + D) * (Real.log 2)⁻¹ ^ (A + B), by positivity,
    fun n hn q hq hqN p hp hpq θ hθ χ => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  have hcond : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcondq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have ht := (hw n hn q hq hqN p hp hpq θ hθ).1
  have hprim := hc n hn χ.conductor hcond (hcondq.trans hqN)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive θ ht
  have hdiff := hd n hn q hq χ θ
  have hE := characterEnvelope_nonneg Θ (by omega : 0 < n) θ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hlogcond : 0 ≤ Real.log ((χ.conductor : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) χ.conductor])
  have hA := log_level_power_le hcond hcondq A B
  have hB : Real.log ((q : ℝ) + 1) ^ B ≤
      (Real.log 2)⁻¹ ^ (A + B) * Real.log ((q : ℝ) + 1) ^ (A + B) := by
    simpa only [Nat.add_comm] using log_level_power_le hq (le_refl q) B A
  have hdc : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hcondq
  have htri : ‖characterError n q χ θ‖ ≤
      ‖characterError n q χ θ - characterError n χ.conductor χ.primitiveCharacter θ‖ +
        ‖characterError n χ.conductor χ.primitiveCharacter θ‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (characterError n q χ θ - characterError n χ.conductor χ.primitiveCharacter θ)
        (characterError n χ.conductor χ.primitiveCharacter θ)
  calc
    _ ≤ D * Real.sqrt n * Real.log ((q : ℝ) + 1) ^ B +
        C * ((χ.conductor : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
          Real.log ((χ.conductor : ℝ) + 1) ^ A := htri.trans (add_le_add hdiff hprim)
    _ ≤ D * Real.sqrt n *
          ((Real.log 2)⁻¹ ^ (A + B) * Real.log ((q : ℝ) + 1) ^ (A + B)) +
        C * ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
          ((Real.log 2)⁻¹ ^ (A + B) * Real.log ((q : ℝ) + 1) ^ (A + B)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hB (by positivity)
      · exact mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith :
            (χ.conductor : ℝ) + Real.sqrt n + characterEnvelope Θ n θ ≤
              (q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) hC)
          hA (by positivity) (by positivity)
    _ ≤ _ := by
      let F : ℝ := (Real.log 2)⁻¹ ^ (A + B) * Real.log ((q : ℝ) + 1) ^ (A + B)
      have hF0 : 0 ≤ F := by dsimp only [F]; positivity
      have hr1 : 0 ≤ D * ((q : ℝ) + characterEnvelope Θ n θ) * F := by
        dsimp only [F]
        positivity
      have hr2 : 0 ≤ C * ((q : ℝ) - (χ.conductor : ℝ)) * F := by
        apply mul_nonneg (mul_nonneg hC (by linarith [hdc])) hF0
      have hrew : ((C + D) * (Real.log 2)⁻¹ ^ (A + B)) *
            ((q : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) *
            Real.log ((q : ℝ) + 1) ^ (A + B) =
          D * Real.sqrt n * F +
            C * ((χ.conductor : ℝ) + Real.sqrt n + characterEnvelope Θ n θ) * F +
            (D * ((q : ℝ) + characterEnvelope Θ n θ) * F +
              C * ((q : ℝ) - (χ.conductor : ℝ)) * F) := by
        dsimp only [F]
        ring
      rw [hrew]
      linarith [hr1, hr2]

#print axioms log_level_power_le
#print axioms primitive_character_bound
#print axioms inducing_character_correction
#print axioms weighted_character_bound
end LeanLab.HardyLittlewood1923.Decomp448d

import LeanLab.PerelliPintz1992.Decomp97a
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The middle strip for Perelli and Pintz 1993 page 47 display 18.
The starting estimate is Perelli and Pintz 1992 page 368 display 39.
https://doi.org/10.1112/jlms/s2-47.1.41
https://www.numdam.org/item/CM_1992__82_3_355_0/
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Filter Finset Real
open LeanLab.PerelliPintz1992.Section6

/-- The finite-family form of PP1993 display 18 between seven twelfths and
three quarters follows from the Ingham estimate in PP1992 display 39.
The distance from one absorbs its unspecified logarithmic power.
CONDITIONAL ON Ingham39. -/
theorem pp1993_middle_density_of_ingham39 (hingham : Ingham39) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T →
      7 / 12 ≤ σ → σ ≤ 3 / 4 → ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        C * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * log ((q : ℝ) * T) ^ 14 := by
  obtain ⟨C, d, hC, hd, hcount⟩ := hingham
  let κ := δ / (4 * d)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let K := C / κ ^ d / log 2 ^ (14 : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro q inst T σ hT hσlo hσhi Z hZ
  let U := (q : ℝ) * T
  let p : ℕ+ := ⟨q, NeZero.pos q⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hU : 2 ≤ U := by dsimp [U]; nlinarith
  have hUp : 0 < U := by linarith
  have hlog : log 2 ≤ log U := log_le_log (by norm_num) hU
  have hlogp := hlog2.trans_le hlog
  have hκd : κ * d = δ / 4 := by dsimp [κ]; field_simp
  have hlogPow : log U ^ d ≤ U ^ (δ / 4) / κ ^ d := by
    have h := rpow_le_rpow hlogp.le (log_le_rpow_div hUp.le hκ) hd.le
    rwa [div_rpow (rpow_nonneg hUp.le _) hκ.le, ← rpow_mul hUp.le, hκd] at h
  have hcoeff : 3 / (2 - σ) ≤ (12 / 5 : ℝ) :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  have hbase : 3 * (1 - σ) / (2 - σ) ≤ (12 / 5 : ℝ) * (1 - σ) := by
    rw [show 3 * (1 - σ) / (2 - σ) = 3 / (2 - σ) * (1 - σ) by ring]
    exact mul_le_mul_of_nonneg_right hcoeff (by linarith)
  have hexp : 3 * (1 - σ) / (2 - σ) + δ / 4 ≤ (12 / 5 + δ) * (1 - σ) := by
    nlinarith only [hbase, mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 - σ by linarith) hδ.le]
  have hlogRatio : 1 ≤ log U ^ (14 : ℕ) / log 2 ^ (14 : ℕ) :=
    (le_div_iff₀ (pow_pos hlog2 _)).2 (by simpa only [one_mul] using pow_le_pow_left₀ hlog2.le hlog 14)
  have hreduce : C * U ^ (3 * (1 - σ) / (2 - σ)) * log U ^ d ≤
      K * U ^ ((12 / 5 + δ) * (1 - σ)) * log U ^ 14 := by
    calc
      _ ≤ C * U ^ (3 * (1 - σ) / (2 - σ)) * (U ^ (δ / 4) / κ ^ d) :=
        mul_le_mul_of_nonneg_left hlogPow (by positivity)
      _ = C / κ ^ d * U ^ (3 * (1 - σ) / (2 - σ) + δ / 4) := by
        rw [rpow_add hUp]
        ring
      _ ≤ C / κ ^ d * U ^ ((12 / 5 + δ) * (1 - σ)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) hexp) (by positivity)
      _ ≤ (C / κ ^ d * U ^ ((12 / 5 + δ) * (1 - σ))) *
          (log U ^ (14 : ℕ) / log 2 ^ (14 : ℕ)) :=
        le_mul_of_one_le_right (by positivity) hlogRatio
      _ = _ := by dsimp [K]; ring
  have hfinite : ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
      (analyticOrderNatAt χ.LFunction ρ : ENNReal) ≤ allCharacterCount p σ T := by
    classical
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, zeroCount (q := p) χ σ T :=
        Finset.sum_le_sum fun χ _ => by
          rw [zeroCount_eq_sum_orders (q := p) χ σ T]
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro ρ hρ
          obtain ⟨hz, hσρ, hρ, ht⟩ := hZ χ ρ hρ
          exact (mem_zeroTruncation (q := p) χ σ T ρ).2 ⟨⟨hσρ, by linarith, hρ, ht⟩, hz⟩
      _ ≤ _ := ENNReal.sum_le_tsum _
  have hb := hfinite.trans (((hcount σ T (by linarith) (by linarith) hT).1 p).trans
    (ENNReal.ofReal_le_ofReal hreduce))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (by simp))] at hreal
  have hsum (χ : DirichletCharacter ℂ q) :
      (∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ENNReal)).toReal =
        ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
    simp only [ENNReal.toReal_natCast]
  simpa only [hsum] using hreal

end LeanLab.Halupczok2012

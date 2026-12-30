import LeanLab.HardyLittlewood1923.U1482ZeroCount

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
Supply the total zero count for the short interval Siegel Walfisz route
from the existing unit height count. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open LeanLab.HardyLittlewood1923

/-- Davenport, Multiplicative Number Theory, chapter 16, page 101 display 1
and page 102 display 3. The zeros of a primitive Dirichlet L function in the
open critical strip up to height T have total multiplicity at most a constant
times T log qT. The same bound holds for each finite subset of those zeros. -/
theorem p15_L_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        C * T * Real.log ((q : ℝ) * T) := by
  classical
  obtain ⟨A, hA, hunit⟩ := U1482.zeroCountUnit
  refine ⟨4 * (A + 1), by positivity, ?_⟩
  intro q _ χ hχ T hT Z hZ
  let heightBin (ρ : ℂ) : ℕ := ⌊|ρ.im|⌋₊
  let bins := Finset.range (⌊T⌋₊ + 1)
  have hT0 : 0 ≤ T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : T ≤ (q : ℝ) * T := le_mul_of_one_le_left hT0 hq1
  have hlog2 : Real.log 2 ≤ Real.log ((q : ℝ) * T) :=
    Real.log_le_log (by norm_num) (hT.trans hqT)
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) :=
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hlog2
  have hmaps : ∀ ρ ∈ Z, heightBin ρ ∈ bins := by
    intro ρ hρ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (hZ ρ hρ).2.2.2))
  have hslice (j : ℕ) (hj : j ∈ bins) :
      (∑ ρ ∈ Z.filter (fun ρ => heightBin ρ = j), U1479.mult χ ρ) ≤
        2 * A * Real.log ((q : ℝ) * T) := by
    have hjT : (j : ℝ) ≤ T :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (Nat.floor_le hT0)
    have hlocal := (hunit q χ hχ (j : ℝ) (Nat.cast_nonneg j)).2
      (Z.filter (fun ρ => heightBin ρ = j)) (fun ρ hρ => by
        obtain ⟨hρZ, hbin⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hz, hleft, hright, _⟩ := hZ ρ hρZ
        have hlo : (heightBin ρ : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
        have hhi : |ρ.im| < (heightBin ρ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hbin] at hlo hhi
        exact ⟨⟨hz, hleft, hright⟩, hlo, hhi.le⟩)
    have harg : (q : ℝ) * ((j : ℝ) + 2) ≤ 2 * ((q : ℝ) * T) := by
      calc
        _ ≤ (q : ℝ) * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    have hlog := Real.log_le_log
      (mul_pos (by positivity : (0 : ℝ) < q) (by positivity : 0 < (j : ℝ) + 2)) harg
    rw [Real.log_mul (x := (2 : ℝ)) (y := (q : ℝ) * T) (by norm_num)
      (ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < (2 : ℝ)) (hT.trans hqT)))] at hlog
    refine hlocal.trans ?_
    have hlogBound : Real.log ((q : ℝ) * ((j : ℝ) + 2)) ≤
        2 * Real.log ((q : ℝ) * T) := by linarith
    exact (mul_le_mul_of_nonneg_left hlogBound hA).trans_eq (by ring)
  have hbins : (bins.card : ℝ) ≤ 2 * T := by
    simp only [bins, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hT0]
  change (∑ ρ ∈ Z, U1479.mult χ ρ) ≤ _
  calc
    _ = ∑ j ∈ bins, ∑ ρ ∈ Z.filter (fun ρ => heightBin ρ = j), U1479.mult χ ρ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (U1479.mult χ)).symm
    _ ≤ ∑ _j ∈ bins, 2 * A * Real.log ((q : ℝ) * T) := Finset.sum_le_sum hslice
    _ = (bins.card : ℝ) * (2 * A * Real.log ((q : ℝ) * T)) := by simp
    _ ≤ (2 * T) * (2 * A * Real.log ((q : ℝ) * T)) :=
      mul_le_mul_of_nonneg_right hbins (by positivity)
    _ ≤ _ := by
      calc
        _ = (4 * A) * (T * Real.log ((q : ℝ) * T)) := by ring
        _ ≤ (4 * (A + 1)) * (T * Real.log ((q : ℝ) * T)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hT0 hlog0)
        _ = _ := by ring

end LeanLab.KumchevLiu2007.Task556a

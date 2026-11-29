/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockSquareShortEnergy628
import LeanLab.KumchevLiu2007.Gallagher634

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 6 before display 20. Real Gallagher smoothing turns the
single character short sum mean square into its Fourier energy on the arc.
CONDITIONAL ON block_square_character_short_energy. -/
theorem block_square_character_energy :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ β in -((q : ℝ) * (H / Real.log X ^ B))⁻¹..((q : ℝ) * (H / Real.log X ^ B))⁻¹,
              ‖∑ m ∈ squareWindow (windowY X ε),
                (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
                  (if χ = 1 then ((Task556a.f2Weight
                      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                   else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hshort⟩ := block_square_character_short_energy B hB ε hε hε'
  refine ⟨π ^ 2 * C, max 3 X0, by positivity, ?_⟩
  intro X H hX hlo hhi q hq hqP χ
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX0' : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0' _
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hH : 0 < H :=
    (mul_pos (Real.rpow_pos_of_pos hX0' _) (zpow_pos hP _)).trans_le hlo
  let R := (q : ℝ) * (H / P)
  have hR : 0 < R := mul_pos (by exact_mod_cast hq) (div_pos hH hP)
  let c : ℕ → ℂ := fun m =>
    roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
      (if χ = 1 then ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
       else 0)
  let f : ℕ → ℝ := fun m => (m : ℝ) ^ 2
  have hf : ∀ m ∈ squareWindow Y, Y / 4 ≤ f m ∧ f m ≤ Y := by
    intro m hm
    have hwin := (Finset.mem_filter.mp hm).2
    have hs := Real.sq_sqrt hY.le
    have hr := Real.sqrt_nonneg Y
    dsimp [f]
    constructor <;> nlinarith [hwin.1, hwin.2, sq_nonneg (m : ℝ)]
  have hb : (2 : ℝ) * (R / 2) * R⁻¹ ≤ 1 := by
    field_simp
    ring_nf
    exact le_rfl
  have h := LeanLab.BHP1997.Gallagher605.gallagher_window_smoothing
    (squareWindow Y) c f (show 0 < R / 2 by positivity)
    (T := R⁻¹) (inv_pos.mpr hR).le (by linarith [hb])
  rw [Task634.frequencyWindow_energy_interval (squareWindow Y) c f (R / 2)
    (Y / 4) Y (by positivity) (by linarith) hf] at h
  have he (β : ℝ) (m : ℕ) :
      LeanLab.PNTPort.LargeSieve.e (f m * β) =
        (fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) : ℂ) := by
    rw [Task556d.fourier_nat_eq_e, Nat.cast_pow]
  simp_rw [he] at h
  have hs := hshort X H ((le_max_right _ _).trans hX) hlo hhi q hq hqP χ
  have hScale : π ^ 2 / (4 * (R / 2) ^ 2) = (π / R) ^ 2 := by
    field_simp [hR.ne']
    norm_num
  rw [hScale] at h
  calc
    _ ≤ _ := h
    _ ≤ (π / R) ^ 2 * (C * R ^ 2 * P ^ (-4 : ℤ)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by
      have hp : (π / R) ^ 2 * (C * R ^ 2) = π ^ 2 * C := by
        field_simp [hR.ne']
      rw [← mul_assoc, hp]

end LeanLab.KumchevLiu2007.BlockSplit628

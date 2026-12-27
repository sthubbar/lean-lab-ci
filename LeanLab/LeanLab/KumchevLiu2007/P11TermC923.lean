/-
Kumchev and Liu, P0088 pages 4 to 7, displays 14, 15, 24 and 28.
The shorter length adds an outer band to the verified narrow-arc estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.P11TermB923

namespace LeanLab.KumchevLiu2007.Task923

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top majorArcs_antitone
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- Page 6 display 24. The local quadratic energy envelope at modulus one
fits the budget only at the length given by this exact comparison. -/
theorem local_model_energy_budget_iff {Y H P C : ℝ} (hH : 0 < H) (hP : 0 < P) :
    (P / H) * Real.sqrt Y ≤ C * P ^ (-(1 / 2 : ℝ)) ↔
      Real.sqrt Y * P ^ (3 / 2 : ℝ) ≤ C * H := by
  have hpow : P * P ^ (1 / 2 : ℝ) = P ^ (3 / 2 : ℝ) := by
    calc
      _ = P ^ (1 : ℝ) * P ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hP]; norm_num
  calc
    _ ↔ (P * Real.sqrt Y) / H ≤ C / P ^ (1 / 2 : ℝ) := by
      rw [div_mul_eq_mul_div, Real.rpow_neg hP.le, div_eq_mul_inv C]
    _ ↔ _ := by
      rw [div_le_div_iff₀ hH (Real.rpow_pos_of_pos hP _), mul_right_comm, hpow,
        mul_comm (P ^ (3 / 2 : ℝ))]

/-- Page 6 display 24. Below the square root scale, the local energy
envelope exceeds the desired budget when the cutoff passes this threshold. -/
theorem local_model_energy_budget_fails_below_root {Y H P C : ℝ}
    (hY : 0 < Y) (hH : 0 < H) (hP : 0 < P) (hC : 0 ≤ C)
    (hsmall : H ≤ Real.sqrt Y) (hcutoff : C < P ^ (3 / 2 : ℝ)) :
    C * P ^ (-(1 / 2 : ℝ)) < (P / H) * Real.sqrt Y := by
  apply lt_of_not_ge
  intro h
  have hbound := (local_model_energy_budget_iff hH hP).mp h
  have hlim : Real.sqrt Y * P ^ (3 / 2 : ℝ) ≤ Real.sqrt Y * C := by
    simpa only [mul_comm C (Real.sqrt Y)] using
      hbound.trans (mul_le_mul_of_nonneg_left hsmall hC)
  exact (not_lt_of_ge hlim) (mul_lt_mul_of_pos_left hcutoff (Real.sqrt_pos.2 hY))

/-- Page 6 display 24 and page 7 display 28. Shortening the length adds only
the band outside the narrower arcs and outside the inner major arcs. -/
theorem termC_sub_eq_outer_band {X Y H K P : ℝ} (hP1 : 1 ≤ P)
    (hH : 2 * P ^ (2 : ℕ) < H) (hHK : H ≤ K) (n : ℕ) :
    termC X Y H P n - termC X Y K P n =
      ∫ α in Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
          (primeSum X Y α * S2star Y H P α) := by
  let e : ℝ → ℂ := fun α => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))
  let f : ℝ → ℂ := fun α => e α * (primeSum X Y α * S2star Y H P α)
  let I := Set.Ioc (0 : ℝ) 1
  let M0 := majorArcs (Y * P ^ (-2 : ℤ)) P
  let M := I ∩ (majorArcs H P \ M0)
  let U := I ∩ (majorArcs K P \ M0)
  have hP : 0 < P := by linarith
  have hH0 : 0 < H := (by positivity : 0 < 2 * P ^ (2 : ℕ)).trans hH
  have hsub := majorArcs_antitone hH0 hP hHK
  have he : MemLp e ⊤ volume := by
    simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
  have hf : MemLp f ⊤ volume := he.mul (r := ⊤)
    ((primeSum_memLp_top X Y).mul (r := ⊤) (BlockSplit628.S2star_memLp_top Y H P))
  have hint : IntegrableOn f I :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  have hsplit := integral_inter_add_sdiff (measurableSet_majorArcs K P)
    (hint.mono_set (show M ⊆ I from Set.inter_subset_left))
  have hinter : M ∩ majorArcs K P = U := by
    ext α
    have hα := @hsub α
    simp only [M, U, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdiff : M \ majorArcs K P =
      I ∩ ((majorArcs H P \ M0) \ majorArcs K P) := by
    ext α
    simp only [M, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [hinter, hdiff] at hsplit
  have hU : MeasurableSet U := measurableSet_Ioc.inter
    ((measurableSet_majorArcs K P).diff (measurableSet_majorArcs _ _))
  have hmodel : (∫ α in U, f α) = termC X Y K P n := by
    unfold termC
    apply setIntegral_congr_fun hU
    intro α hα
    simp only [f, e]
    rw [S2star_eq_on_nested_major hP1 hH hHK ⟨hα.1, hα.2.1⟩]
  rw [hmodel] at hsplit
  change termC X Y H P n - termC X Y K P n =
    ∫ α in I ∩ ((majorArcs H P \ M0) \ majorArcs K P), f α
  change _ + _ = termC X Y H P n at hsplit
  rw [← hsplit]
  ring

/-- Page 6 display 24. CONDITIONAL on the supplied mean square of
the added band and the narrow-arc estimate at four times the square root
of Y times P. -/
theorem termC_wide_of_outer_band
    (hband : ∀ A : ℝ, 2 ≤ A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
        17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
          ∀ᶠ X : ℝ in atTop,
            let Y := windowY X ε
            let P := Real.log X ^ B
            let K := 4 * Real.sqrt Y * P
            ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
              H < X ^ (7 / 18 + ε) →
              H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
              H < Y ^ (2 / 3 + η) → H < K →
              (∑ n ∈ intervalNumbers X H,
                ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                    ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P),
                  fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                    (primeSum X Y α * S2star Y H P α)‖ ^ 2) ≤
                C * H * Y / Real.log X ^ (3 * A))
    (href : ∀ B ε : ℝ, 0 < B → 0 < ε → ε ≤ 5 / 6 →
      ∃ D T : ℝ, 0 < D ∧ ∀ X H : ℝ, T ≤ X →
        4 * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H →
        ∀ n, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ))) :
    ∀ A : ℝ, 2 ≤ A →
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  intro A hA
  obtain ⟨B0, hB0, hb⟩ := hband A hA
  refine ⟨max (6 * A) B0, hB0.trans_le (le_max_right _ _), ?_⟩
  intro B hB ε hlo hhi
  have hBA := (le_max_left (6 * A) B0).trans hB
  have hBp : 0 < B := by linarith
  have hε : 0 < ε := by linarith
  obtain ⟨η, C, hη, hC, hband⟩ := hb B ((le_max_right _ _).trans hB) ε hlo hhi
  obtain ⟨D, T, hD, hanchor⟩ := href B ε hBp hε hhi
  refine residue_mean_square_of_length_split termC
    (fun X => 4 * Real.sqrt (windowY X ε) * Real.log X ^ B)
    A B ε η C hBA hε hhi hη hC ?_ ⟨D, hD, ?_⟩
  · filter_upwards [hband, residue_arcs_disjoint_eventually B ε hBp.le hhi]
      with X hband hgeom
    intro H hHlo hHX hHY h718 hdiscount htheta hHK
    have heq (n : ℕ) := termC_sub_eq_outer_band (X := X) (Y := windowY X ε)
      hgeom.1 (hgeom.2.trans_lt hHlo) hHK.le n
    simpa only [heq] using hband H hHlo hHX hHY h718 hdiscount htheta hHK
  · filter_upwards [eventually_ge_atTop T] with X hX
    intro H hHK _ n
    exact hanchor X H hX hHK n

#print axioms local_model_energy_budget_iff
#print axioms local_model_energy_budget_fails_below_root
#print axioms termC_sub_eq_outer_band
#print axioms termC_wide_of_outer_band

end LeanLab.KumchevLiu2007.Task923

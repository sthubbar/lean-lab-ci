import LeanLab.KumchevLiu2007.TypeOneSquareWindowWeighted788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.InteriorHalvesAux

/-!
Kumchev and Liu, page 10 Lemma 3.1 and page 11 display 42.
Restrict the weighted Type I estimate to subintervals of the upper edge.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped Classical

theorem type_one_edge_subinterval (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        ∀ l r : ℝ, windowY X ε - H / 4 ≤ l → l ≤ r → r ≤ windowY X ε →
        (∫ s in l..r,
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 2
  let C : ℝ := 2 * (4 : ℝ) ^ (15 : ℕ) +
    8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  refine ⟨B0, by dsimp [B0]; positivity, ?_⟩
  intro B hB ε hε
  let θ : ℝ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hMargin := Eq33RouteC.log_rpow_le_eventually (A + 15) (θ / 2) (1 / 16)
    (by positivity) (by norm_num)
  have hCut := Eq33RouteC.log_rpow_le_eventually (2 * B - 1) (θ / 4) (1 / 2)
    (by positivity) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hMargin.and hCut)
  refine ⟨C, max T (Real.exp 4), by dsimp [C]; positivity, ?_, ?_⟩
  · exact (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
      (le_max_right _ _)
  intro X H hX hlo hHYlo hHY α q a hcop hqlo hqhi hdir M hM hMP am ham hsupp l r hl hlr hr
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let P' := L ^ (B - 1)
  have hXe := (le_max_right T (Real.exp 4)).trans hX
  have hX1 : 1 < X := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hXe
  have hX0 : 0 < X := by linarith
  have hL4 : 4 ≤ L := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL0 : 0 < L := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hX1.le hθ.le
  have he : ε < 7 / 18 := by
    by_contra! he
    have hpow : Y ≤ X ^ (7 / 18 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
    exact (hpow.trans hlo).not_gt hHY
  have hYX : Y ≤ X := by
    change X ^ θ ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (show θ ≤ 1 by dsimp [θ]; linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP' : 0 < P' := Real.rpow_pos_of_pos hL0 _
  have hPP' : P' ≤ P := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hEqP : P' * L = P := by
    dsimp only [P, P']
    calc
      _ = L ^ (B - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0, sub_add_cancel]
  have hB' : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B - 1 := by
    dsimp only [B0] at hB
    linarith
  have hH0 : 0 < H := by linarith
  obtain ⟨hLogMargin, hLogCut⟩ := hT X ((le_max_left _ _).trans hX)
  have hSqrt : X ^ (θ / 2) = Real.sqrt Y := by
    change X ^ (θ / 2) = Real.sqrt (X ^ θ)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hYquarter : X ^ (θ / 4) = Y ^ (1 / 4 : ℝ) := by
    change X ^ (θ / 4) = (X ^ θ) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hHmargin : Real.sqrt Y * L ^ (A + 15) ≤ H / 4 := by
    rw [hSqrt] at hLogMargin
    have hmul := mul_le_mul_of_nonneg_left hLogMargin (Real.sqrt_nonneg Y)
    rw [← mul_assoc, mul_comm (Real.sqrt Y) (1 / 16 : ℝ), mul_assoc, ← pow_two,
      Real.sq_sqrt (by linarith)] at hmul
    linarith
  have hRcap : M ≤ (Y / 2) ^ (1 / 4 : ℝ) / P' := by
    apply (le_div_iff₀ hP').2
    have hmul : M * P' ≤ L ^ (2 * B - 1) := calc
      _ ≤ P * P' := mul_le_mul_of_nonneg_right hMP hP'.le
      _ = _ := by
        dsimp only [P, P']
        rw [← Real.rpow_add hL0]
        congr 1
        ring
    rw [hYquarter] at hLogCut
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        _ = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    calc
      _ ≤ (1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ) := hmul.trans hLogCut
      _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = _ := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ Y)]
        congr 1
        ring
  have hq : 0 < q := by exact_mod_cast hP.trans hqlo
  have hqhi' : (q : ℝ) ≤ (H / 4) / P' := hqhi.trans (by
    change H / P ≤ H / 4 / P'
    rw [div_div]
    apply div_le_div_of_nonneg_left hH0.le (mul_pos (by norm_num) hP')
    rw [← hEqP]
    simpa only [mul_comm (4 : ℝ)] using mul_le_mul_of_nonneg_left hL4 hP'.le)
  have hRight := type_one_square_window_weighted_energy A (B - 1) X Y (Y / 2) (H / 4)
    α M q a hA.le hB' (by linarith) hY hYX (by linarith) hHmargin
    (by linarith) hM hRcap hcop (hPP'.trans hqlo.le) hqhi'
    (display41_of_minor hq hqhi hdir).le am (fun m _ => ham m)
  rw [show 2 * (Y / 2) = Y by ring] at hRight
  have hweight (n : ℕ) : cofactorTypeIWeight M am n = ∑ m ∈ n.divisors, am m := by
    unfold cofactorTypeIWeight
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hn => ?_
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hm, hsupp m hne⟩)
  let c (n : ℕ) : ℂ :=
    (∑ m ∈ n.divisors, am m) * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f : ℝ → ℝ := fun t =>
    ‖∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H / 4), c n‖ ^ 2
  have hRight' : (∫ t in Y / 2..Y, f t) ≤ C * (H / 4) ^ 2 / L ^ A := by
    simpa only [quadraticEnergy, hweight, c, f, C] using hRight
  have hi := short_sum_sq_intervalIntegrable (squareWindow Y) c (H / 4) (Y / 2) Y
  change (∫ t in l..r, f t) ≤ C * H ^ 2 / L ^ A
  calc
    _ ≤ ∫ t in Y / 2..Y, f t :=
      intervalIntegral.integral_mono_interval (by linarith) hlr hr
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hi
    _ ≤ C * (H / 4) ^ 2 / L ^ A := hRight'
    _ ≤ _ := by
      gcongr
      linarith

end LeanLab.KumchevLiu2007.BlockSplit628

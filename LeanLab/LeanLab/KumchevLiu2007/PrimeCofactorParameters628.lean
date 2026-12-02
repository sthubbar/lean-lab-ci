/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Task556a

/-- P0088 pages 11 and 15. The logarithmic upper bound on H ensures that the
interior lies inside the square window. The small power in the lower
bound supplies the rough cutoff in Lemma 3.4 even after logarithmic losses. -/
theorem cofactor_bulk_parameters (B ε : ℝ) (hB : 2 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ T : ℝ, 3 ≤ T ∧ ∀ X H : ℝ, T ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      0 < H ∧ H ≤ windowY X ε / 4 ∧
      windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ 2 ≤ H := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (6 * B) (show 0 < ε / 4 by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num))
  refine ⟨max 3 (max T (Real.exp 4)), le_max_left _ _, ?_⟩
  intro X H hX hlo hhi
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXT : T ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXe : Real.exp 4 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  have hL4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL : 0 < Real.log X := by linarith
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have hP4 : 4 ≤ Real.log X ^ B := by
    calc
      (4 : ℝ) ≤ Real.log X := hL4
      _ = Real.log X ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hlo hhi
  refine ⟨lt_of_lt_of_le (by positivity) hlo, ?_, ?_⟩
  · refine hhi.trans (div_le_div_of_nonneg_left hY.le (by norm_num) ?_)
    exact (show (4 : ℝ) ≤ 4 ^ (4 : ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP4 4)
  · refine le_trans ((le_div_iff₀ (pow_pos hP 4)).2 ?_) hlo
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY, windowY, ← Real.rpow_mul hX0.le]
    have hlogs : (Real.log X ^ B) ^ (6 : ℕ) ≤ X ^ (ε / 4) := by
      have h := hT X hXT
      simp only [Real.norm_eq_abs, one_mul] at h
      rw [abs_of_pos (Real.rpow_pos_of_pos hL _),
        abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at h
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      norm_num only [Nat.cast_ofNat]
      rw [show B * (6 : ℝ) = 6 * B by ring]
      exact h
    rw [show ∀ a p : ℝ, a * p ^ 2 * p ^ 4 = a * p ^ 6 by intro a p; ring]
    calc
      _ ≤ X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2 + 1 / 2)) * X ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left hlogs (by positivity)
      _ = X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2 + 1 / 2) + ε / 4) :=
        (Real.rpow_add hX0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')])

/-- P0088 page 15 display 52. The bases Y over four and Y over two
have logarithms comparable to log X. Their square roots fit in the
short interval once the lower H hypothesis of Lemma 3.4 holds. -/
theorem cofactor_half_logs {X ε x : ℝ} (hX : 3 ≤ X)
    (hLarge : Real.exp (12 * Real.log 4 + 4) ≤ X) (hε : 0 ≤ ε) (hε' : ε ≤ 7 / 18)
    (hxlo : windowY X ε / 4 ≤ x) (hxhi : x ≤ windowY X ε) :
    0 < x ∧ Real.sqrt X ≤ x ∧ Real.log X / 2 ≤ Real.log x ∧
      Real.log x ≤ Real.log X := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hx0 : 0 < x := (div_pos hY0 (by norm_num)).trans_le hxlo
  have hyX : windowY X ε ≤ X := by
    unfold windowY
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hl : 12 * Real.log 4 + 4 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hLarge
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hcomp : Real.log X / 2 ≤ Real.log x := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hxlo)
    rw [Real.log_div hY0.ne' (by norm_num), windowY, Real.log_rpow hX0]
    nlinarith [mul_nonneg hε hL.le]
  have hs : Real.sqrt X ≤ x := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    rw [← Real.exp_log hs0, ← Real.exp_log hx0]
    apply Real.exp_le_exp.mpr
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hX0, show (1 / 2 : ℝ) * Real.log X = Real.log X / 2 by ring]
  exact ⟨hx0, hs, hcomp, Real.log_le_log hx0 (hxhi.trans hyX)⟩

/-- P0088 page 10 Lemmas 3.1 and 3.2. Replacing the logarithm of the
half-window base by log X costs at most two to the power of the log saving. -/
theorem cofactor_log_bound {x X H A C : ℝ} (hX : 1 < X) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hlog : Real.log X / 2 ≤ Real.log x) :
    C * H ^ 2 / Real.log x ^ A ≤ (2 : ℝ) ^ A * C * H ^ 2 / Real.log X ^ A := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hpos : 0 < Real.log X / 2 := by positivity
  calc
    _ ≤ C * H ^ 2 / (Real.log X / 2) ^ A :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_le_rpow hpos.le hlog hA)
    _ = _ := by
      rw [Real.div_rpow hL.le (by norm_num)]
      have h1 := (Real.rpow_pos_of_pos hL A).ne'
      have h2 := (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) A).ne'
      field_simp

end LeanLab.KumchevLiu2007.BlockSplit628

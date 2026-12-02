import LeanLab.LanguascoPintzZaccagnini2007.Decomp484a

/-!
P0045 journal page 774 display 8. The classical zero free region excludes
nonreal zeros at bounded height below a sufficiently small power of X.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The classical gap already excludes nonreal zeros from the exceptional box
at a small power of X. The power depends on H. The threshold also depends on T. -/
theorem zeroBox_nonreal_conductor_power758 {H T : ℝ} (hH : 0 < H) (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ P : ℝ, ∀ z ∈ zeroBox481 X H T P, z.2.2.im ≠ 0 →
        (X : ℝ) ^ δ < (z.1 : ℝ) := by
  obtain ⟨b, hb, hgap⟩ := primitive_nonreal_gap484
  let δ := b / (4 * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlim : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop (max 1 (Real.log (T + 2) / δ))))
  refine ⟨δ, hδ, X₀, fun X hX P z hz him => ?_⟩
  have hlog : max 1 (Real.log (T + 2) / δ) ≤ Real.log (X : ℝ) := hX₀ X hX
  have hlog₁ : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog
  have hlog₀ : 0 < Real.log (X : ℝ) := by linarith
  have hX₀' : (0 : ℝ) < X := by
    by_contra! h
    have he : (X : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simp [he] at hlog₀
  have hconst : Real.log (T + 2) ≤ δ * Real.log (X : ℝ) := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right 1 _).trans hlog)
    rwa [mul_comm] at h
  obtain ⟨hr, -, hprim, hzfun, hlo, -, hheight⟩ := hz
  by_contra hrng
  have hrng' : (z.1 : ℝ) ≤ (X : ℝ) ^ δ := le_of_not_gt hrng
  have hr' : (1 : ℝ) ≤ z.1 := by exact_mod_cast hr
  let d := Real.log ((z.1 : ℝ) * (|z.2.2.im| + 2))
  have hd₀ : 0 < d := by
    dsimp [d]
    apply Real.log_pos
    have h := abs_nonneg z.2.2.im
    nlinarith only [hr', h, mul_nonneg (sub_nonneg.mpr hr') h]
  have hd : d ≤ 2 * δ * Real.log (X : ℝ) := by
    calc
      _ ≤ Real.log ((X : ℝ) ^ δ * (T + 2)) := by
        apply Real.log_le_log (by positivity)
        exact mul_le_mul hrng' (by linarith) (by positivity) (by positivity)
      _ = δ * Real.log (X : ℝ) + Real.log (T + 2) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hX₀' δ).ne'
          (by linarith : T + 2 ≠ 0), Real.log_rpow hX₀']
      _ ≤ _ := by linarith
  have hHd : H * d ≤ b * Real.log (X : ℝ) / 2 := by
    calc
      _ ≤ H * (2 * δ * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hd hH.le
      _ = _ := by dsimp [δ]; field_simp; ring
  have hcompare : H / Real.log (X : ℝ) < b / d :=
    (div_lt_div_iff₀ hlog₀ hd₀).mpr (by linarith [mul_pos hb hlog₀])
  have hb' : b / d ≤ 1 - z.2.2.re := hgap z.1 hr z.2.1 hprim z.2.2 hzfun him
  linarith

end LeanLab.LPZ2007

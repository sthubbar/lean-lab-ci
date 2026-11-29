import LeanLab.ExceptionalSet.SmallCaseRepair1122

/-! Karacuba page 248. AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open U1539 U1539.KaracubaSplit

/-- Conditional on Karacuba Lemma 2, the fixed block estimate includes all positive scales. -/
theorem full_block_bound (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ A0 ρ : ℝ, 0 < A0 ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ N P n : ℕ, 0 < P → 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ x ∈ Finset.Ico a (a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊), eC (f x)‖ ≤
                A0 * ((⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℕ) : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 h01 h11 h24
  obtain ⟨K, ρ, P₀, hK, hρ, hρ1, hP₀, hlarge⟩ :=
    fixed_block_bound_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 h01 h11 h24
  refine ⟨max K P₀, ρ, hK.trans_le (le_max_left _ _), hρ, hρ1, ?_⟩
  intro N P n hP hn hn0 f T hf a ha haL
  let L := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊
  have hL : 1 ≤ L := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow
      (by exact_mod_cast hP : (1 : ℝ) ≤ P) (by linarith : 0 ≤ c1 - c4 / 2)
  have hW : 1 ≤ (L : ℝ) ^ (1 - ρ) := Real.one_le_rpow (by exact_mod_cast hL) (by linarith)
  by_cases hbig : P₀ ≤ P
  · exact (hlarge N P n hn hn0 hbig f T hf a ha haL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hW))
  · have hLP : L ≤ P := by change a + L ≤ N + P at haL; omega
    have hunit (x : ℕ) : ‖eC (f x)‖ = 1 := by
      unfold eC
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ((f x : ℝ) : ℂ)) =
          ((2 * Real.pi * f x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    calc _ ≤ ∑ x ∈ Finset.Ico a (a + L), ‖eC (f x)‖ := norm_sum_le _ _
         _ = (L : ℝ) := by simp [hunit]
         _ ≤ (P : ℝ) := by exact_mod_cast hLP
         _ ≤ max K P₀ := (le_of_not_ge hbig).trans (le_max_right _ _)
         _ ≤ _ := le_mul_of_one_le_right (hK.le.trans (le_max_left _ _)) hW

end LeanLab.ExceptionalSet.Task737

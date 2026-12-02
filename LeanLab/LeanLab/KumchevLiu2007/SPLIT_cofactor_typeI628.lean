/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeI_offDiagonal628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 and display 41 on the range used by the
sealed block. The divisor moment bounds the diagonal. The logarithmic
margin on the window absorbs this term. The remaining estimate is cited
to Liu and Zhan 1997 pages 383 to 385. -/
theorem cofactor_typeI628 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x * Real.log x ^ B ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, 1 ≤ R → R ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        ∀ c : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) →
        quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
          (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m) ≤
          C * H ^ 2 / Real.log x ^ A := by
  obtain ⟨B0, hB0, hoff⟩ := cofactor_typeI_offDiagonal628 A hA
  refine ⟨max B0 (A + 15), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB
  obtain ⟨C, x0, hC, hx0, hoff⟩ := hoff B ((le_max_left _ _).trans hB)
  let K : ℝ := 2 * 4 ^ 15
  refine ⟨K + C, max x0 (Real.exp 1), by dsimp [K]; positivity,
    hx0.trans (le_max_left _ _), ?_⟩
  intro x H hx hmargin hHx α q a hcop hq1 hq2 happ R hR hRU c hc
  have hx1 : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx1
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hx1
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hH : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt x * Real.log x ^ B).trans hmargin
  have hpow : Real.log x ^ (15 : ℕ) * Real.log x ^ A ≤ Real.log x ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlogpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hB' := (le_max_right B0 (A + 15)).trans hB
    norm_num
    linarith
  have hsmall : Real.sqrt x * (Real.log x ^ (15 : ℕ) * Real.log x ^ A) ≤ H :=
    (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)).trans hmargin
  have hdiag : H * (K * Real.sqrt x * Real.log x ^ (15 : ℕ)) ≤ K * H ^ 2 / Real.log x ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).2
    calc
      _ = (H * K) * (Real.sqrt x * (Real.log x ^ (15 : ℕ) * Real.log x ^ A)) := by ring
      _ ≤ (H * K) * H := mul_le_mul_of_nonneg_left hsmall (by dsimp [K]; positivity)
      _ = _ := by ring
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  have hoff' := hoff x H ((le_max_left _ _).trans hx) hmargin hHx α q a hcop hq1 hq2 happ R hR hRU c hc
  change quadraticEnergy S H α x (2 * x) (cofactorTypeIWeight R c) ≤ _
  calc
    _ ≤ H * (∑ n ∈ S, ‖cofactorTypeIWeight R c n‖ ^ 2) +
        quadraticOffDiagonal S H α x (2 * x) (cofactorTypeIWeight R c) :=
      cofactor_energy_le_offDiagonal S H α x (2 * x) _ (by linarith) hH
    _ ≤ K * H ^ 2 / Real.log x ^ A + C * H ^ 2 / Real.log x ^ A :=
      add_le_add ((mul_le_mul_of_nonneg_left (cofactor_typeI_diagonal_mass x R hxpos hlog c hc) hH).trans hdiag) hoff'
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

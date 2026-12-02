/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIFiniteBound628
import LeanLab.KumchevLiu2007.CofactorWeightedResidues628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.Vinogradov
open scoped BigOperators

/-- P0088 page 10 Lemma 3.1 and display 41. The positive gaps give
arithmetic progressions. Group the frequencies and apply the weighted
geometric sum bound of Liu and Zhan 1997 pages 384 and 385. -/
theorem cofactor_typeI_offDiagonal628 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x * Real.log x ^ B ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, 1 ≤ R → R ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        ∀ c : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) →
        quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
          (cofactorTypeIWeight R c) ≤ C * H ^ 2 / Real.log x ^ A := by
  let d : ℕ := 2 ^ (2 * 5)
  let K : ℝ := 240 * (2 : ℝ) ^ d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max 2 (2 * A + (d : ℝ) + 1), by positivity, ?_⟩
  intro B hB
  have hB2 := (le_max_left (2 : ℝ) _).trans hB
  have hB' := (le_max_right (2 : ℝ) (2 * A + (d : ℝ) + 1)).trans hB
  refine ⟨8 * Real.sqrt K, Real.exp 2, by positivity, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (2 : ℝ)]
  intro x H hx hmargin hHx α q a hcop hqlo hqhi hα R hR hRcap c hc
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hs := Real.sqrt_pos.2 hx0
  let L := Real.log x
  have hL : 2 ≤ L := (Real.le_log_iff_exp_le hx0).2 hx
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLP : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hL2 : 2 ≤ L ^ B := by
    calc
      _ ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hH : 0 ≤ H := (mul_nonneg hs.le hLP.le).trans hmargin
  have hR2 : R ^ 2 * (L ^ B) ^ 2 ≤ Real.sqrt x := by
    have hr := pow_le_pow_left₀ (show 0 ≤ R by linarith) hRcap 2
    rw [div_pow, ← Real.rpow_mul_natCast hx0.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hr
    exact (le_div_iff₀ (sq_pos_of_pos hLP)).1 hr
  have hRsmall : 4 * R ^ 2 ≤ Real.sqrt x := by
    have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hL2 2
    exact (show 4 * R ^ 2 ≤ R ^ 2 * (L ^ B) ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg R)]).trans hR2
  let N := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  have hN : (N : ℝ) ≤ H / L ^ B := by
    refine (Nat.floor_le (by positivity : 0 ≤ 2 * H * R ^ 2 / Real.sqrt x)).trans ?_
    have hh : 2 * R ^ 2 * L ^ B ≤ Real.sqrt x := by
      have hh' := mul_le_mul_of_nonneg_right hL2 (show 0 ≤ R ^ 2 * L ^ B by positivity)
      exact (show 2 * R ^ 2 * L ^ B ≤ R ^ 2 * (L ^ B) ^ 2 by nlinarith).trans hR2
    apply (le_div_iff₀ hLP).2
    calc
      _ = H * ((2 * R ^ 2 * L ^ B) / Real.sqrt x) := by ring
      _ ≤ H * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs).2 hh) hH
      _ = _ := mul_one _
  let S := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (5 : ℕ) * G (H / n) (α * (2 * n))
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (G_nonneg (by positivity) _))
  have hS2 : S ^ 2 ≤ K * H ^ 2 / (L ^ A) ^ 2 :=
    cofactor_weighted_reciprocal_residue_saving 5 N q a A B x H α hA.le hB' hL1 hH hHx
      hN hqlo hqhi hcop hα.le
  have hS : S ≤ Real.sqrt K * (H / L ^ A) := by
    apply (sq_le_sq₀ hS0 (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hK.le, div_pow, ← mul_div_assoc]
    exact hS2
  calc
    _ ≤ 8 * H * S := cofactor_typeI_finite_bound x H α R hx0 hH hR hRsmall c hc
    _ ≤ 8 * H * (Real.sqrt K * (H / L ^ A)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

/-
Pintz 2018 pages 36 and 37, displays 10.25 to 10.27.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3

namespace LeanLab.LPZ2007

open Finset

open Classical in
/-- The squared weighted zero mass controls the height cutoff error
in the completed Gamma model. -/
theorem eq25_discard_high_gamma_pairs_weighted839 :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ρ : Fin (K + 1) → ℂ)
      (S : Fin (K + 1) → Fin (K + 1) → ℂ) (A n T : ℝ),
      (∀ i, 1 / 2 ≤ (ρ i).re ∧ (ρ i).re ≤ 1) → (∀ i j, ‖S i j‖ ≤ A) →
      1 ≤ n → 0 < T →
      let F i j := S i j * Aw i * Aw j *
        (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j) *
          (n : ℂ) ^ (ρ i + ρ j - 1))
      ‖(∑ i, ∑ j, F i j) - ∑ i, ∑ j,
          (if max |(ρ i).im| |(ρ j).im| ≤ T then F i j else 0)‖ ≤
        A * (C * n / Real.sqrt T) * (∑ i, n ^ ((ρ i).re - 1)) ^ 2 := by
  obtain ⟨C, hC, hΓ⟩ := eq25_gamma_pair_height_decay
  refine ⟨C, hC, ?_⟩
  intro K ρ S A n T hρ hS hn hT F
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hA := (norm_nonneg _).trans (hS 0 0)
  let w (i : Fin (K + 1)) : ℝ := n ^ ((ρ i).re - 1)
  have hw (i : Fin (K + 1)) : 0 ≤ w i := Real.rpow_nonneg hnpos.le _
  have hAw (i : Fin (K + 1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
  let D i j := F i j - (if max |(ρ i).im| |(ρ j).im| ≤ T then F i j else 0)
  have hD (i j : Fin (K + 1)) : ‖D i j‖ ≤ (A * (C * n / Real.sqrt T)) * (w i * w j) := by
    dsimp only [D]
    split_ifs with h
    · rw [sub_self, norm_zero]
      positivity
    · rw [sub_zero]
      let G := Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)
      have hheight : Real.sqrt T ≤ Real.sqrt (1 + max |(ρ i).im| |(ρ j).im|) :=
        Real.sqrt_le_sqrt ((le_of_not_ge h).trans (le_add_of_nonneg_left zero_le_one))
      have hG : ‖G‖ ≤ C / Real.sqrt T := by
        apply (le_div_iff₀ (Real.sqrt_pos_of_pos hT)).mpr
        exact (mul_le_mul_of_nonneg_left hheight (norm_nonneg G)).trans
          (hΓ _ _ (hρ i).1 (hρ i).2 (hρ j).1 (hρ j).2)
      have hnw : n ^ (ρ i + ρ j - 1).re = n * (w i * w j) := by
        calc
          _ = n ^ (1 + (((ρ i).re - 1) + ((ρ j).re - 1))) := by
            congr 1
            simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
            ring
          _ = n ^ (1 : ℝ) * (w i * w j) := by
            rw [Real.rpow_add hnpos, Real.rpow_add hnpos]
          _ = _ := by rw [Real.rpow_one]
      change ‖S i j * Aw i * Aw j * (G * (n : ℂ) ^ (ρ i + ρ j - 1))‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul, hAw, hAw, mul_one, mul_one, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hnpos, hnw]
      calc
        _ ≤ A * (C / Real.sqrt T * (n * (w i * w j))) := by
          gcongr
          exact hS i j
        _ = _ := by ring
  simp only [← sum_sub_distrib]
  change ‖∑ i, ∑ j, D i j‖ ≤ _ * (∑ i, w i) ^ 2
  calc
    _ ≤ ∑ i, ∑ j, ‖D i j‖ := (norm_sum_le ..).trans (sum_le_sum fun i _ => norm_sum_le ..)
    _ ≤ ∑ i, ∑ j, (A * (C * n / Real.sqrt T)) * (w i * w j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hD i j
    _ = ∑ i, ((A * (C * n / Real.sqrt T)) * w i) * (∑ j, w j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [← sum_mul, ← mul_sum]; ring

/-- A bound for the total mass at scale X transfers to a target in the
fixed-fraction window used in the Gamma cutoff. -/
theorem eq25_gamma_target_mass839 {ι : Type*} (S : Finset ι) (δ : ι → ℝ)
    {X n a D : ℝ} (hX : 0 < X) (ha : 1 ≤ a) (hn : X / a ≤ n)
    (hd : ∀ i ∈ S, 0 ≤ δ i ∧ δ i ≤ D) :
    (∑ i ∈ S, n ^ (-δ i)) ≤ a ^ D * ∑ i ∈ S, X ^ (-δ i) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  calc
    _ ≤ ∑ i ∈ S, (X / a) ^ (-δ i) := by
      apply sum_le_sum
      intro i hi
      exact Real.rpow_le_rpow_of_nonpos (div_pos hX ha0) hn (neg_nonpos.mpr (hd i hi).1)
    _ = ∑ i ∈ S, a ^ δ i * X ^ (-δ i) := by
      apply sum_congr rfl
      intro i _
      rw [Real.div_rpow hX.le ha0.le, Real.rpow_neg ha0.le, div_inv_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, a ^ D * X ^ (-δ i) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha (hd i hi).2)
        (Real.rpow_nonneg hX.le _)
    _ = _ := (mul_sum ..).symm

end LeanLab.LPZ2007

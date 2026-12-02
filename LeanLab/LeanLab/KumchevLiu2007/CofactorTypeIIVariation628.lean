/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIIRows628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 383. The clipped overlap weight in a fixed
factor row also includes the upper bound on the products. -/
noncomputable def cofactorTypeIIOverlap (Q : ℕ) (x H : ℝ) (m r n : ℕ) : ℝ :=
  if m * (n + r) < Q then quadraticOverlap H x (2 * x) (m * (n + r)) (m * n) else 0

/-- Liu and Zhan 1997 page 383. The clipped overlap has bounded variation
as the lower second factor increases. The product cutoff costs one
additional monotone weight. -/
theorem cofactor_typeII_overlap_variation (Q m r u J : ℕ) (x H : ℝ) (hH : 0 ≤ H) :
    let w := fun n : ℕ => cofactorTypeIIOverlap Q x H m r (u + n)
    (∀ n, 0 ≤ w n ∧ w n ≤ H) ∧ (∑ n ∈ Finset.range J, |w (n + 1) - w n|) ≤ 3 * H := by
  let v (j : ℕ) := m * (u + j)
  let s (j : ℕ) := m * (u + j + r)
  let P (j : ℕ) := min (max 0 (min (2 * x) ((v j : ℝ) ^ 2) - x)) H
  let T (j : ℕ) := max 0 (min (2 * x + H - ((s j : ℕ) : ℝ) ^ 2)
    (H - (2 * ((v j : ℕ) : ℝ) * (m * r : ℕ) + ((m * r : ℕ) : ℝ) ^ 2)))
  let C (j : ℕ) : ℝ := if s j < Q then H else 0
  let w (j : ℕ) := cofactorTypeIIOverlap Q x H m r (u + j)
  have hv : Monotone v := fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
  have hs : Monotone s := fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
  have hP : Monotone P := by
    intro i j hij
    dsimp only [P]
    exact min_le_min_right _ (max_le_max_left _ (sub_le_sub_right (min_le_min_left _
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv hij) 2)) _))
  have hT : Antitone T := by
    intro i j hij
    dsimp only [T]
    have hv' : (v i : ℝ) ≤ v j := by exact_mod_cast hv hij
    have hs' : (s i : ℝ) ≤ s j := by exact_mod_cast hs hij
    gcongr
  have hC : Antitone C := by
    intro i j hij
    by_cases hj : s j < Q
    · have hi := (hs hij).trans_lt hj
      simp [C, hi, hj]
    · by_cases hi : s i < Q <;> simp [C, hj, hi, hH]
  have hPbounds (j : ℕ) : 0 ≤ P j ∧ P j ≤ H := by
    exact ⟨le_min (le_max_left _ _) hH, min_le_right _ _⟩
  have hTbounds (j : ℕ) : 0 ≤ T j ∧ T j ≤ H := by
    refine ⟨le_max_left _ _, max_le hH ((min_le_right _ _).trans (sub_le_self _ ?_))⟩
    positivity
  have hCbounds (j : ℕ) : 0 ≤ C j ∧ C j ≤ H := by
    unfold C
    split_ifs <;> simp [hH]
  have hw (j : ℕ) : w j = min (min (P j) (T j)) (C j) := by
    have he : s j = v j + m * r := by simp [s, v, Nat.mul_add]
    have hvj : (v j : ℝ) ^ 2 ≤ (s j : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast (show v j ≤ s j by rw [he]; exact Nat.le_add_right _ _)
    have hclip : quadraticOverlap H x (2 * x) (s j) (v j) = min (P j) (T j) := by
      have hleft : min (2 * x) ((v j : ℝ) ^ 2) - ((s j : ℝ) ^ 2 - H) =
          min (2 * x + H - (s j : ℝ) ^ 2)
            (H - (2 * (v j : ℝ) * (m * r : ℕ) + ((m * r : ℕ) : ℝ) ^ 2)) := by
        rw [← min_sub_sub_right]
        have hs' : (s j : ℝ) = (v j : ℝ) + ((m * r : ℕ) : ℝ) := by exact_mod_cast he
        rw [hs']
        congr 1 <;> ring
      unfold quadraticOverlap
      rw [min_eq_right hvj, max_eq_left hvj, ← min_sub_sub_left, max_min_distrib_left, hleft]
      change min (max 0 (min (2 * x) ((v j : ℝ) ^ 2) - x)) (T j) = _
      conv_lhs => rw [← min_eq_right (hTbounds j).2, ← min_assoc]
    change (if s j < Q then quadraticOverlap H x (2 * x) (s j) (v j) else 0) = _
    rw [hclip]
    by_cases hh : s j < Q
    · simp only [C, hh, ite_true, min_eq_left ((min_le_left _ _).trans (hPbounds j).2)]
    · simp only [C, hh, ite_false, min_eq_right (le_min (hPbounds j).1 (hTbounds j).1)]
  have hvari {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ H) (hm : Monotone f) :
      (∑ n ∈ Finset.range J, |f (n + 1) - f n|) ≤ H := by
    have he : (∑ n ∈ Finset.range J, |f (n + 1) - f n|) = f J - f 0 := by
      rw [← Finset.sum_range_sub]
      exact Finset.sum_congr rfl (fun n _ => abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ _))))
    rw [he]
    linarith [(hf 0).1, (hf J).2]
  have hvard {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ H) (hm : Antitone f) :
      (∑ n ∈ Finset.range J, |f (n + 1) - f n|) ≤ H := by
    have he : (∑ n ∈ Finset.range J, |f (n + 1) - f n|) = -(f J - f 0) := by
      rw [← Finset.sum_range_sub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun n _ => abs_of_nonpos (sub_nonpos.mpr (hm (Nat.le_succ _))))
    rw [he]
    linarith [(hf 0).2, (hf J).1]
  change (∀ n, 0 ≤ w n ∧ w n ≤ H) ∧ (∑ n ∈ Finset.range J, |w (n + 1) - w n|) ≤ 3 * H
  refine ⟨fun n => ?_, ?_⟩
  · rw [hw]
    exact ⟨le_min (le_min (hPbounds n).1 (hTbounds n).1) (hCbounds n).1,
      (min_le_right _ _).trans (hCbounds n).2⟩
  · calc
      _ ≤ ∑ n ∈ Finset.range J, (|P (n + 1) - P n| + |T (n + 1) - T n| + |C (n + 1) - C n|) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hw, hw]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ((max_le ?_ ?_))
        · calc
            _ ≤ max |P (j + 1) - P j| |T (j + 1) - T j| := abs_min_sub_min_le_max _ _ _ _
            _ ≤ |P (j + 1) - P j| + |T (j + 1) - T j| :=
              max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
            _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
        · exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hvari hPbounds hP, hvard hTbounds hT, hvard hCbounds hC]

/-- Liu and Zhan 1997 page 383. Partial summation bounds the product of
two exact clipped weights against a linear phase. -/
theorem cofactor_typeII_pair_geometric (Q m m' r u J : ℕ) (x H β θ : ℝ) (hH : 0 ≤ H) :
    ‖∑ j ∈ Finset.range J,
      (cofactorTypeIIOverlap Q x H m r (u + j) * cofactorTypeIIOverlap Q x H m' r (u + j)) •
        e (β + (j : ℝ) * θ)‖ ≤ 7 * H ^ 2 * G J θ := by
  let w (j : ℕ) := cofactorTypeIIOverlap Q x H m r (u + j)
  let v (j : ℕ) := cofactorTypeIIOverlap Q x H m' r (u + j)
  let U (j : ℕ) := w j * v j
  let f (j : ℕ) := e (β + (j : ℝ) * θ)
  obtain ⟨hw, hwvar⟩ := cofactor_typeII_overlap_variation Q m r u (J - 1) x H hH
  obtain ⟨hv, hvvar⟩ := cofactor_typeII_overlap_variation Q m' r u (J - 1) x H hH
  change (∀ j, 0 ≤ w j ∧ w j ≤ H) at hw
  change (∀ j, 0 ≤ v j ∧ v j ≤ H) at hv
  have hU (j : ℕ) : 0 ≤ U j ∧ U j ≤ H ^ 2 :=
    ⟨mul_nonneg (hw j).1 (hv j).1, by
      rw [pow_two]
      exact mul_le_mul (hw j).2 (hv j).2 (hv j).1 hH⟩
  have hvar : (∑ j ∈ Finset.range (J - 1), |U (j + 1) - U j|) ≤ 6 * H ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (J - 1),
          (H * |v (j + 1) - v j| + H * |w (j + 1) - w j|) := by
        apply Finset.sum_le_sum
        intro j _
        have he : U (j + 1) - U j =
            w (j + 1) * (v (j + 1) - v j) + (w (j + 1) - w j) * v j := by
          dsimp only [U]
          ring
        rw [he]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hw (j + 1)).1, abs_of_nonneg (hv j).1,
          mul_comm |w (j + 1) - w j|]
        exact add_le_add (mul_le_mul_of_nonneg_right (hw _).2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hv _).2 (abs_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left hwvar hH
        have h2 := mul_le_mul_of_nonneg_left hvvar hH
        change H * (∑ j ∈ Finset.range (J - 1), |w (j + 1) - w j|) ≤ _ at h1
        change H * (∑ j ∈ Finset.range (J - 1), |v (j + 1) - v j|) ≤ _ at h2
        nlinarith only [h1, h2]
  have hf (k : ℕ) (hk : k ≤ J) : ‖∑ j ∈ Finset.range k, f j‖ ≤ G J θ := by
    simp only [f, e_add, ← Finset.mul_sum, norm_mul, norm_e, one_mul]
    have hp := norm_sum_Ioc_e_le 0 k θ
    rw [sum_Ioc_e_eq, norm_mul, norm_e, one_mul] at hp
    exact hp.trans (G_mono (by exact_mod_cast hk) θ)
  have hG : 0 ≤ G J θ := G_nonneg (by positivity) _
  change ‖∑ j ∈ Finset.range J, U j • f j‖ ≤ _
  rw [Finset.sum_range_by_parts]
  calc
    _ ≤ ‖U (J - 1) • ∑ j ∈ Finset.range J, f j‖ +
        ‖∑ j ∈ Finset.range (J - 1), (U (j + 1) - U j) • ∑ i ∈ Finset.range (j + 1), f i‖ :=
      norm_sub_le _ _
    _ ≤ H ^ 2 * G J θ + ∑ j ∈ Finset.range (J - 1), |U (j + 1) - U j| * G J θ := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hU _).1]
        exact mul_le_mul (hU _).2 (hf _ le_rfl) (norm_nonneg _) (sq_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf _ (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hvar hG)).trans_eq (by ring)

end LeanLab.KumchevLiu2007.BlockSplit628

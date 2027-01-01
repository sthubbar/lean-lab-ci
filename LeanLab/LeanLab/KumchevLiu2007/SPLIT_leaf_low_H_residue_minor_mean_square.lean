import LeanLab.KumchevLiu2007.SPLIT_low_H_residue_below_theta_leaves
import LeanLab.KumchevLiu2007.Recut932_SPLIT_low_H_residue_below_theta_leaves

/-!
Minor arc mean square on the shorter residue below the theta range, split for
the two root classes of the rough support. Each output index is an integer
strictly above X and at most X plus H. The two LEAF estimates carry the
signed correlation of distinct roots, one leaf for the prime roots and one
for the nonprime roots. The diagonal contribution is bounded by the proved
Parseval supplies. The assembly adds the squared norm inequality for the two
root classes and restores the full minor coefficient sum. AI wrote the Lean
code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task768r

open Real Complex LeanLab.KumchevLiu2007 Task556a Recut932
attribute [local instance] Classical.propDecidable

/-- LEAF: split step 1 of 2. Signed correlation of distinct prime roots of the
rough support over the output indices. Bound the real signed part of the
coefficient products at a prime root and another distinct prime root by a
constant times H * windowY X ε / log X to the power 3 * A. Strictly weaker
than the whole mean square because it sees only the prime off diagonal. -/
theorem leaf_low_H_residue_minor_prime_root_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          offDiagonal (intervalNumbers X H)
            ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime)
            (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (m : ℤ)^2)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: split step 2 of 2. Signed correlation of distinct nonprime roots of
the rough support over the output indices. Bound the real signed part of the
coefficient products at a nonprime root and another distinct nonprime root by
a constant times H * windowY X ε / log X to the power 3 * A. Strictly weaker
than the whole mean square because it sees only the nonprime off diagonal. -/
theorem leaf_low_H_residue_minor_nonprime_root_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          offDiagonal (intervalNumbers X H)
            ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime))
            (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (m : ℤ)^2)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly: minor arc mean square on the shorter residue below the theta
range for A at least two, from the prime and nonprime signed correlation
leaves. The diagonal is bounded by interval Parseval. No sorry here. -/
theorem leaf_low_H_residue_minor_mean_square_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, prime⟩ := leaf_low_H_residue_minor_prime_root_correlation A hA
  obtain ⟨B₂, hB₂, nonprime⟩ := leaf_low_H_residue_minor_nonprime_root_correlation A hA
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, prime⟩ :=
    prime B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, nonprime⟩ :=
    nonprime B ((le_max_right _ _).trans hB) ε hεlo hεhi
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (3 * A) (show (0 : ℝ) < 1 / 12 by norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, 4 + 2 * C₁ + 2 * C₂, max (max X₁ X₂) X₃,
    by positivity, hX₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hx₁ := ((le_max_left X₁ X₂).trans (le_max_left (max X₁ X₂) X₃)).trans hX
  have hx₂ := ((le_max_right X₁ X₂).trans (le_max_left (max X₁ X₂) X₃)).trans hX
  have hx₃ := (le_max_right (max X₁ X₂) X₃).trans hX
  have hXone : 1 ≤ X := by linarith [hX₁.trans hx₁]
  have hXpos : 0 < X := by linarith
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hYone : 1 ≤ Y := Real.one_le_rpow hXone (by linarith)
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
      _ = X := Real.rpow_one X
  have hHone : 1 ≤ H := (Real.one_le_rpow hXone (by linarith : 0 ≤ 1 - ε)).trans hlow.le
  have hHnonneg : 0 ≤ H := by linarith
  have hθ₁ : H < Y ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone (by linarith [min_le_left η₁ η₂]))
  have hθ₂ : H < Y ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone (by linarith [min_le_right η₁ η₂]))
  set s := intervalNumbers X H
  set roots := roughRoots Y P
  set c := fun (n m : ℕ) => primeMinor X Y H P ((n : ℤ) - (m : ℤ)^2)
  have hp : offDiagonal s (roots.filter Nat.Prime) c ≤
      C₁ * H * Y / Real.log X ^ (3 * A) := prime X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have hn : offDiagonal s (roots.filter (fun m => ¬m.Prime)) c ≤
      C₂ * H * Y / Real.log X ^ (3 * A) := nonprime X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  have hroot : X ^ (1 / 12 : ℝ) ≤ Real.sqrt H := by
    rw [Real.sqrt_eq_rpow, show (1 / 12 : ℝ) = (1 / 6) * (1 / 2) by norm_num,
      Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le hXone (by linarith : (1 / 6 : ℝ) ≤ 1 - ε)).trans
        hlow.le) (by norm_num)
  have hL : 0 < Real.log X ^ (3 * A) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith [hX₁.trans hx₁])) _
  have hsave : 4 * Real.log X ^ (3 * A) ≤ Real.sqrt H := by
    have hh := hX₃ X hx₃
    simp only [Real.norm_eq_abs, abs_of_pos hL,
      abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hh
    linarith
  have hsize : (Real.sqrt H + 1) * (2 * Y) ≤ H * Y / Real.log X ^ (3 * A) := by
    have hsqrtone : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hHone
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ (2 * Real.sqrt H) * (2 * Y) * Real.log X ^ (3 * A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hL.le
      _ = (Real.sqrt H * Y) * (4 * Real.log X ^ (3 * A)) := by ring
      _ ≤ (Real.sqrt H * Y) * Real.sqrt H := by gcongr
      _ = _ := by rw [mul_right_comm, ← sq, Real.sq_sqrt hHnonneg]
  have hdiag (r : Finset ℕ) : (∑ n ∈ s, ∑ m ∈ r, ‖c n m‖ ^ 2) ≤
      H * Y / Real.log X ^ (3 * A) :=
    (minor_diagonal_bound P hXpos.le hHnonneg (sub_nonneg.mpr hYX) hYone r).trans hsize
  have hsplit (n : ℕ) : minorCoefficient X Y H P n =
      (∑ m ∈ roots.filter Nat.Prime, c n m) +
      ∑ m ∈ roots.filter (fun m => ¬m.Prime), c n m := by
    rw [minorCoefficient_eq_shifted_prime_sum]
    exact (Finset.sum_filter_add_sum_filter_not roots Nat.Prime (c n)).symm
  simp_rw [hsplit]
  calc
    _ ≤ _ := Task506aTask129b.mean_square_add s _ _
    _ ≤ 2 * (H * Y / Real.log X ^ (3 * A) + C₁ * H * Y / Real.log X ^ (3 * A)) +
        2 * (H * Y / Real.log X ^ (3 * A) + C₂ * H * Y / Real.log X ^ (3 * A)) := by
      rw [mean_square_eq_diagonal_add_offDiagonal s (roots.filter Nat.Prime) c,
        mean_square_eq_diagonal_add_offDiagonal s (roots.filter (fun m => ¬m.Prime)) c]
      linarith [hdiag (roots.filter Nat.Prime), hdiag (roots.filter (fun m => ¬m.Prime))]
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768r

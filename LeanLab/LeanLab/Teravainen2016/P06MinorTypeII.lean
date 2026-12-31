/-
Teräväinen, arXiv:1611.08585v2, Section 8, displays 8.4 and 8.5, pages 33 to 34.
The progression case with the second modulus equal to one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIISquareExpansion
import LeanLab.PNTPort.Vinogradov.Count

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e dist0_neg)

namespace LeanLab.Teravainen2016.P06

/-- For one progression modulus, the diagonal and the rational kernel bound
control the Type II square without a character expansion. -/
theorem typeII_single_modulus_rational_sq_le {A B c : ℤ} (hAB : A ≤ B)
    (D R : ℕ) (hD : 0 < D) (hc : IsCoprime c (D : ℤ))
    (N : Finset ℤ) (l u : ℤ → ℤ)
    (hspan : ∀ n₁ ∈ N, ∀ n₂ ∈ N, |n₁ - n₂| ≤ (R : ℤ) * D)
    (a b : ℤ → ℂ) {ξ : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ))
    (hξ : |(D : ℝ) ^ 2 * ξ - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let L := 1 + ((B : ℝ) - A) / D
    let Y := L * R
    ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ N.filter (fun n => l n < m ∧ m ≤ u n ∧ m * n ≡ c [ZMOD (D : ℤ)]),
        b n * e ((m : ℝ) * ((n : ℝ) * ξ))‖ ^ 2 ≤
      (∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * ((∑ n ∈ N, ‖b n‖ ^ 2) *
        (L + 24 * (Y / q + R + q) * (1 + Real.log q + Real.log R))) := by
  intro L Y
  let H := (Ioc ((-(R : ℤ) - 1) * D) ((R : ℤ) * D)).filter
    (fun h : ℤ => h ≡ 0 [ZMOD (D : ℤ)])
  have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
  have hcover (n₁ : ℤ) (hn₁ : n₁ ∈ N) (n₂ : ℤ) (hn₂ : n₂ ∈ N)
      (hc' : n₁ ≡ n₂ [ZMOD (D : ℤ)]) : n₁ - n₂ ∈ H := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hspan n₁ hn₁ n₂ hn₂)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hhi⟩,
      Int.modEq_zero_iff_dvd.mpr hc'.symm.dvd⟩
    nlinarith only [hlo, hDZ]
  have hbox := typeII_single_modulus_difference_bound hAB hDZ hc N H l u hcover a b ξ
  let φ := (D : ℝ) ^ 2 * ξ
  let F (j : ℤ) := LeanLab.PNTPort.Vinogradov.G L (φ * (j : ℝ))
  let U := 12 * (Y / q + R + q) * (1 + Real.log q + Real.log R)
  have hL : 0 ≤ L := by
    have hab : (A : ℝ) ≤ B := by exact_mod_cast hAB
    dsimp [L]
    positivity
  have hpositive : ∑ j ∈ Icc 1 R, LeanLab.PNTPort.Vinogradov.G L (φ * j) ≤ U := by
    refine (Finset.sum_le_sum (fun j hj => ?_)).trans
      (sum_G_div_le hq hp hξ R (show 0 ≤ Y by dsimp [Y]; positivity))
    refine G_mono ((le_div_iff₀ (by
      exact_mod_cast (show 0 < j from (Finset.mem_Icc.mp hj).1) : (0 : ℝ) < j)).mpr ?_) _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hj).2) hL
  have hpos : (∑ j ∈ Ioc (0 : ℤ) (R : ℤ), F j) = ∑ j ∈ Icc 1 R, LeanLab.PNTPort.Vinogradov.G L (φ * j) := by
    symm
    refine Finset.sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast (show 0 < j from (Finset.mem_Icc.mp hj).1),
        by exact_mod_cast (Finset.mem_Icc.mp hj).2⟩
    · intro j _ k _ h
      exact_mod_cast h
    · intro j hj
      have h := Finset.mem_Ioc.mp hj
      exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg h.1.le⟩
  have hneg : (∑ j ∈ Ioc (-(R : ℤ) - 1) (-1 : ℤ), F j) = ∑ j ∈ Icc 1 R, LeanLab.PNTPort.Vinogradov.G L (φ * j) := by
    symm
    refine Finset.sum_bij (fun j _ => -(j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have h := Finset.mem_Icc.mp hj
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro j _ k _ h
      exact_mod_cast neg_inj.mp h
    · intro j hj
      have h := Finset.mem_Ioc.mp hj
      refine ⟨(-j).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
    · intro j _
      dsimp [F]
      rw [Int.cast_neg, Int.cast_natCast, mul_neg]
      unfold LeanLab.PNTPort.Vinogradov.G
      rw [dist0_neg]
  have hHsum : (∑ h ∈ H, LeanLab.PNTPort.Vinogradov.G L ((D : ℝ) * ((h : ℝ) * ξ))) ≤
      L + 24 * (Y / q + R + q) * (1 + Real.log q + Real.log R) := by
    have htransform : (∑ h ∈ H, LeanLab.PNTPort.Vinogradov.G L ((D : ℝ) * ((h : ℝ) * ξ))) =
        ∑ j ∈ Ioc (-(R : ℤ) - 1) (R : ℤ), F j := by
      unfold H
      rw [sum_affine_residue_reindex hDZ]
      simp only [sub_zero, Int.mul_ediv_cancel _ hDZ.ne', zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [F, φ]
      push_cast
      congr 1
      ring
    have hsplit : Ioc (-(R : ℤ) - 1) (R : ℤ) =
        Ioc (-(R : ℤ) - 1) (0 : ℤ) ∪ Ioc 0 (R : ℤ) :=
      (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (Int.natCast_nonneg R)).symm
    have hsplit' : Ioc (-(R : ℤ) - 1) (0 : ℤ) =
        Ioc (-(R : ℤ) - 1) (-1 : ℤ) ∪ Ioc (-1) (0 : ℤ) :=
      (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by decide)).symm
    have hzero : Ioc (-1 : ℤ) 0 = {0} := by
      ext z
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [htransform, hsplit, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), hsplit',
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), hpos, hneg, hzero, Finset.sum_singleton]
    have hF0 : F 0 = L := by simp [F, LeanLab.PNTPort.Vinogradov.G, LeanLab.PNTPort.LargeSieve.dist0]
    rw [hF0]
    linarith only [hpositive]
  exact hbox.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hHsum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end LeanLab.Teravainen2016.P06

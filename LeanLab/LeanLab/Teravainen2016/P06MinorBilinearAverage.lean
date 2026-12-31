/-
Teräväinen, arXiv:1611.08585v2, pages 32 to 33, displays 8.1 and 8.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorBilinear

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e)

namespace LeanLab.Teravainen2016.P06

/-- Average over primary moduli in a dyadic block. The oscillating part
has the same rescaled phase for all primary moduli before the quadratic factor. -/
theorem typeII_primary_average_sq_le {A B c' : ℤ} (hAB : A ≤ B)
    {D v : ℕ} (hD : 0 < D) (hv : 0 < v) (R : ℕ)
    (P : Finset ℕ) (hP : P ⊆ Ico D (2 * D)) (c : ℕ → ℤ)
    (hc : ∀ d ∈ P, IsCoprime (c d) ((d * v : ℕ) : ℤ))
    (S : Finset ℤ) (l u : ℤ → ℤ) (a b : ℤ → ℂ)
    {M X : ℝ} (hM : 0 < M) (hlen : (B : ℝ) - A ≤ M)
    (hMR : 2 * (D : ℝ) * v * R ^ 2 ≤ M)
    (hspan : ∀ n₁ ∈ S, ∀ n₂ ∈ S, |(n₁ : ℝ) - n₂| * M ≤ X) (hX : 0 ≤ X)
    (J : ℕ) (hJ : X * (R : ℝ) ^ 2 / ((D : ℝ) * v * M) < J + 1) (α : ℝ) :
    let V (d : ℕ) := (Icc 1 R).filter (fun r : ℕ =>
      IsCoprime ((d * v : ℕ) : ℤ) (r : ℤ) ∧ IsCoprime c' (r : ℤ))
    let W (d j : ℕ) := G ((2 * X / (v : ℝ) ^ 2) / ((d : ℝ) ^ 2 * j))
      ((((v : ℝ) ^ 2 * α) * j) * (d : ℝ) ^ 2)
    (∑ d ∈ P, ∑ r ∈ V d, ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ S.filter (fun n => l n < m ∧ m ≤ u n ∧
        m * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)] ∧ m * n ≡ c' [ZMOD (r : ℤ)]),
          b n * e ((m : ℝ) * ((n : ℝ) * α))‖) ^ 2 ≤
      ((∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * (∑ n ∈ S, ‖b n‖ ^ 2)) *
        (2 * M * D / v * (1 + Real.log R) ^ 3 +
          2 * D * ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * ∑ d ∈ Ico D (2 * D), W d j) := by
  intro V W
  let Z (d : ℕ) := ∑ r ∈ V d, ‖∑ m ∈ Ioc A B, a m *
    ∑ n ∈ S.filter (fun n => l n < m ∧ m ≤ u n ∧
      m * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)] ∧ m * n ≡ c' [ZMOD (r : ℤ)]),
        b n * e ((m : ℝ) * ((n : ℝ) * α))‖
  let E := (∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * (∑ n ∈ S, ‖b n‖ ^ 2)
  let C := 2 * M / ((D : ℝ) * v) * (1 + Real.log R) ^ 3
  let K (d : ℕ) := ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * W d j
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have hv₀ : (0 : ℝ) < v := by exact_mod_cast hv
  have hlog := Real.log_natCast_nonneg R
  have hE : 0 ≤ E := mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW (d j : ℕ) : 0 ≤ W d j := G_nonneg (by positivity) _
  have hK (d : ℕ) : 0 ≤ K d := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hW d j)
  have hpoint (d : ℕ) (hd : d ∈ P) : (Z d) ^ 2 ≤ E * (C + 2 * K d) := by
    obtain ⟨hdd, hdu⟩ := mem_Ico.mp (hP hd)
    have hdp : 0 < d := hD.trans_le hdd
    have hddr : (D : ℝ) ≤ d := by exact_mod_cast hdd
    have hdrr : (d : ℝ) ≤ 2 * D := by exact_mod_cast hdu.le
    have hdvr : (D : ℝ) * v ≤ (d * v : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hddr hv₀.le
    have hJd : X * (R : ℝ) ^ 2 / (((d * v : ℕ) : ℝ) * M) < (J : ℝ) + 1 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hdvr hM.le)).trans_lt hJ
    have hMRd : ((d * v : ℕ) : ℝ) * R ^ 2 ≤ M := by
      rw [Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdrr hv₀.le) (sq_nonneg (R : ℝ))).trans hMR
    have hWd (j : ℕ) : G (2 * X / (((d * v : ℕ) : ℝ) ^ 2 * j))
        ((((d * v : ℕ) : ℝ) ^ 2 * α) * j) = W d j := by
      unfold W
      rw [Nat.cast_mul, div_div, mul_pow]
      congr 1 <;> ring
    have hloc := typeII_fixed_primary_bilinear_sq_le (c' := c') hAB (Nat.mul_pos hdp hv)
      (hc d hd) R S l u a b hM hlen hMRd hspan hX J hJd α
    change (Z d) ^ 2 ≤ E * (2 * M / ((d * v : ℕ) : ℝ) * (1 + Real.log R) ^ 3 +
      2 * ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 *
        G (2 * X / (((d * v : ℕ) : ℝ) ^ 2 * j)) ((((d * v : ℕ) : ℝ) ^ 2 * α) * j)) at hloc
    simp_rw [hWd] at hloc
    refine hloc.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hE)
    dsimp [C]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdvr
  have hcard : P.card ≤ D := by
    exact (card_le_card hP).trans_eq (by rw [Nat.card_Ico]; omega)
  have hnorm : (∑ d ∈ P, Z d) ^ 2 ≤ (D : ℝ) * (∑ d ∈ P, (Z d) ^ 2) := by
    have he := sum_mul_sq_le_sq_mul_sq P (fun _ => 1) Z
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sum_nonneg fun _ _ => sq_nonneg _))
  have hsum : (∑ d ∈ P, K d) ≤
      ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * ∑ d ∈ Ico D (2 * D), W d j := by
    calc
      _ ≤ ∑ d ∈ Ico D (2 * D), K d := sum_le_sum_of_subset_of_nonneg hP (fun d _ _ => hK d)
      _ = _ := by
        unfold K
        rw [sum_comm]
        simp only [mul_sum]
  let B' := ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * ∑ d ∈ Ico D (2 * D), W d j
  change (∑ d ∈ P, Z d) ^ 2 ≤ E *
    (2 * M * D / v * (1 + Real.log R) ^ 3 + 2 * D * B')
  calc
    _ ≤ (D : ℝ) * ∑ d ∈ P, (Z d) ^ 2 := hnorm
    _ ≤ (D : ℝ) * ∑ d ∈ P, E * (C + 2 * K d) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hpoint) hD₀.le
    _ = (D : ℝ) * (E * ((P.card : ℝ) * C + 2 * ∑ d ∈ P, K d)) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ (D : ℝ) * (E * ((D : ℝ) * C + 2 * B')) := by
      apply mul_le_mul_of_nonneg_left _ hD₀.le
      apply mul_le_mul_of_nonneg_left _ hE
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)
        (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by dsimp [C]; field_simp

end LeanLab.Teravainen2016.P06

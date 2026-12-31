/-
Teräväinen, arXiv:1611.08585v2, Lemma 8.2, pages 31 to 33.
The first bound for a single frequency, as used in Section 10.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorBilinearAverage
import LeanLab.Teravainen2016.P06MinorMikawaBlocks

open Finset
open LeanLab.PNTPort.LargeSieve (e)

namespace LeanLab.Teravainen2016.P06

/-- Apply the quadratic kernel saving to the averaged Type II square.
The denominator is the common denominator after scaling by the square of the base modulus. -/
theorem typeII_primary_average_f1_le {A B c' : ℤ} (hAB : A ≤ B)
    {D v : ℕ} (hD : 0 < D) (hv : 0 < v) (R : ℕ)
    (P : Finset ℕ) (hP : P ⊆ Ico D (2 * D)) (c : ℕ → ℤ)
    (hc : ∀ d ∈ P, IsCoprime (c d) ((d * v : ℕ) : ℤ))
    (S : Finset ℤ) (l u : ℤ → ℤ) (a b : ℤ → ℂ)
    {M X : ℝ} (hM : 0 < M) (hlen : (B : ℝ) - A ≤ M)
    (hMR : 2 * (D : ℝ) * v * R ^ 2 ≤ M)
    (hspan : ∀ n₁ ∈ S, ∀ n₂ ∈ S, |(n₁ : ℝ) - n₂| * M ≤ X)
    (hX : 1 ≤ 2 * X / (v : ℝ) ^ 2)
    (J : ℕ) (hJ₀ : 0 < J) (hJ : X * (R : ℝ) ^ 2 / ((D : ℝ) * v * M) < J + 1)
    {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ))
    (hqX : (q : ℝ) ≤ 2 * X / (v : ℝ) ^ 2)
    (hα : |(v : ℝ) ^ 2 * α - p / q| ≤ 1 / (q : ℝ) ^ 2) :
    let V (d : ℕ) := (Icc 1 R).filter (fun r : ℕ =>
      IsCoprime ((d * v : ℕ) : ℤ) (r : ℤ) ∧ IsCoprime c' (r : ℤ))
    let Y := 2 * X / (v : ℝ) ^ 2
    let L := 1 + Real.log (2 * (J : ℝ))
    let t := 1 + Real.log (4 * Y)
    let Q := 1 / (q : ℝ) + 1 / (D : ℝ) + (q : ℝ) / Y
    let C := (64 * Real.pi * (Nat.log 2 ⌊Y⌋₊ + 1 : ℕ) * (Nat.log 2 J + 1 : ℕ)) *
      (2 * L ^ 4 * (D : ℝ) ^ 2 * J + 12 * Y * Real.sqrt (2 * L ^ 16) * t ^ 5 * Real.sqrt (Real.sqrt Q))
    (∑ d ∈ P, ∑ r ∈ V d, ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ S.filter (fun n => l n < m ∧ m ≤ u n ∧
        m * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)] ∧ m * n ≡ c' [ZMOD (r : ℤ)]),
          b n * e ((m : ℝ) * ((n : ℝ) * α))‖) ^ 2 ≤
      ((∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * (∑ n ∈ S, ‖b n‖ ^ 2)) *
        (2 * M * D / v * (1 + Real.log R) ^ 3 + 2 * C) := by
  intro V Y L t Q C
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hX₀ : 0 ≤ X := by
    have h := (le_div_iff₀ (sq_pos_of_pos hvR)).mp hX
    linarith only [h, sq_nonneg (v : ℝ)]
  have hprim := typeII_primary_average_sq_le (c' := c') hAB hD hv R P hP c hc S l u a b
    hM hlen hMR hspan hX₀ J hJ α
  have hquad := typeII_mikawa_full_kernel_le D J 2 hD hJ₀ hX
    (fun j => (j.divisors.card : ℝ) ^ 2) (fun _ => sq_nonneg _) (fun _ _ => le_rfl)
    hq hqX hp hα
  have hPbox : Ioc ((D : ℤ) - 1) (2 * (D : ℤ) - 1) =
      (Ico D (2 * D)).map (Nat.castEmbedding : ℕ ↪ ℤ) := by
    ext d
    simp only [mem_Ioc, mem_map, mem_Ico, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨hd, hu⟩
      exact ⟨d.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · rintro ⟨k, ⟨hl, hu⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  dsimp only at hquad
  simp only [hPbox, sum_map, Nat.castEmbedding_apply, Int.cast_natCast] at hquad
  refine hprim.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hquad (by norm_num)

end LeanLab.Teravainen2016.P06

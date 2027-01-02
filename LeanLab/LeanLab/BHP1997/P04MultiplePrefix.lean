/-
P0069 page 44. The inner sum over a multiple in Lemma 30.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MeanValue132

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset

/-- Auxiliary to P0069 page 44. On a positive window, a character sum over
multiples of a fixed divisor factors into the divisor term times the difference
of two partial sums from Lemma 9. -/
theorem p04_twisted_multiple_sum {q d : ℕ} {Y : ℝ} (hd : 0 < d) (hY : 0 ≤ Y)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (d ∣ ·),
      χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) =
      (χ (d : ZMod q) / (d : ℂ) ^ Thm4.half t) *
        (MeanValue132.partialSum (2 * Y / d) χ t - MeanValue132.partialSum (Y / d) χ t) := by
  let F (n : ℕ) := χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  let J := Finset.Ioc ⌊Y / d⌋₊ ⌊2 * Y / d⌋₊
  let Jd := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (d ∣ ·)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h2Y : 0 ≤ 2 * Y := by positivity
  have hdiv2 : 0 ≤ 2 * Y / (d : ℝ) := by positivity
  have hdiv1 : 0 ≤ Y / (d : ℝ) := by positivity
  have hmaps (m : ℕ) : m ∈ J ↔ d * m ∈ Jd := by
    unfold J Jd
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Nat.floor_lt hdiv1,
      Nat.le_floor_iff hdiv2, Nat.floor_lt hY, Nat.le_floor_iff h2Y, div_lt_iff₀ hdR, le_div_iff₀ hdR,
      Nat.cast_mul, mul_comm (d : ℝ) (m : ℝ)]
    simp
  have hJd : J.image (d * ·) = Jd := by
    ext n
    constructor
    · intro hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      exact (hmaps m).mp hm
    · intro hn
      obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hn).2
      exact Finset.mem_image.mpr ⟨m, (hmaps m).mpr hn, rfl⟩
  have hinj : Function.Injective (d * ·) := fun m n h => Nat.eq_of_mul_eq_mul_left hd h
  have hJ : J = Finset.Icc 1 ⌊2 * Y / d⌋₊ \ Finset.Icc 1 ⌊Y / d⌋₊ := by
    ext m
    simp only [J, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    omega
  have hsub : Finset.Icc 1 ⌊Y / d⌋₊ ⊆ Finset.Icc 1 ⌊2 * Y / d⌋₊ := by
    apply Finset.Icc_subset_Icc le_rfl
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith) hdR.le
  have hprefix : ∑ m ∈ J, F m =
      MeanValue132.partialSum (2 * Y / d) χ t - MeanValue132.partialSum (Y / d) χ t := by
    rw [eq_sub_iff_add_eq]
    unfold MeanValue132.partialSum
    rw [hJ]
    exact Finset.sum_sdiff hsub
  change (∑ n ∈ Jd, F n) = F d * _
  rw [← hprefix, ← hJd, Finset.sum_image hinj.injOn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  unfold F
  rw [Nat.cast_mul, Nat.cast_mul, map_mul]
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hp := Complex.mul_cpow_ofReal_nonneg hdR.le hmR (Thm4.half t)
  push_cast at hp
  rw [hp, div_mul_div_comm]

end LeanLab.BHP1997.DecompC165d

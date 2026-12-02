import LeanLab.HelfgottMajor.Residue123

/-!
An Abel summation estimate for initial sums that take the values zero and one.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

/-- LEAF. Class EASY. P0014 page 36, display 4.18. If the initial
character sums take only the values zero and one, the Abel sum at one
starts at one half and has nonnegative remaining real terms. -/
theorem L_one_re_ge_half_of_small_partials {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hparts : ∀ n : ℕ, (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)) = 0 ∨
      (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)) = 1) :
    1 / 2 ≤ (DirichletCharacter.LFunction χ 1).re := by
  let A := fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)
  have hA (n : ℕ) : ‖A n‖ ≤ 1 := by
    rcases hparts n with hn | hn <;> change A n = _ at hn <;> simp [hn]
  let f := fun n : ℕ => A (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) -
    ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  have hs : Summable f := Summable.of_norm (by
    simpa [f] using StripBound123.tail_summable hA
      (s := (1 : ℂ)) (by norm_num) 0)
  have hL : DirichletCharacter.LFunction χ 1 = ∑' n, f n :=
    StripBound123.LFunction_eq_tsum χ hχ (s := 1) (by norm_num)
  have hd (n : ℕ) :
      (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))) =
        ((((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.ofReal_sub,
      Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hpos (n : ℕ) : 0 ≤ (f n).re := by
    have hinv : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
      by
        simpa only [one_div] using one_div_le_one_div_of_le
          (by positivity : 0 < ((n + 1 : ℕ) : ℝ))
          (by exact_mod_cast (by omega : n + 1 ≤ n + 2) : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
    dsimp only [f]
    rw [hd]
    rcases hparts (n + 1) with h | h
    · change A (n + 1) = 0 at h
      simp [h]
    · change A (n + 1) = 1 at h
      rw [h, one_mul, Complex.ofReal_re]
      exact sub_nonneg.mpr hinv
  have hf0 : (f 0).re = 1 / 2 := by
    dsimp only [f]
    rw [hd]
    norm_num [A, Finset.Icc_self]
  rw [hL, Complex.re_tsum hs, ← hf0]
  have hsum : Summable (fun n => (f n).re) := Complex.reCLM.summable hs
  exact hsum.le_tsum 0 (fun n _ => hpos n)

end LeanLab.HelfgottMajor

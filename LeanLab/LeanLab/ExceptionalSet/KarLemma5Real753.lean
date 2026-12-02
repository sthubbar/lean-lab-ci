import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A real axis instance of the zeta truncation estimate. AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.Task753

open Finset MeasureTheory Set

/-- Karacuba 1971, page 244, Lemma 5 on the real axis above one and at a positive integer cutoff.
The remainder after the partial sum and the main integral term has norm at most the first
omitted interval bound. -/
theorem karLemma5_real_axis (N : ℕ) (hN : 0 < N) (σ : ℝ) (hσ : 1 < σ) :
    ‖riemannZeta (σ : ℂ) - (∑ n ∈ range N, ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) +
      (N : ℂ) ^ (1 - (σ : ℂ)) / (1 - (σ : ℂ))‖ ≤ (N : ℝ) ^ (-σ) := by
  let f (x : ℝ) := x ^ (-σ)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have anti : AntitoneOn f (Ici (N : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hNreal.trans_le hx) hxy (by linarith)
  have nonneg (x : ℝ) (hx : x ∈ Ioi (N : ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg (hNreal.trans hx).le _
  have summable : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr (by linarith)
  have integrable : IntegrableOn f (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNreal
  let tailValue := ∑' n : ℕ, f (n + N + 1 : ℕ)
  have hUpper : tailValue ≤ ∫ x in Ioi (N : ℝ), f x :=
    anti.tsum_comp_add_le_integral N integrable nonneg
  have summableShifted := (summable_nat_add_iff (f := fun n : ℕ => f n) N).2 summable
  have hLower : (∫ x in Ioi (N : ℝ), f x) ≤ f N + tailValue := by
    have hlo := anti.integral_le_tsum_comp_add N summable nonneg
    refine hlo.trans_eq ?_
    convert summableShifted.tsum_eq_zero_add using 2
    · simp
    · apply tsum_congr
      intro n
      congr 2
      omega
  have hIntegral : (∫ x in Ioi (N : ℝ), f x) = -(N : ℝ) ^ (1 - σ) / (1 - σ) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hNreal]
    rw [show -σ + 1 = 1 - σ by ring]
  have hTerm (n : ℕ) : ((f (n + 1 : ℕ) : ℝ) : ℂ) =
      ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
    dsimp [f]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
  have hzeta : riemannZeta (σ : ℂ) = ((∑' n : ℕ, f (n + 1 : ℕ)) : ℝ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [hTerm, Complex.cpow_neg, one_div, Nat.cast_add, Nat.cast_one]
  have htail :
      (∑' n : ℕ, f (n + 1 : ℕ)) =
        (∑ n ∈ range N, f (n + 1 : ℕ)) + tailValue :=
    ((summable_nat_add_iff (f := fun n : ℕ => f n) 1).2 summable).sum_add_tsum_nat_add N |>.symm
  have hfinite : (∑ n ∈ range N, ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) =
      ((∑ n ∈ range N, f (n + 1 : ℕ)) : ℝ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun n _ => (hTerm n).symm)
  have hpow : (N : ℂ) ^ (1 - (σ : ℂ)) / (1 - (σ : ℂ)) =
      ((((N : ℝ) ^ (1 - σ)) / (1 - σ)) : ℝ) := by
    rw [Complex.ofReal_div, Complex.ofReal_cpow hNreal.le]
    push_cast
    rfl
  rw [hzeta, htail, hfinite, hpow, Complex.ofReal_add, add_sub_cancel_left,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  change |tailValue + (N : ℝ) ^ (1 - σ) / (1 - σ)| ≤ f N
  rw [hIntegral] at hUpper hLower
  rw [neg_div] at hUpper hLower
  exact abs_le.mpr ⟨by linarith, by linarith [Real.rpow_nonneg hNreal.le (-σ)]⟩

#print axioms karLemma5_real_axis

end LeanLab.ExceptionalSet.Task753

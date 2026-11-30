import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_no_zero_open_strip481_steps

/-!
A split of the leaf `iwaniec_squarefree_series_bound1122` of
`SPLIT_iwaniec_squarefree_series1122`, the bound `Σ |μ(n)| n^(-σ) < 1 / (σ - 1)` of the line
before display (16) on page 103 of H. Iwaniec, On zeros of Dirichlet's L series,
Invent. Math. 23, 1974, 97 to 104, into the two analytic inputs of that line:
* no multiple of 4 is squarefree, so `Σ |μ(n)| n^(-σ) ≤ (1 - 4^(-σ)) ζ(σ)`;
* `ζ(σ) ≤ σ / (σ - 1)` for `σ > 1`.
The numerical step `σ (1 - 4^(-σ)) ≤ 1` on `1 < σ ≤ 6/5` is proved in the assembly, from
`4^6 ≤ 6^5`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Iwaniec 1974 page 103, the line before display (16), the squarefree saving.
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103: in
`Σ |μ(n)| n^(-σ)` every multiple of 4 has `μ(n) = 0`, so the sum is at most
`Σ_{4 ∤ n} n^(-σ) = (1 - 4^(-σ)) ζ(σ)`. In Lean the `n = 0` terms are `0` on both sides. -/
theorem iwaniec_squarefree_saving1122 (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ ≤ (1 - (4 : ℝ) ^ (-σ)) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
  set g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ σ with hg
  have hσ0 : σ ≠ 0 := by linarith
  have hs : Summable g := Real.summable_one_div_nat_rpow.mpr hσ
  have gnn : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; positivity
  set a : ℕ → ℝ := fun n => ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ with ha
  set f : ℕ → ℝ := fun n => if 4 ∣ n then g n else 0 with hf
  have key : ∀ n, a n + f n ≤ g n := by
    intro n
    simp only [ha, hf, LSeries.norm_term_eq, Complex.ofReal_re]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg, Real.zero_rpow hσ0]
    · simp only [hn, ite_false]
      by_cases h4 : 4 ∣ n
      · have hnsq : ¬ Squarefree n := by
          intro hsq
          have : IsUnit (2 : ℕ) := hsq 2 (by simpa using h4)
          simp at this
        simp [h4, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      · simp only [h4, ite_false, add_zero, hg]
        rw [one_div]
        rw [div_eq_mul_inv]
        have hb : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have : 0 ≤ ((n : ℝ) ^ σ)⁻¹ := by positivity
        nlinarith
  have ann : ∀ n, 0 ≤ a n := fun n => norm_nonneg _
  have fnn : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; split_ifs <;> simp [gnn]
  have hsa : Summable a := hs.of_nonneg_of_le ann (fun n => by linarith [key n, fnn n])
  have hsf : Summable f := hs.of_nonneg_of_le fnn (fun n => by linarith [key n, ann n])
  have hsum : ∑' n, a n + ∑' n, f n ≤ ∑' n, g n := by
    rw [← hsa.tsum_add hsf]
    exact (hsa.add hsf).tsum_le_tsum key hs
  have hinj : Function.Injective (fun m : ℕ => 4 * m) := fun x y h => by simpa using h
  have hfeq : ∑' n, f n = (4 : ℝ) ^ (-σ) * ∑' n, g n := by
    rw [← hinj.tsum_eq (f := f)]
    · rw [← tsum_mul_left]
      congr 1
      funext m
      simp only [hf, hg, dvd_mul_right, ite_true]
      push_cast
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num)]
      rw [one_div, one_div, mul_inv]
    · intro n hn
      simp only [Function.mem_support, hf] at hn
      split_ifs at hn with h
      · obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩
      · exact absurd rfl hn
  rw [hfeq] at hsum
  linarith

/-- LEAF: Iwaniec 1974 page 103, the bound for `ζ(σ)` used in the line before display (16).
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103: for `σ > 1`,
`ζ(σ) = Σ n^(-σ) ≤ 1 + ∫₁^∞ x^(-σ) dx = σ / (σ - 1)`. In Lean the `n = 0` term is `0`. -/
theorem iwaniec_zeta_real_upper1122 (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) := Real.summable_one_div_nat_rpow.mpr hσ
  rw [hs.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ σ = 0 := by
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  rw [h0, zero_add]
  have h1 := ZetaAsymptotics.zeta_limit_aux1 hσ
  have h2 : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n + 1) σ
  have h3 : ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ σ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ := by
    push_cast; rfl
  rw [h3]
  have hσ1 : 0 < σ - 1 := by linarith
  have : σ / (σ - 1) = 1 + 1 / (σ - 1) := by field_simp; ring
  rw [this]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ σ) h2]

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_squarefree_saving1122
#print axioms LeanLab.LPZ2007.iwaniec_zeta_real_upper1122

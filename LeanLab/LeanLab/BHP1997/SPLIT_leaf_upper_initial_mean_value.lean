/-
Split of `leaf_upper_initial_mean_value` in
LeanLab.BHP1997.Recut884_T131DiscardedSplit1208.

The tapered sifted initial rough term agrees eventually on the dyadic window with the
tapered rough coefficient. The height integral estimate is then separated by the sign
of the height and by whether the character is principal. Each leaf states one of these
steps, and the assembly repeats the sealed statement binder for binder.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
import LeanLab.BHP1997.SPLIT_BHPS_leaf_initial_tapered_sifted_eq_rough
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

set_option quotPrecheck false in local notation "bump" =>
  (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
set_option quotPrecheck false in local notation "dyadic" =>
  (fun x : ℝ => Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
set_option quotPrecheck false in local notation "taperSift" =>
  (fun (a : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) =>
    bump ((k : ℝ) / x) * section4SiftedFamily a x k)

/-- LEAF: this is the eventual identity comparing the sifted initial rough term with the
rough coefficient on the dyadic window. For large x the sieve cutoff exp ((log x) ^ (9/10))
is at most lowCut x, while the rough indicator is zero or one, so the sifted factor is one
wherever lowerC1 x k is one and zero otherwise. -/
theorem leaf_initial_tapered_sifted_eq_rough :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ dyadic x,
      (taperSift lowerC1) x k = bump ((k : ℝ) / x) * lowerC1 x k := by
  exact LeanLab.BHP1997.OpusBHPS.leaf_initial_tapered_sifted_eq_rough_BHPS

/-- LEAF: this is the positive height estimate for the principal character. It bounds the
height integral of the tapered first rough term at half t by C x^(1/2) (log x)^(-A) for
every principal character in the conductor range. -/
theorem leaf_initial_positive_principal
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: this is the positive height estimate for a nonprincipal character. It bounds the
same tapered first rough term height integral at half t by C x^(1/2) (log x)^(-A) for
every nonprincipal character in the conductor range. -/
theorem leaf_initial_positive_nonprincipal
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: CONDITIONAL on leaf_initial_positive_principal. Conjugation supplies the negative height estimate for the principal character. It bounds the
height integral of the tapered first rough term at half (-t) by C x^(1/2) (log x)^(-A)
for every principal character in the conductor range. -/
theorem leaf_initial_negative_principal
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := leaf_initial_positive_principal h4 ε hε hε10 A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ hχ
  have hstar : star χ = 1 := by simp [hχ]
  simpa only [LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    (fun k => bump ((k : ℝ) / x) * lowerC1 x k) (dyadic x) χ]
    using hbound x hx q hq hqA (star χ) hstar

/-- LEAF: CONDITIONAL on `leaf_initial_positive_nonprincipal`.
The negative height estimate for a nonprincipal character bounds the
same tapered first rough term height integral at half (-t) by C x^(1/2) (log x)^(-A) for
every nonprincipal character in the conductor range. -/
theorem leaf_initial_negative_nonprincipal
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := leaf_initial_positive_nonprincipal h4 ε hε hε10 A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ hχ
  have hstar : star χ ≠ 1 := by
    intro h
    apply hχ
    simpa only [star_star, star_one] using congrArg star h
  simpa only [LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    (fun k => bump ((k : ℝ) / x) * lowerC1 x k) (dyadic x) χ]
    using hbound x hx q hq hqA (star χ) hstar

/-- The exact statement of `leaf_upper_initial_mean_value`, proved from the five leaves
with no other gap. The four sign and character cases give the rough coefficient estimate,
and the eventual window identity transfers it to the sifted family. -/
theorem leaf_upper_initial_mean_value_split (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) : MeanValue41 ε (taperSift lowerC1) := by
  have hraw : MeanValue41 ε (fun x k => bump ((k : ℝ) / x) * lowerC1 x k) := by
    intro A hA
    obtain ⟨Cpp, Xpp, hpp⟩ := leaf_initial_positive_principal h4 ε hε hε10 A hA
    obtain ⟨Cpn, Xpn, hpn⟩ := leaf_initial_positive_nonprincipal h4 ε hε hε10 A hA
    obtain ⟨Cmp, Xmp, hmp⟩ := leaf_initial_negative_principal h4 ε hε hε10 A hA
    obtain ⟨Cmn, Xmn, hmn⟩ := leaf_initial_negative_nonprincipal h4 ε hε hε10 A hA
    let C : ℝ := max (max (max Cpp Cpn) Cmp) Cmn
    let X : ℝ := max (max (max Xpp Xpn) Xmp) (max Xmn 1)
    refine ⟨C, X, ?_⟩
    intro x hx q hq hqA χ σ hσ
    have hxXpp : Xpp ≤ x :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
    have hxXpn : Xpn ≤ x :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
    have hxXmp : Xmp ≤ x :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
    have hxXmn : Xmn ≤ x :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
    have hx1 : (1 : ℝ) ≤ x :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
    have hCpp : Cpp ≤ C :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hCpn : Cpn ≤ C :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hCmp : Cmp ≤ C :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hCmn : Cmn ≤ C := le_max_right _ _
    have hxhalf : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    have hσ' : σ = -1 ∨ σ = 1 := by simpa using hσ
    by_cases hχ : χ = 1
    · rcases hσ' with hneg | hpos
      · subst σ
        have hb := hmp x hxXmp q hq hqA χ hχ
        simp only [neg_one_mul]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCmp hxhalf) hlog)
      · subst σ
        have hb := hpp x hxXpp q hq hqA χ hχ
        simp only [one_mul]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCpp hxhalf) hlog)
    · rcases hσ' with hneg | hpos
      · subst σ
        have hb := hmn x hxXmn q hq hqA χ hχ
        simp only [neg_one_mul]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCmn hxhalf) hlog)
      · subst σ
        have hb := hpn x hxXpn q hq hqA χ hχ
        simp only [one_mul]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCpn hxhalf) hlog)
  exact leaf_mean_value_congr_window
    (a := fun x k => bump ((k : ℝ) / x) * lowerC1 x k) (b := taperSift lowerC1)
    leaf_initial_tapered_sifted_eq_rough hraw

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

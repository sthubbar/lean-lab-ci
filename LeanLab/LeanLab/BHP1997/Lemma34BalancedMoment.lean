/-
Baker, Harman and Pintz 1997, page 12 displays 3.6 to 3.8 and pages 48 to 50.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165c
import LeanLab.BHP1997.Thm4Exponents

namespace LeanLab.BHP1997.DecompC165d

open Complex DecompC165c

/-- Compose two supported Dirichlet polynomials in a larger window by
multiplying their truncated coefficient sequences. -/
private theorem lemma34_dirPoly_product_window {f g : ℕ → ℂ}
    {Bf Bg c₁ c₂ d₁ d₂ e₁ e₂ Fa Fb F : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : Thm4.CoeffBound f Bf) (hg : Thm4.CoeffBound g Bg)
    (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hFa : 0 < Fa) (hFb : 0 < Fb)
    (he₁ : e₁ * F ≤ c₁ * Fa * (d₁ * Fb)) (he₂ : c₂ * Fa * (d₂ * Fb) ≤ e₂ * F) :
    ∃ h : ℕ → ℂ, Thm4.CoeffBound h (Bf + Bg + 1) ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
        Thm4.dirPoly h e₁ e₂ F χ s =
          Thm4.dirPoly f c₁ c₂ Fa χ s * Thm4.dirPoly g d₁ d₂ Fb χ s := by
  classical
  let a := truncatedCoeffs f c₁ c₂ Fa
  let b := truncatedCoeffs g d₁ d₂ Fb
  have ha0 : a.coeff 0 = 0 := truncatedCoeffs_zero f (mul_nonneg hc₁.le hFa.le)
  have hb0 : b.coeff 0 = 0 := truncatedCoeffs_zero g (mul_nonneg hd₁.le hFb.le)
  have ha := truncatedCoeffs_bound hf c₁ c₂ Fa
  have hb := truncatedCoeffs_bound hg d₁ d₂ Fb
  refine ⟨(a * b).coeff, coeff_mul_bound a b hBf hBg ha0 hb0 ha hb, ?_⟩
  have hwindow (w : ℕ → ℂ) (l u L : ℝ) (n : ℕ)
      (hn : n ∈ (truncatedCoeffs w l u L).coeff.support) :
      l * L < (n : ℝ) ∧ (n : ℝ) < u * L := by
    have h := Finsupp.mem_support_iff.mp hn
    rw [truncatedCoeffs_coeff] at h
    split_ifs at h with hh
    · exact hh
    · exact False.elim (h rfl)
  have hsupp (n : ℕ) (hn : n ∈ (a * b).coeff.support) :
      e₁ * F < (n : ℝ) ∧ (n : ℝ) < e₂ * F := by
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_mul.mp
      (MonoidAlgebra.support_coeff_mul_subset _ _ hn)
    have hi' := hwindow f c₁ c₂ Fa i hi
    have hj' := hwindow g d₁ d₂ Fb j hj
    rw [Nat.cast_mul]
    exact ⟨he₁.trans_lt (mul_lt_mul'' hi'.1 hj'.1 (mul_nonneg hc₁.le hFa.le)
      (mul_nonneg hd₁.le hFb.le)),
      (mul_lt_mul'' hi'.2 hj'.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_le he₂⟩
  intro q χ s
  rw [← lift_eq_dirPoly (a * b) e₁ e₂ F hsupp χ s, map_mul,
    dirPoly_eq_lift f c₁ c₂ Fa χ s, dirPoly_eq_lift g d₁ d₂ Fb χ s]


/-- CONDITIONAL on Theorem 4 and the logarithmic saving for the prime polynomial.
For the Lemma 34 block, square the prime factor and pair the divisor factor with
the rough factor twice. The two resulting long lengths have equal exponents.
This grouping covers the lower prime band and the upper band through exponent one ninth. -/
theorem lemma34_balanced_prime_square_mean
    {δ B : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 10 ^ 8) (hB : 0 ≤ B)
    (h4 : Thm4.Theorem4 δ (B + B + 1))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂)
    (K : ℝ → ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ θ β x X T D R : ℝ, ∀ q : ℕ,
      ∀ S : Finset (ℝ × DirichletCharacter ℂ q), ∀ a r p : ℕ → ℂ,
      (531 / 1000 : ℝ) ≤ θ → θ < 7 / 12 → β ≤ 1 / 9 →
      2 ≤ x → (X = x ∨ X = (x ^ (11 / 20 + δ)) ^ 2) →
      1 ≤ q → (q : ℝ) ≤ x → 2 < T → T ≤ x / 4 → (q : ℝ) * T = X ^ (1 - θ) →
      0 < D → 0 < R → D * R = X ^ ((1 - β) / 2) →
      2 ≤ X ^ ((1 - β) / 2) → X ^ ((1 - β) / 2) ≤ x →
      2 ≤ X ^ β → X ^ β ≤ x →
      Thm4.WellSpaced S → (∀ v ∈ S, |v.1| ≤ T) →
      Thm4.CoeffBound a B → Thm4.CoeffBound r B → Thm4.CoeffBound p B →
      (∀ A' : ℝ, 0 < A' → ∀ v ∈ S,
        ‖Thm4.dirPoly p c₁ c₂ (X ^ (β / 2)) v.2 (Thm4.half v.1)‖ ≤
          K A' * (X ^ (β / 2)) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
      ∑ v ∈ S,
        ‖Thm4.dirPoly a c₁ c₂ D v.2 (Thm4.half v.1) *
          Thm4.dirPoly r c₁ c₂ R v.2 (Thm4.half v.1) *
          Thm4.dirPoly p c₁ c₂ (X ^ (β / 2)) v.2 (Thm4.half v.1)‖ ^ 2 ≤
        C * X ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  have hc₂0 : 0 < c₂ := hc₁.trans hc₂
  have hc₁sq : 0 < c₁ * c₁ := mul_pos hc₁ hc₁
  have hc₂sq : c₁ * c₁ < c₂ * c₂ := mul_lt_mul'' hc₂ hc₂ hc₁.le hc₁.le
  obtain ⟨C, hC⟩ := h4 (c₁ * c₁) (c₂ * c₂) hc₁sq hc₂sq (fun e => K (e / 2) ^ 2) A hA
  refine ⟨C, fun θ β x X T D R q S a r p hθ hθ' hβ hx hX hq1 hqx hT hTx hqT
    hD hR hDR hF2 hFx hP2 hPx hsp ht ha hr hp hsmall => ?_⟩
  let α := (1 - β) / 2
  let P := X ^ (β / 2)
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by
    rcases hX with rfl | rfl
    · exact hx0
    · exact pow_pos (Real.rpow_pos_of_pos hx0 _) _
  have hP0 : 0 < P := Real.rpow_pos_of_pos hX0 _
  have hXX : X ^ β = P * P := by
    dsimp [P]
    rw [← Real.rpow_add hX0]
    congr 1
    ring
  have hα : 1 - (α + α) = β := by dsimp [α]; ring
  have hα' : 1 - α - α = β := by dsimp [α]; ring
  have hθ0 : 1 / 2 + δ < θ := by linarith
  have hbalance : |α - α| < 2 * θ - 1 - δ := by
    rw [sub_self, abs_zero]
    linarith
  have hshort : 1 - (α + α) < Thm4.gam θ - δ := by
    rw [hα, lt_sub_iff_add_lt]
    unfold Thm4.gam
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨f, hf, hfpoly⟩ := lemma34_dirPoly_product_window (F := X ^ α) (e₁ := c₁ * c₁) (e₂ := c₂ * c₂)
    (c₂ := c₂) (d₂ := c₂) hB hB ha hr hc₁ hc₁ hD hR
    (by rw [← hDR]; exact le_of_eq (by ring))
    (by rw [← hDR]; exact le_of_eq (by ring))
  obtain ⟨g, hg, hgpoly⟩ := lemma34_dirPoly_product_window (F := X ^ β) (e₁ := c₁ * c₁) (e₂ := c₂ * c₂)
    (c₂ := c₂) (d₂ := c₂) hB hB hp hp hc₁ hc₁ hP0 hP0
    (by rw [hXX]; exact le_of_eq (by ring))
    (by rw [hXX]; exact le_of_eq (by ring))
  have hgSmall (A' : ℝ) (hA' : 0 < A') (v : ℝ × DirichletCharacter ℂ q) (hv : v ∈ S) :
      ‖Thm4.dirPoly g (c₁ * c₁) (c₂ * c₂) (X ^ (1 - α - α)) v.2 (Thm4.half v.1)‖ ≤
        K (A' / 2) ^ 2 * (X ^ (1 - α - α)) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow : ((X ^ β) ^ (1 / 2 : ℝ)) = P := by
      rw [← Real.rpow_mul hX0.le]
      congr 1
      ring
    rw [hα', hgpoly, norm_mul, ← pow_two, hpow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hsmall (A' / 2) (by positivity) v hv) 2).trans_eq ?_
    change (K (A' / 2) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) ^ 2 = _
    have hPpow : (P ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
      norm_num
    have hlogpow : (Real.log x ^ (-(A' / 2))) ^ (2 : ℕ) = Real.log x ^ (-A') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
      congr 1
      ring
    rw [mul_pow, mul_pow, hPpow, hlogpow]
  have hmain := hC θ α α x X T q S f f g hθ0 hθ' hbalance hshort hx hX
    hq1 hqx hT hTx hqT hF2 hFx hF2 hFx
    (by rw [hα']; exact hP2) (by rw [hα']; exact hPx)
    hsp ht hf hf hg hgSmall
  refine le_trans (le_of_eq ?_) hmain
  apply Finset.sum_congr rfl
  intro v _
  simp only [hα', hfpoly, hgpoly]
  rw [← norm_pow]
  congr 1
  ring

end LeanLab.BHP1997.DecompC165d

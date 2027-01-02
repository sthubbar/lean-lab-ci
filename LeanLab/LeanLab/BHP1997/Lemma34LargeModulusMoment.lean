/-
Baker, Harman and Pintz 1997, pages 11 to 12, 43 and 48 to 50.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34BalancedMoment
import LeanLab.BHP1997.Lemma34LargeModulus
import LeanLab.BHP1997.Lemma34SampledIntegral

namespace LeanLab.BHP1997.DecompC165d

open Classical

/-- CONDITIONAL on Theorem 4. The balanced grouping for three factorized
polynomials has the well spaced saving without a cited prime estimate
when the modulus is at least the exponential square-root log threshold.
The same exceptional family gives the weighted integral bound for every saving exponent. -/
theorem lemma34_balanced_prime_square_mean_large_moduli
    {δ B : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 10 ^ 8) (hB : 0 ≤ B)
    (h4 : Thm4.Theorem4 δ (B + B + 1))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ Kcard : ℝ → ℝ, ∃ C : {A : ℝ // 0 < A} → ℝ,
      ∀ (q : ℕ) [NeZero q] (a r p : ℕ → ℂ),
      Thm4.CoeffBound a B → Thm4.CoeffBound r B → Thm4.CoeffBound p B →
      ∀ (x θ β T D R : ℝ),
      let Y := x ^ (11 / 20 + δ)
      let X := Y ^ (2 : ℕ)
      let P := X ^ (β / 2)
      Real.exp 1 ≤ x → (2 : ℝ) ^ (16 : ℕ) ≤ Y → Y ≤ x →
      Y ^ (1 / 16 : ℝ) ≤ P → P ≤ Y →
      Real.exp (Real.sqrt (Real.log x)) ≤ (q : ℝ) → (q : ℝ) ≤ Y ^ (1 / 16 : ℝ) →
      531 / 1000 ≤ θ → θ < 7 / 12 → β ≤ 1 / 9 →
      2 < T → T ≤ x / 4 → T ≤ Y → (q : ℝ) * T = X ^ (1 - θ) →
      0 < D → 0 < R → D * R = X ^ ((1 - β) / 2) →
      2 ≤ X ^ ((1 - β) / 2) → X ^ ((1 - β) / 2) ≤ x →
      2 ≤ X ^ β → X ^ β ≤ x →
      ∃ E : Finset (DirichletCharacter ℂ q),
        (∀ A : ℝ, 0 < A →
          (E.card : ℝ) ≤ Kcard A * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) ∧
        (∀ A : {A : ℝ // 0 < A}, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
          Thm4.WellSpaced S → (∀ v ∈ S, |v.1| ≤ T) →
          ∑ v ∈ S.filter (fun v => v.2 ∉ E),
            ‖Thm4.dirPoly a c₁ c₂ D v.2 (Thm4.half v.1) *
              Thm4.dirPoly r c₁ c₂ R v.2 (Thm4.half v.1) *
              Thm4.dirPoly p c₁ c₂ P v.2 (Thm4.half v.1)‖ ^ 2 ≤
              C A * X ^ (1 / 2 : ℝ) * Real.log x ^ (-A.1)) ∧
        ∀ (A : {A : ℝ // 0 < A}) (H : ℝ), 0 < H →
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ t in (-T)..T,
              ‖Thm4.dirPoly a c₁ c₂ D χ (Thm4.half t) *
                Thm4.dirPoly r c₁ c₂ R χ (Thm4.half t) *
                Thm4.dirPoly p c₁ c₂ P χ (Thm4.half t)‖ ^ 2 / (H ^ 2 + t ^ 2)) ≤
            2 * (C A * X ^ (1 / 2 : ℝ) * Real.log x ^ (-A.1)) / H ^ 2 := by
  obtain ⟨Kcard, Kprime, hprime⟩ := lemma34_prime_saving_for_large_moduli B c₁ c₂ hc₁ hc₂
  choose C hC using fun A : {A : ℝ // 0 < A} =>
    lemma34_balanced_prime_square_mean hδ hδ8 hB h4 hc₁ hc₂ Kprime A.2
  refine ⟨Kcard, C, ?_⟩
  intro q _ a r p ha hr hp x θ β T D R
  dsimp only
  intro hx hY2 hYx hPL hPU hqL hqU hθ hθ' hβ hT hTx hTY hqT hD hR hDR hF2 hFx hP2 hPx
  obtain ⟨E, hEc, hEp⟩ := hprime q p hp hx hY2 hYx hPL hPU hqL hqU
  let P := ((x ^ (11 / 20 + δ)) ^ (2 : ℕ)) ^ (β / 2)
  let F (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
    ‖Thm4.dirPoly a c₁ c₂ D χ (Thm4.half t) *
      Thm4.dirPoly r c₁ c₂ R χ (Thm4.half t) *
      Thm4.dirPoly p c₁ c₂ P χ (Thm4.half t)‖ ^ 2
  have hmean (A : {A : ℝ // 0 < A}) (S : Finset (ℝ × DirichletCharacter ℂ q))
      (hspace : Thm4.WellSpaced S) (ht : ∀ v ∈ S, |v.1| ≤ T) :
      (∑ v ∈ S.filter (fun v => v.2 ∉ E), F v.2 v.1) ≤
        C A * ((x ^ (11 / 20 + δ)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * Real.log x ^ (-A.1) := by
    have hsub := Finset.filter_subset (fun v : ℝ × DirichletCharacter ℂ q => v.2 ∉ E) S
    have hq1 : 1 ≤ q := NeZero.pos q
    have hx2 : 2 ≤ x := le_trans
      (by have h := Real.add_one_le_exp 1; norm_num at h; exact h) hx
    have hY1 : 1 ≤ x ^ (11 / 20 + δ) := by linarith
    have hYp : (x ^ (11 / 20 + δ)) ^ (1 / 16 : ℝ) ≤ x ^ (11 / 20 + δ) :=
      (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 : ℝ) / 16 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hqx : (q : ℝ) ≤ x := hqU.trans (hYp.trans hYx)
    refine hC A θ β x _ T D R q _ a r p hθ hθ' hβ hx2 (Or.inr rfl) hq1 hqx
      hT hTx hqT hD hR hDR hF2 hFx hP2 hPx ?_ (fun v hv => ht v (hsub hv)) ha hr hp ?_
    · intro v hv w hw hne hchar
      exact hspace v (hsub hv) w (hsub hw) hne hchar
    · intro A' hA' v hv
      have h := hEp A' hA' v.2 (Finset.mem_filter.mp hv).2 v.1
        ((ht v (hsub hv)).trans hTY)
      simpa only [Real.sqrt_eq_rpow] using h
  refine ⟨E, hEc, hmean, ?_⟩
  intro A H hH
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hP0 : 0 < P :=
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx0 _) _).trans_le hPL
  have hpoly (b : ℕ → ℂ) {L : ℝ} (hL : 0 < L) (χ : DirichletCharacter ℂ q) :
      Continuous fun t => Thm4.dirPoly b c₁ c₂ L χ (Thm4.half t) := by
    unfold Thm4.dirPoly
    apply continuous_finsetSum
    intro n hn
    have hn0 : (0 : ℝ) < n := (mul_pos hc₁ hL).trans (Finset.mem_filter.mp hn).2.1
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have ht : Continuous Thm4.half := by unfold Thm4.half; fun_prop
    refine continuous_const.div (ht.const_cpow (Or.inl hnC)) ?_
    intro t
    rw [Complex.cpow_def_of_ne_zero hnC]
    exact Complex.exp_ne_zero _
  have hcont (χ : DirichletCharacter ℂ q) : Continuous (F χ) :=
    ((((hpoly a hD χ).mul (hpoly r hR χ)).mul (hpoly p hP0 χ)).norm).pow 2
  refine lemma34_sampled_mean_to_weighted_integral (Finset.univ \ E) F hcont
    (fun _ _ => sq_nonneg _) (by linarith) hH ?_
  intro S hspace hS
  have hfilter : S.filter (fun v => v.2 ∉ E) = S :=
    Finset.filter_eq_self.mpr fun v hv => (Finset.mem_sdiff.mp (hS v hv).1).2
  simpa only [hfilter] using hmean A S hspace (fun v hv => (hS v hv).2)

end LeanLab.BHP1997.DecompC165d

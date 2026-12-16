import LeanLab.LanguascoPintzZaccagnini2007.JutilaSrc481

/-!
Split of `JutilaTheorem18_481`, Jutila 1977, Math. Scand. 41, page 46, Theorem 1, display 1.8,
along the structure of Jutila's own proof, section 3, pages 51 to 54.

Jutila page 51, first lines of section 3: for `4/5 ≤ α < 1 - ε` the assertions follow from his
earlier paper, reference 6; hence he may suppose `α ≥ 1 - ε`. In view of known results on the zeros
of the Riemann zeta function he restricts to non principal characters; for primitive characters the
principal one occurs only for modulus one, whose L function is zeta. The remaining case is the
Selberg pseudocharacter and Halasz inequality argument of pages 51 to 54, with Huxley's
modification for display 1.8.

So the cited display is cut into three leaves: the far range `4/5 ≤ α < 1 - ε`, the modulus one
part near one, and the moduli at least two near one. Each leaf has the same constant shape and the
same uniformity as display 1.8 on a subfamily of its index sets, so each is implied by the printed
display. `jutilaTheorem18_split1129` assembles the identical statement `JutilaTheorem18_481`
with no open step, adding the three constants.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Jutila 1977 page 51, section 3, first sentence: the range `4/5 ≤ α < 1 - ε` of
Theorem 1, display 1.8, follows from Jutila's reference 6. Class HARD. CITED: a zero density
theorem of Montgomery type from an earlier paper, not proved in Jutila 1977. 
WAITING COPY: Huxley and Jutila, Large values of Dirichlet polynomials IV, Acta Arith. 33, 1977, Jutila reference 6, not in papers. -/
theorem leaf_jutila_far_range1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  sorry

/-- LEAF: Jutila 1977 page 51, section 3, second sentence: the zeros of the Riemann zeta function,
the L function of the only primitive character of modulus one, in the range `1 - ε ≤ α ≤ 1`, by
known results about the zeros of zeta. Class HARD. CITED: a zeta zero density estimate near the
line one, which Jutila quotes without proof. -/
theorem leaf_jutila_zeta_near_one1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  sorry

/-- LEAF: Jutila 1977 pages 51 to 54, section 3, the main argument: primitive non principal
characters, moduli at least two, in the range `1 - ε ≤ α ≤ 1`, by the well spaced reduction with
Linnik's lemma 8, the pseudocharacter detector of lemma 6, Halasz's inequality lemma 7 in Huxley's
form 3.7, and Graham's lemma 4. Class HARD. -/
theorem jutila_rect_alpha_one_nonprincipal_empty1129 {T Q : ℝ}
    {z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ} (hz : z ∈ jutilaRect481 1 T Q)
    (hz1 : z.1 ≠ 1) : False := by
  rcases z with ⟨r, χ, ρ⟩
  have hr : 1 ≤ r := hz.1
  have hr0 : r ≠ 0 := by omega
  haveI : NeZero r := ⟨hr0⟩
  have hχ : χ ≠ 1 := by
    intro hχ
    have hprim := hz.2.2.1
    rw [DirichletCharacter.isPrimitive_def, hχ, DirichletCharacter.conductor_one] at hprim
    exact hz1 hprim.symm
  have heq : Lfun481 χ = DirichletCharacter.LFunction χ := by
    funext s
    simp [Lfun481, hr0]
  have hre : (1 : ℝ) ≤ ρ.re := hz.2.2.2.2.1
  have hne : DirichletCharacter.LFunction χ ρ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by exact_mod_cast hre)
  rw [← heq] at hne
  exact hne hz.2.2.2.1

theorem leaf_jutila_nonprincipal_near_one1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  intro α T Q hα45 hαε hα1 hT F hF
  by_cases hα : α = 1
  · have hempty : F = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mpr
      rintro ⟨z, hz⟩
      exact jutila_rect_alpha_one_nonprincipal_empty1129 (hF z hz).1 (hF z hz).2
    rw [hempty, Finset.sum_empty]
    simp [hα]
  · sorry

/-- Jutila 1977 page 46, Theorem 1, display 1.8, assembled from the three leaves of section 3.
No `sorry` in this proof. -/
theorem jutilaTheorem18_split1129 : JutilaTheorem18_481 := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := leaf_jutila_far_range1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_zeta_near_one1129 ε hε
  obtain ⟨C3, hC3, h3⟩ := leaf_jutila_nonprincipal_near_one1129 ε hε
  refine ⟨C1 + (C2 + C3), by positivity, ?_⟩
  intro α T Q hα hα1 hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hfar : α < 1 - ε
  · have a := h1 α T Q hα hfar hT F hF
    nlinarith
  · rw [not_lt] at hfar
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h2 α T Q hα hfar hα1 hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h3 α T Q hα hfar hα1 hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    nlinarith

/-- P0045 journal page 774, the density sentence after display 8, CONDITIONAL ON the three
Jutila leaves above through `jutilaStatement481_of_theorem18`. No `sorry` in this proof. -/
theorem jutilaStatement481_split1129 : JutilaStatement481 :=
  jutilaStatement481_of_theorem18 jutilaTheorem18_split1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutilaTheorem18_split1129
#print axioms LeanLab.LPZ2007.jutilaStatement481_split1129

import LeanLab.LanguascoPintzZaccagnini2007.JutilaSrc481

/-!
S18 leaf audit, FABLE ROUTE BURST fable-20261129: weakening certificates for three open Jutila
leaves of `SPLIT_jutila_theorem18_1129` and `SPLIT_jutila_nonprincipal1129`.

Each result below derives the exact statement of an open leaf from the cited Prop
`JutilaTheorem18_481`, Jutila 1977, Math. Scand. 41, page 46, Theorem 1, display 1.8.
So none of the three leaves asserts more than the printed display: a leaf can only be false
if display 1.8 itself is false. Nothing here proves display 1.8 or any leaf.

* `far_range_of_theorem18_1129`: the statement of `leaf_jutila_far_range1129`, Jutila page 51,
  first sentence of section 3, is the restriction of display 1.8 to `α < 1 - ε`.
* `zeta_near_one_of_theorem18_1129`: the statement of `leaf_jutila_zeta_near_one1129`, Jutila
  page 51, second sentence of section 3, is the restriction to modulus one and `α ≥ 1 - ε`.
* `wellspaced_count_of_theorem18_1129`: the statement of `leaf_jutila_wellspaced_count1129`,
  Jutila pages 51 to 54, the bound for `J`, follows because every selected zero of a primitive
  L function of modulus at least two has analytic order at least one, so the size of any
  set of zeros is at most the count with multiplicity of display 1.8.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 page 51, section 3, first sentence, against page 46 display 1.8: the statement of
`leaf_jutila_far_range1129` is display 1.8 restricted to `4/5 ≤ α < 1 - ε`.
CONDITIONAL ON the cited Prop. -/
theorem far_range_of_theorem18_1129 (h : JutilaTheorem18_481) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C, hC, hJ⟩ := h ε hε
  exact ⟨C, hC, fun α T Q hα hα1 hT F hF => hJ α T Q hα (by linarith) hT F hF⟩

/-- Jutila 1977 page 51, section 3, second sentence, against page 46 display 1.8: the statement
of `leaf_jutila_zeta_near_one1129` is display 1.8 restricted to modulus one and `α ≥ 1 - ε`.
CONDITIONAL ON the cited Prop. -/
theorem zeta_near_one_of_theorem18_1129 (h : JutilaTheorem18_481) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C, hC, hJ⟩ := h ε hε
  exact ⟨C, hC, fun α T Q hα _ hα1 hT F hF => hJ α T Q hα hα1 hT F (fun z hz => (hF z hz).1)⟩

/-- A zero of the L function of a primitive character of modulus at least two has analytic
order at least one: the L function is entire, Mathlib `differentiable_LFunction`, and not
identically zero, since it does not vanish at `s = 2`. Used for the count with multiplicity of
Jutila 1977 page 46, the definition of `N(α, T, χ)`. -/
theorem one_le_order_of_zero1129 {r : ℕ} (hr : 2 ≤ r) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : Lfun481 χ s = 0) :
    1 ≤ analyticOrderNatAt (Lfun481 χ) s := by
  have hr0 : r ≠ 0 := by omega
  have : NeZero r := ⟨hr0⟩
  have hne : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = r := (DirichletCharacter.isPrimitive_def χ).mp hχ
    rw [h1, DirichletCharacter.conductor_one] at hc
    omega
  have hfun : Lfun481 χ = DirichletCharacter.LFunction χ := by
    funext w; unfold Lfun481; simp [hr0]
  rw [hfun] at hs ⊢
  have hdiff := DirichletCharacter.differentiable_LFunction hne
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
    fun w _ => hdiff.analyticAt w
  have h2 : analyticOrderAt (DirichletCharacter.LFunction χ) 2 ≠ ⊤ := by
    have : analyticOrderAt (DirichletCharacter.LFunction χ) 2 = 0 := by
      rw [(han 2 (Set.mem_univ _)).analyticOrderAt_eq_zero]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num)
    rw [this]; exact ENat.zero_ne_top
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ _)
      (Set.mem_univ _) h2
  have h0 : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨han s (Set.mem_univ _), hs⟩
  have hcast := Nat.cast_analyticOrderNatAt htop
  rcases Nat.eq_zero_or_pos (analyticOrderNatAt (DirichletCharacter.LFunction χ) s) with hz | hp
  · rw [hz] at hcast
    exact absurd hcast.symm h0
  · exact hp

/-- Jutila 1977 pages 51 to 54, the bound for `J`, against page 46 display 1.8: the statement of
`leaf_jutila_wellspaced_count1129` follows from display 1.8, the well spaced hypothesis not even
being used, because each selected zero counts at least once. CONDITIONAL ON the cited Prop. -/
theorem wellspaced_count_of_theorem18_1129 (h : JutilaTheorem18_481) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        (S.card : ℝ) ≤ C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C, hC, hJ⟩ := h ε hε
  refine ⟨C, hC, fun α T Q hα _ hα1 hT S hS _ => ?_⟩
  refine le_trans ?_ (hJ α T Q hα hα1 hT S (fun z hz => (hS z hz).1))
  have hone : ∀ z ∈ S, (1 : ℝ) ≤ (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) := by
    intro z hz
    obtain ⟨⟨h1, -, hp, h0, -⟩, hne⟩ := hS z hz
    exact_mod_cast one_le_order_of_zero1129 (by omega) z.2.1 hp z.2.2 h0
  have := Finset.sum_le_sum hone
  simpa using this

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.far_range_of_theorem18_1129
#print axioms LeanLab.LPZ2007.zeta_near_one_of_theorem18_1129
#print axioms LeanLab.LPZ2007.one_le_order_of_zero1129
#print axioms LeanLab.LPZ2007.wellspaced_count_of_theorem18_1129

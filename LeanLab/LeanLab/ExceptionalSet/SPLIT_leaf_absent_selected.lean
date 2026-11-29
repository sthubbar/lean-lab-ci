import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import LeanLab.ExceptionalSet.SPLIT_leaf_absent_major_formula

/-!
Split of `leaf_absent_selected` of `LeanLab.ExceptionalSet.UpJ200.Decomp559b`.

The statement being split asks, for `1 < γ < 3/2` and `a > 0`, for a positive cap on the
truncation parameter, a positive cap on the height parameter, positive constants `c` and `A`
and a threshold `N₀`, such that for every admissible truncation, every `N ≥ N₀`, every
conductor `r` selected by `SelectedRealZero` which equals one, and every index `n` of the floor
window with a shift `j` in `{0, 1}` whose adjacent integer `ν_n + j` is even and at most
`F γ N`, the real part of the major arc integral at that even integer is at least `c F γ N`
minus `A F γ N` times the divisor error.

The case being split uses one property of the shift only: with `j` in `{0, 1}` the parity
condition `Even (ν_n + j)` forces `j = 0` when `ν_n` is even and `j = 1` when `ν_n` is odd,
so the even adjacent integer is `ν_n` in the first case and `ν_n + 1` in the second. The two
leaves below are the two halves of that dichotomy. Each names one even frequency only and
drops the shift parameter and the parity condition on it, so each covers strictly less than
the whole statement: the even half says nothing about the frequency `ν_n + 1`, and the odd
half says nothing about the frequency `ν_n`.

The assembly is the dichotomy itself. It reads the parity of `ν_n`, recovers `j` from the
parity condition, then takes the smaller of the two lower constants, the larger of the two
error constants and the larger of the two thresholds. The error constants may be combined
because the divisor error is nonnegative, which is proved here rather than assumed. Every
step of the assembly is proved. Both halves use the same short interval and major arc bounds.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Brüdern and Perelli 1998 page 362, case i.
For an even floor value `ν_n` in the window, use the major arc integral at `ν_n`.
Its real part dominates `c F γ N` up to the divisor error for conductor one. -/
theorem leaf_absent_even_index (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          SelectedRealZero a (F γ N ^ (6 * δ)) 1 →
          ∀ n ∈ window γ N, Even (nu γ n) →
            ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              c * F γ N ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
                  A * F γ N * divisorError 1 (F γ N ^ (6 * δ)) (nu γ n) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := AbsentSelected732.absent_selected_of_gallagher γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hd hd₀ => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hd hd₀
  refine ⟨κ₀, hκ₀, fun κ hk hk₀ => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, hbound⟩ := hκ κ hk hk₀
  refine ⟨c, A, hc, hA, N₀, fun N hN hs n hn heven hm => ?_⟩
  have hF : 1 ≤ F γ N :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg N) γ)
  have hP : 1 ≤ F γ N ^ (6 * δ) := Real.one_le_rpow hF (by positivity)
  simpa using hbound N hN 1 le_rfl (by simpa using hP) hs 0 (Or.inl rfl) n hn
    (by simpa using heven) (by simpa using hm) rfl

/-- LEAF. Brüdern and Perelli 1998 page 362, case i.
For an odd floor value `ν_n` in the window, use the major arc integral at `ν_n + 1`.
Its real part dominates `c F γ N` up to the divisor error for conductor one. -/
theorem leaf_absent_odd_index (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          SelectedRealZero a (F γ N ^ (6 * δ)) 1 →
          ∀ n ∈ window γ N, ¬ Even (nu γ n) →
            ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
              c * F γ N ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                  A * F γ N * divisorError 1 (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := AbsentSelected732.absent_selected_of_gallagher γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hd hd₀ => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hd hd₀
  refine ⟨κ₀, hκ₀, fun κ hk hk₀ => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, hbound⟩ := hκ κ hk hk₀
  refine ⟨c, A, hc, hA, N₀, fun N hN hs n hn hodd hm => ?_⟩
  have hF : 1 ≤ F γ N :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg N) γ)
  have hP : 1 ≤ F γ N ^ (6 * δ) := Real.one_le_rpow hF (by positivity)
  have heven : Even (nu γ n + 1) := by
    obtain ⟨k, hk'⟩ := Int.not_even_iff_odd.mp hodd
    exact ⟨k + 1, by omega⟩
  exact hbound N hN 1 le_rfl (by simpa using hP) hs 1 (Or.inr rfl) n hn heven hm rfl

/-- Assembly. The whole statement follows from the two frequency halves: the parity condition
fixes the shift, the lower constants are minimised, the error constants are maximised and the
thresholds are maximised, and the divisor error is nonnegative so the larger error constant
costs nothing. -/
theorem leaf_absent_selected_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨δe, hδe, he⟩ := leaf_absent_even_index γ h1 h2 a ha
  obtain ⟨δo, hδo, ho⟩ := leaf_absent_odd_index γ h1 h2 a ha
  refine ⟨min δe δo, lt_min hδe hδo, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨hδe', hδo'⟩ := lt_min_iff.mp hδsmall
  obtain ⟨κe, hκe, he⟩ := he δ hδ hδe'
  obtain ⟨κo, hκo, ho⟩ := ho δ hδ hδo'
  refine ⟨min κe κo, lt_min hκe hκo, ?_⟩
  intro κ hκ hκsmall
  obtain ⟨hκe', hκo'⟩ := le_min_iff.mp hκsmall
  obtain ⟨ce, Ae, hce, hAe, Ne, he⟩ := he κ hκ hκe'
  obtain ⟨co, Ao, hco, hAo, No, ho⟩ := ho κ hκ hκo'
  refine ⟨min ce co, max Ae Ao, lt_min hce hco, lt_of_lt_of_le hAe (le_max_left _ _),
    max Ne No, ?_⟩
  intro N hN
  obtain ⟨hNe, hNo⟩ := max_le_iff.mp hN
  intro r hr hrP hs j hj n hn heven hm hr1
  subst hr1
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  have hP0 : 0 ≤ F γ N ^ (6 * δ) := Real.rpow_nonneg hX _
  have hD : ∀ m : ℤ, 0 ≤ divisorError 1 (F γ N ^ (6 * δ)) m := by
    intro m
    unfold divisorError
    apply add_nonneg
    · refine mul_nonneg ?_ (sum_nonneg (fun q _ => div_nonneg (by positivity) (by positivity)))
      simpa using div_nonneg zero_le_one hP0
    · refine mul_nonneg ?_ (tsum_nonneg (fun q => by split_ifs <;> positivity))
      simp
  have transfer : ∀ (ci Ai c A d Y X : ℝ), 0 ≤ X → 0 ≤ d → c ≤ ci → Ai ≤ A →
      ci * X ≤ Y + Ai * X * d → c * X ≤ Y + A * X * d := by
    intro ci Ai c A d Y X hX' hd hci hAi h
    have h1 : c * X ≤ ci * X := mul_le_mul_of_nonneg_right hci hX'
    have h2 : Ai * X * d ≤ A * X * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAi hX') hd
    linarith only [h1, h2, h]
  by_cases hν : Even (nu γ n)
  · have hj0 : j = 0 := by
      rcases hj with h | h
      · exact h
      · exfalso
        subst h
        obtain ⟨k, hk⟩ := heven
        obtain ⟨l, hl⟩ := hν
        omega
    subst hj0
    simpa using transfer ce Ae (min ce co) (max Ae Ao)
      (divisorError 1 (F γ N ^ (6 * δ)) (nu γ n)) _ _
      hX (hD (nu γ n)) (min_le_left _ _) (le_max_left _ _)
      (by simpa using he N hNe hs n hn hν (by simpa using hm))
  · have hj1 : j = 1 := by
      rcases hj with h | h
      · exfalso
        subst h
        exact hν (by simpa using heven)
      · exact h
    subst hj1
    simpa using transfer co Ao (min ce co) (max Ae Ao)
      (divisorError 1 (F γ N ^ (6 * δ)) (nu γ n + 1)) _ _
      hX (hD (nu γ n + 1)) (min_le_right _ _) (le_max_right _ _)
      (by simpa using ho N hNo hs n hn hν (by simpa using hm))

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

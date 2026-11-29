import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import LeanLab.ExceptionalSet.SPLIT_near_zero_character_route728

/-!
Split of `leaf_near_zero_selected` of `LeanLab.ExceptionalSet.UpJ200.Decomp559b`.

The statement being split keeps both admissible even frequencies of the floor window inside
one quantifier: a shift `j` in `{0, 1}` with `Even (nu γ n + j)`, an upper bound for the
shifted integer, a nontrivial common divisor with the selected conductor, no prime above
three outside that common divisor, and a cap on the selected modulus in terms of the
truncation scale.  The parity condition alone fixes the shift: `j = 0` when `nu γ n` is
even, and `j = 1` when `nu γ n` is odd, so the even frequency of the pair is `nu γ n` in the
first case and `nu γ n + 1` in the second.

The two leaves below are the two halves of that dichotomy.  Each names one even frequency
only and drops the shift parameter together with the parity condition on it, so each covers
strictly less than the whole statement: the even half says nothing about the frequency
`nu γ n + 1`, and the odd half says nothing about the frequency `nu γ n`.  Neither leaf
mentions the target statement, and no leaf is a restatement of it.

The assembly is the dichotomy itself.  It reads the parity of `nu γ n`, recovers the shift
from the parity condition, takes the smaller of the two lower constants, the larger of the
two error constants and the larger of the two thresholds, and passes from the leaf's error
coefficient to the assembled one using that the divisor error and the truncation scale are
nonnegative.  Every step of the assembly is proved. The two frequency halves now use the independent
character expansion split through SPLIT_near_zero_character_route728. The continuous
expansion and exceptional character mean square estimate remain analytic inputs.

AI wrote the Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Even frequency half of the shift dichotomy: on an index of the floor window whose
floor value `nu γ n` is even, the even member of the pair is `nu γ n` itself, and the real
part of the major arc integral at that single frequency dominates `c F γ N` times the
negative tenth power of the truncation scale, up to the divisor error term.  One frequency,
no shift parameter, no parity condition on a shift. -/
theorem leaf_near_zero_even_index (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, Even (nu γ n) →
              ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n) r →
                (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n) →
                (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) →
                c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
  obtain ⟨δ₀, hδ₀, H⟩ := near_zero_character_route728 γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H δ hδ hδlt
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, H⟩ := H κ hκ hκle
  refine ⟨c, A, hc, hA, N₀, ?_⟩
  intro N hN r hr hrP hs n hn hev hm hg hp hrE
  simpa only [add_zero] using
    H N hN r hr hrP hs 0 (Or.inl rfl) n hn
      (by simpa only [add_zero] using hev)
      (by simpa only [add_zero] using hm)
      (by simpa only [add_zero] using hg)
      (by simpa only [add_zero] using hp) hrE

/-- LEAF. Odd frequency half of the shift dichotomy: on an index of the floor window whose
floor value `nu γ n` is odd, the even member of the pair is the upper neighbour `nu γ n + 1`,
and the real part of the major arc integral at that single frequency dominates `c F γ N`
times the negative tenth power of the truncation scale, up to the divisor error term.  One
frequency, no shift parameter, no parity condition on a shift. -/
theorem leaf_near_zero_odd_index (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, ¬ Even (nu γ n) →
              ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n + 1) r →
                (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + 1) →
                (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) →
                c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  obtain ⟨δ₀, hδ₀, H⟩ := near_zero_character_route728 γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H δ hδ hδlt
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, H⟩ := H κ hκ hκle
  refine ⟨c, A, hc, hA, N₀, ?_⟩
  intro N hN r hr hrP hs n hn hodd hm hg hp hrE
  exact H N hN r hr hrP hs 1 (Or.inr rfl) n hn
    (Int.even_add_one.mpr hodd) hm hg hp hrE

/-- Assembly.  The whole statement follows from the two frequency halves: the parity
condition fixes the shift, the lower constants are minimised, the error constants are
maximised and the thresholds are maximised, and the divisor error is nonnegative so the
larger error constant costs nothing. -/
theorem leaf_near_zero_selected_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n + j) r →
                (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) →
                (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) →
                c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨δe, hδe, he⟩ := leaf_near_zero_even_index γ h1 h2 a ha
  obtain ⟨δo, hδo, ho⟩ := leaf_near_zero_odd_index γ h1 h2 a ha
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
  intro r hr hrP hs j hj n hn heven hm hgcd hnop hrE
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  have hEpos : 0 < calE γ κ N := by
    unfold calE
    exact Real.exp_pos _
  have hℓ : 0 ≤ calE γ κ N ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hEpos.le _
  have hP0 : 0 ≤ F γ N ^ (6 * δ) := Real.rpow_nonneg hX _
  have hD : ∀ m : ℤ, 0 ≤ divisorError r (F γ N ^ (6 * δ)) m := by
    intro m
    unfold divisorError
    apply add_nonneg
    · refine mul_nonneg (div_nonneg (by positivity) hP0)
        (sum_nonneg (fun q _ => div_nonneg (by positivity) (by positivity)))
    · refine mul_nonneg (by positivity)
        (tsum_nonneg (fun q => by split_ifs <;> positivity))
  have transfer : ∀ (ci Ai c A d Y : ℝ), 0 ≤ d → c ≤ ci → Ai ≤ A →
      ci * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤ Y + Ai * F γ N * d →
      c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤ Y + A * F γ N * d := by
    intro ci Ai c A d Y hd hci hAi h
    have h1 : c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
        ci * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) := by
      have h0 := mul_le_mul_of_nonneg_right hci (mul_nonneg hX hℓ)
      calc c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ))
          = c * (F γ N * calE γ κ N ^ (-(1 / 10 : ℝ))) := by ring
        _ ≤ ci * (F γ N * calE γ κ N ^ (-(1 / 10 : ℝ))) := h0
        _ = ci * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) := by ring
    have h2 : Ai * F γ N * d ≤ A * F γ N * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAi hX) hd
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
    have hm' : ((nu γ n : ℤ) : ℝ) ≤ F γ N := by simpa using hm
    have hgcd' : 1 < Int.gcd (nu γ n) r := by simpa using hgcd
    have hnop' : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n := by
      simpa using hnop
    simpa using transfer ce Ae (min ce co) (max Ae Ao)
      (divisorError r (F γ N ^ (6 * δ)) (nu γ n)) _
      (hD (nu γ n)) (min_le_left _ _) (le_max_left _ _)
      (he N hNe r hr hrP hs n hn hν hm' hgcd' hnop' hrE)
  · have hj1 : j = 1 := by
      rcases hj with h | h
      · exfalso
        subst h
        exact hν (by simpa using heven)
      · exact h
    subst hj1
    exact transfer co Ao (min ce co) (max Ae Ao)
      (divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1)) _
      (hD (nu γ n + 1)) (min_le_right _ _) (le_max_right _ _)
      (ho N hNo r hr hrP hs n hn hν hm hgcd hnop hrE)

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

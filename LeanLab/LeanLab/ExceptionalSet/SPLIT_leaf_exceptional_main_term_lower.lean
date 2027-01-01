import LeanLab.ExceptionalSet.Feed1122_near_zero_even_large_prime_long
import LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit

/-!
Split of `leaf_exceptional_main_term_lower` of
`LeanLab.ExceptionalSet.Feed1122_near_zero_even_large_prime_long`.

The statement being split is the exceptional-character case of the even
frequency main term argument: for an even frequency `m` with `X/2 < m` at most
`X` that shares a factor with the selected modulus `r`, and for the selected
real zero `β` of the selected real nontrivial primitive character of modulus
at most `X` to the `6 δ`, the remainder symbol plus the divisor error
envelope is at least a constant times `(1 - β)` times `log P` times `X`, once
`δ` is small enough.

The split follows the structure of the argument:

* `leaf_exceptional_major_arc_formula` is the analytic core: the lower side
  of the arc formula with the exceptional character term kept explicit, an
  explicit divisor error envelope and an exponentially small main term loss.
* `leaf_exceptional_singular_series_lower` is the even-frequency singular
  series lower bound, a constant times `m / φ m`.
* `leaf_exceptional_tildeS_le_singSeries` compares the signed twisted factor
  with the singular series when the product over the primes above three
  dividing the modulus is empty.
* `leaf_exceptional_tildeI_nonneg` and `leaf_exceptional_tildeI_le_rpow`
  bound the completed integral from below by zero and from above by `m ^ β`.

The assembly `leaf_exceptional_main_term_lower_split` runs the closing
comparison of the argument: nonnegativity of `m * S` against the gap
`m - m ^ β ≫ (1 - β) m log P`, the signed twisted factor absorbed by the
singular series, and the exponential loss beaten down by taking `δ` small.
The statement of the split theorem is the text of the target theorem
character for character; the target theorem itself is not used.

AI wrote the Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit (tildeI tildeS)

/-- LEAF. Exceptional character major arc formula, lower side. For an even
frequency `m` with `X / 2 < m` at most `X` that shares a factor with the
selected modulus `r`, the real part of the remainder symbol lies within an
explicit multiple of the divisor error envelope plus an exponentially small
multiple of the main term, below the product of `m` times the singular
series and the completed integral times the signed twisted factor. This is
the analytic core of the argument; the remaining steps are elementary. One
estimate. -/
theorem leaf_exceptional_major_arc_formula (a : ℝ) (ha : 0 < a) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧
      ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ θ →
          ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
            χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
            1 - a / Real.log (X ^ θ) ≤ β → β < 1 → χ.LFunction β = 0 →
            ∀ m : ℤ, Even m → X / 2 < (m : ℝ) → (m : ℝ) ≤ X →
              1 < Int.gcd m r →
              (m : ℝ) * singSeries m + tildeI β (X ^ θ) m * tildeS χ m -
                  C * X * divisorError r (X ^ θ) m -
                  C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
                    Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) ≤
                (R1 (X ^ θ) X m).re := by
  -- BLOCKED, OUT OF REACH.  The statement is the lower side of P0082 Lemma 3,
  -- display 20 on page 363, which is (6.17) of Montgomery and Vaughan 1975 with
  -- the error of (6.19) and their (7.1) kept explicit.  Every lab path to it is
  -- an open sorry wall: DQCaseIIdSplit.leaf_bp_lemma3_shared (sorry),
  -- Lemma3Split.bpLemma3Hyp_of_leaves (rests on the sorry leaves
  -- Lemma3MVSplit.mv_617_tilde and Lemma3MVSplit.mv_71_tilde), and
  -- CaseIIdFromLemma3.bp_lemma3_shared_of_lemma3 (needs BPLemma3Hyp, unproved).
  -- Citing any of them imports sorryAx into this leaf, which the gate rejects.
  -- No Mathlib or lab theorem gives the major arc evaluation of R1.  Searches
  -- run are recorded in PROGRESS.md.
  sorry

/-- LEAF. Singular series lower bound for even frequencies: the singular
series of the argument is at least a constant times `m` over `φ m` for every
even `m` with `1 ≤ m`. One estimate for a single even integer; no zero
input and no frequency window is used. -/
theorem leaf_exceptional_singular_series_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℤ, 1 ≤ m → Even m →
      c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) ≤ singSeries m := by
  exact LeanLab.ExceptionalSet.Task672.singSeriesLowerHyp_proved672

/-- LEAF. Twisted singular series comparison: when every prime above three
dividing the modulus also divides the frequency, the product of the signed
twisted Euler factors is empty and the absolute value of the twisted
singular series is at most the singular series. One inequality; a finite
Euler factor comparison with no zero input. -/
theorem leaf_exceptional_tildeS_le_singSeries (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : 1 ≤ m) (he : Even m)
    (hprod : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) :
    |tildeS χ m| ≤ singSeries m := by
  exact DQCaseIIdSplit.leaf_tildeS_le_of_empty r χ m hm he hprod

/-- LEAF. The completed integral is nonnegative on its defining range: every
summand of the truncated sum is a power of a nonnegative base, so the sum is
nonnegative. One nonnegativity estimate for a single even frequency. -/
theorem leaf_exceptional_tildeI_nonneg (β P : ℝ) (m : ℤ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 1 ≤ m) :
    0 ≤ tildeI β P m := by
  exact (DQCaseIIdSplit.tildeI_bounds β P m hβ0 hβ1 hm).1

/-- LEAF. The completed integral is at most `m` to the `β`: each summand in
the defining range is at most `(m - 1)` to the `β - 1`, at most `m - 1`
summands remain, and `(m - 1)` to the `β` is at most `m` to the `β`. One
estimate for a single even frequency. -/
theorem leaf_exceptional_tildeI_le_rpow (β P : ℝ) (m : ℤ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 1 ≤ m) :
    tildeI β P m ≤ (m : ℝ) ^ β := by
  exact (DQCaseIIdSplit.tildeI_bounds β P m hβ0 hβ1 hm).2

/-- Assembly. The exceptional character main term lower bound follows from
the five leaves above by the elementary closing comparison of the argument:
the singular series lower bound and the twisted factor comparison feed the
main term lower bound `S (m - m ^ β) ≤ m S + I S~`, the gap estimate
`m ((1 - β) log P) exp (-a) ≤ m - m ^ β` turns `(1 - β) log P` into a
positive main term, the exponential loss from the arc formula is absorbed by
taking `δ` below an explicit cap, and the divisor error stays on the right
hand side with the constant `A = C`. The statement after the name is the
text of the target theorem; the target theorem is not used. -/
theorem leaf_exceptional_main_term_lower_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
        ∀ m : ℤ, Even m → F γ N / 2 < (m : ℝ) → (m : ℝ) ≤ F γ N →
          1 < Int.gcd m r →
          (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
          ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
            χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
            1 - a / Real.log (F γ N ^ (6 * δ)) ≤ β → β < 1 → χ.LFunction β = 0 →
            (∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q),
              1 ≤ q → (q : ℝ) ≤ F γ N ^ (6 * δ) → ψ.IsPrimitive →
                ∀ σ : ℝ, 1 - a / Real.log (F γ N ^ (6 * δ)) ≤ σ → σ < 1 →
                  ψ.LFunction σ = 0 → q = r ∧ HEq ψ χ ∧ σ = β) →
            c * (1 - β) * Real.log (F γ N ^ (6 * δ)) * F γ N ≤
              (R1 (F γ N ^ (6 * δ)) (F γ N) m).re +
                A * F γ N * divisorError r (F γ N ^ (6 * δ)) m := by
  obtain ⟨C, c₂, hC, hc₂, hL3⟩ := leaf_exceptional_major_arc_formula a ha
  obtain ⟨c₀, hc₀, hS⟩ := leaf_exceptional_singular_series_lower
  set K : ℝ := 4 * C * Real.exp a / c₀ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min (1 / 100) (c₂ / (6 * (|Real.log K| + 1))), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδ hδlt
  have hδ1 : δ < 1 / 100 := (lt_min_iff.mp hδlt).1
  have hδ2 : δ < c₂ / (6 * (|Real.log K| + 1)) := (lt_min_iff.mp hδlt).2
  have hθ : (6 * δ : ℝ) < 6 / 100 := by linarith
  obtain ⟨P₀, hL3b⟩ := hL3 (6 * δ) (by positivity) hθ
  refine ⟨c₀ * Real.exp (-a) / 4, C, by positivity, hC, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  have hQ : Tendsto (fun N : ℕ => F γ N ^ (1 - 6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 6 * δ)).comp hF
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hP.eventually_ge_atTop (max P₀ 2)).and (hQ.eventually_ge_atTop 2))
  refine ⟨N₀, ?_⟩
  intro N hN r hr hrP m hev hlow hle hgcd hprod hNZr χ β hp hreal hne hβ0 hβlo hβ1 hz _huniq
  obtain ⟨hPN, hQN⟩ := hN₀ N hN
  have hX : 0 < F γ N := Real.exp_pos _
  have hP2 : 2 ≤ F γ N ^ (6 * δ) := le_trans (le_max_right _ _) hPN
  have hPP₀ : P₀ ≤ F γ N ^ (6 * δ) := le_trans (le_max_left _ _) hPN
  have hsplit : F γ N = F γ N ^ (6 * δ) * F γ N ^ (1 - 6 * δ) := by
    rw [← Real.rpow_add hX]; simp
  have hPpos : 0 ≤ F γ N ^ (6 * δ) := Real.rpow_nonneg hX.le _
  have hPX : F γ N ^ (6 * δ) ≤ F γ N / 2 := by
    have hh := mul_le_mul_of_nonneg_left hQN hPpos
    rw [← hsplit] at hh
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hmpos
    omega
  have hbound := hL3b (F γ N) hX hPP₀ r hr hrP hNZr χ β hp hreal hne hβ0 hβlo hβ1 hz m hev
    hlow hle hgcd
  have hmnat : 1 ≤ m.toNat := by omega
  have hφpos : (0 : ℝ) < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hqnn : (0 : ℝ) ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hM : 1 ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ) := by
    rw [le_div_iff₀ hφpos, one_mul]; exact_mod_cast Nat.totient_le _
  have hSm : c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) ≤ singSeries m := hS m hm1 hev
  have hS0 : 0 ≤ singSeries m :=
    le_trans (mul_nonneg hc₀.le hqnn) hSm
  have hSt : |tildeS χ m| ≤ singSeries m :=
    @leaf_exceptional_tildeS_le_singSeries r hNZr χ m hm1 hev hprod
  have hI0 : 0 ≤ tildeI β (F γ N ^ (6 * δ)) m :=
    leaf_exceptional_tildeI_nonneg β (F γ N ^ (6 * δ)) m hβ0 hβ1.le hm1
  have hI : tildeI β (F γ N ^ (6 * δ)) m ≤ (m : ℝ) ^ β :=
    leaf_exceptional_tildeI_le_rpow β (F γ N ^ (6 * δ)) m hβ0 hβ1.le hm1
  have hL : 0 < Real.log (F γ N ^ (6 * δ)) := Real.log_pos (by linarith)
  have hL2 : F γ N ^ (6 * δ) ≤ (m : ℝ) := le_trans hPX hlow.le
  have hLm : Real.log (F γ N ^ (6 * δ)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by linarith) hL2
  have hβa : (1 - β) * Real.log (F γ N ^ (6 * δ)) ≤ a := by
    have h' : 1 - β ≤ a / Real.log (F γ N ^ (6 * δ)) := by linarith [hβlo]
    calc (1 - β) * Real.log (F γ N ^ (6 * δ))
        ≤ a / Real.log (F γ N ^ (6 * δ)) * Real.log (F γ N ^ (6 * δ)) :=
          mul_le_mul_of_nonneg_right h' hL.le
      _ = a := div_mul_cancel₀ a hL.ne'
  have hgap := LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit.gap_lower (m : ℝ) β
    (Real.log (F γ N ^ (6 * δ))) a hmpos hL hLm hβ1 hβa
  have hmain := LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit.main_term_lower (m : ℝ)
    (singSeries m) (tildeI β (F γ N ^ (6 * δ)) m) (tildeS χ m) ((m : ℝ) ^ β) hS0 hI0 hI hSt
  have hea : 0 < Real.exp (-a) := Real.exp_pos _
  have hy0 : 0 ≤ (1 - β) * Real.log (F γ N ^ (6 * δ)) :=
    mul_nonneg (by linarith) hL.le
  have hT : c₀ * Real.exp (-a) * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
        ((1 - β) * Real.log (F γ N ^ (6 * δ))) * F γ N / 2 ≤
      (m : ℝ) * singSeries m + tildeI β (F γ N ^ (6 * δ)) m * tildeS χ m := by
    have e1 : singSeries m *
          ((m : ℝ) * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-a)) ≤
        singSeries m * ((m : ℝ) - (m : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left hgap hS0
    have e2 : c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          ((m : ℝ) * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-a)) ≤
        singSeries m * ((m : ℝ) * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-a)) :=
      mul_le_mul_of_nonneg_right hSm
        (mul_nonneg (mul_nonneg hmpos.le hy0) hea.le)
    have hCM : 0 ≤ c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) := mul_nonneg hc₀.le hqnn
    have e3 : c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          ((F γ N / 2) * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-a)) ≤
        c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          ((m : ℝ) * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-a)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hy0) hea.le) hCM
    have e4 : c₀ * Real.exp (-a) * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          ((1 - β) * Real.log (F γ N ^ (6 * δ))) * F γ N / 2 =
        c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          ((F γ N / 2) * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-a)) := by
      ring
    linarith
  have hcmp : |Real.log K| + 1 < c₂ / (6 * δ) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * δ)]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (|Real.log K| + 1))] at hδ2
    linarith
  have hexpK : Real.exp (-(c₂ / (6 * δ))) ≤ K⁻¹ := by
    rw [← Real.exp_log hKpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hle : Real.log K ≤ |Real.log K| := le_abs_self _
    linarith
  have hCE : C * Real.exp (-(c₂ / (6 * δ))) ≤ c₀ * Real.exp (-a) / 4 := by
    have hea0 : Real.exp a ≠ 0 := ne_of_gt (Real.exp_pos a)
    have hKinv : C * K⁻¹ = c₀ * Real.exp (-a) / 4 := by
      rw [hK, inv_div, Real.exp_neg]
      field_simp
    calc C * Real.exp (-(c₂ / (6 * δ))) ≤ C * K⁻¹ := mul_le_mul_of_nonneg_left hexpK hC.le
      _ = c₀ * Real.exp (-a) / 4 := hKinv
  have hR' : (m : ℝ) * singSeries m + tildeI β (F γ N ^ (6 * δ)) m * tildeS χ m -
      C * F γ N * divisorError r (F γ N ^ (6 * δ)) m -
      C * Real.exp (-(c₂ / (6 * δ))) * F γ N *
        ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
        ((1 - β) * Real.log (F γ N ^ (6 * δ))) ≤
        (R1 (F γ N ^ (6 * δ)) (F γ N) m).re := by
    have e : C * F γ N * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
          Real.exp (-(c₂ / (6 * δ))) * Real.log (F γ N ^ (6 * δ)) =
        C * Real.exp (-(c₂ / (6 * δ))) * F γ N *
          ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          ((1 - β) * Real.log (F γ N ^ (6 * δ))) := by ring
    linarith
  have hfin := LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit.combine_ii_d
    (R1 (F γ N ^ (6 * δ)) (F γ N) m).re
    ((m : ℝ) * singSeries m + tildeI β (F γ N ^ (6 * δ)) m * tildeS χ m)
    (C * F γ N * divisorError r (F γ N ^ (6 * δ)) m)
    (C * Real.exp (-(c₂ / (6 * δ)))) c₀ (Real.exp (-a))
    ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) (F γ N)
    ((1 - β) * Real.log (F γ N ^ (6 * δ)))
    hR' hT hCE hM hX.le hy0 hc₀ hea
  have e : c₀ * Real.exp (-a) / 4 * (1 - β) * Real.log (F γ N ^ (6 * δ)) * F γ N =
      c₀ * Real.exp (-a) / 4 * ((1 - β) * Real.log (F γ N ^ (6 * δ))) * F γ N := by ring
  linarith

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

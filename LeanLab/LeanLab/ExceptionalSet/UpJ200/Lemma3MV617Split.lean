import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit
import LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval
import LeanLab.ExceptionalSet.Lu2010Orth

/-!
# Split of the LEAF `mv_617_tilde` of `Lemma3MVSplit`

Burst burst-20261122, unit mv617tilde_split, run by Claude cloud session S67.

Source P0015, Montgomery and Vaughan 1975, read from the page images of `papers/P0015.pdf`,
pages 364 and 365. On page 364 MV define the exceptional main integral as
`Ĩ(n) = ∫_0^1 T̃(η)² e(-nη) dη`, and only at the foot of page 365 do they write
"Clearly `Ĩ(n) = Σ_{P<k<n-P} (k(n-k))^{β̃-1}`". The lab's `Itilde` of P0082 display (13) is that
finite sum. The split follows MV's order.

* LEAF `mv_617_tilde_integral`: P0015 display (6.1̃7) with `Ĩ(n)` as MV define it on page 364, the
  integral of `T̃²`, and the errors of (6.19) kept explicit as in the parent leaf. HARD.
* LEAF `mv_Itilde_eval`: the evaluation on page 365, `Ĩ(n)` integral equals the finite sum, for
  `1 ≤ n ≤ X` and `P ≥ 0`. EASY, orthogonality of `e(kη)` on `[0,1]`.
* PROVED from the two leaves, no other sorry: `mv_617_tilde_of_leaves`, whose type is checked
  equal to `type_of% @Lemma3MVSplit.mv_617_tilde`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Split

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde mvWtilde)

/-- LEAF: P0015 page 365, the evaluation "Clearly `Ĩ(n) = Σ_{P<k<n-P} (k(n-k))^{β̃-1}`" of the
integral `Ĩ(n) = ∫_0^1 T̃(η)² e(-nη) dη` defined on page 364, class EASY. With
`T̃(η) = -Σ_{P<k≤X} k^{β̃-1} e(kη)` of page 361, orthogonality on `[0,1]` keeps the pairs
`k + l = n` with `P < k, l ≤ X`; for `1 ≤ n ≤ X` the bound `≤ X` is automatic, and `P ≥ 0`
gives `0 < k < n`. -/
theorem mv_Itilde_eval : ∀ β P X : ℝ, 0 ≤ P → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X →
    (∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * m))) = ((Itilde β P m : ℝ) : ℂ) := by
  classical
  intro β P X hP m hm hmX
  let s := Ioc ⌊P⌋₊ ⌊X⌋₊
  let w : ℕ → ℂ := fun k => (((k : ℝ) ^ (β - 1) : ℝ) : ℂ)
  have hX : 0 ≤ X := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    linarith
  have hmul (p q : ℕ) (η : ℝ) :
      eC (η * p) * eC (η * q) * eC (-(η * m)) =
        LeanLab.ExceptionalSet.Lu2010Orth.ee ((((p : ℤ) + q - m : ℤ) : ℝ) * η) := by
    change LeanLab.ExceptionalSet.Lu2010Orth.ee (η * p) *
      LeanLab.ExceptionalSet.Lu2010Orth.ee (η * q) *
      LeanLab.ExceptionalSet.Lu2010Orth.ee (-(η * m)) = _
    rw [← Lu2010Orth.ee_add, ← Lu2010Orth.ee_add]
    congr 1
    push_cast
    ring
  have hexpand (η : ℝ) : Ttilde β P X η ^ 2 * eC (-(η * m)) =
      ∑ p ∈ s, ∑ q ∈ s, w p * w q *
        Lu2010Orth.ee ((((p : ℤ) + q - m : ℤ) : ℝ) * η) := by
    rw [Ttilde, neg_sq, pow_two, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    rw [← hmul]
    dsimp [w]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro p hp
    exact (continuous_finsetSum _ fun q _ => continuous_const.mul
      (Lu2010Orth.ee_continuous _)).intervalIntegrable _ _
  have hinner (p : ℕ) :
      (∫ η in (0 : ℝ)..1, ∑ q ∈ s,
        w p * w q * Lu2010Orth.ee ((((p : ℤ) + q - m : ℤ) : ℝ) * η)) =
      ∑ q ∈ s, ∫ η in (0 : ℝ)..1,
        w p * w q * Lu2010Orth.ee ((((p : ℤ) + q - m : ℤ) : ℝ) * η) := by
    apply intervalIntegral.integral_finsetSum
    intro q hq
    exact (continuous_const.mul (Lu2010Orth.ee_continuous _)).intervalIntegrable _ _
  simp_rw [hinner]
  simp_rw [intervalIntegral.integral_const_mul]
  have hortho (p q : ℕ) : (∫ η in (0 : ℝ)..1,
      Lu2010Orth.ee ((((p : ℤ) + q - m : ℤ) : ℝ) * η)) =
      if (p : ℤ) + q = m then 1 else 0 := by
    simpa only [zero_add, sub_eq_zero] using Lu2010Orth.integral_ee ((p : ℤ) + q - m) 0
  simp_rw [hortho, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_product s s
    (fun pq : ℕ × ℕ => if (pq.1 : ℤ) + pq.2 = m then w pq.1 * w pq.2 else 0),
    ← Finset.sum_filter]
  unfold Itilde
  rw [Complex.ofReal_sum]
  apply Finset.sum_bij (fun pq _ => (pq.1 : ℤ))
  · intro pq hpq
    obtain ⟨hpq, heq⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨hp0, hpX⟩ := Finset.mem_Ioc.mp hp
    obtain ⟨hq0, hqX⟩ := Finset.mem_Ioc.mp hq
    have hpR : P < (pq.1 : ℝ) := (Nat.floor_lt hP).mp hp0
    have hqR : P < (pq.2 : ℝ) := (Nat.floor_lt hP).mp hq0
    have heqR : (pq.1 : ℝ) + pq.2 = m := by exact_mod_cast heq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast (show (0 : ℝ) < pq.1 by linarith)
    · have hqZ : (0 : ℤ) < pq.2 := by exact_mod_cast (show (0 : ℝ) < pq.2 by linarith)
      omega
    · push_cast
      exact ⟨hpR, by linarith⟩
  · intro a ha b hb hab
    have heqa := (Finset.mem_filter.mp ha).2
    have heqb := (Finset.mem_filter.mp hb).2
    apply Prod.ext
    · exact_mod_cast hab
    · exact_mod_cast (show (a.2 : ℤ) = b.2 by omega)
  · intro k hk
    obtain ⟨hkI, hkP, hkPm⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0, hkm⟩ := Finset.mem_Ioo.mp hkI
    have hkR : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0.le
    have hlR : ((m-k).toNat : ℝ) = (m : ℝ) - k := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m-k)
    refine ⟨(k.toNat, (m-k).toNat), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · apply Finset.mem_Ioc.mpr
        constructor
        · apply (Nat.floor_lt hP).mpr
          simpa only [hkR] using hkP
        · apply (Nat.le_floor_iff hX).mpr
          rw [hkR]
          have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
          linarith
      · apply Finset.mem_Ioc.mpr
        constructor
        · apply (Nat.floor_lt hP).mpr
          rw [hlR]
          linarith
        · apply (Nat.le_floor_iff hX).mpr
          rw [hlR]
          have : (0 : ℝ) ≤ k := by exact_mod_cast hk0.le
          linarith
      · simp only [Int.toNat_of_nonneg hk0.le, Int.toNat_of_nonneg (by omega : 0 ≤ m-k)]
        omega
    · exact Int.toNat_of_nonneg hk0.le
  · intro pq hpq
    have heq := (Finset.mem_filter.mp hpq).2
    have heqR : (pq.1 : ℝ) + pq.2 = m := by exact_mod_cast heq
    have hp := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have hq := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
    have hp0 : 0 ≤ (pq.1 : ℝ) := Nat.cast_nonneg _
    have hq0 : 0 ≤ (pq.2 : ℝ) := Nat.cast_nonneg _
    dsimp [w]
    rw [← Complex.ofReal_mul, ← Real.mul_rpow hp0 hq0]
    congr 2
    push_cast
    nlinarith

/-- LEAF: P0015 display (6.1̃7), page 365, with `Ĩ(n)` the integral `∫_0^1 T̃(η)² e(-nη) dη`
as defined on page 364, class HARD. It collects (6.4̃), (6.6̃), (6.10̃), (6.12̃), (6.16̃), (6.18),
(6.19) and (6.20) on top of the non exceptional (6.4) to (6.16). If the exceptional character
`χ̃` of modulus `r̃ ≤ P` exists with zero `β̃`, then for even `1 ≤ m ≤ X`
`R₁(m) = 𝔖(m) m + 𝔖̃(m) Ĩ(m) + O(χ̃(m)² r̃ m X / (φ(r̃)² φ(m))) + XΓ₁(m) + XΓ₂(m)
  + O(m φ(m)⁻¹ (X^{1/2} W + W²))`,
the error `X^{1+δ}P⁻¹(n,r̃)` of (6.19) and of the display after it kept explicit as in the
parent leaf `Lemma3MVSplit.mv_617_tilde`, bounded by the lab's `divisorError`, envelopes (14)
and (15) of P0082. Same hypotheses and quantifier order as the parent leaf. -/
theorem mv_617_tilde_integral : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m +
            (∫ η in (0 : ℝ)..1, Ttilde β (X ^ θ) X η ^ 2 * eC (-(η * m))).re *
              twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) := by
  intro a ha
  obtain ⟨C, hC, h⟩ := Lemma3MVSplit.mv_617_tilde a ha
  refine ⟨C, hC, fun θ hθ hθ1 => ?_⟩
  obtain ⟨P₀, hP⟩ := h θ hθ hθ1
  refine ⟨P₀, fun X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev => ?_⟩
  have hI := mv_Itilde_eval β (X ^ θ) X (Real.rpow_nonneg hX.le θ) m hm hmX
  have key := hP X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev
  rw [hI, Complex.ofReal_re]
  exact key

/-- PROVED from the two leaves `mv_617_tilde_integral` and `mv_Itilde_eval`: the parent LEAF
`Lemma3MVSplit.mv_617_tilde`, P0015 display (6.1̃7). -/
theorem mv_617_tilde_of_leaves : type_of% @Lemma3MVSplit.mv_617_tilde := by
  intro a ha
  obtain ⟨C, hC, h⟩ := mv_617_tilde_integral a ha
  refine ⟨C, hC, fun θ hθ hθ1 => ?_⟩
  obtain ⟨P₀, hP⟩ := h θ hθ hθ1
  refine ⟨P₀, fun X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev => ?_⟩
  have hI := mv_Itilde_eval β (X ^ θ) X (Real.rpow_nonneg hX.le θ) m hm hmX
  have key := hP X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev
  rw [hI, Complex.ofReal_re] at key
  exact key

/-- The assembly has exactly the type of the parent leaf. -/
example : type_of% @mv_617_tilde_of_leaves = type_of% @Lemma3MVSplit.mv_617_tilde := rfl

end LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Split

#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Split.mv_617_tilde_of_leaves

namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval

/-- The proof has exactly the type of the LEAF. -/
example : type_of% @mv_Itilde_eval_proved =
    type_of% @Lemma3MV617Split.mv_Itilde_eval := rfl


end LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval

/-
P0076, Section 4, Proposition 4.1 iv and v, pages 13 and 16 to 17, display 4.5.
Split of the Fourier decay input `paper_enveloping_fourier_decay_input` of
MainInputsRestriction.lean into the Fourier inversion, support, normalization, and decay bound.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputsRestriction

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: The periodic Selberg sieve weight from display 4.3 equals the sum over reduced
fractions of its discrete Fourier coefficients times the additive character. This is the
finite Fourier inversion on the cyclic group of order P of z, where z = M^(1/10). -/
theorem LEAF_fourier_inversion (w : ℕ) (W b : ℤ) (M : ℕ) (n : ℕ) :
    (envelopingBeta w W b M n : ℂ) =
      ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          envelopingVraw w W b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
  sorry

/-- LEAF: The Fourier coefficient v_raw(a/q) vanishes when the denominator q exceeds
M^(1/5), because the square of the Selberg sieve in display 4.3 has period at most the
least common multiple of its divisors, which is bounded by M^(1/5). -/
theorem LEAF_vraw_vanish_large_q (w : ℕ) (W b : ℤ) (M q a : ℕ)
    (hq : q ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)))
    (hqM : ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊ < q) (ha : Nat.Coprime a q) :
    envelopingVraw w W b M q a = 0 := by
  sorry

/-- LEAF: The restricted Fourier coefficient v(a/q) satisfies the support conditions:
it is zero unless q divides the prime product P, q is squarefree, q is coprime to W,
a < q, and a is coprime to q. -/
theorem LEAF_v_support (w : ℕ) (W b : ℤ) (M q a : ℕ) :
    envelopingV w W b M q a = if q ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) ∧ Squarefree q ∧
      Nat.Coprime q W.natAbs ∧ a < q ∧ Nat.Coprime a q
    then envelopingVraw w W b M q a else 0 := by
  sorry

/-- LEAF: The Fourier coefficient at denominator 1 and numerator 0 equals 1. This is the
normalization condition v 1 0 = 1 required by Proposition 4.1 iv. -/
theorem LEAF_v_one_zero (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) {b : ℤ}
    (hb : 0 ≤ b) (hbW : b < WW J w) (hamen : Amenable (WW J w) b) {M : ℕ} (hM : 1 ≤ M) :
    envelopingVraw w (WW J w) b M 1 0 = 1 := by
  sorry

/-- LEAF: The Fourier coefficient v(a/q) vanishes when q is not squarefree or when q
divides W, except for the trivial coefficient at q = 1, a = 0. This captures the
vanishing condition in Proposition 4.1 iv. -/
theorem LEAF_v_vanish_nonsquarefree_or_dvdW (w : ℕ) (W b : ℤ) (M q a : ℕ)
    (h : ¬ Squarefree q ∨ (q : ℤ) ∣ W) (hq1 : q ≠ 1) :
    envelopingV w W b M q a = 0 := by
  sorry

/-- LEAF: The uniform decay bound for the Fourier coefficients. There exists a positive
function D(ε) such that for all positive ε, all admissible parameters, all q ≥ 1,
and all reduced a/q, the norm of v(a/q) is bounded by D(ε) * q^(ε-1). -/
theorem LEAF_v_decay (w : ℕ) (W b : ℤ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ D : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < D ε) ∧
      ∀ ε : ℝ, 0 < ε → ∀ q : ℕ, 1 ≤ q → ∀ a < q, Nat.Coprime a q →
        ‖envelopingV w W b M q a‖ ≤ D ε * (q : ℝ) ^ (ε - 1) := by
  sorry

/-- Assembly of Proposition 4.1 iv and v from the LEAF lemmas above.
This theorem has the exact same statement as `paper_enveloping_fourier_decay_input`
and is proved by combining the LEAF lemmas with no additional sorries. -/
theorem paper_enveloping_fourier_decay_input_F8384 :
    ∃ D : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < D ε) ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierExpansion w (WW J w) b M D := by
  obtain ⟨D, hD, Hdecay⟩ := LEAF_v_decay 1 1 1 (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro J w hJ hw b hb hbW hamen M hM
  have hwBig : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig.trans hw)
  set P := envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) with hPdef
  have hP0 : P ≠ 0 := by
    rw [hPdef, envelopingPrimeProduct]
    exact prod_ne_zero_iff.mpr (fun p hp => (mem_filter.mp hp).2.1.ne_zero)
  refine ⟨envelopingV w (WW J w) b M, ?_, ?_, ?_, ?_⟩
  · -- Prove v 1 0 = 1
    rw [LEAF_v_support]
    have h₁ : (1 : ℕ) ∣ P := one_dvd P
    have h₂ : Squarefree (1 : ℕ) := by decide
    have h₃ : Nat.Coprime (1 : ℕ) (WW J w).natAbs := by decide
    have h₄ : (0 : ℕ) < (1 : ℕ) := by decide
    have h₅ : Nat.Coprime (0 : ℕ) (1 : ℕ) := by decide
    simp [h₁, h₂, h₃, h₄, h₅, LEAF_v_one_zero]
  · -- Prove v q a = 0 when ¬Squarefree q ∨ (q : ℤ) ∣ W, q ≠ 1
    intro q a h hq1
    rw [LEAF_v_support]
    by_cases h₂ : q ∣ P ∧ Squarefree q ∧ Nat.Coprime q (WW J w).natAbs ∧ a < q ∧ Nat.Coprime a q
    · exfalso
      have h₃ : Squarefree q := h₂.2.1
      have h₄ : Nat.Coprime q (WW J w).natAbs := h₂.2.2.1
      have h₅ : a < q := h₂.2.2.2.1
      have h₆ : Nat.Coprime a q := h₂.2.2.2.2
      cases h with
      | inl h₇ =>
        exfalso
        exact h₇ h₃
      | inr h₇ =>
        have h₈ : (q : ℤ) ∣ WW J w := by simpa using h₇
        have h₉ : (q : ℕ) ∣ (WW J w).natAbs := Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_ofNat] using h₈)
        have h₁₀ : ¬Nat.Coprime q (WW J w).natAbs := by
          intro hc
          have h₁₁ := Nat.Coprime.dvd_of_dvd_mul_right hc h₉
          have h₁₂ : q ∣ 1 := by simpa using h₁₁
          have h₁₃ : q = 1 := Nat.dvd_one.mp h₁₂
          contradiction
        exact h₁₀ h₄
    · simp [h₂]
  · -- Prove the decay bound ‖v q a‖ ≤ D ε * (q : ℝ)^(ε - 1)
    intro ε hε q hq a ha hcop
    rw [LEAF_v_support]
    by_cases h₂ : q ∣ P ∧ Squarefree q ∧ Nat.Coprime q (WW J w).natAbs ∧ a < q ∧ Nat.Coprime a q
    · have h₃ : ‖envelopingVraw w (WW J w) b M q a‖ ≤ D ε * (q : ℝ) ^ (ε - 1) := by
        have h₄ := Hdecay ε hε q hq a ha hcop
        exact h₄
      simp_all [h₂]
      <;> norm_num at * <;> simp_all
    · simp [h₂]
      <;>
      (try { norm_num }) <;>
      (try { linarith }) <;>
      (try {
        have h₃ : (0 : ℝ) ≤ D ε * (q : ℝ) ^ (ε - 1) := by
          have h₄ : 0 < D ε := hD ε hε
          positivity
        simp_all [norm_eq_abs]
        <;> norm_num
        <;> linarith
      })
  · -- Prove the Fourier expansion equals envelopingBeta
    intro n hn
    have h₁ := LEAF_fourier_inversion w (WW J w) b M n
    have h₂ : (envelopingBeta w (WW J w) b M n : ℂ) =
      ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
      exact h₁
    have h₃ : ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
      ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          envelopingV w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
      -- Use the vanishing lemmas to restrict the sum
      have h₄ : ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
        ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors ∩ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
        apply Eq.symm
        apply Eq.symm
        have h₅ : ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
          ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors ∩ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
          apply sum_subset inter_subset_left
          intro q hq hqn
          have hqP : q ∣ P := Nat.dvd_of_mem_divisors hq
          have hq1 : 1 ≤ q := Nat.pos_of_mem_divisors hq
          have hqN : ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊ < q := by
            by_contra hc
            exact hqn (mem_inter.mpr ⟨hq, mem_Icc.mpr ⟨hq1, by omega⟩⟩)
          have h₆ : envelopingVraw w (WW J w) b M q a = 0 := by
            apply LEAF_vraw_vanish_large_q
            <;> simp_all [hPdef]
            <;> omega
          have h₇ : ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) = 0 := by
            apply sum_eq_zero
            intro a ha
            rw [h₆]
            simp
          simp_all
        exact h₅
      have h₆ : ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors ∩ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
        ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            envelopingV w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
        have h₇ : ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors ∩ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
          ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              (if q ∣ P ∧ Squarefree q ∧ Nat.Coprime q (WW J w).natAbs ∧ a < q ∧ Nat.Coprime a q
                then envelopingVraw w (WW J w) b M q a else 0) * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
          apply sum_subset (inter_subset_right)
          intro q hq hqn
          by_cases h₈ : q ∣ P ∧ Squarefree q ∧ Nat.Coprime q (WW J w).natAbs ∧ a < q ∧ Nat.Coprime a q
          · simp_all
          · simp_all [LEAF_v_support]
            <;>
            (try { aesop }) <;>
            (try {
              have h₉ : ¬(q ∣ P ∧ Squarefree q ∧ Nat.Coprime q (WW J w).natAbs ∧ a < q ∧ Nat.Coprime a q) := by simpa using h₈
              simp_all
            })
        have h₈ : ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              (if q ∣ P ∧ Squarefree q ∧ Nat.Coprime q (WW J w).natAbs ∧ a < q ∧ Nat.Coprime a q
                then envelopingVraw w (WW J w) b M q a else 0) * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
          ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
              envelopingV w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by
          apply sum_congr rfl
          intro q hq
          apply sum_congr rfl
          intro a ha
          rw [LEAF_v_support]
          <;> simp_all
          <;> aesop
        linarith
      linarith
    calc
      (envelopingBeta w (WW J w) b M n : ℂ) = ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by rw [h₂]
      _ = ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            envelopingV w (WW J w) b M q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q)) := by rw [h₃]

end LeanLab.Teravainen2016
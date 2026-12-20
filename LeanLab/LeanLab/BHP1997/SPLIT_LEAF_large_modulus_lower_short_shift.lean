/-
Split of `LEAF_large_modulus_lower_short_shift` in
`LeanLab.BHP1997.DecompF8562` into three leaves.

Write Q for sieveQ ε x and X for x ^ (11 / 20 + ε). In the lower cell z ≤ 2 Q / X,
the window lower bound (q * Q) / (6 * X) ≤ z multiplies to q * Q ≤ 12 * Q, and
positivity of Q gives q ≤ 12. The large-modulus condition Real.log x ^ A < q then
forces Real.log x ^ A < 12. On the other hand, the threshold
Real.exp ((12 : ℝ) ^ (1 / A)) + 1 ≤ x forces Real.log x ^ A ≥ 12, so no x lies in
the lower cell above the chosen constant.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_large_modulus_short_shift

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF 1 of 3. Step: multiply the lower-shift window bound and the lower-cell bound
z ≤ 2 Q / X by the positive denominator 6 * X to compare the modulus with 12. -/
theorem LEAF_lower_short_shift_modulus_mul_bound
    {q : ℕ} {Q X z : ℝ} (hX : 0 < X)
    (hzlo : ((q : ℝ) * Q) / (6 * X) ≤ z)
    (hzup : z ≤ 2 * Q / X) :
    (q : ℝ) * Q ≤ 12 * Q := by
  have h6X : (0 : ℝ) < 6 * X := by linarith
  calc (q : ℝ) * Q ≤ z * (6 * X) := (div_le_iff₀ h6X).mp hzlo
    _ ≤ (2 * Q / X) * (6 * X) := mul_le_mul_of_nonneg_right hzup h6X.le
    _ = 12 * Q := by
      field_simp [hX.ne']
      ring

/-- LEAF 2 of 3. Step: cancel the positive sieve cutoff Q from the comparison
q * Q ≤ 12 * Q to bound the modulus by twelve. -/
theorem LEAF_lower_short_shift_modulus_le_twelve
    {q : ℕ} {Q : ℝ} (hQ : 0 < Q)
    (hmul : (q : ℝ) * Q ≤ 12 * Q) :
    (q : ℝ) ≤ 12 := by
  exact le_of_mul_le_mul_right hmul hQ

/-- LEAF 3 of 3. Step: show that the chosen threshold constant forces the
large-modulus quantity log x ^ A to be at least twelve. -/
theorem LEAF_lower_short_shift_log_ge_twelve
    {x A : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hx_threshold : Real.exp ((12 : ℝ) ^ (1 / A)) + 1 ≤ x) :
    (12 : ℝ) ≤ Real.log x ^ A := by
  have hexp_le : Real.exp ((12 : ℝ) ^ (1 / A)) ≤ x := by
    have := Real.exp_pos ((12 : ℝ) ^ (1 / A))
    linarith
  have hlog_ge : (12 : ℝ) ^ (1 / A) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos ((12 : ℝ) ^ (1 / A))) hexp_le
    simpa [Real.log_exp] using h
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 12) (1 / A)) hlog_ge hA.le
  have hrhs : ((12 : ℝ) ^ (1 / A)) ^ A = 12 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    have hAne : A ≠ 0 := ne_of_gt hA
    have : (1 / A) * A = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [← hrhs]
  exact hpow

/-- Assembly: the lower-cell bounds force q ≤ 12 while the threshold forces
log x ^ A ≥ 12, contradicting the large-modulus condition log x ^ A < q ≤ 12.
No target theorem is used. -/
theorem LEAF_large_modulus_lower_short_shift_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        Real.log x ^ A < (q : ℝ) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 2 * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  refine ⟨Real.exp ((12 : ℝ) ^ (1 / A)) + 1, ?_⟩
  intro x hx q hq hqQ hqA hq3 z hzlo hzup hzCell hz12
  exfalso
  have hthr : Real.exp ((12 : ℝ) ^ (1 / A)) + 1 ≤ x := hx
  have hexp_pos : (0 : ℝ) < Real.exp ((12 : ℝ) ^ (1 / A)) := Real.exp_pos _
  have hxpos : (0 : ℝ) < x := by linarith
  have hXpos : (0 : ℝ) < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hQnat : 3 ≤ sieveQ ε x := le_trans hq3 hqQ
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hQnat)
  have hmul : (q : ℝ) * (sieveQ ε x : ℝ) ≤ 12 * (sieveQ ε x : ℝ) :=
    LEAF_lower_short_shift_modulus_mul_bound hXpos hzlo hzCell
  have hq12 : (q : ℝ) ≤ 12 :=
    LEAF_lower_short_shift_modulus_le_twelve hQpos hmul
  have hlog_lt : Real.log x ^ A < 12 := by
    calc Real.log x ^ A < (q : ℝ) := hqA
      _ ≤ 12 := hq12
  have hlog_ge : (12 : ℝ) ≤ Real.log x ^ A :=
    LEAF_lower_short_shift_log_ge_twelve hA hxpos hthr
  linarith

end LeanLab.BHP1997.DecompF8562

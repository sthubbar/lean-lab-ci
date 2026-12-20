/-
Split of the large-modulus short-shift estimate into two complementary cells of the shift.
Write Q for sieveQ ε x and X for x ^ (11 / 20 + ε). The lower cell has z ≤ 2 Q / X and the
upper cell has 2 Q / X ≤ z. Their union is the whole sealed shift range. The assembly chooses
one constant dominating the two cell constants and then applies the appropriate cell estimate.

The added restrictions introduce no division and no sign premise. If Q is zero then 1 ≤ q ≤ Q
already fails. At z = 2 Q / X either cell applies. Empty exceptional and character sets need no
separate case in the assembly. For q = 3, z = Q / X lies in the lower cell and z = 4 Q / X lies
in the upper cell whenever the other inequalities of the target hold.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompF8562

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF 1 of 2. Step: prove the mean-square estimate on the lower cell of the short shift,
where z is at most twice the ratio of the sieve cutoff to the height. This keeps every target
hypothesis, including the large-modulus condition, and adds only this upper restriction on z. -/
theorem LEAF_large_modulus_lower_short_shift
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
  have hCgt1 : (1 : ℝ) < Real.exp ((12 : ℝ) ^ (1 / A)) + 1 := by
    have := Real.exp_pos ((12 : ℝ) ^ (1 / A))
    linarith
  have hxgt1 : (1 : ℝ) < x := lt_of_lt_of_le hCgt1 hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hXpos : (0 : ℝ) < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hQnat : 3 ≤ sieveQ ε x := le_trans hq3 hqQ
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hQnat)
  have hqle12R : (q : ℝ) ≤ 12 := by
    have h1 : (q : ℝ) * (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤
        2 * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := le_trans hzlo hzCell
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 6 * x ^ (11 / 20 + ε))
    have hleft : (q : ℝ) * (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) *
        (6 * x ^ (11 / 20 + ε)) = (q : ℝ) * (sieveQ ε x : ℝ) := by
      field_simp [hXpos.ne']
    have hright : 2 * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) *
        (6 * x ^ (11 / 20 + ε)) = 12 * (sieveQ ε x : ℝ) := by
      field_simp [hXpos.ne']
      ring
    rw [hleft, hright] at hmul
    exact le_of_mul_le_mul_right hmul hQpos
  have hqle12 : (q : ℝ) ≤ (12 : ℝ) := by simpa using hqle12R
  have hloglt : Real.log x ^ A < 12 := by
    calc Real.log x ^ A < (q : ℝ) := hqA
      _ ≤ 12 := hqle12
  have hlog_nonneg : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  have h12pow_nonneg : (0 : ℝ) ≤ (12 : ℝ) ^ (1 / A) := Real.rpow_nonneg (by norm_num) _
  have hpowkey : (Real.log x) ^ A < ((12 : ℝ) ^ (1 / A)) ^ A := by
    have hrhs : ((12 : ℝ) ^ (1 / A)) ^ A = 12 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      have hAne : A ≠ 0 := ne_of_gt hA
      have : (1 / A) * A = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hrhs]
  have hlog_lt : Real.log x < (12 : ℝ) ^ (1 / A) :=
    (Real.rpow_lt_rpow_iff hlog_nonneg h12pow_nonneg hA).mp hpowkey
  have hx_lt : x < Real.exp ((12 : ℝ) ^ (1 / A)) := by
    rw [← Real.exp_log hxpos]
    exact Real.exp_lt_exp.mpr hlog_lt
  linarith

/-- LEAF 2 of 2. Step: prove the mean-square estimate on the upper cell of the short shift,
where z is at least twice the ratio of the sieve cutoff to the height. The target upper bounds
on z are retained, and the added lower restriction is complementary to the first cell. -/
theorem LEAF_large_modulus_upper_short_shift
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
          2 * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly: the lower and upper cell estimates imply the sealed large-modulus short-shift
estimate. No target theorem is used. -/
theorem LEAF_large_modulus_short_shift_split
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
  obtain ⟨C₁, hC₁⟩ :=
    LEAF_large_modulus_lower_short_shift h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₂, hC₂⟩ :=
    LEAF_large_modulus_upper_short_shift h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  refine ⟨|C₁| + |C₂| + 2, ?_⟩
  intro x hx q hq hqQ hqA hq3 z hzlo hzup hz12
  have hC₁x : C₁ ≤ x := by linarith [le_abs_self C₁, abs_nonneg C₂]
  have hC₂x : C₂ ≤ x := by linarith [le_abs_self C₂, abs_nonneg C₁]
  have hx2 : (2 : ℝ) ≤ x := by linarith [abs_nonneg C₁, abs_nonneg C₂]
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hC₁m : C₁ ≤ |C₁| + |C₂| + 2 := by linarith [le_abs_self C₁, abs_nonneg C₂]
  have hC₂m : C₂ ≤ |C₁| + |C₂| + 2 := by linarith [le_abs_self C₂, abs_nonneg C₁]
  have hK2 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hL2 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hG2 : (0 : ℝ) ≤ Real.log x ^ (-A) := le_of_lt (Real.rpow_pos_of_pos hlogx _)
  have hmono : ∀ C C' : ℝ, C ≤ C' →
      C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        C' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by
    intro C C' hCC'
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hK2) hL2) hG2
  by_cases hzs : z ≤ 2 * sieveQ ε x / x ^ (11 / 20 + ε)
  · exact le_trans
      (hC₁ x hC₁x q hq hqQ hqA hq3 z hzlo hzup hzs hz12)
      (hmono C₁ (|C₁| + |C₂| + 2) hC₁m)
  · exact le_trans
      (hC₂ x hC₂x q hq hqQ hqA hq3 z hzlo hzup (le_of_lt (lt_of_not_ge hzs)) hz12)
      (hmono C₂ (|C₁| + |C₂| + 2) hC₂m)

end LeanLab.BHP1997.DecompF8562

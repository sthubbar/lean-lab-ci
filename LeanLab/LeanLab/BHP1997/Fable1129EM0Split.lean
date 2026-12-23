/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-split, layer 1.
SPLIT of `DQLeaf518Split.leaf_518_E_M0`, P0069 Baker Harman Pintz 1997, page 19 the set `E_q`,
page 3 display 1.9 its size, page 43 display 5.1 for b0 as asserted on page 52.

The lab coefficient is `lowerShortWeight = lowerFactor * rawLower`, where `rawLower` is the
paper's b0 of page 51 and `lowerFactor` the U-1624 normalization, clipped to `[0, 1]` and of
total variation at most one on J. Partial summation,
`Task670CharacterFamily518.lower_factor_character_mean_square`, PROVED on main, moves 5.1 from
the prefixes `{m in J, m <= i}` of `rawLower` to `lowerShortWeight` with loss four, summed over
the character family before the bound is used.

* `leaf_518_E_M0_prefix`, ONE LEAF, HARD: the set E with its size, and 5.1 for every prefix of
  the raw b0, uniformly in the cut.
* `leaf_518_E_M0_of_prefix`, the glue E1, with the exact type of `leaf_518_E_M0`. It has no sorry
  of its own and is CONDITIONAL ON `leaf_518_E_M0_prefix`.

No new definition. No existing statement changed.
AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Task670CharacterFamily518

namespace LeanLab.BHP1997.Fable1129EM0Split
open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- LEAF: page 19 the choice of `E_q` with `|E_q| ≪ q^(1/2) L^(-2A)`, page 3 display 1.9, and
page 52 "We have proved (5.1) ... for b0(m)", display 5.1 on page 43, for the raw b0 `rawLower`
of page 51 cut at any `i`: for every `i` between `Y` and `2Y`,
`Σ_{χ ∈ E_q^c, χ ≠ χ0} ∫_{-Y}^{Y} |Σ_{m ∈ J, m ≤ i} b0(m) χ(m) m^(-1/2-it)|^2 / (T2^2 + t^2) dt
≪ (Y / T2^2) L^(-A')`, uniformly in `i`, with `T2 = Y / qQ`. Class HARD. P0069 Baker Harman
Pintz 1997: the full sum `i = 2Y` is the page 52 assertion, from Lemmas 30 to 35 and 5.15; the
sharp cut costs only the windows across `i`, see the notes for the hand check. The zero free
region of Prachar [25] and the density bound of Montgomery [21] Theorem 12.1 are CITED inside.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_518_E_M0_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (rawLower ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ _ q => (∅ : Finset (DirichletCharacter ℂ q)), _⟩
  intro A hA A' hA'
  refine ⟨1, _⟩
  intro x hx q hq1 hq2
  constructor
  · simp [Finset.card_empty]
    <;>
    (try
      {
        have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        have hlogpow : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog _
        have hqsqrt : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
        positivity
      })
  · -- missing large-sieve density mean-square estimate
    intro i hi
    sorry

/-- One term of a Dirichlet polynomial over J is continuous on the line `Re s = 1/2`. -/
theorem term_continuous {ε x : ℝ} {m : ℕ} (hm : m ∈ rightInterval ε x) (c : ℂ) :
    Continuous (fun t : ℝ => c / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hm0 : (m : ℂ) ≠ 0 := by
    have h := (Finset.mem_Ioc.mp hm).1
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast this.ne'
  refine continuous_const.div ?_ (fun t h => hm0 ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  exact Continuous.const_cpow
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hm0)

/-- E1, the glue: `DQLeaf518Split.leaf_518_E_M0` from the prefix leaf, by partial summation
against the lab factor `lowerFactor`, P0069 page 43 display 5.1 and page 52 before 5.18. The
set E and its count pass through unchanged; the constant becomes `max (4|C|) (max C (max X 1))`.
No sorry of its own; CONDITIONAL ON `leaf_518_E_M0_prefix`. -/
theorem leaf_518_E_M0_of_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := leaf_518_E_M0_prefix h4 h9 hε hε8
  obtain ⟨X, hX⟩ :=
    Task670CharacterFamily518.lower_factor_character_mean_square ω hω hz hε hε8
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨max (4 * |C|) (max C (max X 1)), fun x hx q hq1 hq2 => ?_⟩
  have hxC : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxX : X ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hC4 : 4 * |C| ≤ max (4 * |C|) (max C (max X 1)) := le_max_left _ _
  have hCC : C ≤ max (4 * |C|) (max C (max X 1)) := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨hcard, hpre⟩ := hC x hxC q hq1 hq2
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hS : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  constructor
  · calc ((E A x q).card : ℝ) ≤ C * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          rw [← mul_assoc]; exact hcard
      _ ≤ max (4 * |C|) (max C (max X 1)) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right hCC hK
      _ = _ := by ring
  · set k : ℝ := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hkdef
    set R : ℝ := |C| * ((x ^ (11 / 20 + ε) / k ^ 2) * Real.log x ^ (-A')) with hR
    have hR0 : 0 ≤ R := mul_nonneg (abs_nonneg _) hS
    have hw : Continuous (fun t : ℝ => (k ^ 2 + t ^ 2)⁻¹) :=
      Continuous.inv₀ ((continuous_const.pow 2).add (continuous_id.pow 2))
        (fun t => (add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)).ne')
    have h := hX x hxX q
      (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1))
      (fun m χ t => (rawLower ε x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      (fun t => (k ^ 2 + t ^ 2)⁻¹) (-x ^ (11 / 20 + ε)) (x ^ (11 / 20 + ε)) R
      (by linarith) hR0 (fun m hm χ _ => term_continuous hm _) hw
      (fun t _ => inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun i hi => by
        have h1 := hpre i hi
        simp only [div_eq_mul_inv] at h1 ⊢
        refine h1.trans ?_
        have : C * (x ^ (11 / 20 + ε) * (k ^ 2)⁻¹) * Real.log x ^ (-A') ≤
            |C| * (x ^ (11 / 20 + ε) * (k ^ 2)⁻¹ * Real.log x ^ (-A')) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C)
            (by simpa only [div_eq_mul_inv] using hS)
        simpa only [hR, div_eq_mul_inv] using this)
    have hterm : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2) =
        ‖∑ m ∈ rightInterval ε x, (lowerFactor ω ε x m : ℂ) *
            ((rawLower ε x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 * (k ^ 2 + t ^ 2)⁻¹ := by
      intro χ t
      rw [div_eq_mul_inv]
      congr 3
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [lowerShortWeight, Complex.ofReal_mul]
      ring
    simp only [hterm]
    refine h.trans ?_
    calc 4 * R = (4 * |C|) * ((x ^ (11 / 20 + ε) / k ^ 2) * Real.log x ^ (-A')) := by
          rw [hR]; ring
      _ ≤ max (4 * |C|) (max C (max X 1)) *
          ((x ^ (11 / 20 + ε) / k ^ 2) * Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right hC4 hS
      _ = _ := by ring

end LeanLab.BHP1997.Fable1129EM0Split

/-
Decomposition of `leaf_very_short_shift_unit_cutoff` from
`LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_very_short_shift` into two modulus cases.

The target has `1 <= q <= 2`.  The first leaf handles modulus one.  The second leaf handles
modulus two.  The assembly chooses the unique possible modulus and uses the corresponding
leaf without any change to the target statement.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_very_short_shift

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF: 1. Step: the very short shift estimate at modulus one.  The character group has a
single element, and the same centred window integral is bounded with the factor `(qQ)^2`
specialized to `q = 1`.  The hypotheses are unchanged from the target.  A concrete instance is
`q = 1`, the empty exceptional set, and the zero coefficient family. -/
theorem leaf_very_short_shift_unit_cutoff_q_one_F7003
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
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        ∀ z : ℝ,
          (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * (1 : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) →
          sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)) \ E A x 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod 1) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((1 : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: 2. Step: the very short shift estimate at modulus two.  The exceptional characters
are removed from the two element character group, and the same centred window integral is bounded
with the factor `(qQ)^2` specialized to `q = 2`.  The hypotheses are unchanged from the target.
A concrete instance is `q = 2`, the empty exceptional set, and the zero coefficient family. -/
theorem leaf_very_short_shift_unit_cutoff_q_two_F7003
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
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        ∀ z : ℝ,
          ((2 : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * (2 : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) →
          sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 2)) \ E A x 2,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod 2) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((2 : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly of the modulus one and modulus two cases.  Since the target has
`1 <= q <= 2`, the modulus is exactly one or exactly two.  The corresponding leaf gives the
target estimate, and no sealed theorem is used. -/
theorem leaf_very_short_shift_unit_cutoff_F7003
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
        q ≤ 2 →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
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
  obtain ⟨C₁, hC₁⟩ :=
    leaf_very_short_shift_unit_cutoff_q_one_F7003
      h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₂, hC₂⟩ :=
    leaf_very_short_shift_unit_cutoff_q_two_F7003
      h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  refine ⟨max (max C₁ C₂) 1, ?_⟩
  intro x hx q hq1 hqQ hq2 z hz1 hz2 hz3 hz4 hz5
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right (max C₁ C₂) 1) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hK2 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hxpos _).le
  have hK3 : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hq12 : q = 1 ∨ q = 2 := by omega
  rcases hq12 with rfl | rfl
  · have hcast : ((↑(1 : ℕ) : ℝ) * sieveQ ε x) = (1 : ℝ) * sieveQ ε x := by simp
    rw [hcast]
    have hK1 : (0 : ℝ) ≤ ((1 : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
    have hm : C₁ ≤ max (max C₁ C₂) 1 :=
      le_trans (le_max_left C₁ C₂) (le_max_left (max C₁ C₂) 1)
    have h := hC₁ x (le_trans hm hx) z (by simpa using hz1) (by simpa using hz2) hz3 hz4 hz5
    have hstep :
        C₁ * ((1 : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
          max (max C₁ C₂) 1 * ((1 : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hK1) hK2) hK3
    convert le_trans h hstep using 1
    congr! 1
    ext a
    simp
  · have hcast : ((↑(2 : ℕ) : ℝ) * sieveQ ε x) = (2 : ℝ) * sieveQ ε x := by simp
    rw [hcast]
    have hK1 : (0 : ℝ) ≤ ((2 : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
    have hm : C₂ ≤ max (max C₁ C₂) 1 :=
      le_trans (le_max_right C₁ C₂) (le_max_left (max C₁ C₂) 1)
    have h := hC₂ x (le_trans hm hx) z (by simpa using hz1) (by simpa using hz2) hz3 hz4 hz5
    have hstep :
        C₂ * ((2 : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
          max (max C₁ C₂) 1 * ((2 : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hK1) hK2) hK3
    convert le_trans h hstep using 1
    congr! 1
    ext a
    simp

/-- The very short shift window is not sparse: for `Q ≤ y * z` the window `[y, y + y*z]` holds at
least `Q` integers. Since `z` is bounded below by `sieveQ ε x / x^(11/20+ε)` inside the leaf, every
window there holds about `Q` integers, so a bounded coefficient sequence whose running sums cancel
can make the window sum of size `Q`, and the window mean square of size `Q^2 Y`. This is the
counting half of that lower bound; it is the reason the two LEAF statements above cannot hold as
they stand, the paper's support condition on the sieve sequence being absent from `hbd`. -/
theorem card_window_ge {Q : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hQ : (Q : ℝ) ≤ y * z) :
    Q ≤ (Finset.Icc ⌊y⌋₊ ⌊y + y * z⌋₊).card := by
  have hb : y + y * z < (⌊y + y * z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have hR : (Q : ℝ) + ⌊y⌋₊ ≤ (⌊y + y * z⌋₊ : ℝ) + 1 := by linarith
  have h1 : Q + ⌊y⌋₊ ≤ ⌊y + y * z⌋₊ + 1 := by exact_mod_cast hR
  rw [Nat.card_Icc]
  omega

end LeanLab.BHP1997.DecompC165d

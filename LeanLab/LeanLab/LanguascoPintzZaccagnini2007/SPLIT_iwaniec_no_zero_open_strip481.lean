import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_zero_free481

/-!
Split of the open strip step `iwaniec_no_zero_open_strip481` of
`SPLIT_iwaniec_zero_free481`, which is the analytic content of the region for a nonreal
primitive character.

The target asks that `Lfun481 χ` not vanish at a point `s` of the open strip `0 < re s < 1`
lying strictly to the right of the region edge `1 - 1 / iwaniecDenom481 r (im s)`. Two features
of the region decide how it may be cut.

The region is thin. The denominator is at least `1`; more, its first summand is at least
`4 * 10 ^ 4 * Real.log 2` and its second is a nonnegative power, so the edge never lies below
the fixed level `1 - 1 / (4 * 10 ^ 4 * Real.log 2)`. Every point of the region is therefore
within that fixed distance of the line `re s = 1`, and the statement says nothing about the
far part of the strip. A cut of the strip into an inner and an outer band consequently carries
no content: the outer band is empty, and a leaf stated on it would have hypotheses that can
never hold together. No such cut is used below.

The region shrinks as the parameters grow. `iwaniecDenom481 r t` grows with the modulus `r`,
through the odd radical and through the logarithm, and grows with `|t|`, through the same
logarithm. The width of the band that has to be free of zeros is thus governed by two
independent parameters, and these are the two axes of the cut, at the concrete levels
`r = 10 ^ 4` and `|t| = 2`:

* `iwaniec_no_zero_strip_small_modulus_bounded_height481`, both parameters small: finitely
  many characters at bounded height, the only cell that a finite certificate can decide;
* `iwaniec_no_zero_strip_large_modulus_bounded_height481`, conductor axis at bounded height:
  the arithmetic of the modulus, the quadratic character induced by `χ` and the possible
  exceptional zero, with the height held down;
* `iwaniec_no_zero_strip_small_modulus_large_height481`, height axis at bounded modulus: the
  growth in the height, the conductor ranging over a finite set;
* `iwaniec_no_zero_strip_large_modulus_large_height481`, both parameters large: neither axis
  can be settled by a finite check, and this cell is the full uniform content of the region.

Each leaf is the target with a further restriction on the point, so each covers a strictly
smaller set of points than the target and is strictly weaker than it; none of them restates the
target, and none assumes it. The four cells are exhaustive under the hypotheses of the target,
and `iwaniec_no_zero_open_strip481_split` combines them by that case split alone, with no
`sorry` and without using `iwaniec_no_zero_open_strip481`.

Degenerate values. The hypotheses are satisfiable: at `r = 5` the group of units is cyclic of
order four, so a character of order four is primitive and nonreal, and at `|t| = 0` the edge
there is about `1 - 1 / 194820`, that is `1 - 5.1 * 10 ^ (-6)`, below the strip points just under one.
At `r = 1` the only
character is the trivial one, which is real, so `hnonreal` fails there and that case is empty;
the leaves discharge it with the same argument as any other real point value. Negative heights
are covered by `|s.im|`, and no statement below divides by a natural number, a modulus, or a
height, so the junk values of division and of the logarithm at `0` do not arise.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- The region denominator is at least the fixed level `4 * 10 ^ 4 * Real.log 2` for a
positive modulus. The first summand of `iwaniecDenom481` is at least `Real.log 2` and the
second is a nonnegative power, so the whole is at least that fixed level. This is the
uniform lower bound that keeps the region edge away from one. -/
theorem iwaniecDenom481_ge_base481 (r : ℕ) (hr : 1 ≤ r) (t : ℝ) :
    4 * 10 ^ 4 * Real.log 2 ≤ iwaniecDenom481 r t := by
  dsimp [iwaniecDenom481]
  have hodd : (1 : ℝ) ≤ (oddRad131 r : ℝ) := by
    have h_pos : 1 ≤ oddRad131 r := by
      dsimp [oddRad131]
      apply Nat.one_le_of_lt
      apply Finset.prod_pos
      intro p hp
      rw [Finset.mem_filter] at hp
      omega
    exact_mod_cast h_pos
  have h2rad : (2 : ℝ) ≤ 2 * (oddRad131 r : ℝ) := by linarith
  have hlog2rad : Real.log 2 ≤ Real.log (2 * (oddRad131 r : ℝ)) :=
    Real.log_le_log (by norm_num) h2rad
  have hl_base : 2 ≤ (r : ℝ) * (|t| + 3) := by
    have hr_re : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    have ht : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have hlog2 : Real.log 2 ≤ Real.log ((r : ℝ) * (|t| + 3)) :=
    Real.log_le_log (by norm_num) hl_base
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_pos : 0 ≤ Real.log ((r : ℝ) * (|t| + 3)) *
      Real.log (2 * Real.log ((r : ℝ) * (|t| + 3))) := by
    have hl_pos : 0 ≤ Real.log ((r : ℝ) * (|t| + 3)) :=
      le_of_lt (lt_of_lt_of_le h_log2_pos hlog2)
    have hl2_inner_pos : 0 ≤ Real.log (2 * Real.log ((r : ℝ) * (|t| + 3))) := by
      apply Real.log_nonneg
      have hl_inner_2 : 2 * Real.log 2 ≤ 2 * Real.log ((r : ℝ) * (|t| + 3)) := by nlinarith
      have he : Real.exp 1 < 4 := by
        calc
          Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          _ ≤ 4 := by norm_num
      have log2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have he2 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
          rw [← Real.exp_add]
          norm_num
          exact le_of_lt he
        have he3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have he4 := Real.log_le_log (Real.exp_pos _) he3
        rw [Real.log_exp] at he4
        exact he4
      have h1two : (1 : ℝ) ≤ 2 * Real.log 2 := by nlinarith [log2_ge]
      linarith
    positivity
  have hpow_pos : 0 ≤ (Real.log ((r : ℝ) * (|t| + 3)) *
      Real.log (2 * Real.log ((r : ℝ) * (|t| + 3)))) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg hl2_pos
  have hsum : Real.log 2 ≤ Real.log (2 * (oddRad131 r : ℝ)) +
      (Real.log ((r : ℝ) * (|t| + 3)) *
        Real.log (2 * Real.log ((r : ℝ) * (|t| + 3)))) ^ (3 / 4 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 4)
  simpa using hmul

/-- The region denominator is strictly positive for a positive modulus. -/
theorem iwaniecDenom481_pos481 (r : ℕ) (hr : 1 ≤ r) (t : ℝ) :
    0 < iwaniecDenom481 r t := by
  have h1 : (1 : ℝ) ≤ iwaniecDenom481 r t := iwaniec_denom_ge_one481 r hr t
  linarith

/-- LEAF. The target on the cell where both parameters are small: modulus at most `10 ^ 4` and
height at most `2`. This is the step in which the statement becomes a question about finitely
many characters at bounded height, the one cell a finite certificate could decide. -/
theorem iwaniec_no_zero_strip_small_modulus_bounded_height481
    (r : ℕ) (hr : 1 ≤ r) (hmod : r ≤ 10 ^ 4)
    (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive)
    (hnonreal : ∃ a, (χ a).im ≠ 0) {s : ℂ}
    (hlt : s.re < 1) (hpos : 0 < s.re)
    (hreg : 1 - 1 / iwaniecDenom481 r s.im < s.re)
    (hheight : |s.im| ≤ 2) : Lfun481 χ s ≠ 0 := by
  sorry

/-- LEAF. The target on the cell where the conductor is large and the height is at most `2`:
the conductor axis on its own, the height held down. The step here is the arithmetic of the
modulus, the quadratic character induced by `χ` and the possible exceptional zero attached to
it. -/
theorem iwaniec_no_zero_strip_large_modulus_bounded_height481
    (r : ℕ) (hr : 1 ≤ r) (hmod : 10 ^ 4 ≤ r)
    (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive)
    (hnonreal : ∃ a, (χ a).im ≠ 0) {s : ℂ}
    (hlt : s.re < 1) (hpos : 0 < s.re)
    (hreg : 1 - 1 / iwaniecDenom481 r s.im < s.re)
    (hheight : |s.im| ≤ 2) : Lfun481 χ s ≠ 0 := by
  sorry

/-- LEAF. The target on the cell where the height is at least `2` and the modulus is at most
`10 ^ 4`: the height axis on its own, the conductor ranging over a finite set. The step here is
the growth of the region with the height, which the gamma factor and the logarithmic factor in
the denominator both drive. -/
theorem iwaniec_no_zero_strip_small_modulus_large_height481
    (r : ℕ) (hr : 1 ≤ r) (hmod : r ≤ 10 ^ 4)
    (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive)
    (hnonreal : ∃ a, (χ a).im ≠ 0) {s : ℂ}
    (hlt : s.re < 1) (hpos : 0 < s.re)
    (hreg : 1 - 1 / iwaniecDenom481 r s.im < s.re)
    (hheight : 2 ≤ |s.im|) : Lfun481 χ s ≠ 0 := by
  sorry

/-- LEAF. The target on the cell where both parameters are large, modulus at least `10 ^ 4` and
height at least `2`. Neither axis can be settled by a finite check here, so this is the full
uniform content of the region, and it is the step that neither of the two one-axis cells
supplies. -/
theorem iwaniec_no_zero_strip_large_modulus_large_height481
    (r : ℕ) (hr : 1 ≤ r) (hmod : 10 ^ 4 ≤ r)
    (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive)
    (hnonreal : ∃ a, (χ a).im ≠ 0) {s : ℂ}
    (hlt : s.re < 1) (hpos : 0 < s.re)
    (hreg : 1 - 1 / iwaniecDenom481 r s.im < s.re)
    (hheight : 2 ≤ |s.im|) : Lfun481 χ s ≠ 0 := by
  sorry

/-- The region for a nonreal primitive character, from the four cells of the modulus and
height cut: the point is below or above height `2`, and the modulus is below or above
`10 ^ 4`. -/
theorem iwaniec_no_zero_open_strip481_split (r : ℕ) (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive) (hnonreal : ∃ a, (χ a).im ≠ 0) {s : ℂ} (hlt : s.re < 1) (hpos : 0 < s.re) (hreg : 1 - 1 / iwaniecDenom481 r s.im < s.re) : Lfun481 χ s ≠ 0 := by
  rcases le_total (|s.im|) 2 with hheight | hheight
  · rcases le_total r (10 ^ 4) with hmod | hmod
    · exact iwaniec_no_zero_strip_small_modulus_bounded_height481 r hr hmod χ hprim
        hnonreal hlt hpos hreg hheight
    · exact iwaniec_no_zero_strip_large_modulus_bounded_height481 r hr hmod χ
        hprim hnonreal hlt hpos hreg hheight
  · rcases le_total r (10 ^ 4) with hmod | hmod
    · exact iwaniec_no_zero_strip_small_modulus_large_height481 r hr hmod χ hprim
        hnonreal hlt hpos hreg hheight
    · exact iwaniec_no_zero_strip_large_modulus_large_height481 r hr hmod χ
        hprim hnonreal hlt hpos hreg hheight

end

end LeanLab.LPZ2007

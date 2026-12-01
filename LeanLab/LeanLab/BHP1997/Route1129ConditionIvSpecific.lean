/-
P0069 Baker Harman Pintz 1997, Section 5, pages 43, 52 and 53. Route step S2-24, burst-20261129:
the start of the faithful repaired route to condition iv, display 1.9 on page 3, for the SPECIFIC
upper family of the lab, `upperNormCoeff ε (fun x m => v / D x m)`, the page 53 raw weight
`upperRawWeight` rescaled by its local density profile `D` as in Prep1121UpslackRoute.

Why this file exists. The leaves `leaf_moment_many_characters`, `leaf_moment_single_character`,
`upper_self_scaled_moment_many_characters` and `upper_self_scaled_moment_single_character` try to
derive 1.9 from condition iii for an ARBITRARY coefficient family, and the block sign family
`(-1)^(m / W)` refutes that, see the notes of S2-15 and S2-20. The paper never does this. Page 53
says "We may now repeat for b1(m) the argument that we have already used to obtain (1.9) for
b0(m)", and that argument is page 52: display 5.18 from Lemma 29 on page 43, display 5.23 from
5.21, display 5.22 from 5.20 and 5.21, and the last line "Now (1.9) follows from (5.18), (5.23)
and (5.22)". This file states 5.18, 5.22 and 5.23 for the specific family as three LEAF lemmas,
with the Perron functions `W` and `H` of pages 43 and 52 given as concrete definitions, and proves
the mean square clause `Task308.ShortMeanSquare` from them with no sorry.

The exceptional set `E_q` comes from 5.18 and is kept, it is not forced to be empty.

Exponents read from the page images: page 52 prints the right sides of 5.18, 5.22 and 5.23 as
`z^2 Y^3 L^(-A)`; with `z` between `qQ / 6Y` and `6qQ / Y` this is `(qQ)^2 Y L^(-A)` up to the
factor 36, the right side of 1.9 on page 3 and of Lemma 29 on page 43, and the lab form is used.

Import note. The lower weight b0 has the same skeleton in LowerShortMeanSquare and
DQLowerExceptionalMeanSquareDecisions, whose definitions `lowerG`, `perronW`, `perronH` are tied
to `lowerShortWeight`. The four short helper lemmas below repeat helpers of LowerShortMeanSquare
for a general family, because that module was not in the build cache of this burst.

DISCLOSURE, added by S2-24b after review. `route1129_condition_iv_specific` below has exactly the
statement and hypotheses of `upslack_short_mean_square` of Prep1121UpslackRoute, already on main,
which main reaches from five open leaves: `upslack_principal_mean_square` in Prep1121UpslackRoute
and `upslack_piece_g_mean_square`, `upslack_piece_h_mean_square`, `upslack_piece_j_mean_square`,
`upslack_piece_kept_mean_square` in Prep1121UpslackLemma29; `upslack_nonprincipal_transfer` is
proved there. So this theorem is a second, coarser route to a clause main already has, not a new
clause. Also the LEAF `route1129_leaf_518` is coarser than main: at a non principal character
`δχ = 0` and its bound is `upslack_nonprincipal_mean_square_split` of Prep1121UpslackLemma29.
Route1129Leaf518Principal reduces it to the principal character alone,
`route1129_leaf_518_principal`, and proves main's open leaf `upslack_principal_mean_square` from
that leaf with `route1129_leaf_523` and `route1129_leaf_522`. Wording: the two assemblies below
depend on sorryAx through the three LEAF statements, so they are CONDITIONAL on the leaves, not
PROVED.

New file, three new definitions, no existing statement touched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

/-! ### Definitions, each one a printed display -/

/-- P0069 page 43, Lemma 29, the Dirichlet polynomial `G(s, χ0) = Σ_{m ~ Y} b_m χ0(m) m^(-s)`
for a coefficient family `b`, summed over the lab's interval J, with `χ0` the principal character
modulo `q`. The upper analogue of `lowerG`, which is tied to b0. -/
noncomputable def route1129G (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ rightInterval ε x,
    (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s

/-- P0069 page 43, Lemma 29, `W(y, z) = (1/2πi) ∫_{1/2-iT0}^{1/2+iT0} G(s, χ0)
((y + yz)^s - y^s) / s ds`, written with `s = 1/2 + it`, so `ds = i dt`, and
`T0 = exp(L^(1/3))`, `L = log x`, from printed page 23. The upper analogue of `perronW`. -/
noncomputable def route1129W (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) (y z : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
      route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)

/-- P0069 page 52, after 5.21, `H(y) = (1/2πi) ∫_{1/2-iT0}^{1/2+iT0} G(s, χ0) y^s ds`. The page
image prints `y^(s-1)`; displays 5.21 to 5.23 compare `z H(y)` with `W(y, z)` and with
`v y z / L'`, which fits `y^s` only, so this takes `y^s`, the same reading as `perronH` for b0. -/
noncomputable def route1129H (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) (y : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
      route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)

/-! ### The elementary skeleton of page 52, for a general family -/

/-- P0069 page 52, last line: the squared norm of a sum of three terms is at most three times
the sum of the squares. PROVED. -/
theorem route1129_norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := norm_add₃_le (a := a) (b := b) (c := c)
  have h0 := norm_nonneg (a + b + c)
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hc := norm_nonneg c
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- P0069 page 52, the decomposition behind "(1.9) follows from (5.18), (5.23) and (5.22)",
pointwise in `y`. PROVED. -/
theorem route1129_pointwise_split (S W Hz M δ : ℂ) :
    ‖S - δ * M‖ ^ 2 ≤
      3 * (‖S - δ * W‖ ^ 2 + ‖δ‖ ^ 2 * ‖W - Hz‖ ^ 2 + ‖δ‖ ^ 2 * ‖Hz - M‖ ^ 2) := by
  have hdec : S - δ * M = (S - δ * W) + δ * (W - Hz) + δ * (Hz - M) := by ring
  have h := route1129_norm_add3_sq_le (S - δ * W) (δ * (W - Hz)) (δ * (Hz - M))
  rw [norm_mul, norm_mul, mul_pow, mul_pow] at h
  rw [hdec]; exact h

/-- P0069 page 3, the definition of `δχ`: the terms carrying `δχ` count only for the principal
character, so their sum over any set of characters is at most the principal term. PROVED. -/
theorem route1129_sum_delta_sq_le {q : ℕ} (T : Finset (DirichletCharacter ℂ q)) {g : ℝ}
    (hg : 0 ≤ g) : ∑ χ ∈ T, ‖Thm2.delta χ‖ ^ 2 * g ≤ g := by
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      ‖Thm2.delta χ‖ ^ 2 * g = if χ = 1 then g else 0 := by
    intro χ
    unfold Thm2.delta
    split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact hg

/-- P0069 page 52, "(1.9) follows from (5.18), (5.23) and (5.22)", integrated over `y` in
`[a, b]` and summed over a set `T` of characters, the complement of `E_q`. PROVED. -/
theorem route1129_mean_square_three {q : ℕ} (T : Finset (DirichletCharacter ℂ q)) {a b : ℝ}
    (hab : a ≤ b) (S : DirichletCharacter ℂ q → ℝ → ℂ) (W Hz M : ℝ → ℂ)
    (hS : ∀ χ ∈ T, IntervalIntegrable (fun y => ‖S χ y - Thm2.delta χ * W y‖ ^ 2) volume a b)
    (hW : IntervalIntegrable (fun y => ‖W y - Hz y‖ ^ 2) volume a b)
    (hH : IntervalIntegrable (fun y => ‖Hz y - M y‖ ^ 2) volume a b) :
    ∑ χ ∈ T, ∫ y in a..b, ‖S χ y - Thm2.delta χ * M y‖ ^ 2 ≤
      3 * (∑ χ ∈ T, ∫ y in a..b, ‖S χ y - Thm2.delta χ * W y‖ ^ 2) +
        3 * (∫ y in a..b, ‖W y - Hz y‖ ^ 2) + 3 * (∫ y in a..b, ‖Hz y - M y‖ ^ 2) := by
  set IW := ∫ y in a..b, ‖W y - Hz y‖ ^ 2 with hIW
  set IH := ∫ y in a..b, ‖Hz y - M y‖ ^ 2 with hIH
  have hIW0 : 0 ≤ IW := intervalIntegral.integral_nonneg hab fun _ _ => by positivity
  have hIH0 : 0 ≤ IH := intervalIntegral.integral_nonneg hab fun _ _ => by positivity
  have key : ∀ χ ∈ T, ∫ y in a..b, ‖S χ y - Thm2.delta χ * M y‖ ^ 2 ≤
      3 * (∫ y in a..b, ‖S χ y - Thm2.delta χ * W y‖ ^ 2) +
        3 * (‖Thm2.delta χ‖ ^ 2 * IW) + 3 * (‖Thm2.delta χ‖ ^ 2 * IH) := by
    intro χ hχ
    set d := ‖Thm2.delta χ‖ ^ 2
    have hR : IntervalIntegrable (fun y => 3 * (‖S χ y - Thm2.delta χ * W y‖ ^ 2 +
        d * ‖W y - Hz y‖ ^ 2 + d * ‖Hz y - M y‖ ^ 2)) volume a b :=
      (((hS χ hχ).add (hW.const_mul d)).add (hH.const_mul d)).const_mul 3
    have hRint : ∫ y in a..b, 3 * (‖S χ y - Thm2.delta χ * W y‖ ^ 2 +
        d * ‖W y - Hz y‖ ^ 2 + d * ‖Hz y - M y‖ ^ 2) =
        3 * (∫ y in a..b, ‖S χ y - Thm2.delta χ * W y‖ ^ 2) + 3 * (d * IW) +
          3 * (d * IH) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hS χ hχ).add (hW.const_mul d)) (hH.const_mul d),
        intervalIntegral.integral_add (hS χ hχ) (hW.const_mul d),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [← hRint]
    by_cases hL : IntervalIntegrable (fun y => ‖S χ y - Thm2.delta χ * M y‖ ^ 2) volume a b
    · exact intervalIntegral.integral_mono_on hab hL hR fun y _ =>
        route1129_pointwise_split (S χ y) (W y) (Hz y) (M y) (Thm2.delta χ)
    · rw [intervalIntegral.integral_undef hL]
      exact intervalIntegral.integral_nonneg hab fun _ _ => by positivity
  calc _ ≤ ∑ χ ∈ T, (3 * (∫ y in a..b, ‖S χ y - Thm2.delta χ * W y‖ ^ 2) +
        3 * (‖Thm2.delta χ‖ ^ 2 * IW) + 3 * (‖Thm2.delta χ‖ ^ 2 * IH)) :=
        Finset.sum_le_sum key
    _ = 3 * (∑ χ ∈ T, ∫ y in a..b, ‖S χ y - Thm2.delta χ * W y‖ ^ 2) +
        3 * (∑ χ ∈ T, ‖Thm2.delta χ‖ ^ 2 * IW) + 3 * (∑ χ ∈ T, ‖Thm2.delta χ‖ ^ 2 * IH) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ _ := by
        have h1 := route1129_sum_delta_sq_le T hIW0
        have h2 := route1129_sum_delta_sq_le T hIH0
        linarith

/-- P0069 page 3, display 1.9: the summand of 1.9 is the window sum of `b χ` minus `δχ` times
the window sum of the constant `v / L'`. PROVED. -/
theorem route1129_window_sum_sub (b : ℝ → ℕ → ℝ) (v ε x : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ∑ m ∈ s, ((b x m : ℂ) * χ (m : ZMod q) -
        Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε))) =
      (∑ m ∈ s, (b x m : ℂ) * χ (m : ZMod q)) -
        Thm2.delta χ * ∑ m ∈ s, ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) := by
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  push_cast
  ring

/-- P0069 page 52, "Now (1.9) follows from (5.18), (5.23) and (5.22)", for a general family `b`
and density `v` in the lab form of 1.9, with `W` and `H` as parameters. The general form of
`LowerShortMeanSquare.lower_exceptional_mean_square_of_518_522_523`. CONDITIONAL on its three
hypotheses; PROVED from them. -/
theorem route1129_mean_square_of_518_522_523 {ε v : ℝ} (b : ℝ → ℕ → ℝ)
    (W : ℝ → ℕ → ℝ → ℝ → ℂ) (H : ℝ → ℕ → ℝ → ℂ)
    (h518 : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * W x q y z‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)) -
                Thm2.delta χ * W x q y z‖ ^ 2 ≤
                  C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (h523 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖W x q y z - z * H x q y‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖W x q y z - z * H x q y‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (h522 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖z * H x q y -
              ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖z * H x q y -
                ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε v b := by
  obtain ⟨E, hE⟩ := h518
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA
  obtain ⟨C2, hC2⟩ := h523 A hA
  obtain ⟨C3, hC3⟩ := h522 A hA
  set K := max (max (max C1 C2) C3) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hC1K : C1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC2K : C2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC3K : C3 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨9 * K, fun x hx q hq hqQ => ?_⟩
  have hxK : K ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hcard, hms⟩ := hC1 x (by linarith) q hq hqQ
  simp only [route1129_window_sum_sub]
  set Y := x ^ (11 / 20 + ε) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hR0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
    positivity
  have hq0 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hx1) (-2 * A)
    have := Real.rpow_nonneg (Nat.cast_nonneg q) (1 / 2 : ℝ)
    positivity
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · calc ((E A x q).card : ℝ) ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard
      _ ≤ 9 * K * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hq0
  obtain ⟨hint1, hb1⟩ := hms z hz1 hz2
  obtain ⟨hint2, hb2⟩ := hC2 x (by linarith) q hq hqQ z hz1 hz2
  obtain ⟨hint3, hb3⟩ := hC3 x (by linarith) q hq hqQ z hz1 hz2
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hmain := route1129_mean_square_three
    ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q) hab
    (fun χ y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (b x m : ℂ) * χ (m : ZMod q))
    (fun y => W x q y z) (fun y => z * H x q y)
    (fun y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))
    (fun χ _ => hint1 χ) hint2 hint3
  have hK9 : 3 * (C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
      3 * (C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
      3 * (C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) ≤
      9 * K * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
    have e : ∀ c : ℝ, c * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) =
        c * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := fun c => by ring
    rw [e, e, e, e]
    have h1 := mul_le_mul_of_nonneg_right hC1K hR0
    have h2 := mul_le_mul_of_nonneg_right hC2K hR0
    have h3 := mul_le_mul_of_nonneg_right hC3K hR0
    nlinarith
  linarith

/-! ### The three leaves, for the specific upper family -/

/-- LEAF: P0069 page 52 display 5.18, read for b1 as page 53 instructs. Lemma 34 for g, h, j and
Lemma 33 for the kept part of k give 5.1 and 5.2 on page 43 for the rescaled raw weight
`(v / D) b1`; Lemma 29 on page 43 then bounds the mean square over `y` in `[Y/2, 3Y]` of the J
window sum of `b χ` minus `δχ W(y, z)`, over the characters outside a set `E_q` of
`O(q^(1/2) L^(-2A))` characters. Page 52 prints `z^2 Y^3 L^(-A)`, equal to `(qQ)^2 Y L^(-A)` up
to a constant on the range of `z`. Stated for this one family and the concrete `W`; the block
sign family, for which 5.1 and 5.2 fail, is not an instance. Integrability included. HARD. -/
theorem route1129_leaf_518
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
                Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
                  C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := upslack_nonprincipal_mean_square_split h4 h9 hε hε8 v hc hDc hDLip
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, h1⟩ := hE A hA
  -- h1 gives the exceptional-set cardinality bound |E| ≤ C1 * q^(1/2) * L^(-2A) and the
  -- non-principal mean-square bound ∑_{χ ∈ (univ \ E).erase 1} ∫ ‖window sum‖² ≤ C1 * (qQ)² * Y * L^(-A),
  -- since for non-principal χ one has δχ = 0 and the subtracted term 0 * route1129W = 0 matches.
  -- The target, however, sums over ALL χ ∈ univ \ E, including the principal character χ = 1.
  -- For χ = 1, δχ = 1, so one must bound ∫ ‖window sum(χ=1) - route1129W(y,z)‖² ≤
  -- C_principal * (qQ)² * Y * L^(-A). This is route1129_leaf_518_principal (P0069 p.52 / Lemma 29
  -- display 5.18), which is itself a sorry in Route1129Leaf518Principal.lean — a file that imports
  -- this file (circular dependency), and a hard analytic result requiring the Perron-window machinery.
  -- The principal character cannot be moved into E: the cardinality bound |E| ≤ C * q^(1/2) * L^(-2A)
  -- forces |E| = 0 for large x, so χ = 1 must be bounded directly. Without route1129_leaf_518_principal
  -- the full sum (and hence route1129_leaf_518) cannot be closed.
  sorry

/-- LEAF: P0069 page 52 display 5.23, "Another consequence of (5.21)", with 5.21 "The proof of
(4.4) yields", page 25: on the segment `|Im s| <= T0` one has
`((y + yz)^s - y^s) / s = z y^s + O(|s| y^(1/2) z^2)`, and `G(1/2 + it, χ0)` is `O(Y^(1/2))`
there since the family is bounded, so `W(y, z) - z H(y)` is `O(T0^2 Y z^2)` pointwise, far below
`z y L^(-A)`. Only the principal character is involved. Page 52 prints the right side as
`z^2 Y^3 L^(-A)`. This step uses only boundedness of the family, so it also holds for the block
sign family and cannot be refuted by it. Integrability included. MEDIUM. -/
theorem route1129_leaf_523
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z - z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z - z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 52 display 5.22, "and consequently", from 5.20 and 5.21: 5.19 is 5.18 at
the longer window `z' <= z0 = 1 / T0^2`, 5.17 on page 51, the prime number theorem with error
term, read for b1 with the constant v1 of page 53, gives the main term at `z0`, and 5.21 moves
it from `z0` to `z`. In the lab form the main term is the J window sum of `v / L'`, as in 1.9 of
`Task308.ShortMeanSquare`, where the paper prints `v y z / L'`; the two differ by `O(1 / L')`
inside J and the edges of J cost a factor `1 / T0` in mean square. The local density hypotheses
on `D` are the ones of `upslack_raw_local_density`. Stated for this one family; the block sign
family is not an instance. Integrability included. HARD. -/
theorem route1129_leaf_522
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y -
              ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y -
                ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### The assembly -/

/-- P0069 page 52, last line, "Now (1.9) follows from (5.18), (5.23) and (5.22)", read for b1 as
page 53 instructs: condition iv, display 1.9 on page 3, for the specific upper family
`(v / D) b1`, in the same shape as `upslack_short_mean_square` and as the mean square clause of
`leaf_upper_mean_square_of_distribution`. The exceptional set is the one of 5.18. No sorry of
its own; CONDITIONAL on the three LEAF statements above and on the cited Theorem 4 and Lemma 9.
Same statement as `upslack_short_mean_square` on main, see the DISCLOSURE in the header. -/
theorem route1129_condition_iv_specific
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) :=
  route1129_mean_square_of_518_522_523 (upperNormCoeff ε (fun x m => v / D x m))
    (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)))
    (route1129H ε (upperNormCoeff ε (fun x m => v / D x m)))
    (route1129_leaf_518 h4 h9 hε hε8 v hc hDc hDLip)
    (route1129_leaf_523 hε hε8 v hc hDc)
    (route1129_leaf_522 h4 h9 hε hε8 v hc hDc hDLip hDpre)

/-- The same clause at the density of the parent leaf `leaf_upper_mean_square_of_distribution`,
`ω(1/c4)/c4` plus the deleted integral, plus a slack `δ`: the instance `v = v1 + δ` of
`route1129_condition_iv_specific`, the shape used by `upslack_route_assembly`. CONDITIONAL on
the three LEAF statements. -/
theorem route1129_condition_iv_parent_density
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (δ : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε + δ)
      (upperNormCoeff ε (fun x m =>
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) / D x m)) :=
  route1129_condition_iv_specific h4 h9 hε hε8 _ hc hDc hDLip hDpre

#print axioms route1129_condition_iv_specific
#print axioms route1129_mean_square_of_518_522_523
#print axioms route1129_mean_square_three

end LeanLab.BHP1997.DecompC165d

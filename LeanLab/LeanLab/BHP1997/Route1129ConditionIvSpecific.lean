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
import LeanLab.BHP1997.Route1129Leaf522Split
import LeanLab.BHP1997.Lemma29PerronCore

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

set_option maxHeartbeats 2000000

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

/-! ### Proved pieces of display 5.23, transplanted and renamed

These are the proved parts of `Route1129Leaf523Split`, copied here under different names because
that module imports this one. -/

/-- The point `1/2 + it` of the critical line is not zero. PROVED. -/
theorem route1129_523_half_line_ne_zero (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The parametrisation `t -> 1/2 + it` is continuous. PROVED. -/
theorem route1129_523_half_line_continuous : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by
  fun_prop

/-- P0069 page 43, Lemma 29: `G(1/2 + it, χ0)` is a finite sum, so it is continuous in `t`.
PROVED. -/
theorem route1129_523G_half_line_continuous (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) :
    Continuous (fun t : ℝ => route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  unfold route1129G
  refine continuous_finsetSum _ (fun m _ => ?_)
  by_cases hm : (m : ℂ) = 0
  · have : ∀ t : ℝ, (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := fun t => by
      rw [hm, Complex.zero_cpow (route1129_523_half_line_ne_zero t)]
    simp only [this, div_zero]
    exact continuous_const
  · refine Continuous.div continuous_const
      (Continuous.const_cpow route1129_523_half_line_continuous (Or.inr route1129_523_half_line_ne_zero)) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hm h.1

/-- For positive real `y`, `y^s = exp(s log y)`. PROVED. -/
theorem route1129_523_cpow_pos_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le, mul_comm]

/-- P0069 page 25, the proof of display 4.4, used for display 5.21 on page 52: for `|s| >= 1/2`,
`z >= 0` and `|s| z <= 1` one has `|((1+z)^s - 1)/s - z| <= 3 |s| z^2`. This is the first of the
four steps of the LEAF `route1129_leaf_523_pointwise`; it is not yet used by the assembly.
Proof: with `w = s log(1+z)`, `|e^w - 1 - w| <= |w|^2`, and `z/(1+z) <= log(1+z) <= z`.
PROVED. -/
theorem route1129_523_cpow_sub_one_div_sub_le {s : ℂ} {z : ℝ} (hs : 1 / 2 ≤ ‖s‖) (hz : 0 ≤ z)
    (hsz : ‖s‖ * z ≤ 1) :
    ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤ 3 * ‖s‖ * z ^ 2 := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have hs0 : 0 < ‖s‖ := by linarith
  have hsne : s ≠ 0 := norm_pos_iff.1 hs0
  set l : ℝ := Real.log (1 + z) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  have hlz : l ≤ z := by
    have := Real.log_le_sub_one_of_pos h1z
    linarith
  have hlow : z - l ≤ z ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos h1z
    have e : z - (1 - (1 + z)⁻¹) = z ^ 2 / (1 + z) := by
      field_simp; ring
    have h2 : z ^ 2 / (1 + z) ≤ z ^ 2 := div_le_self (sq_nonneg z) (by linarith)
    linarith
  set w : ℂ := s * (l : ℂ) with hw
  have hwn : ‖w‖ = ‖s‖ * l := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]
    exact le_trans (mul_le_mul_of_nonneg_left hlz hs0.le) hsz
  have hexp := Complex.norm_exp_sub_one_sub_id_le hw1
  have e : (Complex.exp w - 1) / s - (z : ℂ) =
      (Complex.exp w - 1 - w) / s + (((l - z : ℝ)) : ℂ) := by
    rw [hw]; push_cast; field_simp; ring
  rw [route1129_523_cpow_pos_eq h1z, e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have h3 : ‖Complex.exp w - 1 - w‖ / ‖s‖ ≤ ‖s‖ * z ^ 2 := by
    rw [div_le_iff₀ hs0]
    refine le_trans hexp ?_
    rw [hwn]
    have : l ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hl0 hlz 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖s‖)]
  have h4 : z ^ 2 ≤ 2 * ‖s‖ * z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]
  linarith

/-- P0069 page 43 Lemma 29 and page 52 after display 5.21: the functions `W(y, z)` and `H(y)`
are integrals over the compact segment `|t| <= T0` of integrands continuous in `(y, t)` for
`y > 0` and `z >= 0`, since `G(s, χ0)` is a finite sum; so both are continuous in `y` on the
positive reals. Any coefficient family. This is the integrability the paper uses silently in
display 5.23. Proof: with `u = log y` both are continuous functions of `u`, by continuity of a
parametric integral. PROVED. -/
theorem route1129_523_continuity
    (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun y : ℝ => route1129W ε b x q y z) (Set.Ioi 0) ∧
      ContinuousOn (fun y : ℝ => route1129H ε b x q y) (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun y hy => ne_of_gt hy)
  constructor
  · set gW : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * ((u + Real.log (1 + z) : ℝ) : ℂ)) -
            Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) / ((1 / 2 : ℂ) + (t : ℂ) * I)
      with hgW
    have hg : Continuous gW := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have hG := (route1129_523G_half_line_continuous ε b x q).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have hs := route1129_523_half_line_continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      refine Continuous.div (hG.mul ?_) hs (fun p => route1129_523_half_line_ne_zero p.2)
      refine Continuous.sub ?_ ?_
      · exact Complex.continuous_exp.comp (hs.mul (Complex.continuous_ofReal.comp
          (continuous_fst.add continuous_const)))
      · exact Complex.continuous_exp.comp (hs.mul (Complex.continuous_ofReal.comp continuous_fst))
    refine (hg.comp_continuousOn hlog).congr (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    have h1z : (0 : ℝ) < 1 + z := by linarith
    have hyz : y + y * z = y * (1 + z) := by ring
    have hyz0 : 0 < y + y * z := by rw [hyz]; exact mul_pos hy0 h1z
    simp only [route1129W, hgW, Function.comp]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [route1129_523_cpow_pos_eq hyz0, route1129_523_cpow_pos_eq hy0, hyz, Real.log_mul hy0.ne' h1z.ne']
  · set gH : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
          Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ)) with hgH
    have hg : Continuous gH := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have hG := (route1129_523G_half_line_continuous ε b x q).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have hs := route1129_523_half_line_continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      exact hG.mul (Complex.continuous_exp.comp
        (hs.mul (Complex.continuous_ofReal.comp continuous_fst)))
    refine (hg.comp_continuousOn hlog).congr (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    simp only [route1129H, hgH, Function.comp]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [route1129_523_cpow_pos_eq hy0]

/-- The algebra of the last step of P0069 page 52 display 5.23, with the powers of `Y` and of
`L` as free variables: from `z <= 6P/Y`, `P^2 <= Y4`, `T^4 LA <= c0 Y74` and `Y74 Y4 = Y^2` the
square of `K T^2 Y z^2` times `3Y - Y/2` is at most `3240 K^2 c0 P^2 Y / LA`. PROVED. -/
theorem route1129_523_size_algebra {K T Y z P LA c0 Y74 Y4 : ℝ}
    (hY : 0 < Y) (hz0 : 0 ≤ z) (hz : z ≤ 6 * P / Y) (hP : P ^ 2 ≤ Y4)
    (hc0 : 0 ≤ c0) (hY74 : 0 ≤ Y74) (_hT : 0 ≤ T)
    (hTL : T ^ 4 * LA ≤ c0 * Y74) (hYY : Y74 * Y4 = Y ^ 2) (hLA : 0 < LA) :
    (K * T ^ 2 * Y * z ^ 2) ^ 2 * (3 * Y - Y / 2) ≤ 3240 * K ^ 2 * c0 * P ^ 2 * Y * LA⁻¹ := by
  have hz2 : z ^ 2 ≤ 36 * P ^ 2 / Y ^ 2 := by
    have := pow_le_pow_left₀ hz0 hz 2
    rwa [div_pow, mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num] at this
  have hz4 : z ^ 4 ≤ 1296 * (P ^ 2 * Y4) / Y ^ 4 := by
    have h := pow_le_pow_left₀ (sq_nonneg z) hz2 2
    have e : (36 * P ^ 2 / Y ^ 2) ^ 2 = 1296 * (P ^ 2 * P ^ 2) / Y ^ 4 := by
      field_simp; ring
    have h3 : 1296 * (P ^ 2 * P ^ 2) / Y ^ 4 ≤ 1296 * (P ^ 2 * Y4) / Y ^ 4 := by
      gcongr
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := e
      _ ≤ _ := h3
  have hT4 : T ^ 4 ≤ c0 * Y74 / LA := by
    rw [le_div_iff₀ hLA]; exact hTL
  have hY4 : 0 ≤ Y4 := le_trans (sq_nonneg P) hP
  have hA : 0 ≤ 5 / 2 * K ^ 2 * Y ^ 3 := by positivity
  have hB : 0 ≤ 1296 * (P ^ 2 * Y4) / Y ^ 4 := by positivity
  calc (K * T ^ 2 * Y * z ^ 2) ^ 2 * (3 * Y - Y / 2)
      = (5 / 2 * K ^ 2 * Y ^ 3) * (T ^ 4 * z ^ 4) := by ring
    _ ≤ (5 / 2 * K ^ 2 * Y ^ 3) * ((c0 * Y74 / LA) * (1296 * (P ^ 2 * Y4) / Y ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul hT4 hz4 (by positivity) (by positivity)
    _ = 3240 * K ^ 2 * c0 * P ^ 2 * (Y74 * Y4) * LA⁻¹ / Y := by
        field_simp; ring
    _ = 3240 * K ^ 2 * c0 * P ^ 2 * Y * LA⁻¹ := by
        rw [hYY]; field_simp


/-- P0069 page 43, Lemma 29 with the divisor bound of page 53: at `Re s = 1/2` the Dirichlet
polynomial of the rescaled raw weight is `O(Y^(1/2))`, with the explicit constant
`4 (|v|/c)(1 + 18 + 18^2 + 18^3)`. PROVED. -/
theorem route1129_523_G_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    {x : ℝ} (hY2 : 2 ≤ x ^ (11 / 20 + ε)) (q : ℕ) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q s‖ ≤
      4 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3)) * (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) := by
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY0 : (0 : ℝ) < Y := by linarith
  set B : ℝ := |v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3) with hB
  have hB0 : (0 : ℝ) ≤ B := by rw [hB]; positivity
  have hcoef : ∀ m ∈ rightInterval ε x,
      ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ)‖ ≤ B := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    have hmY : (m : ℝ) ≤ 2 * Y := by
      have h2 := (Finset.mem_Ioc.mp hm).2
      have h3 : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h2
      have h4 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      linarith
    have hraw := upper_raw_abs_le hε8 hY2 (by omega) hmY
    have hD0 : (0 : ℝ) < D x m := lt_of_lt_of_le hc (hDc x m)
    have hlam : |v / D x m| ≤ |v| / c := by
      rw [abs_div, abs_of_pos hD0]
      exact div_le_div_of_nonneg_left (abs_nonneg v) hc (hDc x m)
    have hdef : upperNormCoeff ε (fun x m => v / D x m) x m =
        (v / D x m) * upperRawWeight ε Y m := by
      unfold upperNormCoeff
      rw [if_pos ⟨hY2, hm⟩]
    rw [hdef, Complex.norm_real, Real.norm_eq_abs, abs_mul, hB]
    exact mul_le_mul hlam hraw (abs_nonneg _) (by positivity)
  have hterm : ∀ m ∈ rightInterval ε x,
      ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖ ≤
        B * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hnorm : ‖(m : ℂ) ^ s‖ = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmpos, hs]
    have hmp : (0 : ℝ) < (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hmpos _
    have hχ : ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    rw [norm_div, norm_mul, hnorm]
    calc ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ)‖ *
          ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ / (m : ℝ) ^ (1 / 2 : ℝ)
        ≤ B * 1 / (m : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul (hcoef m hm) hχ (norm_nonneg _) hB0) hmp.le
      _ = B * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [mul_one, div_eq_mul_inv]
  have hsum : ∑ m ∈ rightInterval ε x, ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 4 * Y ^ (1 / 2 : ℝ) := by
    have hY2' : (2 : ℝ) ≤ Y := hY2
    have hYh : (0 : ℝ) < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have hstep : ∀ m ∈ rightInterval ε x,
        ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 2 * (Y ^ (1 / 2 : ℝ))⁻¹ := by
      intro m hm
      have hmY : Y / 2 ≤ (m : ℝ) := by
        have h1 := (Finset.mem_Ioc.mp hm).1
        have h2 : Y - 1 < (⌊Y⌋₊ : ℝ) := Nat.sub_one_lt_floor Y
        have h3 : (⌊Y⌋₊ : ℝ) < (m : ℝ) := by exact_mod_cast h1
        linarith
      have hmp : (0 : ℝ) < (m : ℝ) := by linarith
      have hge : (Y / 2) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hmY (by norm_num)
      have hge2 : (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≤ (Y / 2) ^ (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ 2 * Y) ^ (1 / 2 : ℝ) by
          rw [Real.mul_rpow (by norm_num) hY0.le, ← Real.rpow_natCast, ← Real.rpow_mul
            (by norm_num : (0:ℝ) ≤ 1/2)]
          norm_num]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by positivity
      have hmp2 : (0 : ℝ) < (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hmp _
      have : ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (((1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)))⁻¹ :=
        (inv_le_inv₀ hmp2 hpos2).mpr (le_trans hge2 hge)
      calc ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ ((1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ))⁻¹ := this
        _ = 2 * (Y ^ (1 / 2 : ℝ))⁻¹ := by
          rw [mul_inv]; norm_num
    have hcard : ((rightInterval ε x).card : ℝ) ≤ 2 * Y := by
      have h1 : (rightInterval ε x).card ≤ ⌊2 * Y⌋₊ := by
        unfold rightInterval
        rw [← hY, Nat.card_Ioc]
        omega
      have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      have h3 : ((rightInterval ε x).card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h1
      linarith
    calc ∑ m ∈ rightInterval ε x, ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹
        ≤ ∑ _m ∈ rightInterval ε x, 2 * (Y ^ (1 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hstep
      _ = ((rightInterval ε x).card : ℝ) * (2 * (Y ^ (1 / 2 : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Y) * (2 * (Y ^ (1 / 2 : ℝ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * Y ^ (1 / 2 : ℝ) := by
          have hsq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
            rw [← Real.rpow_add hY0]
            norm_num
          have hmul : Y * (Y ^ (1 / 2 : ℝ))⁻¹ = Y ^ (1 / 2 : ℝ) := by
            nth_rewrite 1 [← hsq]
            rw [mul_assoc, mul_inv_cancel₀ hYh.ne', mul_one]
          rw [show (2 * Y) * (2 * (Y ^ (1 / 2 : ℝ))⁻¹) = 4 * (Y * (Y ^ (1 / 2 : ℝ))⁻¹) by ring,
            hmul]
  unfold route1129G
  calc ‖∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖
      ≤ ∑ m ∈ rightInterval ε x,
          ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ rightInterval ε x, B * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = B * ∑ m ∈ rightInterval ε x, ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (4 * Y ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsum hB0
    _ = 4 * B * Y ^ (1 / 2 : ℝ) := by ring

/-- P0069 page 52 display 5.21. The pointwise contour error uses the explicit
threshold and coefficient constant. -/
theorem route1129_523_pointwise_at_threshold
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ x : ℝ, max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
            ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
                z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤
              max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 := by
  intro x hx q hq1 hqQ z hzl hzu y hy1 hy2
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  set B : ℝ := |v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3) with hB
  set T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0
  set bb : ℝ → ℕ → ℝ := upperNormCoeff ε (fun x m => v / D x m) with hbb
  have hB0 : (0 : ℝ) ≤ B := by rw [hB]; positivity
  have hK16 : 16 * B ≤ max (16 * B) (Real.exp 64) := le_max_left _ _
  -- x is large
  have hx64 : Real.exp 64 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx64
  have hx0 : (0 : ℝ) < x := by linarith
  have hx4 : (4 : ℝ) ≤ x := le_trans (by have := Real.add_one_le_exp 64; linarith) hx64
  have hL64 : (64 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx64
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hY0 : (0 : ℝ) < Y := by rw [hY]; positivity
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hY]; exact Real.one_le_rpow hx1 (by linarith)
  have hYh : (0 : ℝ) < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ Y := by
      rw [hY]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hT0pos : (0 : ℝ) < T0 := by rw [hT0]; exact Real.exp_pos _
  have hT01 : (1 : ℝ) ≤ T0 := by
    rw [hT0]; exact Real.one_le_exp (Real.rpow_nonneg hL0 _)
  -- z is positive, and the sieve bound gives the size of z
  have hq0 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hQ1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by
    have : (1 : ℕ) ≤ sieveQ ε x := le_trans hq1 hqQ
    exact_mod_cast this
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) hzl
  have hQ16 : (sieveQ ε x : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    unfold sieveQ
    have h0 : 0 ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
    refine le_trans (Nat.floor_le (by positivity)) ?_
    refine le_trans (half_le_self h0) ?_
    rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hZZ : (q : ℝ) * sieveQ ε x ≤ Y ^ (1 / 8 : ℝ) := by
    have h1 : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    calc (q : ℝ) * sieveQ ε x ≤ (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) :=
          mul_le_mul h1 le_rfl (Nat.cast_nonneg _) (le_trans (by norm_num : (0 : ℝ) ≤ 1) hQ1)
      _ ≤ Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) := by gcongr
      _ = Y ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hY0]; norm_num
  -- `12 T0 <= Y^(7/8)`
  have hY78 : (12 : ℝ) * T0 ≤ Y ^ (7 / 8 : ℝ) := by
    have hlog : Real.log 12 ≤ 11 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
      linarith
    have ht3 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 8 := by
      have ht : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x := by
        rw [← Real.rpow_natCast (Real.log x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hL0]
        norm_num
      have ht0 : (0 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
      have ht4 : (4 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := by
        by_contra h
        have hlt : Real.log x ^ (1 / 3 : ℝ) < 4 := lt_of_not_ge h
        have hp := pow_lt_pow_left₀ hlt ht0 (by norm_num : (3 : ℕ) ≠ 0)
        rw [ht] at hp
        norm_num at hp
        linarith
      have ht2 : (8 : ℝ) ≤ (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left ht2 ht0, ht]
    have hexp : Real.log x ^ (1 / 3 : ℝ) + Real.log 12 ≤
        (7 / 8 : ℝ) * ((11 / 20 + ε) * Real.log x) := by
      nlinarith [ht3, hlog, hL64, hε, hL0]
    have hYeq : Y ^ (7 / 8 : ℝ) =
        Real.exp ((7 / 8 : ℝ) * ((11 / 20 + ε) * Real.log x)) := by
      rw [Real.rpow_def_of_pos hY0,
        show Real.log Y = (11 / 20 + ε) * Real.log x by rw [hY, Real.log_rpow hx0]]
      ring
    calc (12 : ℝ) * T0 = Real.exp (Real.log 12) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
          rw [hT0, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
      _ = Real.exp (Real.log 12 + Real.log x ^ (1 / 3 : ℝ)) := by rw [← Real.exp_add]
      _ ≤ Real.exp ((7 / 8 : ℝ) * ((11 / 20 + ε) * Real.log x)) :=
          Real.exp_le_exp.2 (by linarith [hexp])
      _ = Y ^ (7 / 8 : ℝ) := by rw [hYeq]
  have hzlt : z ≤ 6 * Y ^ (-7 / 8 : ℝ) := by
    calc z ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) / Y := by
          have h := hzu
          push_cast at h
          exact h
      _ ≤ 6 * Y ^ (1 / 8 : ℝ) / Y := by
          have h1 : 6 * (q : ℝ) * (sieveQ ε x : ℝ) ≤ 6 * Y ^ (1 / 8 : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hZZ (by norm_num : (0 : ℝ) ≤ 6)
            calc 6 * (q : ℝ) * (sieveQ ε x : ℝ) = 6 * ((q : ℝ) * (sieveQ ε x : ℝ)) := by ring
              _ ≤ 6 * Y ^ (1 / 8 : ℝ) := h
          exact div_le_div_of_nonneg_right h1 hY0.le
      _ = 6 * Y ^ (-7 / 8 : ℝ) := by
          have h : Y ^ (1 / 8 : ℝ) / Y = Y ^ (-7 / 8 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one Y]
            rw [← Real.rpow_sub hY0]
            norm_num
          rw [show 6 * Y ^ (1 / 8 : ℝ) / Y = 6 * (Y ^ (1 / 8 : ℝ) / Y) by ring, h]
  have hsz : (2 : ℝ) * T0 * z ≤ 1 := by
    have hYp : (0 : ℝ) < Y ^ (-7 / 8 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have hkey : Y ^ (7 / 8 : ℝ) * Y ^ (-7 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hY0]
      norm_num
    have h3 : 12 * T0 * Y ^ (-7 / 8 : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hY78 hYp.le
      rw [hkey] at h
      calc 12 * T0 * Y ^ (-7 / 8 : ℝ) = (12 * T0) * Y ^ (-7 / 8 : ℝ) := by ring
        _ ≤ 1 := h
    have h5 : (2 : ℝ) * T0 * z ≤ 2 * T0 * (6 * Y ^ (-7 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hzlt (by positivity)
    have h6 : (2 : ℝ) * T0 * (6 * Y ^ (-7 / 8 : ℝ)) = 12 * T0 * Y ^ (-7 / 8 : ℝ) := by ring
    linarith [h5, h6, h3]
  -- the two integrands
  set F : ℝ → ℂ := fun t => route1129G ε bb x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
      ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I) with hF
  set F2 : ℝ → ℂ := fun t => route1129G ε bb x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hF2
  have hWeq : route1129W ε bb x q y z = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F t :=
    rfl
  have hHeq : route1129H ε bb x q y = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F2 t :=
    rfl
  -- continuity of the integrands
  have hscont : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    route1129_523_half_line_continuous
  have hy0 : (0 : ℝ) < y := by linarith
  have hyz0 : (0 : ℝ) < y + y * z := by nlinarith
  have hAcont : Continuous (fun t : ℝ => (((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    Continuous.const_cpow hscont (Or.inl (by exact_mod_cast hyz0.ne'))
  have hBcontC : Continuous (fun t : ℝ => (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    Continuous.const_cpow hscont (Or.inl (by exact_mod_cast hy0.ne'))
  have hGcont : Continuous (fun t : ℝ => route1129G ε bb x q ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    route1129_523G_half_line_continuous ε bb x q
  have hFcont : Continuous F := by
    rw [hF]
    exact (hGcont.mul (hAcont.sub hBcontC)).div hscont
      (fun t => route1129_523_half_line_ne_zero t)
  have hF2cont : Continuous F2 := by
    rw [hF2]
    exact hGcont.mul hBcontC
  have hFint : IntervalIntegrable F volume (-T0) T0 := hFcont.intervalIntegrable (-T0) T0
  have hF2int : IntervalIntegrable (fun t : ℝ => (z : ℂ) * F2 t) volume (-T0) T0 :=
    (hF2cont.const_mul (z : ℂ)).intervalIntegrable (-T0) T0
  -- the difference as one integral
  have hsplit : route1129W ε bb x q y z - z * route1129H ε bb x q y
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t) := by
    rw [hWeq, hHeq, intervalIntegral.integral_sub hFint hF2int,
      intervalIntegral.integral_const_mul]
    ring
  rw [hsplit]
  -- the pointwise size of the integrand
  have hbrk : ∀ t ∈ Set.uIcc (-T0) T0,
      ‖F t - (z : ℂ) * F2 t‖ ≤ 48 * B * Y * T0 * z ^ 2 := by
    intro t ht
    have htT : |t| ≤ T0 := by
      rw [Set.uIcc_of_le (by linarith : -T0 ≤ T0)] at ht
      exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hsd
    have hsne : s ≠ 0 := route1129_523_half_line_ne_zero t
    have hsn : ‖s‖ ≤ 2 * T0 := by
      have h1 : ‖s‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := by
        rw [hsd]; exact norm_add_le _ _
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h3 : ‖(t : ℂ) * I‖ = |t| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      rw [h2, h3] at h1
      linarith
    have hsn12 : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
      have h2 : s.re = 1 / 2 := by
        rw [hsd]; norm_num
      linarith
    have hszs : ‖s‖ * z ≤ 1 := by
      have h1 : ‖s‖ * z ≤ (2 * T0) * z := mul_le_mul_of_nonneg_right hsn hz0.le
      have h2 : (2 : ℝ) * T0 * z = 2 * T0 * z := rfl
      linarith [hsz]
    have hB0n : ‖(y : ℂ) ^ s‖ = y ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have hsr : s.re = 1 / 2 := by
        rw [hsd]
        norm_num
      rw [hsr]
    have hA : ((y + y * z : ℝ) : ℂ) ^ s = (y : ℂ) ^ s * (((1 + z : ℝ)) : ℂ) ^ s := by
      have hmul : ((y + y * z : ℝ) : ℂ) = (y : ℂ) * (((1 + z : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.mul_cpow_ofReal_nonneg hy0.le (by linarith)]
    have hfac : (((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s - (z : ℂ) * (y : ℂ) ^ s =
        (y : ℂ) ^ s * (((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)) := by
      rw [hA]
      field_simp
    have h1 : F t - (z : ℂ) * F2 t = route1129G ε bb x q s *
        ((((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s - (z : ℂ) * (y : ℂ) ^ s) := by
      simp only [hF, hF2, hsd]
      field_simp
    have heq : F t - (z : ℂ) * F2 t = route1129G ε bb x q s *
        ((y : ℂ) ^ s * (((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ))) := by
      rw [h1, hfac]
    have hnormeq : ‖F t - (z : ℂ) * F2 t‖ = ‖route1129G ε bb x q s‖ *
        ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ * y ^ (1 / 2 : ℝ) := by
      rw [heq, norm_mul, norm_mul, hB0n]
      ring
    rw [hnormeq]
    have hcp := route1129_523_cpow_sub_one_div_sub_le (s := s) (z := z) hsn12 hz0.le hszs
    have hGb := route1129_523_G_bound hε hε8 v hc hDc hY2 q s (by rw [hsd]; norm_num)
    have hyh : y ^ (1 / 2 : ℝ) ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      have h1 : y ^ (1 / 2 : ℝ) ≤ (4 * Y) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hy0.le (by linarith) (by norm_num)
      have h2 : (4 * Y) ^ (1 / 2 : ℝ) = 2 * Y ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hY0.le, ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hK1 : ‖route1129G ε bb x q s‖ ≤ 4 * B * Y ^ (1 / 2 : ℝ) := by
      rw [hB, hY]
      simpa only [hbb] using hGb
    have hmul2 : ‖route1129G ε bb x q s‖ *
        ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤
        24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2 := by
      have hcp2 : ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤ 3 * (2 * T0) * z ^ 2 := by
        have h1 : 3 * ‖s‖ * z ^ 2 ≤ 3 * (2 * T0) * z ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
          linarith
        linarith
      calc ‖route1129G ε bb x q s‖ * ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖
          ≤ (4 * B * Y ^ (1 / 2 : ℝ)) * (3 * (2 * T0) * z ^ 2) :=
            mul_le_mul hK1 hcp2 (norm_nonneg _) (by positivity)
        _ = 24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2 := by ring
    calc ‖route1129G ε bb x q s‖ *
          ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ * y ^ (1 / 2 : ℝ)
        ≤ (24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2) * y ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul2 (Real.rpow_nonneg hy0.le _)
      _ ≤ (24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2) * (2 * Y ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hyh (by positivity)
      _ = 48 * B * Y * T0 * z ^ 2 := by
          have hsq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
            rw [← Real.rpow_add hY0]
            norm_num
          calc (24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2) * (2 * Y ^ (1 / 2 : ℝ))
              = 48 * B * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) * T0 * z ^ 2 := by ring
            _ = 48 * B * Y * T0 * z ^ 2 := by rw [hsq]
  -- assemble
  have hlen : |T0 - -T0| = 2 * T0 := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T0 - -T0)]
    ring
  have hcst : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 / 6 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [show ((2 * Real.pi : ℝ))⁻¹ = 1 / (2 * Real.pi) by ring]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hInt : ‖∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t)‖ ≤ (48 * B * Y * T0 * z ^ 2) * (2 * T0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T0) (b := T0) (C := 48 * B * Y * T0 * z ^ 2)
      (fun t ht => hbrk t (Set.uIoc_subset_uIcc ht))
    rw [hlen] at h
    exact h
  calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t)‖
      = ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
          ‖∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t)‖ := norm_mul _ _
    _ ≤ (1 / 6) * ((48 * B * Y * T0 * z ^ 2) * (2 * T0)) := by
        apply mul_le_mul hcst hInt (norm_nonneg _) (by norm_num)
    _ = 16 * B * Y * T0 ^ 2 * z ^ 2 := by ring
    _ ≤ max (16 * B) (Real.exp 64) * T0 ^ 2 * Y * z ^ 2 := by
        have h1 : 16 * B ≤ max (16 * B) (Real.exp 64) := le_max_left _ _
        have h2 : (0 : ℝ) ≤ T0 ^ 2 * Y * z ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 h2]
    _ = max (16 * B) (Real.exp 64) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 *
          x ^ (11 / 20 + ε) * z ^ 2 := by rw [hT0, hY]


/-- P0069 page 52 display 5.21, "The proof of (4.4) yields", the pointwise form behind display
5.23: for `y` in `[Y/2, 3Y]` the difference `W(y, z) - z H(y)` is at most `K T0^2 Y z^2` in norm,
`T0 = exp(L^(1/3))`. The bracket `((1+z)^s - 1)/s - z` is `O(|s| z^2)` by
`route1129_523_cpow_sub_one_div_sub_le`, `|G(1/2 + it)|` is bounded by `route1129_523_G_bound`,
`|y^s| = y^(1/2)`, and the segment has length `2 T0`. PROVED. -/
theorem route1129_523_pointwise_proved
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∃ K : ℝ, ∀ x : ℝ, K ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
            ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
                z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤
              K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 := by
  exact ⟨max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64),
    route1129_523_pointwise_at_threshold hε hε8 v hc hDc⟩

/-- P0069 page 52 display 5.23, the last step, the size comparison: the square of the
pointwise bound `K T0^2 Y z^2` times the length `3Y - Y/2` of the range of `y` is at most
`C (qQ)^2 Y L^(-A)`. With `z <= 6qQ/Y` the left side is at most
`3240 K^2 T0^4 (qQ)^4 / Y`, and `(qQ)^2 <= Q^4 <= Y^(1/4)` by the definition of `sieveQ`,
page 3, while `T0^4 = exp(4 L^(1/3)) <= x^(2/5)` once `L >= 64` and
`L^A <= (2A)^A x^(1/2)`, and `x^(9/10) <= Y^(7/4)`. The constant is
`max (3240 K^2 (2A)^A) (exp 64)`. PROVED. -/
theorem route1129_523_size
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (K : ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2) ^ 2 *
              (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  refine ⟨max (3240 * K ^ 2 * (2 * A) ^ A) (Real.exp 64), fun x hx q hq1 hqQ z hzl hzu => ?_⟩
  have hx64 : Real.exp 64 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx64
  have hx0 : (0 : ℝ) < x := by linarith
  have hL64 : (64 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx64
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hY0 : (0 : ℝ) < Y := by linarith
  -- the size of Q
  have hQ : (sieveQ ε x : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    unfold sieveQ
    have h0 : 0 ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
    refine le_trans (Nat.floor_le (by positivity)) ?_
    refine le_trans (half_le_self h0) ?_
    rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hY16 : (0 : ℝ) ≤ Y ^ (1 / 16 : ℝ) := Real.rpow_nonneg hY0.le _
  have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hqQ' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
  have hP0 : (0 : ℝ) ≤ (q : ℝ) * sieveQ ε x := mul_nonneg hq0 hQ0
  have hPle : (q : ℝ) * sieveQ ε x ≤ (Y ^ (1 / 16 : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_trans hqQ' hQ) hQ hQ0 hY16
  have hP2 : ((q : ℝ) * sieveQ ε x) ^ 2 ≤ Y ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hP0 hPle 2
    have e : ((Y ^ (1 / 16 : ℝ)) ^ 2) ^ 2 = Y ^ (1 / 4 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    rwa [e] at h
  have hYY : Y ^ (7 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y ^ 2 := by
    rw [← Real.rpow_add hY0, show (7 / 4 : ℝ) + 1 / 4 = 2 by norm_num, Real.rpow_two]
  -- the size of T0
  set t : ℝ := Real.log x ^ (1 / 3 : ℝ) with htdef
  have ht0 : 0 ≤ t := Real.rpow_nonneg hL0 _
  have ht3 : t ^ 3 = Real.log x := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have ht4 : 4 ≤ t := by
    by_contra h
    have h' : t < 4 := lt_of_not_ge h
    have := pow_lt_pow_left₀ h' ht0 (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have h4t : 4 * t ≤ Real.log x * (2 / 5) := by
    have : 0 ≤ t * (t ^ 2 - 16) := mul_nonneg ht0 (by nlinarith)
    nlinarith
  have hT4 : Real.exp t ^ 4 ≤ x ^ (2 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    exact h4t
  have hδ : (0 : ℝ) < 1 / (2 * A) := by positivity
  have hLA : Real.log x ^ A ≤ (2 * A) ^ A * x ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div hx0.le hδ
    have e1 : x ^ (1 / (2 * A)) / (1 / (2 * A)) = 2 * A * x ^ (1 / (2 * A)) := by
      field_simp
    rw [e1] at h1
    have h2 := Real.rpow_le_rpow hL0 h1 hA.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
      show 1 / (2 * A) * A = 1 / 2 by field_simp] at h2
    exact h2
  have hLApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos _
  have hc0 : (0 : ℝ) ≤ (2 * A) ^ A := Real.rpow_nonneg (by positivity) _
  have hxY : x ^ (2 / 5 : ℝ) * x ^ (1 / 2 : ℝ) ≤ Y ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hx0, hYdef, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have hTL : Real.exp t ^ 4 * Real.log x ^ A ≤ (2 * A) ^ A * Y ^ (7 / 4 : ℝ) := by
    calc Real.exp t ^ 4 * Real.log x ^ A
        ≤ x ^ (2 / 5 : ℝ) * ((2 * A) ^ A * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul hT4 hLA hLApos.le (Real.rpow_nonneg hx0.le _)
      _ = (2 * A) ^ A * (x ^ (2 / 5 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxY hc0
  have hz0 : 0 ≤ z := le_trans (by positivity) hzl
  have hzu' : z ≤ 6 * ((q : ℝ) * sieveQ ε x) / Y := by
    rw [← mul_assoc]; exact hzu
  have hmain := route1129_523_size_algebra (K := K) hY0 hz0 hzu' hP2 hc0
    (Real.rpow_nonneg hY0.le _) (Real.exp_pos t).le hTL hYY hLApos
  rw [Real.rpow_neg hL0]
  refine le_trans hmain ?_
  have hC : 3240 * K ^ 2 * (2 * A) ^ A ≤ max (3240 * K ^ 2 * (2 * A) ^ A) (Real.exp 64) :=
    le_max_left _ _
  have hnn : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * (Real.log x ^ A)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hC hnn]


/-- P0069 page 52 display 5.23 from the three pieces above: the mean square over `y` of
`W(y, z) - z H(y)` is at most `C (qQ)^2 Y L^(-A)`, with integrability. The integral of the square
is at most the square of the pointwise bound times the length of the range, and integrability
comes from continuity on the compact range inside the positive reals. No sorry of its own; the pointwise
bound is `route1129_523_pointwise_proved`. Same statement as `route1129_leaf_523`. -/
theorem route1129_523_assembly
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
  intro A hA
  obtain ⟨K, hK⟩ := route1129_523_pointwise_proved hε hε8 v hc hDc
  obtain ⟨C1, hC1⟩ := route1129_523_size hε hε8 K A hA
  refine ⟨max C1 (max K 1), fun x hx q hq1 hqQ z hzl hzu => ?_⟩
  have hxC1 : C1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : K ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := le_trans (by positivity) hzl
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  set f : ℝ → ℝ := fun y =>
    ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
      z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 with hf
  obtain ⟨hWc, hHc⟩ := route1129_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz0
  have hsub : Set.uIcc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have := hy.1
    show (0 : ℝ) < y
    linarith
  have hcont : ContinuousOn f (Set.uIcc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) :=
    (((hWc.sub (continuousOn_const.mul hHc)).norm).pow 2).mono hsub
  have hint : IntervalIntegrable f volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) :=
    hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  set M : ℝ := K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 with hM
  have hpt : ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)), f y ≤ M ^ 2 := by
    intro y hy
    have h := hK x hxK q hq1 hqQ z hzl hzu y hy.1 hy.2
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hmono := intervalIntegral.integral_mono_on hab hint
    (intervalIntegrable_const (c := M ^ 2)) hpt
  have hconst : ∫ _y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), M ^ 2 =
      M ^ 2 * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsize := hC1 x hxC1 q hq1 hqQ z hzl hzu
  have hCle : C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max C1 (max K 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    have h1 : C1 ≤ max C1 (max K 1) := le_max_left _ _
    have h2 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  calc ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), f y
      ≤ ∫ _y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), M ^ 2 := hmono
    _ = M ^ 2 * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := hconst
    _ ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hsize
    _ ≤ _ := hCle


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
  -- h1 gives |E| ≤ C1 * q^(1/2) * L^(-2A) and the non-principal mean-square bound
  --   ∑_{χ ∈ (univ \ E).erase 1} ∫ ‖window sum‖² ≤ C1 * (qQ)² * Y * L^(-A)
  -- (for non-principal χ, δχ = 0, so 0 * route1129W = 0 and the integrands match exactly).
  -- The target sums over ALL χ ∈ univ \ E. The only term h1 does not cover is the principal
  -- character χ = 1:
  --   ∫ ‖window sum(1) - route1129W‖² ≤ C_principal * (qQ)² * Y * L^(-A),
  -- which is route1129_leaf_518_principal's integral conjunct. That leaf is itself `sorry`'d in
  -- Route1129Leaf518Principal.lean (a HARD leaf importing this file), so it is unavailable here;
  -- see the BLOCKED note in PROGRESS.md. Everything else below is proved.
  set M := max C1 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hC1M : C1 ≤ M := le_max_left _ _
  refine ⟨2 * M, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hcard, hms⟩ := h1 x (by linarith) q hq hqQ
  have hcard' : ((E A x q).card : ℝ) ≤ 2 * M * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    calc
      ((E A x q).card : ℝ) ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard
      _ ≤ M * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
        have hP : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
          have hP1 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [Nat.zero_le q]) _
          have hP2 : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg (Real.log_nonneg (by linarith [hx1])) _
          exact mul_nonneg hP1 hP2
        nlinarith [hC1M]
      _ ≤ 2 * M * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
        have hP : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
          have hP1 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [Nat.zero_le q]) _
          have hP2 : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg (Real.log_nonneg (by linarith [hx1])) _
          exact mul_nonneg hP1 hP2
        nlinarith [hM1]
  refine ⟨hcard', fun z hz1 hz2 => ⟨?_, ?_⟩⟩
  · -- Interval integrability of the integrand for every character χ, including χ = 1.
    -- `leaf_lemma29_integrable` is PROVED (Lemma29PerronCore): the window sum is a step function
    -- and route1129W is continuous in y on [Y/2, 3Y]; its W is spelled out exactly like route1129W.
    intro χ
    have hz0 : 0 ≤ z := by
      have h₁ : 0 ≤ (q : ℝ) := by positivity
      have h₂ : 0 ≤ (sieveQ ε x : ℝ) := by positivity
      have h₃ : 0 < x ^ (11 / 20 + ε : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h₄ : 0 ≤ (q : ℝ) * (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) := by
        apply div_nonneg
        · nlinarith [h₁, h₂]
        · positivity
      linarith [hz1]
    have hinteg := LeanLab.BHP1997.DQLeaf518Split.leaf_lemma29_integrable
      (upperNormCoeff ε (fun x m => v / D x m)) ε x hx1 q χ z hz0
    simpa only [route1129W, route1129G] using hinteg
  · -- Mean-square sum over all χ ∈ univ \ E. Non-principal characters are bounded by hms.
    -- The principal character χ = 1 requires route1129_leaf_518_principal, whose integral bound is
    -- itself `sorry` in Route1129Leaf518Principal.lean and cannot be used here, so this sum stays open.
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
  exact route1129_523_assembly hε hε8 v hc hDc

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
  intro A hA
  obtain ⟨C, hC⟩ :=
    route1129_leaf_522_bound h4 h9 hε hε8 v hc hDc hDLip hDpre A hA
  refine ⟨C, fun x hx q hq hqQ z hzl hzu => ⟨?_, ?_⟩⟩
  · simpa only [route1129H, route1129G] using
      route1129_leaf_522_integrable (D := D) (c := c) hε hε8 v hc hDc x q hq hqQ z hzl hzu
  · simpa only [route1129H, route1129G] using hC x hx q hq hqQ z hzl hzu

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

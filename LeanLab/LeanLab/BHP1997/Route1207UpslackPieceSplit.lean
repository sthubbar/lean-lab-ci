/-
Burst burst-20261207, session S2, unit S2-01, BHP1997, route step
`UpperShortC165Leaves.upper_normalized_raw_conditions_slack`.
P0069 Baker Harman Pintz 1997, page 53, with Lemma 34 on pages 49 and 50, Lemma 33 on page 48,
Lemma 29 on pages 43 and 44, and displays 5.1 and 5.2 on page 43.

The route of the slack target runs through `upslack_route`, and below it through the four open
HARD leaves `upslack_piece_g_mean_square`, `upslack_piece_h_mean_square`,
`upslack_piece_j_mean_square` and `upslack_piece_kept_mean_square` of Prep1121UpslackLemma29.
Each of them is the paper's two step argument, display 5.1 for one piece of b1 by Lemma 34 or
Lemma 33, then Lemma 29 applied to the characters of F = E_q^c minus the principal character,
where the delta chi term is zero.

Display 5.1 for each piece is already on main in a split form: `l34s_lemma34_51` of
Prep1122Lemma34Split51 for a coefficient of the shape `b_m = sum over n l = m of a_n psi(l, Y^c1)`,
and `upK_kept_51` of Prep1122KeptBoxes for the kept part of k_m. What was missing is the wiring of
5.1 to the mean square over F. This file supplies it.

`route1207_lemma29_nonprincipal` sums the verified per-character estimate from
`S64LowExcCharNP.leaf_char_nonprincipal_of_leaves`. Display 5.1 bounds the
sum of the Perron moments. The number of characters and the lower bound for
the sieve modulus control the summed error.
PROVED here: the combination `route1207_piece_of_51` of 5.1 with Lemma 29 into the exact shape of
the four pieces, the divisor bounds of the four pieces, the identities of `g_m`, `h_m` and `j_m` as
sums `sum a_n psi(l, Y^c1)` of Lemma 34 form, the last by a reindexing over the product `p1 p2`, and the four assemblies `route1207_piece_g_split`, `route1207_piece_h_split`,
`route1207_piece_j_split`, `route1207_piece_kept_split`, each with the statement of the original
leaf by `type_of%`, and the two wired twins `route1207_raw_nonprincipal_wired` and
`route1207_nonprincipal_mean_square_wired` of the consumers in Prep1121UpslackLemma29.
The four concrete display 5.1 estimates remain inputs to the piece assemblies.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackLemma29
import LeanLab.BHP1997.Prep1121LowExcLemma29
import LeanLab.BHP1997.Prep1122Lemma34Split51
import LeanLab.BHP1997.Prep1122KeptBoxes

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 pages 43 and 44, Lemma 29 over F, the characters off the principal one, where
delta chi is zero. MEDIUM. The divisor bound 3.1 and display 5.1 over F give the window mean square
at most (qQ)^2 Y L^(-A) for z in the range of 1.9. Cited: [30] Lemma 3.19 and [8] Lemma 2. The F
part of `DQLeaf518Split.leaf_lemma29` without 5.2. Proved twin of the per character step:
`S64LowExcCharNP.leaf_char_nonprincipal_of_leaves`. -/
theorem route1207_lemma29_nonprincipal
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hK, CP, hP⟩ := S64LowExcCharNP.leaf_char_nonprincipal_of_leaves b hε hb
  obtain ⟨CV, hV⟩ := h51 A hA A hA
  obtain ⟨CE, hE⟩ := Prep1121LowExc.leaf_error_arith hε A hA K hK
  let T := max CE (max (K * CV + 1) 2)
  let C := max (max CP CV) T
  refine ⟨C, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxP : CP ≤ x := (le_max_left CP CV).trans ((le_max_left _ _).trans hx)
  have hxV : CV ≤ x := (le_max_right CP CV).trans ((le_max_left _ _).trans hx)
  have hxE : CE ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx2 : 2 ≤ x :=
    (le_max_right (K * CV + 1) 2).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  let Y := x ^ (11 / 20 + ε)
  let P := (q : ℝ) * sieveQ ε x
  let L := Real.log x ^ (-A)
  let R := P ^ 2 * Y * L
  let e := K * Y * Y ^ (1 / 50 : ℝ)
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q
  let F := S.filter (· ≠ 1)
  let W := fun χ : DirichletCharacter ℂ q =>
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2
  let V := fun χ : DirichletCharacter ℂ q =>
    ∫ t in (-Y)..Y,
      ‖∑ m ∈ rightInterval ε x,
          (b x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((Y / P) ^ 2 + t ^ 2)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hP0 : 0 < P :=
    mul_pos (lt_of_lt_of_le zero_lt_one hq') (lt_of_lt_of_le zero_lt_one hQ')
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (sq_nonneg _) hY0.le) hL0
  have he0 : 0 ≤ e :=
    mul_nonneg (mul_nonneg hK hY0.le) (Real.rpow_nonneg hY0.le _)
  have hF : S.erase 1 = F := by
    ext χ
    simp [F, and_comm]
  change (∑ χ ∈ S.erase 1, W χ) ≤ C * P ^ 2 * Y * L
  rw [hF]
  have hPer (χ : DirichletCharacter ℂ q) (hχF : χ ∈ F) :
      W χ ≤ K * Y ^ 2 * V χ + e := by
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχF).2
    have hd : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
    simpa only [W, V, e, Y, P, hd, zero_mul, sub_zero] using hP x hxP q hq hqQ z hz1 hz2 χ hχ
  have hV' : (∑ χ ∈ F, V χ) ≤ CV * (Y / (Y / P) ^ 2) * L :=
    hV x hxV q hq hqQ
  have hVert := mul_le_mul_of_nonneg_left hV' (mul_nonneg hK (sq_nonneg Y))
  have hscale : K * Y ^ 2 * (CV * (Y / (Y / P) ^ 2) * L) = (K * CV) * R := by
    calc
      _ = K * CV * (Y ^ 2 * (Y / (Y / P) ^ 2)) * L := by ring
      _ = _ := by rw [Prep1121LowExc.y_sq_mul_div_T2_sq hY0 hP0]; dsimp [R]; ring
  rw [hscale] at hVert
  have hcard : ((F.card : ℕ) : ℝ) ≤ q :=
    le_trans (by exact_mod_cast Finset.card_le_univ F) (Prep1121LowExc.leaf_card_le q hq)
  have hError : ((F.card : ℕ) : ℝ) * e ≤ R :=
    (mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) he0).trans
      (hE x hxE q hq hqQ)
  have hC : K * CV + 1 ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  calc
    _ ≤ ∑ χ ∈ F, (K * Y ^ 2 * V χ + e) :=
      Finset.sum_le_sum fun χ hχ => hPer χ hχ
    _ = K * Y ^ 2 * (∑ χ ∈ F, V χ) + ((F.card : ℕ) : ℝ) * e := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * CV) * R + R := add_le_add hVert hError
    _ = (K * CV + 1) * R := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_right hC hR0
    _ = C * P ^ 2 * Y * L := by dsimp [R]; ring

/-- P0069 page 43 with page 3: display 5.1 over F with the set E, together with Lemma 29 over F,
gives the shape of the four piece leaves of `upslack_route`. The count of E comes from the same
display 5.1 as on page 19. PROVED from `route1207_lemma29_nonprincipal`. -/
theorem route1207_piece_of_51
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (h51 : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := h51
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA A hA
  obtain ⟨C2, hC2⟩ := route1207_lemma29_nonprincipal b hε hb E
    (fun A hA A' hA' => (hE A hA A' hA').imp
      fun C hC x hx q hq hqQ => (hC x hx q hq hqQ).2) A hA
  refine ⟨max (max C1 C2) 3, fun x hx q hq hqQ => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have h1x : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h2x : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h1M : C1 ≤ max (max C1 C2) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2M : C2 ≤ max (max C1 C2) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · refine le_trans (hC1 x h1x q hq hqQ).1 ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hL0 _)
  · refine le_trans (hC2 x h2x q hq hqQ z hz1 hz2) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2M (sq_nonneg _)) hY0) hLA

/-- Real absolute value of a finite sum of terms of absolute value at most one is at most the
number of terms. PROVED. -/
theorem route1207_abs_sum_le_card {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) : |∑ i ∈ S, f i| ≤ (S.card : ℝ) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have := Finset.sum_le_card_nsmul S (fun i => |f i|) 1 hf
  simpa using this

/-- The sifting indicator has absolute value at most one. PROVED. -/
theorem route1207_upperRough_abs (n : ℕ) (w : ℝ) : |upperRough n w| ≤ 1 := by
  rw [abs_of_nonneg (upperRough_nonneg _ _)]
  exact upperRough_le_one n w

/-- The number of distinct prime factors is at most the number of divisors. PROVED. -/
theorem route1207_omega_le_d (m : ℕ) : (m.primeFactors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact_mod_cast Finset.card_le_card
      (fun p hp => Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hm⟩)

/-- The prime factors of `m / p` are prime factors of `m` when `p` is one. PROVED. -/
theorem route1207_pf_div {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (m / p).primeFactors ⊆ m.primeFactors := by
  obtain ⟨_, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) hm0

/-- Divisor bound for g_m. PROVED. -/
theorem route1207_g_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |(fun (x : ℝ) (m : ℕ) => upperG ε (x ^ (11 / 20 + ε)) m) x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact route1207_upperRough_abs _ _

/-- Divisor bound for h_m, with exponent one. PROVED. -/
theorem route1207_h_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |(fun (x : ℝ) (m : ℕ) => upperH ε (x ^ (11 / 20 + ε)) m) x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  rw [Real.rpow_one, one_mul]
  show |upperH ε (x ^ (11 / 20 + ε)) k| ≤ _
  unfold upperH
  refine le_trans (route1207_abs_sum_le_card _ _
    (fun p _ => route1207_upperRough_abs _ _)) ?_
  exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) (route1207_omega_le_d k)

/-- Divisor bound for j_m, with exponent two. PROVED. -/
theorem route1207_j_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |(fun (x : ℝ) (m : ℕ) => upperJ ε (x ^ (11 / 20 + ε)) m) x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  rw [Real.rpow_two, one_mul]
  show |upperJ ε (x ^ (11 / 20 + ε)) k| ≤ _
  unfold upperJ
  have hω := route1207_omega_le_d k
  have hω0 : (0 : ℝ) ≤ (k.primeFactors.card : ℝ) := Nat.cast_nonneg _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ))
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (route1207_abs_sum_le_card _ _
      (fun p _ => route1207_upperRough_abs _ _)) ?_
    have : ((k / p1).primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card ≤
        k.primeFactors.card :=
      le_trans (Finset.card_filter_le _ _)
        (Finset.card_le_card (route1207_pf_div hp1'))
    exact_mod_cast this
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((k.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (k.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc hω0
      _ ≤ (k.divisors.card : ℝ) ^ 2 := by nlinarith

/-- Divisor bound for the kept part of k_m, with exponent three. PROVED. -/
theorem route1207_kept_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |(fun (x : ℝ) (m : ℕ) => upperKept ε (x ^ (11 / 20 + ε)) m) x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  have e3 : ((k.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) = ((k.divisors.card : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast Real.rpow_natCast ((k.divisors.card : ℕ) : ℝ) 3
  rw [e3, one_mul]
  show |upperKept ε (x ^ (11 / 20 + ε)) k| ≤ _
  unfold upperKept
  have hω := route1207_omega_le_d k
  have hω0 : (0 : ℝ) ≤ (k.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hinner : ∀ (p1 p2 : ℕ), p1 ∈ k.primeFactors → p2 ∈ (k / p1).primeFactors →
      ((k / p1 / p2).primeFactors.card : ℝ) ≤ (k.primeFactors.card : ℝ) := by
    intro p1 p2 hp1 hp2
    exact_mod_cast Finset.card_le_card
      ((route1207_pf_div hp2).trans (route1207_pf_div hp1))
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ) ^ 2)
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ))
      (fun p2 hp2 => ?_)) ?_
    · have hp2' := (Finset.mem_filter.mp hp2).1
      refine le_trans (route1207_abs_sum_le_card _ _ (fun p3 _ => ?_)) ?_
      · split_ifs
        · exact route1207_upperRough_abs _ _
        · simp
      · refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact hinner p1 p2 hp1' hp2'
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (((k / p1).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℝ)
          ≤ (k.primeFactors.card : ℝ) := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact_mod_cast Finset.card_le_card (route1207_pf_div hp1')
      calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) :=
            mul_le_mul_of_nonneg_right hc hω0
        _ = (k.primeFactors.card : ℝ) ^ 2 := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((k.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (k.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (k.divisors.card : ℝ) ^ 3 := by
          have : (k.primeFactors.card : ℝ) ^ 3 ≤ (k.divisors.card : ℝ) ^ 3 :=
            pow_le_pow_left₀ hω0 hω 3
          nlinarith

/-- The exponent bound of Lemma 34 on page 49 is nonnegative for eps at most 10^-8. PROVED. -/
theorem route1207_exp_nonneg {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
  norm_num at hε8 ⊢
  linarith

/-- P0069 page 53: g_m = psi(m, Y^c1) is the Lemma 34 coefficient `sum_{n l = m} a_n psi(l, Y^c1)`
with `a_n` the indicator of `n = 1`. PROVED. -/
theorem route1207_g_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperG ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  rw [Finset.sum_eq_single 1]
  · simp [upperG]
  · intro n _ hn
    simp [hn]
  · intro h1
    exfalso
    apply h1
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd k, hk0⟩, ?_⟩
    have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x ^ (11 / 20 + ε))
      (route1207_exp_nonneg hε8)
    simpa using this

/-- P0069 page 53: h_m is the Lemma 34 coefficient with `a_n` the indicator of the primes
`Y^c1 <= n < Y^c4`; such `n` are below the cutoff `Y^(1/2 + theta2/4 - 2 eps)` of Lemma 34. PROVED. -/
theorem route1207_h_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperH ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
            (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have hc : upperC4 ε ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    unfold upperC4
    norm_num at hε8 ⊢
    linarith
  have hpow : (x ^ (11 / 20 + ε)) ^ upperC4 ε ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hc
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  unfold upperH
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpp, hpk, hk0'⟩, hlo, hhi⟩
    exact ⟨⟨⟨hpk, hk0'⟩, le_trans hhi.le hpow⟩, hpp, hlo, hhi⟩
  · rintro ⟨⟨⟨hpk, hk0'⟩, _⟩, hpp, hlo, hhi⟩
    exact ⟨⟨hpp, hpk, hk0'⟩, hlo, hhi⟩

/-- P0069 page 53 with Lemma 34 on page 49: j_m is the Lemma 34 coefficient
`sum_{n l = m} a_n psi(l, Y^c1)` for `a_n` the number of ways to write `n = p1 p2` with
`Y^c1 <= p2 < p1 < Y^c4`, so that `n < Y^(2 c4) = Y^(1/2 + theta2/4 - 2 eps)`. A reindexing of a
double sum over primes by the product, with `p1 p2 | m` equivalent to `p1 | m` and `p2 | m / p1`.
PROVED. -/
theorem route1207_j_convolution {ε : ℝ} (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperJ ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (∑ p1 ∈ n.primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          if (n / p1).Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ ((n / p1 : ℕ) : ℝ) ∧
              ((n / p1 : ℕ) : ℝ) < (p1 : ℝ) then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  generalize x ^ (11 / 20 + ε) = Y at hx ⊢
  have hY0 : 0 < Y := by linarith
  have hbd : Y ^ upperC4 ε * Y ^ upperC4 ε =
      Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    rw [← Real.rpow_add hY0]
    congr 1
    unfold upperC4
    ring
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  simp only [← Finset.sum_filter]
  symm
  refine Eq.trans (Finset.sum_comm'
    (t' := k.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε))
    (s' := fun p1 => ((k / p1).primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).image (fun p2 => p1 * p2))
    ?_) ?_
  · intro n p1
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hnk, _⟩, hnb⟩, ⟨⟨hp1, hp1n, hn0⟩, hlo1, hhi1⟩, hpp, hlo2, hhi2⟩
      have hp1k : p1 ∣ k := hp1n.trans hnk
      have hmul : p1 * (n / p1) = n := Nat.mul_div_cancel' hp1n
      refine ⟨⟨n / p1, ⟨⟨hpp, ?_, ?_⟩, hlo2, hhi2⟩, hmul⟩, ⟨hp1, hp1k, hk0⟩, hlo1, hhi1⟩
      · refine Nat.dvd_div_of_mul_dvd ?_
        rw [hmul]; exact hnk
      · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hp1k) hp1.pos).ne'
    · rintro ⟨⟨p2, ⟨⟨hpp, hp2d, hkp⟩, hlo2, hhi2⟩, rfl⟩, ⟨hp1, hp1k, _⟩, hlo1, hhi1⟩
      have hp1p : 0 < p1 := hp1.pos
      have hdiv : p1 * p2 ∣ k := by
        have := Nat.mul_dvd_mul_left p1 hp2d
        rwa [Nat.mul_div_cancel' hp1k] at this
      have hn0 : p1 * p2 ≠ 0 := (Nat.mul_pos hp1p hpp.pos).ne'
      have hq : p1 * p2 / p1 = p2 := Nat.mul_div_cancel_left p2 hp1p
      refine ⟨⟨⟨hdiv, hk0⟩, ?_⟩, ⟨⟨hp1, dvd_mul_right _ _, hn0⟩, hlo1, hhi1⟩, ?_⟩
      · have h1 : (p2 : ℝ) < p1 := by exact_mod_cast hhi2
        have h2 : ((p1 * p2 : ℕ) : ℝ) ≤ (p1 : ℝ) * (p1 : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
        have h3 : (p1 : ℝ) * (p1 : ℝ) ≤ Y ^ upperC4 ε * Y ^ upperC4 ε :=
          mul_le_mul hhi1.le hhi1.le (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
        rw [← hbd]
        exact h2.trans h3
      · rw [hq]; exact ⟨hpp, hlo2, hhi2⟩
  · unfold upperJ
    refine Finset.sum_congr rfl (fun p1 hp1 => ?_)
    have hp1' := (Finset.mem_filter.mp hp1).1
    have hp1p : 0 < p1 := (Nat.prime_of_mem_primeFactors hp1').pos
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp1p hab)]
    refine Finset.sum_congr rfl (fun p2 _ => ?_)
    rw [Nat.div_div_eq_div_mul]

/-- The g piece. PROVED from the leaf `route1207_lemma29_nonprincipal` and the cited 5.1. -/
theorem route1207_piece_g_split : type_of% @upslack_piece_g_mean_square := by
  intro h4 h9 ε hε hε8
  exact route1207_piece_of_51 (fun x m => upperG ε (x ^ (11 / 20 + ε)) m) (B := 0) hε
    (route1207_g_bound ε)
    (l34s_lemma34_51 h4 h9 hε hε8 (fun _ n => if n = 1 then 1 else 0)
      (fun x m => upperG ε (x ^ (11 / 20 + ε)) m) (B := 0)
      ⟨1, fun x n => by
        rw [Real.rpow_zero, mul_one]
        split_ifs <;> simp⟩
      (fun x hx k hk => route1207_g_convolution hε8 x hx k hk))

/-- The h piece. PROVED from the leaf `route1207_lemma29_nonprincipal` and the cited 5.1. -/
theorem route1207_piece_h_split : type_of% @upslack_piece_h_mean_square := by
  intro h4 h9 ε hε hε8
  exact route1207_piece_of_51 (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (B := 1) hε
    (route1207_h_bound ε)
    (l34s_lemma34_51 h4 h9 hε hε8
      (fun x n => if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
            (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then 1 else 0)
      (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (B := 0)
      ⟨1, fun x n => by
        rw [Real.rpow_zero, mul_one]
        split_ifs <;> simp⟩
      (fun x hx k hk => route1207_h_convolution hε8 x hx k hk))

/-- The j piece. CONDITIONAL on the leaf `route1207_lemma29_nonprincipal` and on the leaves under
`l34s_lemma34_51`. -/
theorem route1207_piece_j_split : type_of% @upslack_piece_j_mean_square := by
  intro h4 h9 ε hε hε8
  exact route1207_piece_of_51 (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2) hε
    (route1207_j_bound ε)
    (l34s_lemma34_51 h4 h9 hε hε8
      (fun x n => ∑ p1 ∈ n.primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          if (n / p1).Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ ((n / p1 : ℕ) : ℝ) ∧
              ((n / p1 : ℕ) : ℝ) < (p1 : ℝ) then (1 : ℝ) else 0)
      (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 1)
      ⟨1, fun x n => by
        rw [Real.rpow_one, one_mul]
        refine le_trans (route1207_abs_sum_le_card _ _ (fun p _ => ?_)) ?_
        · split_ifs <;> simp
        · exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) (route1207_omega_le_d n)⟩
      (fun x hx k hk => route1207_j_convolution x hx k hk))

/-- The kept piece: display 5.1 is `upK_kept_51` of Prep1122KeptBoxes. CONDITIONAL on the leaf
`route1207_lemma29_nonprincipal` and on the leaves under `upK_kept_51`. -/
theorem route1207_piece_kept_split : type_of% @upslack_piece_kept_mean_square := by
  intro h4 h9 ε hε hε8
  exact route1207_piece_of_51 (fun x m => upperKept ε (x ^ (11 / 20 + ε)) m) (B := 3) hε
    (route1207_kept_bound ε) (upK_kept_51 h4 h9 hε hε8)

/-- P0069 page 53: the statement of `upslack_raw_nonprincipal_mean_square`, fed the four split
pieces of this file in place of the four open piece leaves. The body is that of the original, with
only the four piece names replaced. CONDITIONAL on `route1207_lemma29_nonprincipal` and the leaves under `l34s_lemma34_51` and `upK_kept_51`. -/
theorem route1207_raw_nonprincipal_wired : type_of% @upslack_raw_nonprincipal_mean_square := by
  intro h4 h9 ε hε hε8
  have e : ∀ (x : ℝ) (m : ℕ), upperRawWeight ε (x ^ (11 / 20 + ε)) m =
      ((upperG ε (x ^ (11 / 20 + ε)) m + -upperH ε (x ^ (11 / 20 + ε)) m) +
        upperJ ε (x ^ (11 / 20 + ε)) m) + -upperKept ε (x ^ (11 / 20 + ε)) m := by
    intro x m; unfold upperRawWeight; ring
  simp only [e]
  exact upslack_np_add (ε := ε) _ _
    (upslack_np_add (ε := ε) _ _
      (upslack_np_add (ε := ε) _ _ (route1207_piece_g_split h4 h9 hε hε8)
        (upslack_np_neg (ε := ε) _ (route1207_piece_h_split h4 h9 hε hε8)))
      (route1207_piece_j_split h4 h9 hε hε8))
    (upslack_np_neg (ε := ε) _ (route1207_piece_kept_split h4 h9 hε hε8))

/-- Page 3 display 1.9 over the characters of F for `(v / D) b1`: the statement of
`upslack_nonprincipal_mean_square_split`, fed `route1207_raw_nonprincipal_wired`. -/
theorem route1207_nonprincipal_mean_square_wired :
    type_of% @upslack_nonprincipal_mean_square_split := by
  intro h4 h9 ε hε hε8 v D c K hc hDc hDLip
  exact upslack_nonprincipal_transfer hε hε8 v hc hDc hDLip
    (route1207_raw_nonprincipal_wired h4 h9 hε hε8)

end LeanLab.BHP1997.DecompC165d

/-
Split of the sealed statement `upslack_piece_kept_mean_square` of
`LeanLab.BHP1997.Prep1121UpslackLemma29` into three smaller leaves: the kept-piece divisor bound,
the horizontal mean square estimate with its exceptional family, and the non-principal window
mean square transfer for a coefficient with the divisor bound and the horizontal estimate.
The assembly theorem `upslack_piece_kept_mean_square_split` has the exact target statement and
is proved from the three leaves without using the target theorem. New file, no new definition,
no existing statement changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackLemma29
import LeanLab.BHP1997.Prep1121LowExcLemma29

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Absolute value of a finite sum of terms of absolute value at most one is at most the number
of terms. PROVED. -/
private theorem upslack_abs_sum_le_card_k7q2 {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) : |∑ i ∈ S, f i| ≤ (S.card : ℝ) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have := Finset.sum_le_card_nsmul S (fun i => |f i|) 1 hf
  simpa using this

/-- The sifting indicator has absolute value at most one. PROVED. -/
private theorem upslack_upperRough_abs_k7q2 (n : ℕ) (w : ℝ) : |upperRough n w| ≤ 1 := by
  rw [abs_of_nonneg (upperRough_nonneg _ _)]
  exact upperRough_le_one n w

/-- The number of distinct prime factors is at most the number of divisors. PROVED. -/
private theorem upslack_omega_le_d_k7q2 (m : ℕ) :
    (m.primeFactors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact_mod_cast Finset.card_le_card
      (fun p hp => Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hm⟩)

/-- The prime factors of `m / p` are prime factors of `m` when `p` is one. PROVED. -/
private theorem upslack_pf_div_k7q2 {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (m / p).primeFactors ⊆ m.primeFactors := by
  obtain ⟨_, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) hm0

/-- LEAF: step 1 of the split, the kept-piece divisor bound. The kept coefficient is a sum over
prime triples dividing m, each term is zero or a rough indicator, so its absolute value is at
most the cube of the divisor count of m, uniformly in the real parameter x and the integer m. -/
theorem leaf_upslack_kept_divisor_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |upperKept ε (x ^ (11 / 20 + ε)) k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  have e3 : ((k.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) = ((k.divisors.card : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast Real.rpow_natCast ((k.divisors.card : ℕ) : ℝ) 3
  rw [e3, one_mul]
  show |upperKept ε (x ^ (11 / 20 + ε)) k| ≤ _
  unfold upperKept
  have hω := upslack_omega_le_d_k7q2 k
  have hω0 : (0 : ℝ) ≤ (k.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hinner : ∀ (p1 p2 : ℕ), p1 ∈ k.primeFactors → p2 ∈ (k / p1).primeFactors →
      ((k / p1 / p2).primeFactors.card : ℝ) ≤ (k.primeFactors.card : ℝ) := by
    intro p1 p2 hp1 hp2
    exact_mod_cast Finset.card_le_card
      ((upslack_pf_div_k7q2 hp2).trans (upslack_pf_div_k7q2 hp1))
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ) ^ 2)
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ))
      (fun p2 hp2 => ?_)) ?_
    · have hp2' := (Finset.mem_filter.mp hp2).1
      refine le_trans (upslack_abs_sum_le_card_k7q2 _ _ (fun p3 _ => ?_)) ?_
      · split_ifs
        · exact upslack_upperRough_abs_k7q2 _ _
        · simp
      · refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact hinner p1 p2 hp1' hp2'
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (((k / p1).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℝ)
          ≤ (k.primeFactors.card : ℝ) := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact_mod_cast Finset.card_le_card (upslack_pf_div_k7q2 hp1')
      calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) :=
            mul_le_mul_of_nonneg_right hc hω0
        _ = (k.primeFactors.card : ℝ) ^ 2 := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((k.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (k.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (k.divisors.card : ℝ) ^ 3 := by
          have : (k.primeFactors.card : ℝ) ^ 3 ≤ (k.divisors.card : ℝ) ^ 3 :=
            pow_le_pow_left₀ hω0 hω 3
          nlinarith

/-- LEAF: step 2 of the split, the horizontal mean square estimate for the kept piece. It
produces the exceptional family with its cardinality bound and the weighted horizontal integral
bound over the non-principal characters away from the family for every pair of logarithms A and
A-prime. This is the page 53 estimate from the kept terms of the fourth coefficient. -/
theorem leaf_upslack_kept_display_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: step 3 of the split, the non-principal window mean square transfer. For any coefficient
with the divisor growth bound and any exceptional family satisfying the horizontal mean square
estimate, the window sum over the non-principal characters away from the family satisfies the
bound of the target for every window parameter z in the stated range. -/
theorem leaf_upslack_kept_lemma29_nonprincipal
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
    simpa only [W, V, e, Y, P, hd, zero_mul, sub_zero] using
      hP x hxP q hq hqQ z hz1 hz2 χ hχ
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

/-- Wiring step: combines the horizontal estimate with the non-principal window mean square
transfer into the target-shaped conjunction. PROVED from leaf 3. -/
private theorem upslack_kept_piece_of_51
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
  obtain ⟨C2, hC2⟩ := leaf_upslack_kept_lemma29_nonprincipal b hε hb E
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

theorem upslack_piece_kept_mean_square_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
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
                ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact upslack_kept_piece_of_51 (fun x m => upperKept ε (x ^ (11 / 20 + ε)) m) (B := 3) hε
    (leaf_upslack_kept_divisor_bound ε)
    (leaf_upslack_kept_display_51 h4 h9 hε hε8)

end LeanLab.BHP1997.DecompC165d

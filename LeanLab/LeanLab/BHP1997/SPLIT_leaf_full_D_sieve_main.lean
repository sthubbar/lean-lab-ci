/-
Split of the main leaf into a fixed-cutoff term and two Buchstab remainders.

A single Buchstab step from the fixed cutoff two to the logarithmic cutoff w writes
the two-prime sieve coefficient as its fixed-cutoff term minus two remainder sums,
according as the new prime is at least three or below three. The three new Full52
estimates assemble along a finite identity and private addition, sign and congruence
lemmas. No existing declaration is used.
-/
import LeanLab.BHP1997.SPLIT_leaf_full_D_sieve

namespace LeanLab.BHP1997.Fable1129M1KeptFull
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-- Full52 is closed under sums of coefficient families, for any fixed cut
parameter kappa: the same proof as the prefix and cut-one forms, with the
lower end exp(kappa * L^(1/3)) carried through unchanged. -/
private theorem D_main_split_full52_add {ε κ : ℝ} {b1 b2 : ℝ → ℕ → ℝ}
    (h1 : Full52 ε κ b1) (h2 : Full52 ε κ b2) :
    Full52 ε κ (fun x m => b1 x m + b2 x m) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := h1 A hA
  obtain ⟨C2, hC2⟩ := h2 A hA
  refine ⟨max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)), fun x hx q hq hqs => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : 2 * |C1| + 2 * |C2| ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    positivity
  have e1 := hC1 x hx1 q hq hqs
  have e2 := hC2 x hx2 q hq hqs
  set χ := (1 : DirichletCharacter ℂ q)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, ((b1 x m + b2 x m : ℝ) : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, ((b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q)) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    Finset.sum_congr rfl fun m _ => by push_cast; ring
  simp_rw [e]
  have hRHS : 2 * C1 * K + 2 * C2 * K ≤
      max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) * K := by
    have h3 : 2 * C1 + 2 * C2 ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) := by
      have := le_abs_self C1; have := le_abs_self C2; linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hK0]
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  rw [hmulK] at e1 e2 ⊢
  by_cases hTY : Real.exp (κ * Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have ia := integral52_add (rightInterval ε x) (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT (a := -x ^ (11 / 20 + ε))
      (d := -Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have ib := integral52_add (rightInterval ε x) (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT hTY
    linarith
  · push_neg at hTY
    have hneg : ∀ (c : ℕ → ℂ) (a d : ℝ), d ≤ a →
        (∫ t in a..d, ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T ^ 2 + t ^ 2)) ≤ 0 := by
      intro c a d hda
      rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ t in d..a, ‖∑ m ∈ rightInterval ε x,
          c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) :=
        intervalIntegral.integral_nonneg hda fun t _ => by positivity
      linarith
    have ha := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (-x ^ (11 / 20 + ε)) (-Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have hb := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY.le
    have : 0 ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) * K :=
      mul_nonneg (le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_right _ _))) hK0
    linarith

/-- Full52 is unchanged under a change of sign of the coefficient family. -/
private theorem D_main_split_full52_neg {ε κ : ℝ} {b : ℝ → ℕ → ℝ} (h : Full52 ε κ b) :
    Full52 ε κ (fun x m => -b x m) := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  refine ⟨C, fun x hx q hq hqs => ?_⟩
  have e : ∀ t : ℝ, ‖∑ m ∈ rightInterval ε x, ((-b x m : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
    intro t
    rw [← norm_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  simp_rw [e]
  exact hC x hx q hq hqs

/-- Full52 only sees the coefficients on J for large x. -/
private theorem D_main_split_full52_congr {ε κ : ℝ} {b b' : ℝ → ℕ → ℝ} (h : Full52 ε κ b)
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    Full52 ε κ b' := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq hqs => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : |C| ≤ max (max C X) (max 1 |C|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, (b' x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun t => Finset.sum_congr rfl fun m hm => by rw [hX x hx2 m hm]
  simp_rw [e]
  refine (hC x hx1 q hq hqs).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  have h3 : C ≤ max (max C X) (max 1 |C|) := (le_abs_self C).trans hCc
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 hK0

/-- The logarithmic cutoff is eventually at least two. -/
private theorem D_main_split_cutoff_two_eventually :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (2 : ℝ) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) := by
  refine ⟨Real.exp 1, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  have hpow : (1 : ℝ) ≤ Real.log x ^ (9 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL
      (by norm_num : (0 : ℝ) ≤ 9 / 10)
    simpa using h
  have hexp : Real.exp 1 ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Real.exp_le_exp.mpr hpow
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  exact htwo.trans hexp

/-- One Buchstab step from the fixed cutoff two to `w`, split at three. -/
private theorem D_main_split_buchstab_terms (P : ℝ → ℝ → Prop) {ε x w : ℝ}
    (hw : (2 : ℝ) ≤ w) (m : ℕ) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then upperRough (m / (p1 * p2)) w else 0) =
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then upperRough (m / (p1 * p2)) (2 : ℝ) else 0) -
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) -
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)
  · simp only [if_pos hc]
    have hsplit :
        (∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (3 : ℝ) ≤ (p : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ)) +
        (∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (p : ℝ) < (3 : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ)) =
        ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w),
          upperRough (m / (p1 * p2) / p) (p : ℝ) := by
      simpa only [Finset.filter_filter, and_assoc, not_le] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w))
          (p := fun p : ℕ => (3 : ℝ) ≤ (p : ℝ))
          (f := fun p : ℕ => upperRough (m / (p1 * p2) / p) (p : ℝ)))
    rw [upper_rough_buchstab_step _ hw, ← hsplit]
    ring
  · simp [hc]

/-- LEAF: the fixed-cutoff term of the two-prime sieve coefficient on the region D, with
cutoff two instead of the logarithmic cutoff. The assembly subtracts the two remainder
terms below from this one. -/
theorem leaf_full_D_sieve_main_fixed_two (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then upperRough (m / (p1 * p2)) (2 : ℝ) else 0) := by
  sorry

/-- LEAF: the remainder term after the Buchstab step from two to the logarithmic cutoff,
restricted to new primes at least three. This is the first remainder in the decomposition. -/
theorem leaf_full_D_sieve_main_above_three (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  sorry

/-- LEAF: the remainder term after the Buchstab step from two to the logarithmic cutoff,
restricted to new primes below three. This is the second remainder in the decomposition. -/
theorem leaf_full_D_sieve_main_below_three (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  sorry

/-- The three Full52 bounds assemble along the finite Buchstab identity. -/
theorem leaf_full_D_sieve_main_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full52 ε (1/2) (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ (pairBase ε (expo ε x p1) (expo ε x p2) ∧ regionD ε (expo ε x p1) (expo ε x p2)) then upperRough (m / (p1 * p2)) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) := by
  have hlower := leaf_full_D_sieve_main_fixed_two h4 h9 hε hε8
  have habove := leaf_full_D_sieve_main_above_three h4 h9 hε hε8
  have hbelow := leaf_full_D_sieve_main_below_three h4 h9 hε hε8
  have hsum := D_main_split_full52_add hlower (D_main_split_full52_neg (D_main_split_full52_add habove hbelow))
  obtain ⟨X, hX⟩ := D_main_split_cutoff_two_eventually
  refine D_main_split_full52_congr hsum ⟨X, fun x hx m _ => ?_⟩
  have hid := D_main_split_buchstab_terms
    (fun a b => pairBase ε a b ∧ regionD ε a b)
    (ε := ε) (x := x)
    (w := Real.exp (Real.log x ^ (9 / 10 : ℝ))) (hX x hx) m
  convert hid.symm using 1 <;> ring

end LeanLab.BHP1997.Fable1129M1KeptFull

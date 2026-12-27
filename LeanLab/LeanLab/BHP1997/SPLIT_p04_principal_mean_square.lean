/-
Split of the sealed statement p04_principal_mean_square into three smaller leaves:
the principal-character window difference estimate at the first Perron term, the bound
comparing the two Perron terms, and the mean square estimate comparing the second Perron
term with the constant window sum. The assembly theorem p04_principal_mean_square_split
has the exact target statement and is proved from the three leaves without using the
target theorem. New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P04_upper_slack

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- The square of the norm of a sum of three complex numbers is at most three times the sum
of the squares of their norms. PROVED. -/
private theorem p04_norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := norm_add₃_le (a := a) (b := b) (c := c)
  have h0 := norm_nonneg (a + b + c)
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hc := norm_nonneg c
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- The pointwise triangle decomposition at the principal character. PROVED. -/
private theorem p04_pointwise_split (S W Hz M : ℂ) :
    ‖S - M‖ ^ 2 ≤ 3 * (‖S - W‖ ^ 2 + ‖W - Hz‖ ^ 2 + ‖Hz - M‖ ^ 2) := by
  have hdec : S - M = (S - W) + (W - Hz) + (Hz - M) := by ring
  rw [hdec]
  exact p04_norm_add3_sq_le (S - W) (W - Hz) (Hz - M)

/-- The summand of the target is the window sum of the coefficient minus the principal
character times the window sum of the constant term. PROVED. -/
private theorem p04_window_sum_sub (b : ℝ → ℕ → ℝ) (v ε x : ℝ) {q : ℕ}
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

/-- LEAF: the display 5.18 principal-character window difference estimate: the integral over
the window of the squared norm of the window sum of the normalized coefficient minus the
first Perron integral is bounded by C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_518
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the display 5.23 comparison of the two Perron terms: the integral over the window
of the squared norm of the difference between the first Perron integral and z times the
second Perron integral is bounded by C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_523
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y => ‖W y - z * H y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖W y - z * H y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the display 5.22 mean square estimate: the integral over the window of the squared
norm of z times the second Perron integral minus the constant window sum is bounded by
C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_522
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
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖z * H y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖z * H y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly of the principal-character mean square from the three display estimates.
PROVED from p04_principal_518, p04_principal_523 and p04_principal_522. -/
theorem p04_principal_mean_square_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c)
    (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, h1⟩ := p04_principal_518 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, h2⟩ := p04_principal_523 (D := D) hε hε8 v hc hDc A hA
  obtain ⟨C3, h3⟩ := p04_principal_522 hε hε8 v hc hDc hDLip hDpre A hA
  set K0 := max (max C1 C2) C3 with hK0
  set Kc := max K0 0 with hKc
  set X := max (max (max C1 C2) C3) 1 with hX
  refine ⟨max (9 * Kc) X, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  rcases max_le_iff.mp hx with ⟨hx9, hxX⟩
  have hxX' : max (max (max C1 C2) C3) 1 ≤ x := by simpa only [hX] using hxX
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxX'
  have hmax : max (max C1 C2) C3 ≤ x := le_trans (le_max_left _ _) hxX'
  have hxC1 : C1 ≤ x :=
    le_trans (le_trans (le_max_left C1 C2) (le_max_left _ _)) hmax
  have hxC2 : C2 ≤ x :=
    le_trans (le_trans (le_max_right C1 C2) (le_max_left _ _)) hmax
  have hxC3 : C3 ≤ x := le_trans (le_max_right _ _) hmax
  let G : ℂ → ℂ := fun s =>
    ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
  let W : ℝ → ℂ := fun y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        G ((1 / 2 : ℂ) + (t : ℂ) * I) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
  let H : ℝ → ℂ := fun y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  obtain ⟨hint1, hb1⟩ := h1 x hxC1 q hq hqQ z hz1 hz2
  obtain ⟨hint2, hb2⟩ := h2 x hxC2 q hq hqQ z hz1 hz2
  obtain ⟨hint3, hb3⟩ := h3 x hxC3 q hq hqQ z hz1 hz2
  set Y := x ^ (11 / 20 + ε) with hY
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hY0 : 0 ≤ Y := hYpos.le
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hqQ0 : 0 ≤ (q : ℝ) * sieveQ ε x := by
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hQ0 : 0 ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    positivity
  set R0 : ℝ := ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) with hR0def
  have hR0 : 0 ≤ R0 := by
    rw [hR0def]
    have h1' : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
    positivity
  let Csum : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let Msum : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)
  let f1 : ℝ → ℝ := fun y => ‖Csum y - W y‖ ^ 2
  let f2 : ℝ → ℝ := fun y => ‖W y - z * H y‖ ^ 2
  let f3 : ℝ → ℝ := fun y => ‖z * H y - Msum y‖ ^ 2
  have hint1f : IntervalIntegrable f1 volume (Y / 2) (3 * Y) := by
    simpa only [f1, Csum, W, Y, G] using hint1
  have hint2f : IntervalIntegrable f2 volume (Y / 2) (3 * Y) := by
    simpa only [f2, W, H, Y, G] using hint2
  have hint3f : IntervalIntegrable f3 volume (Y / 2) (3 * Y) := by
    simpa only [f3, H, Msum, Y, G] using hint3
  have hb1R : ∫ y in (Y / 2)..(3 * Y), f1 y ≤ C1 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f1 y
        ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f1, Csum, W, Y, G] using hb1
      _ = C1 * R0 := by rw [hR0def]; ring
  have hb2R : ∫ y in (Y / 2)..(3 * Y), f2 y ≤ C2 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f2 y
        ≤ C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f2, W, H, Y, G] using hb2
      _ = C2 * R0 := by rw [hR0def]; ring
  have hb3R : ∫ y in (Y / 2)..(3 * Y), f3 y ≤ C3 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f3 y
        ≤ C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f3, H, Msum, Y, G] using hb3
      _ = C3 * R0 := by rw [hR0def]; ring
  have hsum_eq : ∀ y : ℝ,
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))) =
      Csum y - Msum y := by
    intro y
    have hsub := p04_window_sum_sub
      (fun x m => upperNormCoeff ε (fun x m => v / D x m) x m) v ε x
      (1 : DirichletCharacter ℂ q)
      ((rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z))
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    simpa only [Csum, Msum, hd, one_mul] using hsub
  have hpt : ∀ y : ℝ,
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
              Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        3 * (f1 y + f2 y + f3 y) := by
    intro y
    rw [hsum_eq y]
    simpa only [f1, f2, f3] using p04_pointwise_split (Csum y) (W y) (z * H y) (Msum y)
  let LHS : ℝ → ℝ := fun y =>
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
  have hRint : IntervalIntegrable (fun y => 3 * (f1 y + f2 y + f3 y)) volume (Y / 2) (3 * Y) :=
    (((hint1f.add hint2f).add hint3f).const_mul 3)
  have hint_main : ∫ y in (Y / 2)..(3 * Y), LHS y ≤
      3 * (∫ y in (Y / 2)..(3 * Y), f1 y) +
        3 * (∫ y in (Y / 2)..(3 * Y), f2 y) +
        3 * (∫ y in (Y / 2)..(3 * Y), f3 y) := by
    by_cases hintL : IntervalIntegrable LHS volume (Y / 2) (3 * Y)
    · have hmono := intervalIntegral.integral_mono_on hab hintL hRint (fun y _ => hpt y)
      have hsplit : ∫ y in (Y / 2)..(3 * Y), 3 * (f1 y + f2 y + f3 y) =
          3 * (∫ y in (Y / 2)..(3 * Y), f1 y) +
            3 * (∫ y in (Y / 2)..(3 * Y), f2 y) +
            3 * (∫ y in (Y / 2)..(3 * Y), f3 y) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hint1f.add hint2f) hint3f,
          intervalIntegral.integral_add hint1f hint2f]
        ring
      rw [← hsplit]
      exact hmono
    · rw [intervalIntegral.integral_undef hintL]
      have h1n : 0 ≤ ∫ y in (Y / 2)..(3 * Y), f1 y :=
        intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
      have h2n : 0 ≤ ∫ y in (Y / 2)..(3 * Y), f2 y :=
        intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
      have h3n : 0 ≤ ∫ y in (Y / 2)..(3 * Y), f3 y :=
        intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
      linarith
  have hC1K : C1 ≤ Kc := by
    have h1' : C1 ≤ K0 := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [hKc]; exact le_trans h1' (le_max_left _ _)
  have hC2K : C2 ≤ Kc := by
    have h2' : C2 ≤ K0 := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hKc]; exact le_trans h2' (le_max_left _ _)
  have hC3K : C3 ≤ Kc := by
    have h3' : C3 ≤ K0 := le_max_right _ _
    rw [hKc]; exact le_trans h3' (le_max_left _ _)
  have hb1K : ∫ y in (Y / 2)..(3 * Y), f1 y ≤ Kc * R0 :=
    le_trans hb1R (mul_le_mul_of_nonneg_right hC1K hR0)
  have hb2K : ∫ y in (Y / 2)..(3 * Y), f2 y ≤ Kc * R0 :=
    le_trans hb2R (mul_le_mul_of_nonneg_right hC2K hR0)
  have hb3K : ∫ y in (Y / 2)..(3 * Y), f3 y ≤ Kc * R0 :=
    le_trans hb3R (mul_le_mul_of_nonneg_right hC3K hR0)
  have h3_1 : 0 ≤ (3 : ℝ) := by norm_num
  have s1 := mul_le_mul_of_nonneg_left hb1K h3_1
  have s2 := mul_le_mul_of_nonneg_left hb2K h3_1
  have s3 := mul_le_mul_of_nonneg_left hb3K h3_1
  have hmainR : ∫ y in (Y / 2)..(3 * Y), LHS y ≤ (9 * Kc) * R0 := by
    nlinarith [hint_main, s1, s2, s3]
  have hfinal : (9 * Kc) ≤ max (9 * Kc) X := le_max_left _ _
  have hmainC : ∫ y in (Y / 2)..(3 * Y), LHS y ≤ max (9 * Kc) X * R0 :=
    le_trans hmainR (mul_le_mul_of_nonneg_right hfinal hR0)
  have hstep1 : (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) = ∫ y in (Y / 2)..(3 * Y), LHS y := by
    simp only [LHS, Y]
  have heq : max (9 * Kc) X * R0 =
      max (9 * Kc) X * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-A) := by
    rw [hR0def, hY]; ring
  rw [hstep1, ← heq]
  exact hmainC

end LeanLab.BHP1997.DecompC165d

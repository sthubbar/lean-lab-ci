/-
P0069 page 52. The first order estimate 5.21 supplies the square integral 5.23.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperCoefficientCore
import LeanLab.BHP1997.MeanValue132
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.WindowIntegrability308
import LeanLab.BHP1997.P04PrincipalPerronCore

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 page 52, the display 5.18 principal-character window difference estimate: the integral over
the window of the squared norm of the window sum of the normalized coefficient minus the
first Perron integral is bounded by C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_518_k922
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

/-- LEAF: P0069 page 52, the display 5.22 mean square estimate: the integral over the window of the squared
norm of z times the second Perron integral minus the constant window sum is bounded by
C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_522_k922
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

/-- LEAF: P0069 page 52, display 5.21. Linearize the principal Perron window on the
bounded contour. Use the coefficient bound and the upper bound on the window length.
The lab uses y to the power s in H because the window increment is y times z.
The pointwise estimate in route1129_523_pointwise_proved gives the analytic bound. -/
theorem p04_principal_521_uniform
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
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
        ContinuousOn (fun y => W y - (z : ℂ) * H y)
          (Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
        ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)),
          ‖W y - (z : ℂ) * H y‖ ≤ C * z * y * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hpoint⟩ := route1129_523_pointwise_proved hε hε8 v hc hDc
  obtain ⟨M, hsize⟩ := route1129_523_size hε hε8 K (2 * A) (by positivity)
  let S : ℝ := max M 1
  let C : ℝ := max K (12 * S)
  have hS1 : 1 ≤ S := le_max_right M 1
  have hS0 : 0 ≤ S := zero_le_one.trans hS1
  have hCS : 12 * S ≤ C := le_max_right K _
  have hSC : S ≤ C := (by linarith : S ≤ 12 * S).trans hCS
  have hC0 : 0 ≤ C := hS0.trans hSC
  refine ⟨C, hC0, ?_⟩
  intro x hx q hq1 hqQ z hzl hzu
  let Y : ℝ := x ^ (11 / 20 + ε)
  let P : ℝ := (q : ℝ) * sieveQ ε x
  let L : ℝ := Real.log x
  let b := upperNormCoeff ε (fun x m => v / D x m)
  have hxK : K ≤ x := (le_max_left K _).trans hx
  have hxM : M ≤ x := (le_max_left M 1).trans (hSC.trans hx)
  have hx1 : 1 ≤ x := hS1.trans (hSC.trans hx)
  have hY : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _
  have hL : 0 ≤ L := Real.log_nonneg hx1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hz : 0 ≤ z := (div_nonneg hP (by positivity : 0 ≤ 6 * Y)).trans hzl
  have hdomain : Set.Icc (Y / 2) (3 * Y) ⊆ Set.Ioi 0 :=
    fun _ hy => (half_pos hY).trans_le hy.1
  have hcont := route1129_523_continuity ε b x q hz
  change ContinuousOn (fun y => route1129W ε b x q y z - (z : ℂ) * route1129H ε b x q y)
      (Set.Icc (Y / 2) (3 * Y)) ∧
    ∀ y ∈ Set.Icc (Y / 2) (3 * Y),
      ‖route1129W ε b x q y z - (z : ℂ) * route1129H ε b x q y‖ ≤ C * z * y * L ^ (-A)
  refine ⟨(hcont.1.sub (continuousOn_const.mul hcont.2)).mono hdomain, ?_⟩
  intro y hy
  let B : ℝ := K * Real.exp (L ^ (1 / 3 : ℝ)) ^ 2 * Y * z ^ 2
  let T : ℝ := z * y * L ^ (-A)
  have hB := hpoint x hxK q hq1 hqQ z hzl hzu y hy.1 hy.2
  have hBsq : B ^ 2 * (3 * Y - Y / 2) ≤ M * P ^ 2 * Y * L ^ (-(2 * A)) :=
    hsize x hxM q hq1 hqQ z hzl hzu
  have hYlen : B ^ 2 * Y ≤ B ^ 2 * (3 * Y - Y / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hB' : B ^ 2 ≤ M * (P * L ^ (-A)) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hY).mp
    calc
      B ^ 2 * Y ≤ M * P ^ 2 * Y * L ^ (-(2 * A)) := hYlen.trans hBsq
      _ = (M * (P * L ^ (-A)) ^ 2) * Y := by
        have hpow : (L ^ (-A)) ^ (2 : ℕ) = L ^ (-(2 * A)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
          congr 1
          push_cast
          ring
        rw [← hpow]
        ring
  have hPz : P ≤ 6 * Y * z := by
    have h := (div_le_iff₀ (show 0 < 6 * Y by positivity)).mp hzl
    linarith
  have hPt : P * L ^ (-A) ≤ 12 * T := by
    have hp : P ≤ 12 * (z * y) := by
      have hyz := mul_le_mul_of_nonneg_right hy.1 hz
      linarith
    simpa [T, mul_assoc] using mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL (-A))
  have hnonneg : 0 ≤ P * L ^ (-A) := mul_nonneg hP (Real.rpow_nonneg hL _)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hz (hdomain hy).le) (Real.rpow_nonneg hL _)
  have hMS : M ≤ S := le_max_left _ _
  have hSS : S ≤ S ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hS1 hS0
  have hBT : B ≤ 12 * S * T := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by positivity : 2 ≠ 0) (by positivity)
    calc
      B ^ 2 ≤ M * (P * L ^ (-A)) ^ 2 := hB'
      _ ≤ S * (P * L ^ (-A)) ^ 2 :=
        mul_le_mul_of_nonneg_right hMS (sq_nonneg _)
      _ ≤ S * (12 * T) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hPt 2) hS0
      _ ≤ S ^ 2 * (12 * T) ^ 2 := mul_le_mul_of_nonneg_right hSS (sq_nonneg _)
      _ = (12 * S * T) ^ 2 := by ring
  calc
    _ ≤ B := hB
    _ ≤ 12 * S * T := hBT
    _ ≤ C * T := mul_le_mul_of_nonneg_right hCS hT
    _ = C * z * y * L ^ (-A) := by dsimp [T]; ring

/-- P0069 page 52, display 5.23. Square and integrate the pointwise bound at half the exponent.
Uses `p04_principal_521_uniform`. -/
theorem p04_principal_523_from_521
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
  intro A hA
  obtain ⟨B, hB, hBound⟩ :=
    p04_principal_521_uniform hε hε8 v hc hDc (A / 2) (by positivity)
  let C := max (max B 4) (810 * B ^ 2)
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ z hz1 hz2
  have hBx : B ≤ x := (le_max_left B 4).trans ((le_max_left _ _).trans hx)
  have hx4 : 4 ≤ x := (le_max_right B 4).trans ((le_max_left _ _).trans hx)
  let Y := x ^ (11 / 20 + ε)
  let P := (q : ℝ) * sieveQ ε x
  let L := Real.log x ^ (-(A / 2))
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : 1 ≤ x := by linarith
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hz0 : 0 ≤ z := (div_nonneg hP (mul_nonneg (by norm_num) hY.le)).trans hz1
  have hzY : z * Y ≤ 6 * P := by
    simpa only [P, mul_assoc] using (le_div_iff₀ hY).mp hz2
  have hSquare : z ^ 2 * Y ^ 3 ≤ 36 * P ^ 2 * Y := by
    calc z ^ 2 * Y ^ 3 = (z * Y) ^ 2 * Y := by ring
      _ ≤ (6 * P) ^ 2 * Y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hz0 hY.le) hzY 2) hY.le
      _ = 36 * P ^ 2 * Y := by ring
  have hLog : L ^ 2 = Real.log x ^ (-A) := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_nonneg hx1)]
    congr 1
    push_cast
    ring
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hIntegrate (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc (Y / 2) (3 * Y)))
      (hPt : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖F y‖ ≤ B * z * y * L) :
      IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) ∧
        ∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2 ≤ C * P ^ 2 * Y * Real.log x ^ (-A) := by
    have hI : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) :=
      ContinuousOn.intervalIntegrable_of_Icc hab (hF.norm.pow 2)
    refine ⟨hI, ?_⟩
    have hPt' : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖F y‖ ^ 2 ≤ (B * z * (3 * Y) * L) ^ 2 := by
      intro y hy
      have hMono := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hB hz0)) hL
      exact pow_le_pow_left₀ (norm_nonneg _) ((hPt y hy).trans hMono) 2
    have hI' := intervalIntegral.integral_mono_on hab hI
      (continuous_const.intervalIntegrable (Y / 2) (3 * Y)) hPt'
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI'
    calc
      _ ≤ (3 * Y - Y / 2) * (B * z * (3 * Y) * L) ^ 2 := hI'
      _ = (45 / 2) * B ^ 2 * L ^ 2 * (z ^ 2 * Y ^ 3) := by ring
      _ ≤ (45 / 2) * B ^ 2 * L ^ 2 * (36 * P ^ 2 * Y) :=
        mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = (810 * B ^ 2) * (P ^ 2 * Y * Real.log x ^ (-A)) := by rw [← hLog]; ring
      _ ≤ C * (P ^ 2 * Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (mul_nonneg (sq_nonneg P) hY.le) (Real.rpow_nonneg (Real.log_nonneg hx1) _))
      _ = _ := by ring
  obtain ⟨hCont, hPt⟩ := hBound x hBx q hq hqQ z hz1 hz2
  exact hIntegrate _ hCont hPt

/-- P0069 page 52 and display 1.9. Assemble the exact principal window statement.
CONDITIONAL on `p04_principal_518_k922` and `p04_principal_522_k922`. -/
theorem p04_principal_mean_square_linearized_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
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
  obtain ⟨C1, h1⟩ := p04_principal_518_k922 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, h2⟩ := p04_principal_523_from_521 (D := D) hε hε8 v hc hDc A hA
  obtain ⟨C3, h3⟩ := p04_principal_522_k922 hε hε8 v hc hDc hDLip hDpre A hA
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
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    simp only [Csum, Msum, hd, one_mul, Finset.sum_sub_distrib, Complex.ofReal_div]
  have hpt : ∀ y : ℝ,
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
              Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        3 * (f1 y + f2 y + f3 y) := by
    intro y
    rw [hsum_eq y]
    have he : Csum y - Msum y = (Csum y - W y) + (W y - z * H y) + (z * H y - Msum y) := by
      ring
    have hn := norm_add₃_le (a := Csum y - W y) (b := W y - z * H y) (c := z * H y - Msum y)
    rw [← he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    dsimp [f1, f2, f3]
    nlinarith [sq_nonneg (‖Csum y - W y‖ - ‖W y - z * H y‖),
      sq_nonneg (‖W y - z * H y‖ - ‖z * H y - Msum y‖),
      sq_nonneg (‖Csum y - W y‖ - ‖z * H y - Msum y‖)]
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
    have hintL : IntervalIntegrable LHS volume (Y / 2) (3 * Y) := by
      dsimp [LHS]
      exact Task308.window_sum_sq_intervalIntegrable (rightInterval ε x) _ z (Y / 2) (3 * Y)
    have hmono := intervalIntegral.integral_mono_on hab hintL hRint (fun y _ => hpt y)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint1f.add hint2f) hint3f,
      intervalIntegral.integral_add hint1f hint2f] at hmono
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

/-
Split of the display 5.21 principal-character window estimate into
smaller estimates. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrincipalLinearization
import LeanLab.BHP1997.Route1129ConditionIvSpecific
import LeanLab.BHP1997.Decomp386c

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the display 5.21 pointwise window estimate in z-squared form. The norm of
W y - z * H y on the closed window is at most
max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (exp 64) * exp (log x ^ (1 / 3)) ^ 2
* (x ^ (11 / 20 + ε)) * z ^ 2. This is the pointwise analytic core of the step; the
logarithmic decay of the target bound is recovered when this leaf is combined with the
z-decay leaf and the log-domination leaf. -/
theorem p04_split_521_pointwise
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ x : ℝ, max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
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
        ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)),
          ‖W y - (z : ℂ) * H y‖ ≤
            max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
              Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 := by
  intro x hx q hq hqQ z hz₁ hz₂
  dsimp only
  intro y hy
  exact route1129_523_pointwise_at_threshold hε hε8 v hc hDc x hx q hq hqQ z hz₁ hz₂ y hy.1 hy.2

/-- LEAF: regularity of the window integrand. The map y ↦ W y - z * H y is continuous on the
closed window Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)); both contour integrals
depend continuously on y and the contour is compact. This is the Continuity conjunct of the
display 5.21 step, split off from the norm estimate. -/
theorem p04_split_521_continuous
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ x : ℝ, max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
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
          (Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) := by
  intro x hx q _ _ z hz _
  let Y := x ^ (11 / 20 + ε)
  let b := upperNormCoeff ε (fun x m => v / D x m)
  have hx0 : 0 < x := (Real.exp_pos 64).trans_le ((le_max_right _ _).trans hx)
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hz0 : 0 ≤ z := (by positivity : 0 ≤
    (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε))).trans hz
  obtain ⟨hW, hH⟩ := route1129_523_continuity ε b x q hz0
  exact (hW.sub (continuousOn_const.mul hH)).mono (fun y hy =>
    (show 0 < Y / 2 by positivity).trans_le hy.1)

/-- LEAF: the sieve range forces z to decay like a negative power of the window height.
From z ≤ 6 * q * sieveQ / (x ^ (11 / 20 + ε)) and q * sieveQ ≤ (x ^ (11 / 20 + ε)) ^ (1 / 8),
one gets z ≤ 6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8). This is one inequality, one step of the
display 5.21 step. -/
theorem p04_split_521_z_decay
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ x : ℝ, 1 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ 6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ) := by
  intro x hx q _ hqQ z _ hz
  let Y := x ^ (11 / 20 + ε)
  let Q := (sieveQ ε x : ℝ)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx (by linarith)
  have hY : 0 < Y := by linarith
  have hQ : Q ≤ Y ^ (1 / 16 : ℝ) := S64LowExcCharNP.sieveQ_le_sixteenth hY1
  have hqQ' : (q : ℝ) ≤ Q := by
    dsimp [Q]
    exact_mod_cast hqQ
  have hP : (q : ℝ) * Q ≤ Y ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) :=
        mul_le_mul (hqQ'.trans hQ) hQ (Nat.cast_nonneg _) (Real.rpow_nonneg hY.le _)
      _ = _ := by rw [← Real.rpow_add hY]; norm_num
  calc
    z ≤ 6 * ((q : ℝ) * Q) / Y := by simpa only [Q, Y, mul_assoc] using hz
    _ ≤ 6 * Y ^ (1 / 8 : ℝ) / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hY.le
    _ = 6 * Y ^ (-7 / 8 : ℝ) := by
      have hpow : Y ^ (1 / 8 : ℝ) / Y = Y ^ (-7 / 8 : ℝ) := by
        calc
          _ = Y ^ (1 / 8 : ℝ) / Y ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hY]; norm_num
      rw [mul_div_assoc, hpow]

/-- LEAF: the window height swallows the contour factor and the log power. For every A > 0
there is a threshold M ≥ 1 beyond which
12 * K * exp (2 * log x ^ (1 / 3 : ℝ)) * log x ^ A ≤ (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ),
where K = max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (exp 64). This is one estimate,
the comparison of exp of log x to a power (1 / 3) against an exp of a positive multiple of
log x. -/
theorem p04_split_521_log_decay
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ A : ℝ, 0 < A → ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
      12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
        Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ A ≤
          (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) := by
  intro A hA
  let K := max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)
  have hK : 0 < K := (Real.exp_pos _).trans_le (le_max_right _ _)
  have hK12 : 0 < 12 * K := by positivity
  have hLog := Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 8))
    (inv_pos.mpr hK12)
  have hEvent : ∀ᶠ x : ℝ in Filter.atTop,
      12 * K * Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ A ≤
        (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) := by
    filter_upwards [hLog, (Decomp386c.eventually_low_height_le_power (α := 1 / 16) (by norm_num)), Filter.eventually_ge_atTop (1 : ℝ)] with x hl ht hx
    have hx0 : 0 < x := by linarith
    have hL := Real.rpow_nonneg (Real.log_nonneg hx) A
    have hX := Real.rpow_nonneg hx0.le (1 / 8 : ℝ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL, abs_of_nonneg hX] at hl
    have hLog' : 12 * K * Real.log x ^ A ≤ x ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ (12 * K) * ((12 * K)⁻¹ * x ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl hK12.le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hK12.ne', one_mul]
    have hExp : Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 8 : ℝ) := by
      have hs := pow_le_pow_left₀ (Real.exp_pos _).le ht 2
      rw [← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le] at hs
      norm_num at hs ⊢
      exact hs
    calc
      _ = (12 * K * Real.log x ^ A) * Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) := by ring
      _ ≤ x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) :=
        mul_le_mul hLog' hExp (Real.exp_pos _).le hX
      _ ≤ (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hEvent
  exact ⟨max M 1, le_max_right _ _, fun x hx => hM x ((le_max_left _ _).trans hx)⟩

/-- The display 5.21 window estimate of the principal-character case, assembled from the
pointwise z-squared bound, the continuity of the window integrand, the z-decay forced by the
sieve range, and the domination of the truncated contour factor by the window height. -/
theorem p04_principal_521_uniform_split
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
  obtain ⟨M, _hM1, hM⟩ := p04_split_521_log_decay hε hε8 v hc A hA
  refine ⟨max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)), ?_, ?_⟩
  · exact le_trans (Real.exp_pos 64).le ((le_max_right _ _).trans (le_max_right _ _))
  · intro x hx q hq hqQ z hz1 hz2
    have hMx : M ≤ x := le_trans (le_max_left _ _) hx
    have hKx : max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) ≤ x := le_trans (le_max_right _ _) hx
    have hK0 : (0 : ℝ) ≤ max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) := le_trans (Real.exp_pos 64).le (le_max_right _ _)
    have hx0 : (0 : ℝ) < x :=
      lt_of_lt_of_le (Real.exp_pos 64) (le_trans (le_max_right _ _) hKx)
    have hx1 : (1 : ℝ) ≤ x :=
      le_trans (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 64)) (le_trans (le_max_right _ _) hKx)
    have hx1' : (1 : ℝ) < x :=
      lt_of_lt_of_le (by have h := Real.add_one_le_exp 64; linarith)
        (le_trans (le_max_right _ _) hKx)
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hLp : 0 < Real.log x := Real.log_pos hx1'
    have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLp A
    have hLz : Real.log x ^ (-A) = (Real.log x ^ A)⁻¹ := Real.rpow_neg hL0 A
    have hY78 : 0 ≤ (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ) := Real.rpow_nonneg hY.le _
    have hYr : (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hY, show (7 / 8 : ℝ) + (-7 / 8 : ℝ) = 0 by norm_num, Real.rpow_zero]
    have hQ1 : (1 : ℕ) ≤ sieveQ ε x := le_trans hq hqQ
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hQ1r : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
    have hBq1 : (1 : ℝ) ≤ (q : ℝ) * (sieveQ ε x : ℝ) :=
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (q : ℝ) * (sieveQ ε x : ℝ) := mul_le_mul hq1r hQ1r zero_le_one (le_trans zero_le_one hq1r)
    have h6Y : (0 : ℝ) < 6 * x ^ (11 / 20 + ε) := mul_pos (by norm_num) hY
    have hz0 : (0 : ℝ) < z :=
      lt_of_lt_of_le (div_pos (lt_of_lt_of_le zero_lt_one hBq1) h6Y) hz1
    have hznn : 0 ≤ z := hz0.le
    have hz6 := p04_split_521_z_decay hε hε8 x hx1 q hq hqQ z hz1 hz2
    have h4x := hM x hMx
    have hTex : Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) =
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [show (2 : ℝ) * Real.log x ^ (1 / 3 : ℝ) =
          Real.log x ^ (1 / 3 : ℝ) + Real.log x ^ (1 / 3 : ℝ) by ring, Real.exp_add]
      ring
    rw [hTex] at h4x
    have hT2 : (0 : ℝ) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := sq_nonneg _
    have hP0nn : (0 : ℝ) ≤
        12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
          Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hT2) hLA.le
    have hP1 := mul_le_mul_of_nonneg_left hz6 hP0nn
    have hstep : (6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ)) *
        (12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
          Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A) ≤ 6 := by
      calc (6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ)) *
            (12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
              Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A)
          ≤ (6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ)) * (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left h4x (mul_nonneg (by norm_num) hY78)
        _ = 6 * ((x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ) * (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ)) := by
            ring
        _ = 6 * 1 := by
            rw [mul_comm ((x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ))
              ((x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ)), hYr]
        _ = 6 := by ring
    have hkey : 12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A * z ≤ 6 := by
      calc 12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
            Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A * z
          ≤ 12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
              Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A *
                (6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ)) := hP1
        _ = (6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ)) *
              (12 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
                Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A) := by ring
        _ ≤ 6 := hstep
    have hcrux : 2 * max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A * z ≤ 1 := by
      linarith [hkey]
    have hK2z : max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * z ^ 2 ≤ z / (2 * Real.log x ^ A) := by
      rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hLA)]
      have h1 := mul_le_mul_of_nonneg_right hcrux hz0.le
      rw [one_mul] at h1
      have h2 : (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) *
          Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * z ^ 2 * (2 * Real.log x ^ A) =
          (2 * (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) *
            Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * Real.log x ^ A * z) * z := by ring
      rw [h2]
      exact h1
    have hrest : max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * (x ^ (11 / 20 + ε)) * z ^ 2
        ≤ z * (x ^ (11 / 20 + ε) / 2) * (Real.log x ^ A)⁻¹ := by
      calc max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
            Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * (x ^ (11 / 20 + ε)) * z ^ 2
          = (x ^ (11 / 20 + ε)) *
              (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64) *
                Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * z ^ 2) := by ring
        _ ≤ (x ^ (11 / 20 + ε)) * (z / (2 * Real.log x ^ A)) :=
            mul_le_mul_of_nonneg_left hK2z hY.le
        _ = z * (x ^ (11 / 20 + ε) / 2) * (Real.log x ^ A)⁻¹ := by
            rw [div_eq_mul_inv z (2 * Real.log x ^ A),
              show (2 * Real.log x ^ A)⁻¹ = 2⁻¹ * (Real.log x ^ A)⁻¹ from mul_inv _ _,
              div_eq_mul_inv (x ^ (11 / 20 + ε)) 2]
            ring
    refine And.intro ?_ ?_
    · exact p04_split_521_continuous hε hε8 v hc hDc x hKx q hq hqQ z hz1 hz2
    · intro y hy
      have hy1 : x ^ (11 / 20 + ε) / 2 ≤ y := hy.1
      have hy2 : y ≤ 3 * x ^ (11 / 20 + ε) := hy.2
      have hylb : (0 : ℝ) ≤ y := le_trans (div_nonneg hY.le (by norm_num)) hy1
      have hC1 : (1 : ℝ) ≤ max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) :=
        le_trans (le_trans (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 64)) (le_max_right _ _))
          (le_max_right M _)
      have hCy : x ^ (11 / 20 + ε) / 2 ≤ max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) * y :=
        calc x ^ (11 / 20 + ε) / 2 ≤ y := hy1
          _ = 1 * y := (one_mul y).symm
          _ ≤ max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) * y := mul_le_mul_of_nonneg_right hC1 hylb
      have hzLI : 0 ≤ z * (Real.log x ^ A)⁻¹ := mul_nonneg hznn (inv_nonneg.mpr hLA.le)
      have hfin : z * (x ^ (11 / 20 + ε) / 2) * (Real.log x ^ A)⁻¹ ≤
          max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) * z * y * (Real.log x ^ A)⁻¹ := by
        calc z * (x ^ (11 / 20 + ε) / 2) * (Real.log x ^ A)⁻¹
            = (z * (Real.log x ^ A)⁻¹) * (x ^ (11 / 20 + ε) / 2) := by ring
          _ ≤ (z * (Real.log x ^ A)⁻¹) * (max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) * y) :=
              mul_le_mul_of_nonneg_left hCy hzLI
          _ = max M (max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64)) * z * y * (Real.log x ^ A)⁻¹ := by ring
      have hP := p04_split_521_pointwise hε hε8 v hc hDc x hKx q hq hqQ z hz1 hz2 y ⟨hy1, hy2⟩
      rw [hLz]
      exact le_trans (le_trans hP hrest) hfin

end LeanLab.BHP1997.DecompC165d

/-
P0069 pages 3, 51 and 52. The constant reference and the centered moment for display 5.22.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04ContinuousReference
import LeanLab.BHP1997.P04PrincipalLinearization
import LeanLab.BHP1997.P04UpperCenteredLogBand
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex MeasureTheory Filter Decomp132 DecompC165b

/-- The lattice reference for display 5.22 has every logarithmic saving on
the paper's bounded Perron contour. P0069 pages 3 and 52. -/
theorem p04_constant_reference_perron_paper_scale {ε A : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≥ K, ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      0 ≤ z → z ≤ 6 * (q : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) →
      let Y := x ^ (11 / 20 + ε)
      let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let p (t : ℝ) := ∑ m ∈ rightInterval ε x,
        1 / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
      let N (y : ℝ) := (((rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℂ)
      let F (y : ℝ) := (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        p t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) - N y
      IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) ∧
        (∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2) ≤
          K * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
  let θ : ℝ := 11 / 20 + ε
  let b : ℝ := 1 / 20
  let r : ℝ := 1 / 16 - 1 / 10 ^ 5
  let K₀ : ℝ := 3 * (259200 / Real.pi + 1944 / Real.pi + 5 + 11664)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hb : 0 < b := by norm_num [b]
  have hrb : 0 < r - b := by norm_num [r, b]
  have hYInf := tendsto_rpow_atTop hθ
  have hRInf := (tendsto_rpow_atTop hrb).comp hYInf
  have hLogY := (isLittleO_log_rpow_rpow_atTop A (mul_pos hθ hb)).bound (show (0 : ℝ) < 1 by norm_num)
  have hU := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp Real.tendsto_log_atTop
  have hLogT := hU.eventually ((isLittleO_rpow_exp_atTop (3 * A)).bound (show (0 : ℝ) < 1 by norm_num))
  have hT3 := ((tendsto_rpow_atTop (show 0 < (2 / 3 : ℝ) by norm_num)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop (3 / θ))
  have hEventually : ∀ᶠ x : ℝ in atTop, 1 < x ∧ 2 ≤ x ^ θ ∧ 4 ≤ (x ^ θ) ^ (r - b) ∧
      ‖Real.log x ^ A‖ ≤ 1 * ‖x ^ (θ * b)‖ ∧
      ‖(Real.log x ^ (1 / 3 : ℝ)) ^ (3 * A)‖ ≤ 1 * ‖Real.exp (Real.log x ^ (1 / 3 : ℝ))‖ ∧
      3 / θ ≤ Real.log x ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hYInf.eventually (eventually_ge_atTop (2 : ℝ)),
      hRInf.eventually (eventually_ge_atTop (4 : ℝ)), hLogY, hLogT, hT3] with x hx hY hR hLY hLT hT
    exact ⟨hx, hY, hR, hLY, hLT, hT⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp hEventually
  refine ⟨max X K₀, (show 0 ≤ K₀ by dsimp [K₀]; positivity).trans (le_max_right _ _), ?_⟩
  intro x hx q hq hqQ z hz hzUp
  dsimp only
  let Y := x ^ θ
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let L := Real.log x ^ A
  let Q := (sieveQ ε x : ℝ)
  let P := (q : ℝ) * Q
  obtain ⟨hx1, hY, hRY, hLogY, hLogT, hT3⟩ := hX x ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hY0 : 0 < Y := by linarith [show 2 ≤ Y from hY]
  have hY1 : 1 ≤ Y := by linarith [show 2 ≤ Y from hY]
  have hT0 : 0 < T := Real.exp_pos _
  have hT1 : 1 ≤ T := Real.one_le_exp (Real.rpow_nonneg hlog.le _)
  have hL0 : 0 < L := Real.rpow_pos_of_pos hlog _
  have hLY : L ≤ Y ^ b := by
    change ‖L‖ ≤ 1 * ‖x ^ (θ * b)‖ at hLogY
    simp only [Real.norm_eq_abs, abs_of_pos hL0, abs_of_pos (Real.rpow_pos_of_pos hx0 (θ * b)),
      one_mul] at hLogY
    simpa only [Real.rpow_mul hx0.le, Y] using hLogY
  have hLT : L ≤ T := by
    change ‖(Real.log x ^ (1 / 3 : ℝ)) ^ (3 * A)‖ ≤ 1 * ‖T‖ at hLogT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT0, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hlog.le _) _),
      ← Real.rpow_mul hlog.le, show (1 / 3 : ℝ) * (3 * A) = A by ring] at hLogT
    exact hLogT
  have hLen : (1 + T) ^ 2 * T ≤ 4 * Y := by
    have hExp : 3 * Real.log x ^ (1 / 3 : ℝ) ≤ θ * Real.log x := by
      have hm := mul_le_mul_of_nonneg_left hT3 (show 0 ≤ θ * Real.log x ^ (1 / 3 : ℝ) by positivity)
      have hPow : Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) = Real.log x := by
        rw [← Real.rpow_add hlog, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
      calc
        _ = (θ * Real.log x ^ (1 / 3 : ℝ)) * (3 / θ) := by field_simp
        _ ≤ _ := hm
        _ = _ := by rw [mul_assoc, hPow]
    have hCube : T ^ 3 ≤ Y := by
      dsimp only [T, Y]
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hx0]
      exact Real.exp_le_exp.mpr (by simpa [mul_comm θ] using hExp)
    calc
      _ ≤ (2 * T) ^ 2 * T := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) hT0.le
      _ = 4 * T ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have hQform : Q = (⌊Y ^ r / 2⌋₊ : ℝ) := by
    dsimp only [Q, sieveQ]
    rw [← Real.rpow_mul hY0.le, show ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2) = r by
      dsimp [r]; ring]
  have hQUpper : Q ≤ Y ^ (1 / 16 : ℝ) := by
    rw [hQform]
    calc
      _ ≤ Y ^ r / 2 := Nat.floor_le (by positivity)
      _ ≤ Y ^ r := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [r])
  have hQLower : Y ^ b ≤ Q := by
    have hExp : Y ^ (r - b) * Y ^ b = Y ^ r := by
      rw [← Real.rpow_add hY0, sub_add_cancel]
    have hFour : 4 * Y ^ b ≤ Y ^ r := hExp ▸
      mul_le_mul_of_nonneg_right hRY (Real.rpow_nonneg hY0.le _)
    have hYb : 1 ≤ Y ^ b := Real.one_le_rpow hY1 hb.le
    rw [hQform]
    have hRound (U V : ℝ) (hUV : 4 * U ≤ V) (hU : 1 ≤ U) : U ≤ (⌊V / 2⌋₊ : ℝ) := by
      linarith only [hUV, hU, Nat.lt_floor_add_one (V / 2)]
    exact hRound _ _ hFour hYb
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hP1 : 1 ≤ P := by
    have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    exact (Real.one_le_rpow hY1 hb.le).trans (hQLower.trans (by dsimp [P]; nlinarith))
  have hLP : L ≤ P := by
    have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    exact hLY.trans (hQLower.trans (by dsimp [P]; nlinarith))
  have hL'Y : L ≤ Y := by
    calc
      L ≤ Y ^ b := hLY
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [b])
      _ = Y := Real.rpow_one Y
  have hPL : P * L ≤ Y := by
    have hqR : (q : ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hqQ
    have hPup : P ≤ Y ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ Q * Q := mul_le_mul_of_nonneg_right hqR hQ0
        _ ≤ Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) :=
          mul_le_mul hQUpper hQUpper hQ0 (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hY0, show (1 / 16 : ℝ) + 1 / 16 = 1 / 8 by norm_num]
    calc
      _ ≤ Y ^ (1 / 8 : ℝ) * Y ^ b := mul_le_mul hPup hLY hL0.le (by positivity)
      _ = Y ^ ((1 / 8 : ℝ) + b) := by rw [Real.rpow_add hY0]
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [b])
      _ = Y := Real.rpow_one Y
  have hz' : z * Y ≤ 6 * P := by
    apply (le_div_iff₀ hY0).mp
    simpa only [P, Q, Y, θ, mul_assoc] using hzUp
  have hzL : z ≤ 6 / L := by
    have h := mul_le_mul_of_nonneg_right hz' hL0.le
    have h' := mul_le_mul_of_nonneg_left hPL (show (0 : ℝ) ≤ 6 by norm_num)
    apply (le_div_iff₀ hL0).mpr
    exact le_of_mul_le_mul_right (by nlinarith only [h, h']) hY0
  have hzSq : z ^ 2 * Y ^ 2 ≤ 36 * P ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hz hY0.le) hz' 2
    nlinarith only [h]
  let S := P ^ 2 * Y / L
  have hS₀ : 0 ≤ S := by dsimp [S]; positivity
  have hSP : P ^ 2 ≤ S := by
    apply (le_div_iff₀ hL0).mpr
    exact mul_le_mul_of_nonneg_left hL'Y (sq_nonneg _)
  have hSY : Y ≤ S := by
    apply (le_div_iff₀ hL0).mpr
    have hPSq : P ≤ P ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hP1 hP0]
    simpa only [mul_comm Y L] using mul_le_mul_of_nonneg_right (hLP.trans hPSq) hY0.le
  have hTinv : 1 / T ≤ 1 / L := one_div_le_one_div_of_le hL0 hLT
  have hB₁ : z ^ 2 * (1800 * Y * T * (1 + T) ^ 2 / Real.pi) ≤ 259200 / Real.pi * S := by
    calc
      _ = (1800 / Real.pi) * (z ^ 2 * Y) * ((1 + T) ^ 2 * T) := by ring
      _ ≤ (1800 / Real.pi) * (z ^ 2 * Y) * (4 * Y) := by gcongr
      _ = (7200 / Real.pi) * (z ^ 2 * Y ^ 2) := by ring
      _ ≤ (7200 / Real.pi) * (36 * P ^ 2) := by gcongr
      _ = (259200 / Real.pi) * P ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hB₂ : z ^ 2 * (54 * Y ^ 3 / (Real.pi * T)) ≤ 1944 / Real.pi * S := by
    calc
      _ = (54 / Real.pi) * (z ^ 2 * Y ^ 2) * (Y / T) := by ring
      _ ≤ (54 / Real.pi) * (36 * P ^ 2) * (Y / T) := by gcongr
      _ ≤ (54 / Real.pi) * (36 * P ^ 2) * (Y / L) := by
        have hYL : Y / T ≤ Y / L := by
          simpa only [div_eq_mul_inv, one_div, one_mul] using mul_le_mul_of_nonneg_left hTinv hY0.le
        gcongr
      _ = _ := by dsimp [S]; ring
  have hB₃ : 54 * Y ^ 3 * z ^ 3 ≤ 11664 * S := by
    calc
      _ = 54 * (z ^ 2 * Y ^ 2) * (Y * z) := by ring
      _ ≤ 54 * (36 * P ^ 2) * (Y * z) := by gcongr
      _ ≤ 54 * (36 * P ^ 2) * (Y * (6 / L)) := by gcongr
      _ = _ := by dsimp [S]; ring
  have hRef := p04_constant_reference_perron_window_error hY hT0 hz
  refine ⟨hRef.1, hRef.2.trans ?_⟩
  change 3 * (z ^ 2 * (1800 * Y * T * (1 + T) ^ 2 / Real.pi + 54 * Y ^ 3 / (Real.pi * T)) +
      (5 * Y + 54 * Y ^ 3 * z ^ 3)) ≤ max X K₀ * P ^ 2 * Y * Real.log x ^ (-A)
  rw [Real.rpow_neg hlog.le]
  change _ ≤ max X K₀ * P ^ 2 * Y * L⁻¹
  calc
    _ ≤ K₀ * S := by dsimp only [K₀]; linarith only [hB₁, hB₂, hB₃, hSY]
    _ ≤ max X K₀ * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS₀
    _ = _ := by dsimp [S]; ring


/-- A square moment for the centered normalized polynomial on the full
bounded contour gives display 5.22. The density hypothesis already bounds
the low band. CONDITIONAL on the full-height centered square moment.
P0069 pages 51 and 52 displays 5.17 and 5.22. -/
theorem p04_principal_522_of_centered_moment
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hM : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ B, 1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      (∫ t in (-T)..T,
        ‖∑ m ∈ rightInterval ε x,
          (((upperNormCoeff ε (fun x m => v / D x m) x m - v / Real.log Y : ℝ) : ℂ)) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
        B * Y * Real.log x ^ (-A)) :
    type_of% (p04_principal_522_k922 hε hε8 v hc hDc hDLip hDpre) := by
  intro A hA
  obtain ⟨B, hB, hM⟩ := hM A hA
  obtain ⟨R, hR, hRef⟩ := p04_constant_reference_perron_paper_scale (A := A) hε
  let S := max (Real.exp 2) (max B R)
  let L₀ := max S (324 / Real.pi * B + 2 * |v| ^ 2 * R)
  refine ⟨L₀, ?_⟩
  intro x hx q hq hqQ z hz₁ hz₂
  dsimp only
  let Y := x ^ (11 / 20 + ε)
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let P := (q : ℝ) * sieveQ ε x
  let J := rightInterval ε x
  let W y := J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)
  let d := ((v / Real.log Y : ℝ) : ℂ)
  let a (m : ℕ) := (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ)
  let s (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
  let G (t : ℝ) := ∑ m ∈ J, a m * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s t
  let g (t : ℝ) := ∑ m ∈ J, (a m - d) / (m : ℂ) ^ s t
  let p (t : ℝ) := ∑ m ∈ J, (1 : ℂ) / (m : ℂ) ^ s t
  let H (f : ℝ → ℂ) (y : ℝ) := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, f t * (y : ℂ) ^ s t
  let F (y : ℝ) := (z : ℂ) * H G y - ∑ _ ∈ W y, d
  let E (y : ℝ) := (z : ℂ) * H p y - ((W y).card : ℂ)
  let U (y : ℝ) := (z : ℂ) * H g y
  let Z (y : ℝ) := d * E y
  have hxS : S ≤ x := (le_max_left _ _).trans hx
  have hx2 : Real.exp 2 ≤ x := (le_max_left _ _).trans hxS
  have hxB : B ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxS)
  have hxR : R ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxS)
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx2
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hT : 0 ≤ T := (Real.exp_pos _).le
  have hOrd : Y / 2 ≤ 3 * Y := by linarith
  have hLog : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx2
  have hLogY : 1 ≤ Real.log Y := by
    rw [show Y = x ^ (11 / 20 + ε) from rfl, Real.log_rpow hx0]
    nlinarith only [hLog, hε, mul_nonneg (by linarith : 0 ≤ Real.log x - 2) hε.le]
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hz₀ : 0 ≤ z := (div_nonneg hP (by positivity)).trans hz₁
  have hzP : z * Y ≤ 6 * P := (le_div_iff₀ hY).mp (by simpa only [P, mul_assoc] using hz₂)
  have hqY : z ^ 2 * Y ^ 2 ≤ 36 * P ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hz₀ hY.le) hzP 2
    nlinarith only [h]
  have hg : Continuous g := DQLeaf518Split.dirichlet_poly_continuous J (fun m => a m - d)
  have hp : Continuous p := DQLeaf518Split.dirichlet_poly_continuous J (fun _ => (1 : ℂ))
  have hG : Continuous G :=
    DQLeaf518Split.dirichlet_poly_continuous J (fun m => a m * (1 : DirichletCharacter ℂ q) (m : ZMod q))
  have hGsplit (t : ℝ) : G t = g t + d * p t := by
    dsimp only [G, g, p]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [show a m * (1 : DirichletCharacter ℂ q) (m : ZMod q) = a m from
      upper_normalized_principal_eq hε hε8 hq hqQ (fun x m => v / D x m) m]
    ring
  have hF (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) : F y = U y + Z y := by
    have hy₀ : 0 < y := (show 0 < Y / 2 by positivity).trans_le hy.1
    have hPow : Continuous (fun t : ℝ => (y : ℂ) ^ s t) :=
      Continuous.const_cpow (by dsimp [s]; fun_prop) (Or.inl (by exact_mod_cast hy₀.ne'))
    have hi (f : ℝ → ℂ) (hf : Continuous f) :
        IntervalIntegrable (fun t => f t * (y : ℂ) ^ s t) volume (-T) T :=
      (hf.mul hPow).intervalIntegrable _ _
    have hH : H G y = H g y + d * H p y := by
      dsimp only [H]
      simp only [hGsplit, add_mul, mul_assoc]
      rw [intervalIntegral.integral_add (hi g hg) (by
        simpa only [mul_assoc] using (hi p hp).const_mul d),
        intervalIntegral.integral_const_mul]
      ring
    simp only [F, U, Z, E, hH, Finset.sum_const, nsmul_eq_mul]
    ring
  have hUI : IntervalIntegrable (fun y => ‖U y‖ ^ 2) volume (Y / 2) (3 * Y) :=
    ((continuousOn_const.mul (p04_linear_perron_continuousOn g hg
      (T := T) (b := 3 * Y) (by positivity))).norm.pow 2).intervalIntegrable_of_Icc hOrd
  have hRd : ‖d‖ ^ 2 ≤ |v| ^ 2 := by
    simp only [d, norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ Real.log Y by linarith)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (abs_nonneg _) hLogY) 2
  have hE := hRef x hxR q hq hqQ z hz₀ hz₂
  have hEI : IntervalIntegrable (fun y => ‖E y‖ ^ 2) volume (Y / 2) (3 * Y) := hE.1
  have hZI : IntervalIntegrable (fun y => ‖Z y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    simp only [Z, norm_mul, mul_pow]
    exact hEI.const_mul _
  let S₀ := P ^ 2 * Y * Real.log x ^ (-A)
  have hS₀ : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have hEbound : (∫ y in (Y / 2)..(3 * Y), ‖E y‖ ^ 2) ≤ R * S₀ := by
    have he := hE.2
    dsimp [S₀, P] at *
    convert he using 1
    ring
  have hZbound : (∫ y in (Y / 2)..(3 * Y), ‖Z y‖ ^ 2) ≤ |v| ^ 2 * R * S₀ := by
    simp only [Z, norm_mul, mul_pow, intervalIntegral.integral_const_mul]
    calc
      _ ≤ ‖d‖ ^ 2 * (R * S₀) := mul_le_mul_of_nonneg_left hEbound (sq_nonneg _)
      _ ≤ |v| ^ 2 * (R * S₀) := mul_le_mul_of_nonneg_right hRd (mul_nonneg hR hS₀)
      _ = _ := by ring
  have hMBound : (∫ t in (-T)..T, ‖g t‖ ^ 2) ≤ B * Y * Real.log x ^ (-A) := by
    simpa only [g, a, d, ← ofReal_sub] using hM x hxB (hq.trans hqQ)
  have hUbound : (∫ y in (Y / 2)..(3 * Y), ‖U y‖ ^ 2) ≤ (162 / Real.pi * B) * S₀ := by
    simp only [U, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hz₀, mul_pow,
      intervalIntegral.integral_const_mul]
    calc
      _ ≤ z ^ 2 * ((9 * Y ^ 2 / (2 * Real.pi)) * ∫ t in (-T)..T, ‖g t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (p04_linear_perron_energy g hg hT hY) (sq_nonneg _)
      _ ≤ z ^ 2 * ((9 * Y ^ 2 / (2 * Real.pi)) * (B * Y * Real.log x ^ (-A))) := by gcongr
      _ = (9 / (2 * Real.pi)) * (z ^ 2 * Y ^ 2) * (B * Y * Real.log x ^ (-A)) := by ring
      _ ≤ (9 / (2 * Real.pi)) * (36 * P ^ 2) * (B * Y * Real.log x ^ (-A)) := by gcongr
      _ = _ := by dsimp [S₀]; ring
  have hDom := (hUI.const_mul 2).add (hZI.const_mul 2)
  have hPoint (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
      ‖F y‖ ^ 2 ≤ 2 * ‖U y‖ ^ 2 + 2 * ‖Z y‖ ^ 2 := by
    rw [hF y hy]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖U y‖ - ‖Z y‖)])
  have hFI : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    have hH := p04_linear_perron_continuousOn G hG (T := T) (b := 3 * Y) (by positivity : 0 < Y / 2)
    have hW := Task308.window_sum_measurable J (fun _ => d) z
    have hFmeas : AEStronglyMeasurable F (volume.restrict (Set.Icc (Y / 2) (3 * Y))) :=
      ((continuousOn_const.mul hH).aestronglyMeasurable measurableSet_Icc).sub hW.aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hOrd] at hDom ⊢
    refine Integrable.mono' hDom ((continuous_pow 2).comp_aestronglyMeasurable hFmeas.norm) ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint y hy)
  refine ⟨hFI, ?_⟩
  have hI := intervalIntegral.integral_mono_on hOrd hFI hDom hPoint
  rw [intervalIntegral.integral_add (hUI.const_mul 2) (hZI.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  change (∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2) ≤ L₀ * P ^ 2 * Y * Real.log x ^ (-A)
  calc
    _ ≤ 2 * ((162 / Real.pi * B) * S₀) + 2 * (|v| ^ 2 * R * S₀) := by linarith only [hI, hUbound, hZbound]
    _ = (324 / Real.pi * B + 2 * |v| ^ 2 * R) * S₀ := by ring
    _ ≤ L₀ * S₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hS₀
    _ = _ := by dsimp [S₀]; ring

/-- The upper part of the positive centered frequency interval suffices for
display 5.22. The cumulative comparison provides the low band, and real
coefficients give the reflection. CONDITIONAL on the positive higher band.
P0069 pages 51 and 52 displays 5.17 and 5.22. -/
theorem p04_principal_522_of_positive_centered_band
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hPos : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ B, 1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      (∫ t in (Real.log x)..T,
        ‖∑ m ∈ rightInterval ε x,
          ((upperNormCoeff ε (fun x m => v / D x m) x m - v / Real.log Y : ℝ) : ℂ) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
        B * Y * Real.log x ^ (-A)) :
    type_of% (p04_principal_522_k922 hε hε8 v hc hDc hDLip hDpre) := by
  apply p04_principal_522_of_centered_moment hε hε8 v hc hDc hDLip hDpre
  intro A hA
  obtain ⟨B, hB, hPos⟩ := hPos A hA
  let b := (A + 1) / 2
  obtain ⟨C, hC⟩ := p04_upper_centered_log_band hε hε8 v hc hDc hDLip hDpre
    (B := 1) (A := b) (by norm_num) (by dsimp [b]; positivity)
  have hU := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp Real.tendsto_log_atTop
  have hE := hU.eventually ((isLittleO_rpow_exp_atTop 3).bound (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hE
  let M := max C 0
  let B₀ := max (max (Real.exp 1) (max B (max C X))) (2 * B + 2 * M ^ 2)
  refine ⟨B₀, (show 0 ≤ 2 * B + 2 * M ^ 2 by positivity).trans (le_max_right _ _), ?_⟩
  intro x hx hxQ Y T
  let L := Real.log x
  let J := rightInterval ε x
  let a (m : ℕ) : ℝ := upperNormCoeff ε (fun x m => v / D x m) x m - v / Real.log Y
  let g (t : ℝ) := ∑ m ∈ J, (a m : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let f (t : ℝ) := ‖g t‖ ^ 2
  have hx' : max (Real.exp 1) (max B (max C X)) ≤ x := (le_max_left _ _).trans hx
  have hx₁ : Real.exp 1 ≤ x := (le_max_left _ _).trans hx'
  have hxB : B ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx')
  have hxC : C ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx'))
  have hxX : X ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx'))
  have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx₁
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hx₀).mpr hx₁
  have hL : 0 < L := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hx₀ _
  have hT : 0 < T := Real.exp_pos _
  have hLT : L ≤ T := by
    have he := hX x hxX
    change ‖(L ^ (1 / 3 : ℝ)) ^ (3 : ℝ)‖ ≤ 1 * ‖T‖ at he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hL.le _) _), ← Real.rpow_mul hL.le,
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at he
    exact he
  have hf : Continuous f := (DQLeaf518Split.dirichlet_poly_continuous J (fun m => (a m : ℂ))).norm.pow 2
  have hEven : (∫ t in (-T)..(-L), f t) = ∫ t in L..T, f t := by
    rw [← intervalIntegral.integral_comp_neg f (a := L) (b := T)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hchar (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
      rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
    have hnorm := LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star a J
      (1 : DirichletCharacter ℂ 1) t
    simp only [star_one, hchar, mul_one, Thm4.half] at hnorm
    simp only [f, g, hnorm]
  have hpos : (∫ t in L..T, f t) ≤ B * Y * L ^ (-A) := hPos x hxB hxQ
  have hLowPt (t : ℝ) (ht : t ∈ Set.Icc (-L) L) : f t ≤ M ^ 2 * Y * L ^ (-(A + 1)) := by
    have hAbs : |t| ≤ L := abs_le.mpr ht
    have hb₀ := hC x hxC 1 le_rfl (by exact_mod_cast hxQ) t (by simpa only [Real.rpow_one] using hAbs)
    have hNorm : ‖g t‖ ≤ M * Y ^ (1 / 2 : ℝ) * L ^ (-b) := by
      have h₀ : ‖g t‖ ≤ C * Y ^ (1 / 2 : ℝ) * L ^ (-b) := by
        simpa only [g, a, J, ← ofReal_sub, upper_normalized_principal_eq hε hε8
          (q := 1) le_rfl hxQ, ← ofReal_div] using hb₀
      exact h₀.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    have hY₂ : (Y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = Y := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hY.le,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    have hL₂ : (L ^ (-b)) ^ (2 : ℕ) = L ^ (-(A + 1)) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hL.le]
      congr 1
      dsimp [b]
      ring
    have hs := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    rw [mul_pow, mul_pow, hY₂, hL₂] at hs
    exact hs
  have hLow : (∫ t in (-L)..L, f t) ≤ 2 * M ^ 2 * Y * L ^ (-A) := by
    have hOrd : -L ≤ L := by linarith
    have h := intervalIntegral.integral_mono_on (μ := volume) hOrd (hf.intervalIntegrable (-L) L)
      (intervalIntegrable_const (c := M ^ 2 * Y * L ^ (-(A + 1)))) hLowPt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc
      _ ≤ _ := h
      _ = (2 * M ^ 2 * Y) * (L ^ (1 : ℝ) * L ^ (-(A + 1))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hL, show (1 : ℝ) + -(A + 1) = -A by ring]
  change (∫ t in (-T)..T, f t) ≤ B₀ * Y * L ^ (-A)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-T) L)
    (hf.intervalIntegrable L T), ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-T) (-L)) (hf.intervalIntegrable (-L) L), hEven]
  calc
    _ ≤ (2 * B + 2 * M ^ 2) * Y * L ^ (-A) := by linarith only [hpos, hLow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hY.le) (Real.rpow_nonneg hL.le _)

end LeanLab.BHP1997.DecompC165d

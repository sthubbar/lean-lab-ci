import LeanLab.BHP1997.Route1129UpslackDensitySplit
import LeanLab.BHP1997.ShortMeanSquarePerturbation
import LeanLab.BHP1997.ShortMeanSquareScaling
import LeanLab.BHP1997.P04PrincipalProfileTransfer

/-!
P0069 pages 3, 51 and 53. The moving-window bound for one admissible density
profile transfers to any other admissible profile of the same raw weight.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open DecompC165b Real

/-- Averaging a Lipschitz function on J over a nearby subinterval gives
pointwise logarithmic saving from prefix sums with every logarithmic saving. -/
theorem upper_pointwise_of_small_prefixes {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    {f : ℝ → ℕ → ℝ}
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |f x m - f x n| ≤ (K / x ^ (11 / 20 + ε)) * |(m : ℝ) - n|)
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ t : ℕ, t ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
        |∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ t, f x m| ≤
          C * x ^ (11 / 20 + ε) * log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ m ∈ rightInterval ε x, |f x m| ≤ C * log x ^ (-A) := by
  intro A hA
  obtain ⟨B, hB, hBpre⟩ := hPre (2 * A) (by linarith)
  have hlarge := (isLittleO_log_rpow_rpow_atTop A
    (by linarith : 0 < 11 / 20 + ε)).bound (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hlarge
  let C := max (max X B) (max (exp 1) (16 * B + K))
  have hXC : X ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have heC : exp 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hconst : 16 * B + K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (exp_pos 1).le.trans heC, fun x hx m hm => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let G := log x ^ A
  have hx0 : 0 < x := (exp_pos 1).trans_le (heC.trans hx)
  have hlog : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) (heC.trans hx)
  have hlog0 : 0 < log x := zero_lt_one.trans_le hlog
  have hY : 0 < Y := rpow_pos_of_pos hx0 _
  have hG : 1 ≤ G := one_le_rpow hlog hA.le
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hGY : 8 * G ≤ Y := by
    have h := hX x (hXC.trans hx)
    change ‖G‖ ≤ (1 / 8 : ℝ) * ‖Y‖ at h
    rw [Real.norm_of_nonneg hG0.le, Real.norm_of_nonneg hY.le] at h
    linarith only [h]
  let n := ⌊Y / (4 * G)⌋₊
  have hscale : 0 < 4 * G := by positivity
  have hnf := Nat.lt_floor_add_one (Y / (4 * G))
  have hnhi : (n : ℝ) ≤ Y / (4 * G) := Nat.floor_le (by positivity)
  have hnlo : Y / (8 * G) ≤ (n : ℝ) := by
    have htwo : 2 ≤ Y / (4 * G) := (le_div_iff₀ hscale).mpr (by linarith only [hGY])
    have hhalf : Y / (8 * G) = Y / (4 * G) / 2 := by ring
    change Y / (4 * G) < (n : ℝ) + 1 at hnf
    rw [hhalf]
    linarith only [htwo, hnf]
  have hn0 : 0 < (n : ℝ) := (by positivity : 0 < Y / (8 * G)).trans_le hnlo
  have hn : 0 < n := by exact_mod_cast hn0
  have hab : ⌊Y⌋₊ + n ≤ ⌊2 * Y⌋₊ := by
    have ha := Nat.floor_le hY.le
    have hb := Nat.lt_floor_add_one (2 * Y)
    have hY8 : 8 ≤ Y := by linarith only [hG, hGY]
    have hnquarter : (n : ℝ) ≤ Y / 4 := hnhi.trans
      (div_le_div_of_nonneg_left hY.le (by norm_num) (by linarith only [hG]))
    exact_mod_cast (show (↑⌊Y⌋₊ : ℝ) + n ≤ ↑⌊2 * Y⌋₊ by linarith)
  have hpoint := upper_prefix_lipschitz_pointwise hn hab
    (div_nonneg hK hY.le) (hLip x) (hBpre x (hBC.trans hx)) hm
  have hpow : log x ^ (-A) = 1 / G := by rw [rpow_neg hlog0.le, one_div]
  have hpow₂ : log x ^ (-(2 * A)) = 1 / G ^ 2 := by
    rw [show -(2 * A) = -(A * 2) by ring, rpow_neg hlog0.le, rpow_mul hlog0.le,
      Real.rpow_two, one_div]
  have hlow : 2 * (B * Y * log x ^ (-(2 * A))) / (n : ℝ) ≤ 16 * B / G := by
    rw [hpow₂]
    calc
      _ ≤ 2 * (B * Y * (1 / G ^ 2)) / (Y / (8 * G)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hnlo
      _ = _ := by field_simp; ring
  have hup : K / Y * (n : ℝ) ≤ K / G := by
    calc
      _ ≤ K / Y * (Y / (4 * G)) :=
        mul_le_mul_of_nonneg_left hnhi (div_nonneg hK hY.le)
      _ = K / (4 * G) := by field_simp
      _ ≤ K / G :=
        div_le_div_of_nonneg_left hK hG0 (by linarith only [hG])
  have hfinish : (16 * B + K) / G ≤ C * log x ^ (-A) := by
    rw [hpow, mul_one_div]
    exact div_le_div_of_nonneg_right hconst hG0.le
  have hparts := add_le_add hlow hup
  rw [← add_div] at hparts
  exact hpoint.trans (hparts.trans hfinish)

/-- Two admissible Lipschitz profiles of the upper raw weight agree pointwise
to every logarithmic power on J. -/
theorem upper_raw_profiles_agree_logarithmically {ε K K' : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D D' : ℝ → ℕ → ℝ}
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ m ∈ rightInterval ε x, |D x m - D' x m| ≤ C * log x ^ (-A) := by
  let K₀ := |K| + |K'|
  have hK₀ : 0 ≤ K₀ := by positivity
  apply upper_pointwise_of_small_prefixes hε hK₀ (f := fun x m => D x m - D' x m)
  · intro x m hm n hn
    have hY : 0 < x ^ (11 / 20 + ε) := by
      have hm' := Finset.mem_Ioc.mp hm
      by_contra! hneg
      have hfloor : ⌊2 * x ^ (11 / 20 + ε)⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
      rw [hfloor] at hm'
      omega
    calc
      _ = |(D x m - D x n) - (D' x m - D' x n)| := by congr 1; ring
      _ ≤ |D x m - D x n| + |D' x m - D' x n| := abs_sub _ _
      _ ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε) +
          K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε) :=
        add_le_add (hLip x m hm n hn) (hLip' x m hm n hn)
      _ ≤ |K| * |(m : ℝ) - n| / x ^ (11 / 20 + ε) +
          |K'| * |(m : ℝ) - n| / x ^ (11 / 20 + ε) := by gcongr <;> exact le_abs_self _
      _ = _ := by dsimp [K₀]; ring
  · intro A hA
    obtain ⟨C₁, h₁⟩ := hPre (A + 1) (by linarith)
    obtain ⟨C₂, h₂⟩ := hPre' (A + 1) (by linarith)
    let B := max (max C₁ C₂) (max (exp 1) (|C₁| + |C₂|))
    have hB1 : C₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    have hB2 : C₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    have hBe : exp 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hBsum : |C₁| + |C₂| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨B, (exp_pos 1).le.trans hBe, fun x hx t ht => ?_⟩
    let Y := x ^ (11 / 20 + ε)
    let L := log x
    have hx0 : 0 < x := (exp_pos 1).trans_le (hBe.trans hx)
    have hY : 0 < Y := rpow_pos_of_pos hx0 _
    have hL : 0 < L := by
      have h := log_le_log (exp_pos 1) (hBe.trans hx)
      rw [log_exp] at h
      exact zero_lt_one.trans_le h
    have hlogY : log Y = (11 / 20 + ε) * L := log_rpow hx0 _
    have hLy : 0 < log Y := by rw [hlogY]; positivity
    have hLyL : log Y ≤ L := by
      rw [hlogY]
      exact mul_le_of_le_one_left hL.le (by linarith)
    have ht' : (t : ℝ) ≤ 2 * Y :=
      (by exact_mod_cast ht : (t : ℝ) ≤ ↑⌊2 * Y⌋₊).trans (Nat.floor_le (by positivity))
    have hF : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ (t : ℝ)) =
        Finset.Ioc ⌊Y⌋₊ t := by
      rw [Decomp514a.rightInterval_filter_eq ε x t (Nat.cast_nonneg _), Nat.floor_natCast,
        min_eq_right ht]
    have hP₁ := h₁ x (hB1.trans hx) t ht'
    have hP₂ := h₂ x (hB2.trans hx) t ht'
    rw [hF] at hP₁ hP₂
    let P := fun j => upperRawWeight ε Y j - D x j / log Y
    let Q := fun j => upperRawWeight ε Y j - D' x j / log Y
    let I := Finset.Ioc ⌊Y⌋₊ t
    have heq : ∑ j ∈ I, (D x j - D' x j) =
        log Y * ((∑ j ∈ I, Q j) - ∑ j ∈ I, P j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [P, Q]
      field_simp
      ring
    have hPQ : |(∑ j ∈ I, Q j) - ∑ j ∈ I, P j| ≤ B * Y * L ^ (-(A + 1)) := by
      calc
        _ ≤ |∑ j ∈ I, Q j| + |∑ j ∈ I, P j| := abs_sub _ _
        _ ≤ C₂ * Y * L ^ (-(A + 1)) + C₁ * Y * L ^ (-(A + 1)) := add_le_add hP₂ hP₁
        _ ≤ |C₂| * Y * L ^ (-(A + 1)) + |C₁| * Y * L ^ (-(A + 1)) := by
          gcongr <;> exact le_abs_self _
        _ = (|C₁| + |C₂|) * Y * L ^ (-(A + 1)) := by ring
        _ ≤ _ := by gcongr
    change |∑ j ∈ I, (D x j - D' x j)| ≤ B * Y * L ^ (-A)
    rw [heq, abs_mul, abs_of_pos hLy]
    calc
      _ ≤ log Y * (B * Y * L ^ (-(A + 1))) := mul_le_mul_of_nonneg_left hPQ hLy.le
      _ ≤ L * (B * Y * L ^ (-(A + 1))) := mul_le_mul_of_nonneg_right hLyL (by positivity)
      _ = B * Y * (L ^ (1 : ℝ) * L ^ (-(A + 1))) := by rw [rpow_one]; ring
      _ = _ := by rw [← rpow_add hL]; congr 1; ring

/-- P0069 page 53, stability of the normalized upper weight under an admissible
change of density profile. CONDITIONAL on the two uniform cumulative density estimates. -/
theorem upper_norm_profiles_agree_logarithmically {ε v c c' K K' : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D D' : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hD : ∀ x m, c ≤ D x m) (hD' : ∀ x m, c' ≤ D' x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A))
    : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ m ∈ rightInterval ε x,
        |upperNormCoeff ε (fun x m => v / D x m) x m -
          upperNormCoeff ε (fun x m => v / D' x m) x m| ≤ C * log x ^ (-A) := by
  intro A hA
  obtain ⟨B, hB, hclose⟩ :=
    upper_raw_profiles_agree_logarithmically hε hε8 hLip hLip' hPre hPre' A hA
  let C := max (max B 4) (|v| * B / (c * c') * (1 + 18 + 18 ^ 2 + 18 ^ 3))
  refine ⟨C, by dsimp [C]; positivity, fun x hx m hm => ?_⟩
  have hxB : B ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx4 : 4 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  let Y := x ^ (11 / 20 + ε)
  have hY : 2 ≤ Y := upper_Y_ge_two hε hx4
  have hm0 : m ≠ 0 := by
    have h := (Finset.mem_Ioc.mp hm).1
    omega
  have hmhi : (m : ℝ) ≤ 2 * Y :=
    (by exact_mod_cast (Finset.mem_Ioc.mp hm).2 : (m : ℝ) ≤ ↑⌊2 * Y⌋₊).trans
      (Nat.floor_le (by linarith : 0 ≤ 2 * Y))
  have hraw := upper_raw_abs_le hε8 hY hm0 hmhi
  have hDc : 0 < D x m := hc.trans_le (hD x m)
  have hDc' : 0 < D' x m := hc'.trans_le (hD' x m)
  have hcc : 0 < c * c' := mul_pos hc hc'
  have hden : c * c' ≤ D x m * D' x m :=
    mul_le_mul (hD x m) (hD' x m) hc'.le hDc.le
  have hdelta := hclose x hxB m hm
  have hlog : 0 ≤ log x := log_nonneg (by linarith)
  have hcoef : |v / D x m - v / D' x m| ≤
      |v| * (B * log x ^ (-A)) / (c * c') := by
    rw [show v / D x m - v / D' x m = v * (D' x m - D x m) / (D x m * D' x m) by
      field_simp, abs_div, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hDc hDc')]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdelta (abs_nonneg _))
      (mul_nonneg hDc.le hDc'.le)).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (abs_nonneg _) (mul_nonneg hB (rpow_nonneg hlog _))) hcc hden)
  simp only [upperNormCoeff, show 2 ≤ x ^ (11 / 20 + ε) from hY, hm, and_self,
    ↓reduceIte, ← sub_mul, abs_mul]
  calc
    _ ≤ (|v| * (B * log x ^ (-A)) / (c * c')) * (1 + 18 + 18 ^ 2 + 18 ^ 3) :=
      mul_le_mul hcoef hraw (abs_nonneg _) (by positivity)
    _ = (|v| * B / (c * c') * (1 + 18 + 18 ^ 2 + 18 ^ 3)) * log x ^ (-A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hlog _)

/-- Display 5.22 for one admissible profile implies the same estimate for another.
P0069 pages 52 and 53. CONDITIONAL on the two cumulative comparisons and display 5.22 for D'. -/
theorem p04_principal_522_of_one_profile
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D D' : ℝ → ℕ → ℝ} {c c' K K' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hD : ∀ x m, c ≤ D x m) (hD' : ∀ x m, c' ≤ D' x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (h522 : type_of% (p04_principal_522_k922 hε hε8 v hc' hD' hLip' hPre')) :
    type_of% (p04_principal_522_k922 hε hε8 v hc hD hLip hPre) := by
  exact p04_principal_522_of_close_coefficients hε hε8 v hc hc' hD hD' hLip hLip' hPre hPre'
    (upper_norm_profiles_agree_logarithmically hε hε8 hc hc' hD hD' hLip hLip' hPre hPre') h522

/-- The slack moving-window problem for all admissible profiles reduces to
the estimate for one admissible profile at the same density. -/
theorem upper_slack_window_of_one_profile {ε v c c' K K' : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D D' : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hD : ∀ x m, c ≤ D x m) (hD' : ∀ x m, c' ≤ D' x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A))
    (hwindow : Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D' x m))) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  apply Task308.short_mean_square_of_pointwise_perturbation hwindow
  exact upper_norm_profiles_agree_logarithmically hε hε8 hc hc' hD hD' hLip hLip' hPre hPre'

/-- The unit-density short-window estimate for a profile gives the estimate
at every target density by scalar multiplication. -/
theorem upper_slack_window_of_unit_density {ε v : ℝ} {D : ℝ → ℕ → ℝ}
    (hunit : Task308.ShortMeanSquare ε 1 (upperNormCoeff ε (fun x m => 1 / D x m))) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  have heq : (fun x m => v * upperNormCoeff ε (fun x m => 1 / D x m) x m) =
      upperNormCoeff ε (fun x m => v / D x m) := by
    funext x m
    unfold upperNormCoeff
    split_ifs <;> simp [div_eq_mul_inv, mul_assoc]
  simpa only [mul_one, heq] using Task308.short_mean_square_smul hunit v

/-- The exact slack conclusion follows from display 1.9 at unit density for
one positive Lipschitz profile with the raw principal prefix estimates. -/
theorem upper_normalized_raw_conditions_slack_of_unit_profile
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D' : ℝ → ℕ → ℝ} {c' K' : ℝ} (hc' : 0 < c') (hD' : ∀ x m, c' ≤ D' x m)
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * log x ^ (-A))
    (hunit : Task308.ShortMeanSquare ε 1 (upperNormCoeff ε (fun x m => 1 / D' x m))) :
    type_of% (@upper_normalized_raw_conditions_slack h4 h9 ω hω hz ε hε hε8 δ hδ) := by
  obtain ⟨D, c, K, hc, hD, hLip, hlim, hPre⟩ := upslack_raw_local_density_of_leaves h4 h9 hω hz hε hε8
  let v := ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε + δ
  obtain ⟨hBound, hDom⟩ := upper_slack_factor_exists (v := v) hc hD (hlim δ hδ)
  refine ⟨fun x m => v / D x m, |v| / c, hBound, hDom,
    upper_slack_short_distribution_of_profile hε hε8 v hc hD hLip hPre, ?_⟩
  exact upper_slack_window_of_one_profile hε hε8 hc hc' hD hD' hLip hLip' hPre hPre'
    (upper_slack_window_of_unit_density hunit)

end LeanLab.BHP1997.DecompC165d

/-
P0069 page 3 display 1.9. Uniformly small coefficient errors.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.MeanSquareClosure308
import LeanLab.BHP1997.UpperProfileAgreementTask895

namespace LeanLab.BHP1997.Task308
open Classical Complex DecompC165b MeasureTheory

/-- A coefficient with every uniform logarithmic saving on the right
interval has density zero in display 1.9. The exceptional set is empty.
Character orthogonality controls the cost of summing over all characters. -/
theorem short_mean_square_of_logarithmically_small {ε : ℝ} {b : ℝ → ℕ → ℝ}
    (hb : ∀ B : ℝ, 0 < B → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      |b x m| ≤ C * Real.log x ^ (-B)) :
    ShortMeanSquare ε 0 b := by
  refine ⟨fun _ _ _ => ∅, fun A hA => ?_⟩
  obtain ⟨C, X, hC⟩ := hb (A / 2) (half_pos hA)
  let M := max (max X (Real.exp 1)) (1000 * |C| ^ 2)
  refine ⟨M, fun x hx q hq hqQ => ?_⟩
  have hxX : X ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxExp : Real.exp 1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxExp
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let P := (q : ℝ) * sieveQ ε x
  let D := |C| * L ^ (-(A / 2))
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL : 0 < L := zero_lt_one.trans_le ((Real.le_log_iff_exp_le hx0).mpr hxExp)
  have hQr : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqP : (q : ℝ) ≤ P := by dsimp [P]; nlinarith
  have hP : 1 ≤ P := hqr.trans hqP
  have hD : 0 ≤ D := by dsimp [D]; positivity
  constructor
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by dsimp [M]; positivity) (by positivity))
      (Real.rpow_nonneg hL.le _)
  intro z hz1 hz2
  have hz : 0 ≤ z := le_trans (by positivity : 0 ≤ P / (6 * Y)) hz1
  have hzu : z ≤ 6 * P / Y := by simpa only [P, mul_assoc] using hz2
  have hYz : Y * z ≤ 6 * P := by
    have h := (le_div_iff₀ hY).mp hzu
    linarith
  have : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  let S (y : ℝ) := (rightInterval ε x).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)
  let F (χ : DirichletCharacter ℂ q) (y : ℝ) :=
    ‖∑ m ∈ S y, (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
      (∑ χ : DirichletCharacter ℂ q, F χ y) ≤ 400 * P ^ 2 * D ^ 2 := by
    have hy0 : 0 ≤ y := (by positivity : 0 ≤ Y / 2).trans hy.1
    have hlen : 0 ≤ y * z + 1 := by positivity
    have hwindow (m : ℕ) (hm : m ∈ S y) :
        y - 1 < (m : ℝ) ∧ (m : ℝ) ≤ (y - 1) + (y * z + 1) := by
      have hmem := (Finset.mem_filter.mp hm).2
      constructor <;> linarith [hmem.1, hmem.2]
    have hcard : ((S y).card : ℝ) ≤ y * z + 2 := by
      have h := LeanLab.RieselVaughan1983.L11.card_class_le_real
        (d := 1) (S y) (y - 1) (y * z + 1) hlen hwindow (0 : ZMod 1)
      have hf : (S y).filter (fun m : ℕ => (m : ZMod 1) = 0) = S y :=
        Finset.filter_eq_self.2 (fun _ _ => Subsingleton.elim _ _)
      rw [hf, Nat.cast_one, div_one] at h
      linarith
    have he (m : ℕ) (hm : m ∈ S y) : ‖(b x m : ℂ)‖ ^ 2 ≤ D ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (hC x hxX m (Finset.mem_filter.mp hm).1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hL.le _))
    have hlenP : y * z ≤ 18 * P := by
      have h := mul_le_mul_of_nonneg_right hy.2 hz
      nlinarith
    have hfactor : (q : ℝ) + (y * z + 1) ≤ 20 * P := by linarith
    have hcardP : ((S y).card : ℝ) ≤ 20 * P := by linarith
    calc
      _ ≤ ((q : ℝ) + (y * z + 1)) * ∑ m ∈ S y, ‖(b x m : ℂ)‖ ^ 2 :=
        Decomp513a.character_square_sum_interval (S y) (fun m => (b x m : ℂ))
          (y - 1) (y * z + 1) hlen hwindow
      _ ≤ (20 * P) * (20 * P * D ^ 2) := by
        apply mul_le_mul hfactor _ (by positivity) (by positivity)
        calc
          _ ≤ ∑ _m ∈ S y, D ^ 2 := Finset.sum_le_sum he
          _ = ((S y).card : ℝ) * D ^ 2 := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcardP (sq_nonneg _)
      _ = _ := by ring
  have hF (χ : DirichletCharacter ℂ q) : IntervalIntegrable (F χ) volume (Y / 2) (3 * Y) :=
    window_sum_sq_intervalIntegrable (rightInterval ε x)
      (fun m => (b x m : ℂ) * χ (m : ZMod q)) z _ _
  simp only [Finset.sdiff_empty, Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
  change (∑ χ : DirichletCharacter ℂ q, ∫ y in (Y / 2)..(3 * Y), F χ y) ≤
    M * P ^ 2 * Y * L ^ (-A)
  rw [← intervalIntegral.integral_finsetSum (fun χ _ => hF χ)]
  have hint := IntervalIntegrable.sum (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ _ => hF χ)
  calc
    _ ≤ ∫ _y in (Y / 2)..(3 * Y), 400 * P ^ 2 * D ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith)
        (by simpa only [Finset.sum_fn] using hint) intervalIntegrable_const hpoint
    _ = 1000 * P ^ 2 * Y * D ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = (1000 * |C| ^ 2) * P ^ 2 * Y * L ^ (-A) := by
      have hp : (L ^ (-(A / 2))) ^ 2 = L ^ (-A) := by
        rw [← Real.rpow_natCast (L ^ (-(A / 2))) 2, ← Real.rpow_mul hL.le,
          show -(A / 2) * ((2 : ℕ) : ℝ) = -A by push_cast; ring]
      rw [show D ^ 2 = |C| ^ 2 * L ^ (-A) by dsimp only [D]; rw [mul_pow, hp]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg P)) hY.le)
      (Real.rpow_nonneg hL.le _)

/-- Changing a coefficient by a uniformly logarithmically small error
preserves display 1.9 at its original density. -/
theorem short_mean_square_congr_logarithmically {ε v : ℝ} {b b' : ℝ → ℕ → ℝ}
    (h : ShortMeanSquare ε v b)
    (he : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      |b' x m - b x m| ≤ C * Real.log x ^ (-A)) :
    ShortMeanSquare ε v b' := by
  have herr := short_mean_square_of_logarithmically_small he
  have hsum := short_mean_square_add h herr
  have heq (x : ℝ) (m : ℕ) : b x m + (b' x m - b x m) = b' x m := by ring
  simp_rw [add_zero, heq] at hsum
  exact hsum

end LeanLab.BHP1997.Task308

namespace LeanLab.BHP1997.DecompC165d
open DecompC165b

/-- P0069 page 53. Changing a positive density profile by a uniformly
logarithmically small error preserves the normalized upper mean square. -/
theorem upper_norm_mean_square_congr_profile {ε v c c' : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D D' : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hD : ∀ x m, c ≤ D x m) (hD' : ∀ x m, c' ≤ D' x m)
    (hclose : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      |D x m - D' x m| ≤ C * Real.log x ^ (-A))
    (h : Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m))) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D' x m)) := by
  refine Task308.short_mean_square_congr_logarithmically h (fun A hA => ?_)
  obtain ⟨C, X, hC⟩ := hclose A hA
  let K : ℝ := 1 + 18 + 18 ^ 2 + 18 ^ 3
  refine ⟨(|v| * K) / (c * c') * C, max X 4, fun x hx m hm => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  have hY : 2 ≤ Y := upper_Y_ge_two hε ((le_max_right _ _).trans hx)
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hmY : (m : ℝ) ≤ 2 * Y :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
  have hb : |upperRawWeight ε Y m| ≤ K := upper_raw_abs_le hε8 hY hm0 hmY
  have hd := hc.trans_le (hD x m)
  have hd' := hc'.trans_le (hD' x m)
  have hp : 0 < D x m * D' x m := mul_pos hd hd'
  have hcc : c * c' ≤ D x m * D' x m :=
    mul_le_mul (hD x m) (hD' x m) hc'.le hd.le
  have hprofile := hC x ((le_max_left _ _).trans hx) m hm
  have hformula :
      v / D' x m * upperRawWeight ε Y m - v / D x m * upperRawWeight ε Y m =
        (v * upperRawWeight ε Y m) * (D x m - D' x m) / (D x m * D' x m) := by
    field_simp [hd.ne', hd'.ne']
  rw [upperNormCoeff, upperNormCoeff, ite_eq_left (And.intro hY hm), ite_eq_left (And.intro hY hm)]
  change |v / D' x m * upperRawWeight ε Y m - v / D x m * upperRawWeight ε Y m| ≤ _
  rw [hformula, abs_div, abs_of_pos hp, abs_mul, abs_mul]
  calc
    _ = (|v| * |upperRawWeight ε Y m|) / (D x m * D' x m) * |D x m - D' x m| := by ring
    _ ≤ ((|v| * K) / (c * c')) * |D x m - D' x m| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ (|v| * K) / (D x m * D' x m) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hp.le
        _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [K]; positivity) (mul_pos hc hc') hcc
    _ ≤ ((|v| * K) / (c * c')) * (C * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left hprofile (by dsimp [K]; positivity)
    _ = _ := by ring

/-- P0069 pages 51 to 53. One mean-square estimate for a positive
Lipschitz profile gives the same estimate for every other positive
Lipschitz profile of the raw upper weight with the same prefix precision. -/
theorem upper_norm_mean_square_of_reference_profile {ε v c c' K K' : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D D' : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hD : ∀ x m, c ≤ D x m) (hD' : ∀ x m, c' ≤ D' x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m /
            Real.log (x ^ (11 / 20 + ε)))| ≤
              C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (h : Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m))) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D' x m)) :=
  upper_norm_mean_square_congr_profile hε hε8 hc hc' hD hD'
    (short_profiles_agree_logarithmically hε hε8 hLip hLip' hPre hPre') h

end LeanLab.BHP1997.DecompC165d

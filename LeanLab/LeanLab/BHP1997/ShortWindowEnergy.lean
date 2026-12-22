import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.WindowIntegrability308
import LeanLab.BHP1997.Upper312RouteNecessary
import LeanLab.BHP1997.UpperShortC165Leaves

/-!
P0069 page 3 display 1.9. An energy estimate for the moving windows and a
one-logarithm bound when the upper coefficient has bounded nonnegative values
and the distribution bound of display 1.8.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Task308

open Complex DecompC165b MeasureTheory

/-- Integrated character orthogonality in the windows of display 1.9.
A fixed integer contributes over a set of y of length at most twelve qQ. -/
theorem short_window_characters_le_energy {ε x z : ℝ} {q : ℕ}
    (hY : 0 < x ^ (11 / 20 + ε)) (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hz : 0 ≤ z) (hz' : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε))
    (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          a m * χ (m : ZMod q)‖ ^ 2) ≤
      240 * ((q : ℝ) * sieveQ ε x) ^ 2 * ∑ m ∈ rightInterval ε x, ‖a m‖ ^ 2 := by
  classical
  let hq0 : NeZero q := ⟨by omega⟩
  let Y := x ^ (11 / 20 + ε)
  let N := (q : ℝ) * sieveQ ε x
  let J := rightInterval ε x
  let W (y : ℝ) := J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)
  let f (χ : DirichletCharacter ℂ q) (y : ℝ) : ℝ :=
    ‖∑ m ∈ W y, a m * χ (m : ZMod q)‖ ^ 2
  let I (m : ℕ) := Set.Icc ((m : ℝ) / (1 + z)) m
  let g (m : ℕ) := (I m).indicator (fun _ : ℝ => ‖a m‖ ^ 2)
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hqN : (q : ℝ) ≤ N := le_mul_of_one_le_right (by positivity) hQ1
  have hN : 1 ≤ N := hq1.trans hqN
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hz1 : 0 < 1 + z := by linarith
  have hzY : z * Y ≤ 6 * N := (le_div_iff₀ hY).mp (by simpa [N, Y, mul_assoc] using hz')
  have hI (m : ℕ) : MeasurableSet (I m) := measurableSet_Icc
  have hg (m : ℕ) : Integrable (g m) volume :=
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator (hI m)
  have hg0 (m : ℕ) (y : ℝ) : 0 ≤ g m y := by
    simp only [g, Set.indicator]
    split_ifs <;> positivity
  have heq (y : ℝ) : ∑ m ∈ W y, ‖a m‖ ^ 2 = ∑ m ∈ J, g m y := by
    rw [show W y = J.filter (fun m : ℕ => y ∈ I m) by
      ext m
      simp only [W, I, Finset.mem_filter, Set.mem_Icc, div_le_iff₀ hz1]
      constructor
      · rintro ⟨hm, h₁, h₂⟩
        exact ⟨hm, by linarith, h₁⟩
      · rintro ⟨hm, h₁, h₂⟩
        exact ⟨hm, h₂, by linarith⟩]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : y ∈ I m <;> simp [g, hm]
  have hf (χ : DirichletCharacter ℂ q) : IntervalIntegrable (f χ) volume (Y / 2) (3 * Y) :=
    window_sum_sq_intervalIntegrable _ _ _ _ _
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
      (∑ χ : DirichletCharacter ℂ q, f χ y) ≤ 20 * N * ∑ m ∈ J, g m y := by
    have hy0 : 0 ≤ y := (div_nonneg hY.le (by norm_num)).trans hy.1
    have hw0 : 0 ≤ y * z + 1 := by positivity
    have hw (m : ℕ) (hm : m ∈ W y) : y - 1 < (m : ℝ) ∧ (m : ℝ) ≤ y - 1 + (y * z + 1) := by
      obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp hm
      constructor <;> linarith
    have hchar := Decomp513a.character_square_sum_interval (q := q)
      (W y) a (y - 1) (y * z + 1) hw0 hw
    have hwidth : y * z ≤ 18 * N := by
      calc
        _ ≤ (3 * Y) * z := mul_le_mul_of_nonneg_right hy.2 hz
        _ = 3 * (z * Y) := by ring
        _ ≤ _ := by linarith only [hzY]
    have hmult : (q : ℝ) + (y * z + 1) ≤ 20 * N := by
      linarith only [hqN, hwidth, hN]
    calc
      _ ≤ ((q : ℝ) + (y * z + 1)) * ∑ m ∈ W y, ‖a m‖ ^ 2 := hchar
      _ ≤ (20 * N) * ∑ m ∈ W y, ‖a m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmult (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [heq]
  have hgInt (m : ℕ) (hm : m ∈ J) :
      (∫ y in (Y / 2)..(3 * Y), g m y) ≤ 12 * N * ‖a m‖ ^ 2 := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h2Y : 0 ≤ 2 * Y := by linarith
    have hmY : (m : ℝ) ≤ 2 * Y := by
      have hfloor : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hm).2
      exact (by exact_mod_cast hfloor : (m : ℝ) ≤ ↑⌊2 * Y⌋₊).trans (Nat.floor_le h2Y)
    have hleft : (m : ℝ) / (1 + z) ≤ m := div_le_self hm0 (by linarith)
    have hmz : (m : ℝ) - m / (1 + z) ≤ 12 * N := by
      calc
        _ = ((m : ℝ) * z) / (1 + z) := by field_simp; ring
        _ ≤ (m : ℝ) * z := div_le_self (mul_nonneg hm0 hz) (by linarith)
        _ ≤ (2 * Y) * z := mul_le_mul_of_nonneg_right hmY hz
        _ = 2 * (z * Y) := by ring
        _ ≤ _ := by linarith only [hzY]
    calc
      _ ≤ ∫ y : ℝ, g m y := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral (hg m) (Filter.Eventually.of_forall (hg0 m))
      _ = ((m : ℝ) - m / (1 + z)) * ‖a m‖ ^ 2 := by
        rw [show (∫ y : ℝ, g m y) = volume.real (I m) • ‖a m‖ ^ 2 from
          integral_indicator_const _ (hI m)]
        rw [Measure.real, show volume (I m) = ENNReal.ofReal ((m : ℝ) - m / (1 + z)) from
          Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hleft), smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hmz (sq_nonneg _)
  change (∑ χ : DirichletCharacter ℂ q, ∫ y in (Y / 2)..(3 * Y), f χ y) ≤
    240 * N ^ 2 * ∑ m ∈ J, ‖a m‖ ^ 2
  rw [← intervalIntegral.integral_finsetSum (fun χ _ => hf χ)]
  have hsum : (fun y => ∑ χ : DirichletCharacter ℂ q, f χ y) =
      ∑ χ : DirichletCharacter ℂ q, f χ := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [hsum]
  have hright : IntervalIntegrable (fun y => ∑ m ∈ J, g m y) volume (Y / 2) (3 * Y) := by
    exact (integrable_finsetSum J (fun m _ => hg m)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab
    (IntervalIntegrable.sum Finset.univ (fun χ _ => hf χ))
    (hright.const_mul (20 * N)) (fun y hy => by simpa only [Finset.sum_apply] using hpoint y hy)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ => (hg m).intervalIntegrable)] at hmono
  refine hmono.trans ?_
  calc
    _ ≤ (20 * N) * ∑ m ∈ J, 12 * N * ‖a m‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgInt) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The centered window sum is bounded by the coefficient energy and the
principal character's constant center. -/
theorem short_window_centered_le_energy {ε x z v : ℝ} {q : ℕ}
    (hY : 0 < x ^ (11 / 20 + ε)) (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hz : 0 ≤ z) (hz' : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε))
    (b : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((b m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
      480 * ((q : ℝ) * sieveQ ε x) ^ 2 * (∑ m ∈ rightInterval ε x, (b m) ^ 2) +
        2000 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          (v / Real.log (x ^ (11 / 20 + ε))) ^ 2 := by
  classical
  let Y := x ^ (11 / 20 + ε)
  let N := (q : ℝ) * sieveQ ε x
  let J := rightInterval ε x
  let W (y : ℝ) := J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)
  let c (χ : DirichletCharacter ℂ q) (m : ℕ) := (b m : ℂ) * χ (m : ZMod q)
  let d (χ : DirichletCharacter ℂ q) (_m : ℕ) := Thm2.delta χ * (v : ℂ) / Real.log Y
  let E (f : ℕ → ℂ) := ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ W y, f m‖ ^ 2
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hqN : (q : ℝ) ≤ N := le_mul_of_one_le_right (by positivity) hQ1
  have hN : 1 ≤ N := hq1.trans hqN
  have hzY : z * Y ≤ 6 * N := (le_div_iff₀ hY).mp (by simpa [N, Y, mul_assoc] using hz')
  have hint (f : ℕ → ℂ) : IntervalIntegrable
      (fun y => ‖∑ m ∈ W y, f m‖ ^ 2) volume (Y / 2) (3 * Y) :=
    window_sum_sq_intervalIntegrable J f z _ _
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
      ‖∑ m ∈ W y, d 1 m‖ ^ 2 ≤ 400 * N ^ 2 * (v / Real.log Y) ^ 2 := by
    have hy0 : 0 ≤ y := (div_nonneg hY.le (by norm_num)).trans hy.1
    have hwidth : y * z ≤ 18 * N := by
      calc
        _ ≤ (3 * Y) * z := mul_le_mul_of_nonneg_right hy.2 hz
        _ = 3 * (z * Y) := by ring
        _ ≤ _ := by linarith only [hzY]
    have hS (m : ℕ) (hm : m ∈ W y) :
        y - 1 < (m : ℝ) ∧ (m : ℝ) ≤ y - 1 + (y * z + 1) := by
      obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hm
      constructor <;> linarith
    have hc := LeanLab.RieselVaughan1983.L11.card_class_le_real (d := 1)
      (W y) (y - 1) (y * z + 1) (by positivity) hS 0
    have hfilter : (W y).filter (fun m : ℕ => (m : ZMod 1) = 0) = W y :=
      Finset.filter_true_of_mem (fun m _ => Subsingleton.elim (m : ZMod 1) 0)
    rw [hfilter] at hc
    norm_num at hc
    have hcard : ((W y).card : ℝ) ≤ 20 * N := by linarith only [hc, hwidth, hN]
    have hd : ∀ m, ‖d 1 m‖ = |v / Real.log Y| := by
      intro m
      dsimp [d]
      rw [show Thm2.delta (1 : DirichletCharacter ℂ q) = 1 by simp [Thm2.delta],
        one_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    have hnorm : ‖∑ m ∈ W y, d 1 m‖ ≤ 20 * N * |v / Real.log Y| := by
      calc
        _ ≤ ∑ m ∈ W y, ‖d 1 m‖ := norm_sum_le _ _
        _ = ((W y).card : ℝ) * |v / Real.log Y| := by simp [hd, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hconst : ∑ χ : DirichletCharacter ℂ q, E (d χ) ≤ 1000 * N ^ 2 * Y * (v / Real.log Y) ^ 2 := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · have h := intervalIntegral.integral_mono_on hab (hint (d 1)) intervalIntegrable_const hpoint
      refine h.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    · intro χ _ hχ
      simp [E, d, Thm2.delta, hχ]
    · simp
  have hraw : ∑ χ : DirichletCharacter ℂ q, E (c χ) ≤
      240 * N ^ 2 * ∑ m ∈ J, b m ^ 2 := by
    simpa only [E, c, W, J, Y, N, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      short_window_characters_le_energy hY hq hqQ hz hz' (fun m => (b m : ℂ))
  have htriangle (χ : DirichletCharacter ℂ q) :
      E (fun m => c χ m - d χ m) ≤ 2 * E (c χ) + 2 * E (d χ) := by
    have hp (y : ℝ) (_hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
        ‖∑ m ∈ W y, (c χ m - d χ m)‖ ^ 2 ≤
          2 * ‖∑ m ∈ W y, c χ m‖ ^ 2 + 2 * ‖∑ m ∈ W y, d χ m‖ ^ 2 := by
      rw [Finset.sum_sub_distrib]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith only [sq_nonneg (‖∑ m ∈ W y, c χ m‖ - ‖∑ m ∈ W y, d χ m‖)]
    have h := intervalIntegral.integral_mono_on hab (hint (fun m => c χ m - d χ m))
      (((hint (c χ)).const_mul 2).add ((hint (d χ)).const_mul 2)) hp
    rw [intervalIntegral.integral_add ((hint (c χ)).const_mul 2) ((hint (d χ)).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    exact h
  have hbound : (∑ χ : DirichletCharacter ℂ q, E (fun m => c χ m - d χ m)) ≤
      480 * N ^ 2 * (∑ m ∈ J, (b m) ^ 2) + 2000 * N ^ 2 * Y * (v / Real.log Y) ^ 2 := by
    refine (Finset.sum_le_sum fun χ _ => htriangle χ).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hraw, hconst]
  simpa only [E, W, J, c, d, Y, N] using hbound

/-- For a bounded nonnegative coefficient, display 1.8 gives a one-logarithm
version of display 1.9 by coefficient energy. There are no exceptional characters. -/
theorem short_window_one_log_of_bounded_distribution {ε v B X : ℝ} {b : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hb : ∀ x : ℝ, X ≤ x →
      ∀ m ∈ rightInterval ε x, 0 ≤ b x m ∧ b x m ≤ B)
    (hdist : ShortDistribution ε v b) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        (∑ χ : DirichletCharacter ℂ q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((b x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) / Real.log x := by
  classical
  obtain ⟨C₀, -, hprefix⟩ := Upper312Route.short_distribution_real_prefix hdist 1 zero_lt_one
  let K := 4 * |v| + |C₀|
  let M := 480 * B * K + 8000 * |v| ^ 2
  let C := max (max C₀ X) (max (Real.exp 1) M)
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hX : X ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have he : Real.exp 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hM : M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, fun x hx q hq hqQ z hz₁ hz₂ => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let N := (q : ℝ) * sieveQ ε x
  let J := rightInterval ε x
  have hx0 : 0 < x := (Real.exp_pos _).trans_le (he.trans hx)
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL1 : 1 ≤ L := by simpa using Real.log_le_log (Real.exp_pos 1) (he.trans hx)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hz : 0 ≤ z := (div_nonneg (by positivity) (by positivity)).trans hz₁
  have hlogY : Real.log Y = (11 / 20 + ε) * L := Real.log_rpow hx0 _
  have hlogHalf : L / 2 ≤ Real.log Y := by
    rw [hlogY]
    nlinarith [mul_nonneg hε.le hL.le]
  have hlog0 : 0 < Real.log Y := (half_pos hL).trans_le hlogHalf
  have hratio : |v / Real.log Y| ≤ 2 * |v| / L := by
    rw [abs_div, abs_of_pos hlog0]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hL) hlogHalf).trans_eq
      (by ring)
  have hfilter : J.filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y) = J := by
    apply Finset.filter_true_of_mem
    intro m hm
    have hfloor : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hm).2
    exact (by exact_mod_cast hfloor : (m : ℝ) ≤ ↑⌊2 * Y⌋₊).trans (Nat.floor_le (by positivity))
  have hcard : (J.card : ℝ) ≤ 2 * Y := by
    have hnat : J.card ≤ ⌊2 * Y⌋₊ := by
      exact (Nat.card_Ioc _ _).trans_le (Nat.sub_le _ _)
    exact (by exact_mod_cast hnat : (J.card : ℝ) ≤ ↑⌊2 * Y⌋₊).trans (Nat.floor_le (by positivity))
  have htotal := (le_abs_self _).trans (hprefix x (hC₀.trans hx) (2 * Y) le_rfl)
  change ∑ m ∈ J.filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y), (b x m - v / Real.log Y) ≤
    C₀ * Y * L ^ (-1 : ℝ) at htotal
  rw [hfilter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Real.rpow_neg hL.le, Real.rpow_one] at htotal
  have hk : (J.card : ℝ) * (v / Real.log Y) ≤ 4 * |v| * Y / L := by
    calc
      _ ≤ (J.card : ℝ) * (2 * |v| / L) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hratio) (Nat.cast_nonneg _)
      _ ≤ (2 * Y) * (2 * |v| / L) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have herror : C₀ * Y * L⁻¹ ≤ |C₀| * Y / L := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hY.le)
      (inv_nonneg.mpr hL.le)
  have hmass : ∑ m ∈ J, b x m ≤ K * Y / L := by
    dsimp [K]
    rw [add_mul, add_div]
    linarith only [htotal, hk, herror]
  have henergy : ∑ m ∈ J, b x m ^ 2 ≤ B * (K * Y / L) := by
    calc
      _ ≤ ∑ m ∈ J, B * b x m := by
        apply Finset.sum_le_sum
        intro m hm
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hb x (hX.trans hx) m hm).2 (hb x (hX.trans hx) m hm).1
      _ = B * ∑ m ∈ J, b x m := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hB
  have hcenter : (v / Real.log Y) ^ 2 ≤ 4 * |v| ^ 2 / L := by
    rw [← sq_abs]
    calc
      _ ≤ (2 * |v| / L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hratio 2
      _ = (4 * |v| ^ 2) / L ^ 2 := by rw [div_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL
        (by simpa only [pow_two] using le_mul_of_one_le_right hL.le hL1)
  refine (short_window_centered_le_energy hY hq hqQ hz hz₂ (b x)).trans ?_
  change 480 * N ^ 2 * (∑ m ∈ J, b x m ^ 2) +
    2000 * N ^ 2 * Y * (v / Real.log Y) ^ 2 ≤ C * N ^ 2 * Y / L
  calc
    _ ≤ 480 * N ^ 2 * (B * (K * Y / L)) + 2000 * N ^ 2 * Y * (4 * |v| ^ 2 / L) :=
      add_le_add (mul_le_mul_of_nonneg_left henergy (by positivity))
        (mul_le_mul_of_nonneg_left hcenter (by positivity))
    _ = M * N ^ 2 * Y / L := by dsimp [M]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) hY.le) hL.le

end LeanLab.BHP1997.Task308

namespace LeanLab.BHP1997.DecompC165d

open Complex DecompC165b

/-- The admissible positive-profile normalization has the one-logarithm
version of display 1.9 for nonnegative density. -/
theorem upper_slack_window_one_log {ε v c K : ℝ} {D : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hv : 0 ≤ v)
    (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        (∑ χ : DirichletCharacter ℂ q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) / Real.log x := by
  let B := (v / c) * (1 + 18 + 18 ^ 2 + 18 ^ 3)
  have hb : ∀ x : ℝ, 4 ≤ x → ∀ m ∈ rightInterval ε x,
      0 ≤ upperNormCoeff ε (fun x m => v / D x m) x m ∧
        upperNormCoeff ε (fun x m => v / D x m) x m ≤ B := by
    intro x hx m hm
    have hY := upper_Y_ge_two hε hx
    have hm1 := Finset.mem_Ioc.mp hm
    have hm0 : m ≠ 0 := by omega
    have hmhi : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
      (by exact_mod_cast hm1.2 : (m : ℝ) ≤ ↑⌊2 * x ^ (11 / 20 + ε)⌋₊).trans
        (Nat.floor_le (by linarith))
    have hr := upper_raw_nonneg ε (by linarith : 1 ≤ x ^ (11 / 20 + ε)) m
    have hrB := (le_abs_self _).trans (upper_raw_abs_le hε8 hY hm0 hmhi)
    have hD0 := hc.trans_le (hD x m)
    simp only [upperNormCoeff, hY, hm, and_self, ↓reduceIte]
    exact ⟨mul_nonneg (div_nonneg hv hD0.le) hr,
      mul_le_mul (div_le_div_of_nonneg_left hv hc (hD x m)) hrB hr (div_nonneg hv hc.le)⟩
  exact Task308.short_window_one_log_of_bounded_distribution hε (B := B) (X := 4)
    (by dsimp [B]; positivity) hb
    (upper_slack_short_distribution_of_profile hε hε8 v hc hD hLip hmain)

end LeanLab.BHP1997.DecompC165d

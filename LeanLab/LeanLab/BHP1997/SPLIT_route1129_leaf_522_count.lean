/-
Split of the open leaf `route1129_leaf_522_count` of SPLIT_route1129_leaf_522_bound.lean into
smaller leaf statements along the elementary count comparison between the reference scale
`z0 = 1 / T^2` and the displayed range of `z`. The assembly
`route1129_leaf_522_count_split` has the exact statement of the open leaf and is proved from
these leaves with no sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_route1129_leaf_522_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

set_option maxHeartbeats 2000000

/-- LEAF: growth of `(log x)^(A/2)` against the height `T = exp((log x)^(1/3))` for large `x`.
-/
theorem route1129_leaf_522_count_growth_log
    {A : ℝ} (hA : 0 < A) {x : ℝ}
    (hx : Real.exp (max (3 * A) 4 ^ 6) ≤ x) :
    Real.log x ^ (A / 2) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: the lower height bound `6 T^3 ≤ exp(r log x)` with `r = (1/16 - 1/10^5)(11/20 + ε)`
for `x` at least `exp(4^6)`. -/
theorem route1129_leaf_522_count_growth_T
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp (4 ^ 6) ≤ x) :
    6 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 3 ≤
      Real.exp ((1 / 16 - 1 / 10 ^ 5) * (11 / 20 + ε) * Real.log x) := by
  sorry

/-- LEAF: the linear growth bound `1 ≤ (11/20 + ε) log x` for large `x`. -/
theorem route1129_leaf_522_count_growth_linear
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp (4 ^ 6) ≤ x) :
    1 ≤ (11 / 20 + ε) * Real.log x := by
  sorry

/-- LEAF: the displayed upper bound on `z` forces `z` to lie below the reference scale
`z0 = 1 / T^2`. -/
theorem route1129_leaf_522_count_scale
    {ε : ℝ} (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∀ x : ℝ, Real.exp (max (3 * A) 4 ^ 6) ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 := by
  sorry

/-- LEAF: the mean square of the scaled count minus the count on `[Y/2, 3Y]`, including
interval integrability. -/
theorem route1129_leaf_522_count_mean_square (a b : ℕ) {Y z z0 v : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hzz : z ≤ z0)
    (hz0 : 0 < z0) :
    IntervalIntegrable (fun y => ‖((z / z0 : ℝ) : ℂ) * (∑ m ∈ (Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0), ((v : ℝ) : ℂ)) -
      ∑ m ∈ (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((v : ℝ) : ℂ)‖ ^ 2) volume (Y / 2) (3 * Y) ∧
    ∫ y in (Y / 2)..(3 * Y), ‖((z / z0 : ℝ) : ℂ) * (∑ m ∈ (Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0), ((v : ℝ) : ℂ)) -
      ∑ m ∈ (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((v : ℝ) : ℂ)‖ ^ 2 ≤
      v ^ 2 * (5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * (((a : ℝ) + 1) * z0 + b * z0)) := by
  sorry

/-- LEAF: the final arithmetic converting the mean square estimate into the power of
`(q * sieveQ ε x)^2 * Y * (log x)^(-A)`. -/
theorem route1129_leaf_522_count_arith {Y z z0 T v V M ℓ a b Lr : ℝ}
    (hY : 1 ≤ Y) (hz : 0 ≤ z) (hYz : Y * z ≤ 6 * M) (hz0 : z0 = 1 / T ^ 2) (hT : 0 < T)
    (hv : v ^ 2 ≤ V) (hM : ℓ ≤ M) (hℓ : 0 < ℓ) (hLr : Lr = 1 / ℓ ^ 2) (hℓT : ℓ ≤ T)
    (h6 : 6 * T ^ 2 * ℓ ≤ Y) (hab : a + 1 + b ≤ 3 * Y + 1) (ha0 : 0 ≤ a + 1) (hb0 : 0 ≤ b) :
    v ^ 2 * (5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0)) ≤
      (20736 * V + 20 * V) * (M ^ 2 * Y * Lr) := by
  sorry

/-- The assembly of `route1129_leaf_522_count` from the six leaves above. -/
theorem route1129_leaf_522_count_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖((z / (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) : ℝ) : ℂ) * (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)) - (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ^ 2)
            volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖((z / (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) : ℝ) : ℂ) * (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)) - (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  refine ⟨max (Real.exp (max (3 * A) 4 ^ 6)) (20736 * v ^ 2 + 20 * v ^ 2),
    fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  set V := v ^ 2 with hVdef
  have hxL : Real.exp (max (3 * A) 4 ^ 6) ≤ x := le_trans (le_max_left _ _) hx
  have hxC : 20736 * V + 20 * V ≤ max (Real.exp (max (3 * A) 4 ^ 6)) (20736 * V + 20 * V) :=
    le_max_right _ _
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxL
  have hx4 : Real.exp (4 ^ 6) ≤ x :=
    le_trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by norm_num) (le_max_right (3 * A) 4) 6)) hxL
  have hℓT : Real.log x ^ (A / 2) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) :=
    route1129_leaf_522_count_growth_log hA hxL
  have h6R : 6 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 3 ≤
      Real.exp ((1 / 16 - 1 / 10 ^ 5) * (11 / 20 + ε) * Real.log x) :=
    route1129_leaf_522_count_growth_T hε hx4
  have heL : 1 ≤ (11 / 20 + ε) * Real.log x :=
    route1129_leaf_522_count_growth_linear hε hx4
  have hL0 : 0 < Real.log x := by
    by_contra h; push Not at h; nlinarith
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hYexp : Y = Real.exp ((11 / 20 + ε) * Real.log x) := by
    rw [hYdef, Real.rpow_def_of_pos hxpos]; ring_nf
  have hY1 : 1 ≤ Y := by rw [hYexp]; exact Real.one_le_exp (by linarith)
  have hY0 : 0 < Y := by linarith
  set T := (Real.exp (Real.log x ^ (1 / 3 : ℝ)))
  have hT1 : 1 ≤ T := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hT0 : 0 < T := by linarith
  set R := (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) with hRdef
  have hRexp : R = Real.exp ((1 / 16 - 1 / 10 ^ 5) * (11 / 20 + ε) * Real.log x) := by
    rw [hRdef, ← Real.rpow_mul hY0.le, hYdef, ← Real.rpow_mul hxpos.le,
      Real.rpow_def_of_pos hxpos]
    ring_nf
  have h6R' : 6 * T ^ 3 ≤ R := by rw [hRexp]; exact h6R
  have hRY : R ≤ Y := by
    rw [hRexp, hYexp]; apply Real.exp_le_exp.mpr; nlinarith
  have hR3 : R ^ 3 ≤ Y := by
    rw [hRexp, hYexp, ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
  have hR0 : 0 ≤ R := by rw [hRexp]; exact (Real.exp_pos _).le
  set Q := (sieveQ ε x : ℝ) with hQdef
  have hQR : Q = (⌊R / 2⌋₊ : ℝ) := rfl
  have hQle : Q ≤ R / 2 := by rw [hQR]; exact Nat.floor_le (by positivity)
  have hQge : R / 2 - 1 < Q := by
    rw [hQR]; have := Nat.lt_floor_add_one (R / 2); linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hqQ
  set ℓ := Real.log x ^ (A / 2) with hℓdef
  have hℓ0 : 0 < ℓ := Real.rpow_pos_of_pos hL0 _
  have hT3 : T ≤ T ^ 3 := by
    have h := mul_nonneg (mul_nonneg hT0.le (sub_nonneg.2 hT1)) (by linarith : (0 : ℝ) ≤ T + 1)
    have e : T * (T - 1) * (T + 1) = T ^ 3 - T := by ring
    linarith
  have hℓQ : ℓ ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := by rw [hQdef]; exact Nat.cast_nonneg _
  set M := (q : ℝ) * Q with hMdef
  have hℓM : ℓ ≤ M := by
    have := mul_le_mul_of_nonneg_right hq1 hQ0
    rw [hMdef]; linarith
  have h6 : 6 * T ^ 2 * ℓ ≤ Y := by
    have h1 := mul_le_mul_of_nonneg_left hℓT (by positivity : (0 : ℝ) ≤ 6 * T ^ 2)
    have e : 6 * T ^ 2 * T = 6 * T ^ 3 := by ring
    linarith
  have hz0 : 0 ≤ z := le_trans (by positivity) hz1
  have hYz : Y * z ≤ 6 * M := by
    have := (le_div_iff₀ hY0).mp hz2
    rw [hMdef]; linarith
  have hZ0 : (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) = 1 / T ^ 2 := rfl
  have hzz0 : z ≤ (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) :=
    route1129_leaf_522_count_scale hε A hA x hxL q hq hqQ z hz1 hz2
  have hlogY : Real.log Y = (11 / 20 + ε) * Real.log x := by
    rw [hYdef, Real.log_rpow hxpos]
  have hv : (v / Real.log Y) ^ 2 ≤ V := by
    rw [div_pow, hVdef]
    apply div_le_self (sq_nonneg _)
    rw [hlogY]; nlinarith
  have hLr : Real.log x ^ (-A) = 1 / ℓ ^ 2 := by
    have e : Real.log x ^ A = ℓ ^ 2 := by
      rw [hℓdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    rw [Real.rpow_neg hL0.le, e, one_div]
  have hab : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 + ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 3 * Y + 1 := by
    have h1 : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Y := Nat.floor_le hY0.le
    have h2Y : (0 : ℝ) ≤ 2 * Y := by linarith
    have h2 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le h2Y
    linarith
  obtain ⟨hint, hbd⟩ := route1129_leaf_522_count_mean_square ⌊Y⌋₊ ⌊2 * Y⌋₊ (v := v / Real.log Y)
    hY0 hz0 hzz0 (by rw [hZ0]; positivity)
  have harith := route1129_leaf_522_count_arith (v := v / Real.log Y) (V := V)
    (a := ((⌊Y⌋₊ : ℕ) : ℝ)) (b := ((⌊2 * Y⌋₊ : ℕ) : ℝ)) (Lr := Real.log x ^ (-A))
    hY1 hz0 hYz hZ0 hT0 hv hℓM hℓ0 hLr hℓT h6 hab (by positivity) (by positivity)
  have hP : 0 ≤ M ^ 2 * Y * Real.log x ^ (-A) := by
    have := Real.rpow_nonneg hL0.le (-A); positivity
  refine ⟨hint, ?_⟩
  calc _ ≤ _ := hbd
    _ ≤ (20736 * V + 20 * V) * (M ^ 2 * Y * Real.log x ^ (-A)) := harith
    _ ≤ max (Real.exp (max (3 * A) 4 ^ 6)) (20736 * V + 20 * V) *
          (M ^ 2 * Y * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hxC hP
    _ = _ := by rw [hMdef]; ring

end LeanLab.BHP1997.DecompC165d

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

private theorem route1129_count_large_c02ca2313b {A e k x : ℝ} (hA : 0 < A) (he : 1 / 2 ≤ e) (hk : 1 / 20 ≤ k)
    (hx : Real.exp (max (3 * A) 4 ^ 6) ≤ x) :
    Real.log x ^ (A / 2) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) ∧
      6 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 3 ≤ Real.exp (k * e * Real.log x) ∧
      1 ≤ e * Real.log x := by
  set m := max (3 * A) 4 with hm
  have hm4 : 4 ≤ m := le_max_right _ _
  have hmA : 3 * A ≤ m := le_max_left _ _
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L := Real.log x with hL
  have hLm : m ^ 6 ≤ L := by
    rw [hL, ← Real.log_exp (m ^ 6)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL0 : 0 ≤ L := le_trans (by positivity) hLm
  set s := L ^ (1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0 _
  have hs6 : s ^ 6 = L := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hs3 : L ^ (1 / 3 : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hsm : m ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 6 < m ^ 6 := pow_lt_pow_left₀ h hs0 (by norm_num)
    linarith
  have hs4 : 4 ≤ s := le_trans hm4 hsm
  have hsA : 3 * A ≤ s := le_trans hmA hsm
  have hlog : Real.log L ≤ 6 * s := by
    have := Real.log_le_rpow_div hL0 (by norm_num : (0:ℝ) < 1 / 6)
    rw [← hs] at this; linarith
  have hLpos : 0 < L := by nlinarith [pow_pos (by linarith : (0:ℝ) < s) 6]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs3, Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    have : Real.log L * (A / 2) ≤ 6 * s * (A / 2) :=
      mul_le_mul_of_nonneg_right hlog (by linarith)
    nlinarith
  · rw [hs3, ← Real.exp_nat_mul, ← hs6]
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2
      have h2 := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc 6 * Real.exp (((3 : ℕ) : ℝ) * s ^ 2) ≤ Real.exp 2 * Real.exp (((3 : ℕ) : ℝ) * s ^ 2) :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = Real.exp (2 + 3 * s ^ 2) := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (k * e * s ^ 6) := by
        apply Real.exp_le_exp.mpr
        have hke : 1 / 40 ≤ k * e := by nlinarith
        have hs2 : 16 ≤ s ^ 2 := by nlinarith
        have hs4' : 256 ≤ s ^ 4 := by nlinarith
        have : 5 * s ^ 2 ≤ k * e * s ^ 6 := by
          have : k * e * s ^ 6 = (k * e * s ^ 4) * s ^ 2 := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        nlinarith
  · have : (4:ℝ) ^ 6 ≤ m ^ 6 := pow_le_pow_left₀ (by norm_num) hm4 6
    nlinarith

/-- LEAF: growth of `(log x)^(A/2)` against the height `T = exp((log x)^(1/3))` for large `x`.
-/
theorem route1129_leaf_522_count_growth_log
    {A : ℝ} (hA : 0 < A) {x : ℝ}
    (hx : Real.exp (max (3 * A) 4 ^ 6) ≤ x) :
    Real.log x ^ (A / 2) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
  exact (route1129_count_large_c02ca2313b (e := 1 / 2) (k := 1 / 20)
    hA (by norm_num) (by norm_num) hx).1

/-- LEAF: the lower height bound `6 T^3 ≤ exp(r log x)` with `r = (1/16 - 1/10^5)(11/20 + ε)`
for `x` at least `exp(4^6)`. -/
theorem route1129_leaf_522_count_growth_T
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp (4 ^ 6) ≤ x) :
    6 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 3 ≤
      Real.exp ((1 / 16 - 1 / 10 ^ 5) * (11 / 20 + ε) * Real.log x) := by
  have hx' : Real.exp (max (3 * (1 : ℝ)) 4 ^ 6) ≤ x := by
    convert hx using 1 <;> norm_num
  exact (route1129_count_large_c02ca2313b (A := 1) (e := 11 / 20 + ε)
    (k := 1 / 16 - 1 / 10 ^ 5) (by norm_num) (by linarith) (by norm_num) hx').2.1

/-- LEAF: the linear growth bound `1 ≤ (11/20 + ε) log x` for large `x`. -/
theorem route1129_leaf_522_count_growth_linear
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp (4 ^ 6) ≤ x) :
    1 ≤ (11 / 20 + ε) * Real.log x := by
  have hx' : Real.exp (max (3 * (1 : ℝ)) 4 ^ 6) ≤ x := by
    convert hx using 1 <;> norm_num
  exact (route1129_count_large_c02ca2313b (A := 1) (e := 11 / 20 + ε)
    (k := 1 / 16 - 1 / 10 ^ 5) (by norm_num) (by linarith) (by norm_num) hx').2.2

/-- LEAF: the displayed upper bound on `z` forces `z` to lie below the reference scale
`z0 = 1 / T^2`. -/
theorem route1129_leaf_522_count_scale
    {ε : ℝ} (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∀ x : ℝ, Real.exp (max (3 * A) 4 ^ 6) ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 := by
  intro x hx q hq hqQ z hz1 hz2
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx4 : Real.exp (4 ^ 6) ≤ x := by
    apply le_trans _ hx
    apply Real.exp_le_exp.mpr
    exact pow_le_pow_left₀ (by norm_num) (le_max_right (3 * A) 4) 6
  have hL4 : (4 : ℝ) ^ 6 ≤ Real.log x := by
    rw [← Real.log_exp (4 ^ 6)]
    exact Real.log_le_log (Real.exp_pos _) hx4
  have hL0 : 0 < Real.log x := by nlinarith [show (0 : ℝ) < (4 : ℝ) ^ 6 by norm_num]
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hYexp : Y = Real.exp ((11 / 20 + ε) * Real.log x) := by
    rw [hYdef, Real.rpow_def_of_pos hxpos]
    ring_nf
  have hY0 : 0 < Y := by rw [hYexp]; exact Real.exp_pos _
  set T := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hTdef
  have hT1 : 1 ≤ T := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  set R := (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) with hRdef
  have hRexp : R = Real.exp ((1 / 16 - 1 / 10 ^ 5) * (11 / 20 + ε) * Real.log x) := by
    rw [hRdef, ← Real.rpow_mul hY0.le, hYdef, ← Real.rpow_mul hxpos.le,
      Real.rpow_def_of_pos hxpos]
    ring_nf
  have hR0 : 0 ≤ R := by rw [hRexp]; exact (Real.exp_pos _).le
  have hR3 : R ^ 3 ≤ Y := by
    rw [hRexp, hYexp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  set Q := (sieveQ ε x : ℝ) with hQdef
  have hQR : Q = (⌊R / 2⌋₊ : ℝ) := rfl
  have hQle : Q ≤ R / 2 := by rw [hQR]; exact Nat.floor_le (by positivity)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hqQ
  set M := (q : ℝ) * Q with hMdef
  have hYz : Y * z ≤ 6 * M := by
    have := (le_div_iff₀ hY0).mp hz2
    rw [hMdef]
    linarith
  have hZ0 : (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) = 1 / T ^ 2 := rfl
  rw [hZ0, le_div_iff₀ (by positivity)]
  have hQ2 : M ≤ Q * Q := by
    rw [hMdef]
    exact mul_le_mul_of_nonneg_right hqQ' (by positivity)
  have hQ2' : Q * Q ≤ (R / 2) * (R / 2) :=
    mul_le_mul hQle hQle (by positivity) (by positivity)
  have h15 : 3 / 2 * T ^ 2 ≤ R := by
    have h1 : T ^ 2 * 1 ≤ T ^ 2 * T := mul_le_mul_of_nonneg_left hT1 (by positivity)
    have e : T ^ 2 * T = T ^ 3 := by ring
    have h2 : (0 : ℝ) ≤ T ^ 2 := by positivity
    have h6R : 6 * T ^ 3 ≤ R := by
      rw [hRexp]
      have h := route1129_leaf_522_count_growth_T hε hx4
      exact h
    linarith
  have hzY : Y * z ≤ 3 / 2 * R ^ 2 := by
    have e : (R / 2) * (R / 2) = R ^ 2 / 4 := by ring
    linarith
  have hfinal : Y * (z * T ^ 2) ≤ Y * 1 := by
    have e1 : Y * (z * T ^ 2) = (Y * z) * T ^ 2 := by ring
    rw [e1]
    calc (Y * z) * T ^ 2 ≤ (3 / 2 * R ^ 2) * T ^ 2 :=
          mul_le_mul_of_nonneg_right hzY (by positivity)
      _ = R ^ 2 * (3 / 2 * T ^ 2) := by ring
      _ ≤ R ^ 2 * R := mul_le_mul_of_nonneg_left h15 (by positivity)
      _ = R ^ 3 := by ring
      _ ≤ Y := hR3
      _ = Y * 1 := (mul_one Y).symm
  exact le_of_mul_le_mul_left hfinal hY0

private theorem route1129_count_card_zero_low_c02ca2313b (a b : ℕ) {y w : ℝ} (h : y + y * w < (a : ℝ) + 1) :
    ((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm hp
  have h1 : a < m := (Finset.mem_Ioc.mp hm).1
  have h2 : (a : ℝ) + 1 ≤ m := by exact_mod_cast h1
  linarith [hp.2]

private theorem route1129_count_card_zero_high_c02ca2313b (a b : ℕ) {y w : ℝ} (h : (b : ℝ) < y) :
    ((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm hp
  have h1 : m ≤ b := (Finset.mem_Ioc.mp hm).2
  have h2 : (m : ℝ) ≤ b := by exact_mod_cast h1
  linarith [hp.1]

private theorem route1129_count_card_mono_c02ca2313b (a b : ℕ) {y w w' : ℝ} (hy : 0 ≤ y) (hw : w ≤ w') :
    ((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w)).card ≤
      ((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w')).card := by
  apply Finset.card_le_card
  intro m
  simp only [Finset.mem_filter]
  rintro ⟨hm, h1, h2⟩
  refine ⟨hm, h1, le_trans h2 ?_⟩
  nlinarith

private theorem route1129_count_filter_sub_c02ca2313b (a b : ℕ) {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w) :
    (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w) ⊆
      Finset.Icc ⌈y⌉₊ ⌊y + y * w⌋₊ := by
  intro m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rintro ⟨_, h1, h2⟩
  exact ⟨Nat.ceil_le.mpr h1, (Nat.le_floor_iff (by positivity)).mpr h2⟩

private theorem route1129_count_filter_eq_c02ca2313b (a b : ℕ) {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w)
    (ha : (a : ℝ) + 1 ≤ y) (hb : y + y * w ≤ b) :
    (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w) =
      Finset.Icc ⌈y⌉₊ ⌊y + y * w⌋₊ := by
  apply le_antisymm (route1129_count_filter_sub_c02ca2313b a b hy hw)
  intro m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  rintro ⟨h1, h2⟩
  have h1' : y ≤ m := Nat.ceil_le.mp h1
  have h2' : (m : ℝ) ≤ y + y * w := (Nat.le_floor_iff (by positivity)).mp h2
  refine ⟨⟨?_, ?_⟩, h1', h2'⟩
  · have : (a : ℝ) < m := by linarith
    exact_mod_cast this
  · have : (m : ℝ) ≤ b := by linarith
    exact_mod_cast this

/-- Real bounds for the number of integers in `[y, u]`. -/
private theorem route1129_count_Icc_card_bounds_c02ca2313b {y u : ℝ} (hy : 0 ≤ y) (hyu : y ≤ u) :
    u - y - 1 ≤ ((Finset.Icc ⌈y⌉₊ ⌊u⌋₊).card : ℝ) ∧
      ((Finset.Icc ⌈y⌉₊ ⌊u⌋₊).card : ℝ) ≤ u - y + 1 := by
  rw [Nat.card_Icc]
  have hu : 0 ≤ u := le_trans hy hyu
  have c1 := Nat.le_ceil y
  have c2 := Nat.ceil_lt_add_one hy
  have f1 := Nat.floor_le hu
  have f2 := Nat.lt_floor_add_one u
  have hle : ⌈y⌉₊ ≤ ⌊u⌋₊ + 1 := by
    have : (⌈y⌉₊ : ℝ) < (⌊u⌋₊ : ℝ) + 2 := by linarith
    have : ⌈y⌉₊ < ⌊u⌋₊ + 2 := by exact_mod_cast this
    omega
  rw [Nat.cast_sub hle]
  push_cast
  constructor <;> linarith

private theorem route1129_count_card_le_c02ca2313b (a b : ℕ) {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w) :
    (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w)).card : ℝ) ≤
      y * w + 1 := by
  have h := Finset.card_le_card (route1129_count_filter_sub_c02ca2313b a b hy hw)
  have h' : (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧
      (m : ℝ) ≤ y + y * w)).card : ℝ) ≤ (Finset.Icc ⌈y⌉₊ ⌊y + y * w⌋₊).card := by
    exact_mod_cast h
  have := (route1129_count_Icc_card_bounds_c02ca2313b hy (le_add_of_nonneg_right (mul_nonneg hy hw))).2
  linarith

private theorem route1129_count_card_near_c02ca2313b (a b : ℕ) {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w)
    (ha : (a : ℝ) + 1 ≤ y) (hb : y + y * w ≤ b) :
    |(((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w)).card : ℝ)
      - y * w| ≤ 1 := by
  rw [route1129_count_filter_eq_c02ca2313b a b hy hw ha hb]
  have := route1129_count_Icc_card_bounds_c02ca2313b hy (le_add_of_nonneg_right (mul_nonneg hy hw))
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

/-- Pointwise bound for the scaled count minus the count. -/
private theorem route1129_count_pointwise_c02ca2313b (a b : ℕ) {y z z0 : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hzz : z ≤ z0)
    (hz0 : 0 < z0) :
    |z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)|
      ≤ z / z0 + 1 + 2 * y * z *
        ((Set.Icc (((a : ℝ) + 1) / (1 + z0)) ((a : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) y +
          (Set.Icc ((b : ℝ) / (1 + z0)) (b : ℝ)).indicator (fun _ => (1 : ℝ)) y) := by
  set N0 := (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) with hN0
  set N := (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ) with hN
  have hr : 0 ≤ z / z0 := div_nonneg hz hz0.le
  have hrz : z / z0 * z0 = z := div_mul_cancel₀ z hz0.ne'
  have h1z : 0 < 1 + z0 := by linarith
  have i1 : 0 ≤ (Set.Icc (((a : ℝ) + 1) / (1 + z0)) ((a : ℝ) + 1)).indicator
      (fun _ => (1 : ℝ)) y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have i2 : 0 ≤ (Set.Icc ((b : ℝ) / (1 + z0)) (b : ℝ)).indicator
      (fun _ => (1 : ℝ)) y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hyz : 0 ≤ 2 * y * z := by positivity
  have hmono : N ≤ N0 := Nat.cast_le.mpr (route1129_count_card_mono_c02ca2313b a b hy hzz)
  have hNn : 0 ≤ N := by positivity
  -- the crude bound
  have crude : |z / z0 * N0 - N| ≤ z / z0 + 1 + 2 * y * z := by
    have e0 := route1129_count_card_le_c02ca2313b a b hy hz0.le
    have e1 := route1129_count_card_le_c02ca2313b a b hy hz
    have hN0n : 0 ≤ N0 := by positivity
    rw [abs_le]
    have : z / z0 * N0 ≤ z / z0 * (y * z0 + 1) := mul_le_mul_of_nonneg_left e0 hr
    have : z / z0 * (y * z0 + 1) = y * z + z / z0 := by
      calc z / z0 * (y * z0 + 1) = y * (z / z0 * z0) + z / z0 := by ring
        _ = y * z + z / z0 := by rw [hrz]
    constructor <;> nlinarith
  by_cases hlow : y < ((a : ℝ) + 1) / (1 + z0)
  · have hl : y + y * z0 < (a : ℝ) + 1 := by
      have := (lt_div_iff₀ h1z).mp hlow; linarith
    have h0 : N0 = 0 := by rw [hN0, route1129_count_card_zero_low_c02ca2313b a b hl]; simp
    have h0' : N = 0 := le_antisymm (h0 ▸ hmono) hNn
    rw [h0, h0']; simp; positivity
  by_cases hhigh : (b : ℝ) < y
  · have h0 : N0 = 0 := by rw [hN0, route1129_count_card_zero_high_c02ca2313b a b hhigh]; simp
    have h0' : N = 0 := le_antisymm (h0 ▸ hmono) hNn
    rw [h0, h0']; simp; positivity
  rw [not_lt] at hlow hhigh
  by_cases hS1 : y ≤ (a : ℝ) + 1
  · have : (Set.Icc (((a : ℝ) + 1) / (1 + z0)) ((a : ℝ) + 1)).indicator
        (fun _ => (1 : ℝ)) y = 1 := Set.indicator_of_mem (show y ∈ Set.Icc (((a : ℝ) + 1) / (1 + z0)) ((a : ℝ) + 1) from ⟨hlow, hS1⟩) _
    rw [this]; nlinarith
  by_cases hS2 : (b : ℝ) / (1 + z0) ≤ y
  · have : (Set.Icc ((b : ℝ) / (1 + z0)) (b : ℝ)).indicator
        (fun _ => (1 : ℝ)) y = 1 := Set.indicator_of_mem (show y ∈ Set.Icc ((b : ℝ) / (1 + z0)) (b : ℝ) from ⟨hS2, hhigh⟩) _
    rw [this]; nlinarith
  rw [not_le] at hS1 hS2
  have hb0 : y + y * z0 ≤ b := by
    have := (lt_div_iff₀ h1z).mp hS2; linarith
  have hb : y + y * z ≤ b := by nlinarith
  have e0 := route1129_count_card_near_c02ca2313b a b hy hz0.le hS1.le hb0
  have e1 := route1129_count_card_near_c02ca2313b a b hy hz hS1.le hb
  have key : z / z0 * N0 - N = z / z0 * (N0 - y * z0) - (N - y * z) := by
    calc z / z0 * N0 - N = z / z0 * (N0 - y * z0) + y * (z / z0 * z0) - N := by ring
      _ = _ := by rw [hrz]; ring
  rw [key]
  have : |z / z0 * (N0 - y * z0)| ≤ z / z0 := by
    rw [abs_mul, abs_of_nonneg hr]
    calc z / z0 * |N0 - y * z0| ≤ z / z0 * 1 := mul_le_mul_of_nonneg_left e0 hr
      _ = z / z0 := mul_one _
  have := abs_sub (z / z0 * (N0 - y * z0)) (N - y * z)
  nlinarith


private theorem route1129_count_meas_c02ca2313b (a b : ℕ) (w : ℝ) : Measurable (fun y : ℝ =>
    (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w)).card : ℝ)) := by
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.measurable_sum
  intro m _
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le measurable_id measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const w)))

private theorem route1129_count_int_indicator_le_c02ca2313b {lo hi p q : ℝ} (hlh : lo ≤ hi) (hpq : p ≤ q) :
    ∫ y in lo..hi, (Set.Icc p q).indicator (fun _ => (1 : ℝ)) y ≤ q - p := by
  rw [intervalIntegral.integral_of_le hlh, integral_indicator_const _ measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, smul_eq_mul, mul_one]
  calc volume.real (Set.Icc p q ∩ Set.Ioc lo hi) ≤ volume.real (Set.Icc p q) :=
        measureReal_mono Set.inter_subset_left
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    _ = q - p := Real.volume_real_Icc_of_le hpq

private theorem route1129_count_ii_indicator_c02ca2313b (lo hi p q : ℝ) :
    IntervalIntegrable ((Set.Icc p q).indicator (fun _ => (1 : ℝ))) volume lo hi := by
  have hc : IntervalIntegrable (fun _ => (1 : ℝ)) volume lo hi := intervalIntegrable_const
  exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hc).indicator measurableSet_Icc)

private theorem route1129_count_norm_eq_c02ca2313b (a b : ℕ) (y z z0 v : ℝ) :
    ‖((z / z0 : ℝ) : ℂ) * (∑ m ∈ (Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0), ((v : ℝ) : ℂ)) -
      ∑ m ∈ (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((v : ℝ) : ℂ)‖ ^ 2 =
      (v * (z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)))
        ^ 2 := by
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have : ((z / z0 : ℝ) : ℂ) * ((((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℂ) * ((v : ℝ) : ℂ)) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℂ) *
        ((v : ℝ) : ℂ) =
      (((v * (z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)))
        : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The mean square of the scaled count minus the count on `[Y/2, 3Y]`. -/
private theorem route1129_count_mean_square_c02ca2313b (a b : ℕ) {Y z z0 v : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hzz : z ≤ z0)
    (hz0 : 0 < z0) :
    IntervalIntegrable (fun y => ‖((z / z0 : ℝ) : ℂ) * (∑ m ∈ (Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0), ((v : ℝ) : ℂ)) -
      ∑ m ∈ (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((v : ℝ) : ℂ)‖ ^ 2) volume (Y / 2) (3 * Y) ∧
    ∫ y in (Y / 2)..(3 * Y), ‖((z / z0 : ℝ) : ℂ) * (∑ m ∈ (Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0), ((v : ℝ) : ℂ)) -
      ∑ m ∈ (Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((v : ℝ) : ℂ)‖ ^ 2 ≤
      v ^ 2 * (5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * (((a : ℝ) + 1) * z0 + b * z0))
      := by
  simp_rw [route1129_count_norm_eq_c02ca2313b]
  set p1 := ((a : ℝ) + 1) / (1 + z0)
  set p2 := (b : ℝ) / (1 + z0)
  set α := z / z0 + 1 with hα
  set β := 144 * Y ^ 2 * z ^ 2 with hβ
  set g : ℝ → ℝ := fun y => v ^ 2 * (2 * α ^ 2 + β *
    ((Set.Icc p1 ((a : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) y +
      (Set.Icc p2 (b : ℝ)).indicator (fun _ => (1 : ℝ)) y)) with hg
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hgi : IntervalIntegrable g volume (Y / 2) (3 * Y) :=
    (intervalIntegrable_const.add
      (((route1129_count_ii_indicator_c02ca2313b _ _ _ _).add (route1129_count_ii_indicator_c02ca2313b _ _ _ _)).const_mul _)).const_mul _
  have hpt : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), (v * (z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)))
        ^ 2 ≤ g y := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have h := route1129_count_pointwise_c02ca2313b a b hy0 hz hzz hz0
    set d := z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)
    set i1 := (Set.Icc p1 ((a : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) y
    set i2 := (Set.Icc p2 (b : ℝ)).indicator (fun _ => (1 : ℝ)) y
    have i1b : i1 = 0 ∨ i1 = 1 := by
      simp only [i1, Set.indicator_apply]; split_ifs <;> simp
    have i2b : i2 = 0 ∨ i2 = 1 := by
      simp only [i2, Set.indicator_apply]; split_ifs <;> simp
    have hii : (i1 + i2) ^ 2 ≤ 2 * (i1 + i2) := by
      rcases i1b with h1 | h1 <;> rcases i2b with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hi0 : 0 ≤ i1 + i2 := by
      rcases i1b with h1 | h1 <;> rcases i2b with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hα0 : 0 ≤ α := by positivity
    have hyz : 2 * y * z ≤ 6 * Y * z := by nlinarith [hy.2]
    have hyz0 : 0 ≤ 2 * y * z := by positivity
    have hd : d ^ 2 ≤ (α + 2 * y * z * (i1 + i2)) ^ 2 := by
      have := abs_le.mp h
      nlinarith [abs_nonneg d, sq_abs d]
    have h2 : (α + 2 * y * z * (i1 + i2)) ^ 2 ≤ 2 * α ^ 2 + 2 * (2 * y * z) ^ 2 * (i1 + i2) ^ 2 :=
      by nlinarith [sq_nonneg (α - 2 * y * z * (i1 + i2))]
    have h3 : (2 * y * z) ^ 2 ≤ (6 * Y * z) ^ 2 := pow_le_pow_left₀ hyz0 hyz 2
    have h4 : 2 * (2 * y * z) ^ 2 * (i1 + i2) ^ 2 ≤ β * (i1 + i2) := by
      have : 2 * (2 * y * z) ^ 2 * (i1 + i2) ^ 2 ≤ 2 * (6 * Y * z) ^ 2 * (2 * (i1 + i2)) := by
        apply mul_le_mul (by linarith) hii (sq_nonneg _) (by positivity)
      rw [hβ]; nlinarith
    have : d ^ 2 ≤ 2 * α ^ 2 + β * (i1 + i2) := by linarith
    calc (v * d) ^ 2 = v ^ 2 * d ^ 2 := by ring
      _ ≤ v ^ 2 * (2 * α ^ 2 + β * (i1 + i2)) := mul_le_mul_of_nonneg_left this (sq_nonneg v)
  have hmeas : Measurable (fun y => (v * (z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)))
        ^ 2) :=
    ((measurable_const.mul ((measurable_const.mul (route1129_count_meas_c02ca2313b a b z0)).sub (route1129_count_meas_c02ca2313b a b z))).pow_const 2)
  have hFi : IntervalIntegrable (fun y => (v * (z / z0 * (((Finset.Ioc a b).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0)).card : ℝ) -
      (((Finset.Ioc a b).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)))
        ^ 2) volume (Y / 2) (3 * Y) := by
    refine hgi.mono_fun hmeas.aestronglyMeasurable ?_
    rw [Set.uIoc_of_le hab]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
    have hgy := hpt y ⟨hy.1.le, hy.2⟩
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (le_trans (sq_nonneg _) hgy)]
    exact hgy
  refine ⟨hFi, ?_⟩
  have hz0' : 0 ≤ z0 := hz0.le
  have hp1 : p1 ≤ (a : ℝ) + 1 := div_le_self (by positivity) (by linarith)
  have hp2 : p2 ≤ (b : ℝ) := div_le_self (by positivity) (by linarith)
  have hl1 : (a : ℝ) + 1 - p1 ≤ ((a : ℝ) + 1) * z0 := by
    have : ((a : ℝ) + 1) - ((a : ℝ) + 1) * z0 ≤ p1 := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg z0, (by positivity : (0:ℝ) ≤ (a:ℝ) + 1)]
    linarith
  have hl2 : (b : ℝ) - p2 ≤ b * z0 := by
    have : (b : ℝ) - b * z0 ≤ p2 := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg z0, (by positivity : (0:ℝ) ≤ (b:ℝ))]
    linarith
  have I1 := route1129_count_int_indicator_le_c02ca2313b hab hp1
  have I2 := route1129_count_int_indicator_le_c02ca2313b hab hp2
  have hgint : ∫ y in (Y / 2)..(3 * Y), g y = v ^ 2 * (2 * α ^ 2 * (3 * Y - Y / 2) + β *
      ((∫ y in (Y / 2)..(3 * Y), (Set.Icc p1 ((a : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) y) +
       (∫ y in (Y / 2)..(3 * Y), (Set.Icc p2 (b : ℝ)).indicator (fun _ => (1 : ℝ)) y))) := by
    rw [hg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        (((route1129_count_ii_indicator_c02ca2313b _ _ _ _).add (route1129_count_ii_indicator_c02ca2313b _ _ _ _)).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (route1129_count_ii_indicator_c02ca2313b _ _ _ _) (route1129_count_ii_indicator_c02ca2313b _ _ _ _),
      smul_eq_mul]
    ring
  have hβ0 : 0 ≤ β := by positivity
  calc _ ≤ ∫ y in (Y / 2)..(3 * Y), g y := intervalIntegral.integral_mono_on hab hFi hgi hpt
    _ = _ := hgint
    _ ≤ v ^ 2 * (2 * α ^ 2 * (3 * Y - Y / 2) + β * (((a : ℝ) + 1) * z0 + b * z0)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg v)
        have : β * ((∫ y in (Y / 2)..(3 * Y), (Set.Icc p1 ((a : ℝ) + 1)).indicator
            (fun _ => (1 : ℝ)) y) + (∫ y in (Y / 2)..(3 * Y), (Set.Icc p2 (b : ℝ)).indicator
            (fun _ => (1 : ℝ)) y)) ≤ β * (((a : ℝ) + 1) * z0 + b * z0) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ0
        linarith
    _ = _ := by ring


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
  exact route1129_count_mean_square_c02ca2313b a b hY hz hzz hz0

/-- LEAF: the final arithmetic converting the mean square estimate into the power of
`(q * sieveQ ε x)^2 * Y * (log x)^(-A)`. -/
theorem route1129_leaf_522_count_arith {Y z z0 T v V M ℓ a b Lr : ℝ}
    (hY : 1 ≤ Y) (hz : 0 ≤ z) (hYz : Y * z ≤ 6 * M) (hz0 : z0 = 1 / T ^ 2) (hT : 0 < T)
    (hv : v ^ 2 ≤ V) (hM : ℓ ≤ M) (hℓ : 0 < ℓ) (hLr : Lr = 1 / ℓ ^ 2) (hℓT : ℓ ≤ T)
    (h6 : 6 * T ^ 2 * ℓ ≤ Y) (hab : a + 1 + b ≤ 3 * Y + 1) (ha0 : 0 ≤ a + 1) (hb0 : 0 ≤ b) :
    v ^ 2 * (5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0)) ≤
      (20736 * V + 20 * V) * (M ^ 2 * Y * Lr) := by
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hT2 : 0 < T ^ 2 := by positivity
  have hzz : z / z0 = z * T ^ 2 := by rw [hz0]; field_simp
  -- z T^2 ≤ M / ℓ
  have e1 : z * T ^ 2 ≤ M / ℓ := by
    rw [le_div_iff₀ hℓ]
    have : (Y * z) * (6 * T ^ 2 * ℓ) ≤ (6 * M) * Y := by
      apply mul_le_mul hYz h6 (by positivity) (by positivity)
    nlinarith
  have e2 : 1 ≤ M / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have e3 : (z / z0 + 1) ^ 2 ≤ 4 * M ^ 2 * Lr := by
    rw [hzz, hLr]
    have h0 : 0 ≤ z * T ^ 2 + 1 := by positivity
    have : z * T ^ 2 + 1 ≤ 2 * (M / ℓ) := by linarith
    calc (z * T ^ 2 + 1) ^ 2 ≤ (2 * (M / ℓ)) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = 4 * M ^ 2 * (1 / ℓ ^ 2) := by field_simp; ring
  have e4 : (a + 1) * z0 + b * z0 ≤ 4 * Y * Lr := by
    have hz0' : z0 ≤ Lr := by
      rw [hz0, hLr]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hℓ.le hℓT 2)
    have hz00 : 0 ≤ z0 := by rw [hz0]; positivity
    have : (a + 1) * z0 + b * z0 = (a + 1 + b) * z0 := by ring
    rw [this]
    calc (a + 1 + b) * z0 ≤ (4 * Y) * z0 :=
          mul_le_mul_of_nonneg_right (by linarith) hz00
      _ ≤ 4 * Y * Lr := mul_le_mul_of_nonneg_left hz0' (by positivity)
  have hLr0 : 0 ≤ Lr := by rw [hLr]; positivity
  have e5 : Y ^ 2 * z ^ 2 ≤ 36 * M ^ 2 := by
    have : (Y * z) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) hYz 2
    nlinarith
  have hV : 0 ≤ V := le_trans (sq_nonneg v) hv
  have t1 : 5 * Y * (z / z0 + 1) ^ 2 ≤ 20 * (M ^ 2 * Y * Lr) := by
    have := mul_le_mul_of_nonneg_left e3 (by positivity : (0:ℝ) ≤ 5 * Y)
    nlinarith
  have t2 : 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0) ≤ 20736 * (M ^ 2 * Y * Lr) := by
    have h1 : 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0) ≤
        144 * (Y ^ 2 * z ^ 2) * (4 * Y * Lr) := by
      have := mul_le_mul_of_nonneg_left e4 (by positivity : (0:ℝ) ≤ 144 * (Y ^ 2 * z ^ 2))
      nlinarith
    have h2 : 144 * (Y ^ 2 * z ^ 2) * (4 * Y * Lr) ≤ 144 * (36 * M ^ 2) * (4 * Y * Lr) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hP : 0 ≤ M ^ 2 * Y * Lr := by positivity
  have hS : 0 ≤ 5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0) := by
    have : 0 ≤ (a + 1) * z0 + b * z0 := by
      have hz00 : 0 ≤ z0 := by rw [hz0]; positivity
      positivity
    positivity
  calc v ^ 2 * (5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0))
      ≤ V * (5 * Y * (z / z0 + 1) ^ 2 + 144 * Y ^ 2 * z ^ 2 * ((a + 1) * z0 + b * z0)) :=
        mul_le_mul_of_nonneg_right hv hS
    _ ≤ V * (20 * (M ^ 2 * Y * Lr) + 20736 * (M ^ 2 * Y * Lr)) :=
        mul_le_mul_of_nonneg_left (by linarith) hV
    _ = (20736 * V + 20 * V) * (M ^ 2 * Y * Lr) := by ring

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

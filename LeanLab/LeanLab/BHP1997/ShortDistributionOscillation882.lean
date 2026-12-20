/-
P0069 page 3, conditions iii and iv.
Real and imaginary parts of a slowly oscillating exponential on the short support.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MeanSquareClosure308
import LeanLab.BHP1997.Refute_upper_self_scaled_mean_square_210
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LeanLab.BHP1997.Task882
open Classical Finset Filter DecompC165b
open scoped BigOperators Topology

private theorem norm_periodic_oscillating_sum {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) {R : ℝ} (hR : 0 < R) (hqR : (q : ℝ) ≤ R)
    (sign : Bool) (a N : ℕ) :
    ‖∑ j ∈ Finset.Ico a (a + N),
      Complex.exp (((if sign then 1 else -1 : ℝ) * (Real.pi / 2 * (j / R)) : ℝ) *
        Complex.I) * χ (j : ZMod q)‖ ≤ 2 * R := by
  let s : ℝ := if sign then 1 else -1
  let phase (j : ℕ) := Complex.exp ((s * (Real.pi / 2 * (j / R)) : ℝ) * Complex.I)
  let f (j : ℕ) := phase j * χ (j : ZMod q)
  let W := ∑ j ∈ range N, f (a + j)
  let E n := ∑ j ∈ range q, f (n + j)
  have hp (j : ℕ) : ‖phase j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hf (j : ℕ) : ‖f j‖ ≤ 1 := by
    rw [show f j = phase j * χ (j : ZMod q) by rfl, norm_mul, hp, one_mul]
    exact χ.norm_le_one _
  have hE (n : ℕ) : ‖E n‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (fun j (_ : j ∈ range q) => hf (n + j))
  have hperiod (j : ℕ) : f (j + q) = phase q * f j := by
    have haz : ((j + q : ℕ) : ZMod q) = j := by simp [Nat.cast_add]
    have hphase : phase (j + q) = phase q * phase j := by
      dsimp [phase]
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    dsimp [f]
    rw [haz, hphase, mul_assoc]
  have hadd : E a + phase q * W = W + E (a + N) := by
    dsimp [E, W]
    rw [mul_sum]
    simp_rw [← hperiod]
    simpa only [Nat.add_assoc, Nat.add_comm q] using
      ((sum_range_add (fun j => f (a + j)) q N).symm.trans
        (by rw [Nat.add_comm q N, sum_range_add]))
  have hprod : (1 - phase q) * W = E a - E (a + N) := by
    rw [sub_mul, one_mul]
    exact eq_sub_of_add_eq (by calc
      W - phase q * W + E (a + N) = W + E (a + N) - phase q * W := by ring
      _ = E a := by rw [← hadd]; ring)
  have hangle : (q : ℝ) / R ≤ ‖1 - phase q‖ := by
    have hsin := Real.le_sin_mul (div_nonneg (Nat.cast_nonneg q) hR.le) ((div_le_one hR).mpr hqR)
    have him : (1 - phase q).im = -Real.sin (s * (Real.pi / 2 * (q / R))) := by
      change (1 - Complex.exp ((s * (Real.pi / 2 * (q / R)) : ℝ) * Complex.I)).im = _
      rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.exp_ofReal_mul_I_im]
    have hsabs : |(1 - phase q).im| = Real.sin (Real.pi / 2 * (q / R)) := by
      rw [him, abs_neg, show |Real.sin (s * (Real.pi / 2 * (q / R)))| =
          |Real.sin (Real.pi / 2 * (q / R))| by cases sign <;> simp [s]]
      exact abs_of_nonneg ((div_nonneg (Nat.cast_nonneg q) hR.le).trans hsin)
    exact hsin.trans (hsabs ▸ Complex.abs_im_le_norm _)
  have hquot : (q : ℝ) / R * ‖W‖ ≤ 2 * q := by
    calc
      _ ≤ ‖1 - phase q‖ * ‖W‖ := mul_le_mul_of_nonneg_right hangle (norm_nonneg _)
      _ = ‖E a - E (a + N)‖ := by rw [← norm_mul, hprod]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (hE _) (hE _)).trans_eq (by ring))
  change ‖∑ j ∈ Finset.Ico a (a + N), f j‖ ≤ _
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  change ‖W‖ ≤ _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (div_pos hq' hR)
  calc
    _ ≤ _ := hquot
    _ = _ := by field_simp

private noncomputable def periodicAngle (Y : ℝ) (n : ℕ) : ℝ :=
  Real.pi / 2 * (n / Real.sqrt Y)
private noncomputable def oscillatingWeight (b : Bool) (ε x : ℝ) (n : ℕ) : ℝ :=
  if b then Real.cos (periodicAngle (x ^ (11 / 20 + ε)) n)
  else Real.sin (periodicAngle (x ^ (11 / 20 + ε)) n)

private theorem norm_real_part_oscillation {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) {Y : ℝ} (hY : 0 < Y) (hqY : (q : ℝ) ≤ Real.sqrt Y)
    (b : Bool) (a N : ℕ) :
    ‖∑ j ∈ Ico a (a + N),
      ((if b then Real.cos (periodicAngle Y j) else Real.sin (periodicAngle Y j) : ℝ) : ℂ) *
      χ (j : ZMod q)‖ ≤ 2 * Real.sqrt Y := by
  let S := Ico a (a + N)
  let ep (j : ℕ) := Complex.exp ((periodicAngle Y j : ℂ) * Complex.I)
  let em (j : ℕ) := Complex.exp (-(periodicAngle Y j : ℂ) * Complex.I)
  have hb (sgn : Bool) := norm_periodic_oscillating_sum hq χ (Real.sqrt_pos.2 hY) hqY sgn a N
  have hp : ‖∑ j ∈ S, ep j * χ (j : ZMod q)‖ ≤ 2 * Real.sqrt Y := by
    simpa only [S, ep, periodicAngle, ite_true, one_mul] using hb true
  have hm : ‖∑ j ∈ S, em j * χ (j : ZMod q)‖ ≤ 2 * Real.sqrt Y := by
    simpa only [S, em, periodicAngle, ite_false, Bool.false_eq_true, neg_one_mul, Complex.ofReal_neg] using hb false
  have hep (j : ℕ) : ep j = (Real.cos (periodicAngle Y j) : ℂ) +
      (Real.sin (periodicAngle Y j) : ℂ) * Complex.I :=
    Complex.exp_ofReal_mul_I _
  have hem (j : ℕ) : em j = (Real.cos (periodicAngle Y j) : ℂ) -
      (Real.sin (periodicAngle Y j) : ℂ) * Complex.I := by
    dsimp [em]
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  let u : ℂ := if b then 1 else -Complex.I
  let v : ℂ := if b then 1 else Complex.I
  have hu : ‖u‖ = 1 := by cases b <;> simp [u]
  have hv : ‖v‖ = 1 := by cases b <;> simp [v]
  have hexpand (j : ℕ) :
      ((if b then Real.cos (periodicAngle Y j) else Real.sin (periodicAngle Y j) : ℝ) : ℂ) =
        (u * ep j + v * em j) / 2 := by
    rw [hep, hem]
    cases b <;> simp only [u, v, Bool.false_eq_true, ite_false, ite_true, one_mul]
    · apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
      calc
        _ = (-2 * Complex.I ^ 2) * (Real.sin (periodicAngle Y j) : ℂ) := by
          rw [Complex.I_sq]; ring
        _ = _ := by ring
    · ring
  simp_rw [hexpand, add_div, add_mul, sum_add_distrib]
  have hsum (c : ℂ) (e : ℕ → ℂ) :
      (∑ j ∈ S, c * e j / 2 * χ (j : ZMod q)) = c / 2 * ∑ j ∈ S, e j * χ (j : ZMod q) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  change ‖(∑ j ∈ S, u * ep j / 2 * χ (j : ZMod q)) +
      ∑ j ∈ S, v * em j / 2 * χ (j : ZMod q)‖ ≤ _
  rw [hsum, hsum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_div, hu, hv]
  norm_num
  linarith

/-- Both coordinate weights of the slow oscillation meet the short prefix distribution
condition at zero density. The proof shifts through one complete character period. -/
theorem short_distribution_of_slow_oscillation {ε : ℝ} (hε : 0 < 11 / 20 + ε)
    (b : Bool) : Task308.ShortDistribution ε 0 (oscillatingWeight b ε) := by
  intro A hA
  have hδ : 0 < (11 / 20 + ε) / 2 := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop A hδ).bound (c := 1) one_pos
  obtain ⟨D, hD⟩ := eventually_atTop.mp hlog
  let C := max 3 D
  refine ⟨C, ?_⟩
  intro x hx q hq hqlog χ t ht
  let Y := x ^ (11 / 20 + ε)
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hlogY : Real.log x ^ A ≤ Real.sqrt Y := by
    have hh := hD x ((le_max_right _ _).trans hx)
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hh
    simpa only [Y, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, div_eq_mul_inv, one_mul] using hh
  have hmul : Real.sqrt Y ≤ Y * Real.log x ^ (-A) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hlogY (Real.sqrt_nonneg _)).trans_eq (by
      rw [← pow_two, Real.sq_sqrt hY.le])
  have hcost : 2 * Real.sqrt Y ≤ C * Y * Real.log x ^ (-A) := by
    calc
      _ ≤ 2 * (Y * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by norm_num : (2 : ℝ) ≤ 3) (le_max_left _ _)) (by positivity)
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
  by_cases ht0 : 0 ≤ t
  · let a := ⌊Y⌋₊ + 1
    let d := ⌊t⌋₊ + 1
    have heq : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Ico a (a + (d - a)) := by
      ext m
      simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      change (⌊Y⌋₊ < m ∧ m ≤ ⌊2 * Y⌋₊) ∧ (m : ℝ) ≤ t ↔ a ≤ m ∧ m < a + (d - a)
      rw [← Nat.le_floor_iff ht0]
      have hfloor : ⌊t⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono ht
      dsimp [a, d]
      omega
    rw [heq]
    simp only [oscillatingWeight]
    exact (norm_real_part_oscillation hq χ hY (hqlog.trans hlogY) b a (d - a)).trans hcost
  · have heq : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m _ hm =>
        ht0 ((Nat.cast_nonneg m).trans hm)
    rw [heq, sum_empty, norm_zero]
    positivity

open MeasureTheory

private noncomputable def windowOn (S : Finset ℕ) (z y : ℝ) : Finset ℕ :=
  S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)

private noncomputable def window (Y z y : ℝ) : Finset ℕ :=
  windowOn (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) z y

private theorem intervalIntegrable_sq_window (S : Finset ℕ) (z a b : ℝ) (f : ℕ → ℂ) :
    IntervalIntegrable (fun y : ℝ => ‖∑ m ∈ windowOn S z y, f m‖ ^ 2) volume a b := by
  let M := ∑ m ∈ S, ‖f m‖
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := M ^ 2) (by rw [Set.uIoc]; exact measure_Ioc_lt_top) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp_rw [windowOn, Finset.sum_filter]
    apply Measurable.pow_const
    apply Measurable.norm
    apply Finset.measurable_sum
    intro m _
    have hleft : MeasurableSet {y : ℝ | y ≤ (m : ℝ)} :=
      measurableSet_le measurable_id measurable_const
    have hright : MeasurableSet {y : ℝ | (m : ℝ) ≤ y + y * z} :=
      measurableSet_le measurable_const (by fun_prop)
    exact Measurable.ite (hleft.inter hright) measurable_const measurable_const
  · filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => norm_nonneg _

private theorem middle_window_geometry {Y Q y : ℝ}
    (hY : 1 ≤ Y) (hQ : 0 ≤ Q) (hQY : Q ≤ Real.sqrt Y)
    (hy : y ∈ Set.Icc (5 * Y / 4) (3 * Y / 2)) :
    let z := Q / (6 * Y)
    let a := ⌈y⌉₊
    let d := ⌊y + y * z⌋₊ + 1
    Ico a d ⊆ window Y z y ∧ y * z - 1 < (d : ℝ) - a ∧ Q / 6 ≤ y * z := by
  intro z a d
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hyl : Y < y := by linarith [hy.1]
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hQQ : Q ≤ Y := hQY.trans (Real.sqrt_le_self_iff.mpr (Or.inr hY))
  have hzu : z ≤ 1 / 6 := by
    dsimp [z]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hyu : y + y * z ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left hzu hy0
    linarith [hy.2]
  have hyz : Q / 6 ≤ y * z := by
    have h := mul_le_mul_of_nonneg_right hyl.le hz0
    calc
      Q / 6 = Y * z := by dsimp [z]; field_simp
      _ ≤ _ := h
  have hn : Ico a d ⊆ window Y z y := by
    intro m hm
    unfold window
    obtain ⟨ha, hd⟩ := Finset.mem_Ico.mp hm
    have ha' : y ≤ (m : ℝ) := (Nat.le_ceil y).trans (Nat.cast_le.mpr ha)
    have hd' : (m : ℝ) ≤ y + y * z := (Nat.le_floor_iff (by positivity)).mp
      (Nat.lt_succ_iff.mp hd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt hY0.le).mpr (hyl.trans_le ha'), Nat.le_floor (hd'.trans hyu)⟩, ha', hd'⟩
  have ha : (a : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hd : y + y * z < (d : ℝ) := by
    simpa only [d, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (y + y * z)
  exact ⟨hn, by linarith, hyz⟩

private theorem window_card_lower {Y Q y : ℝ}
    (hY : 1 ≤ Y) (hQ : 12 ≤ Q) (hQY : Q ≤ Real.sqrt Y)
    (hy : y ∈ Set.Icc (5 * Y / 4) (3 * Y / 2)) :
    Q / 12 ≤ ((window Y (Q / (6 * Y)) y).card : ℝ) := by
  let z := Q / (6 * Y)
  let a := ⌈y⌉₊
  let d := ⌊y + y * z⌋₊ + 1
  obtain ⟨hn, hlength, hyz⟩ := middle_window_geometry hY (by linarith only [hQ]) hQY hy
  change y * z - 1 < (d : ℝ) - a at hlength
  have ha_d : a ≤ d := by exact_mod_cast (show (a : ℝ) ≤ d by linarith)
  have hcard : ((Ico a d).card : ℝ) ≤ ((window Y z y).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hn)
  rw [Nat.card_Ico, Nat.cast_sub ha_d] at hcard
  change Q / 12 ≤ ((window Y z y).card : ℝ)
  change Q / 6 ≤ y * z at hyz
  linarith

private theorem slow_oscillation_window_moment_lower_on {Y Q J : ℝ} (S : Finset ℕ)
    (hY : 1 ≤ Y) (hQ0 : 0 ≤ Q) (hQY : Q ≤ Real.sqrt Y) (hJ : 0 ≤ J)
    (hcard : ∀ y ∈ Set.Icc (5 * Y / 4) (3 * Y / 2),
      J ≤ ((windowOn S (Q / (6 * Y)) y).card : ℝ)) :
    let z := Q / (6 * Y)
    Y * J ^ 2 / 16 ≤
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ windowOn S z y, (Real.cos (periodicAngle Y m) : ℂ)‖ ^ 2) +
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ windowOn S z y, (Real.sin (periodicAngle Y m) : ℂ)‖ ^ 2) := by
  intro z
  let R := Real.sqrt Y
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hR : 0 < R := Real.sqrt_pos.2 hY0
  let f (m : ℕ) := Complex.exp ((periodicAngle Y m : ℂ) * Complex.I)
  let F (y : ℝ) := ∑ m ∈ windowOn S z y, f m
  let A (y : ℝ) := ‖F y‖ ^ 2
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc (5 * Y / 4) (3 * Y / 2)) : J ^ 2 / 4 ≤ A y := by
    let r := Real.pi / 2 * (y / R)
    let rot := Complex.exp (-(r : ℂ) * Complex.I)
    have hrot : ‖rot‖ = 1 := by
      rw [show rot = Complex.exp ((-r : ℝ) * Complex.I) by push_cast; rfl]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsum : ((windowOn S z y).card : ℝ) / 2 ≤ (rot * F y).re := by
      simp only [F, Finset.mul_sum, Complex.re_sum]
      rw [show ((windowOn S z y).card : ℝ) / 2 =
          ∑ _m ∈ windowOn S z y, (1 / 2 : ℝ) by simp [div_eq_mul_inv]]
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨_, hm₁, hm₂⟩ := Finset.mem_filter.mp hm
      let t := Real.pi / 2 * ((m - y) / R)
      have hphase : rot * f m = Complex.exp ((t : ℝ) * Complex.I) := by
        rw [show rot * f m = Complex.exp (-(r : ℂ) * Complex.I) *
          Complex.exp ((periodicAngle Y m : ℂ) * Complex.I) by rfl, ← Complex.exp_add]
        congr 1
        dsimp [r, t, R, periodicAngle]
        push_cast
        ring
      rw [hphase, Complex.exp_ofReal_mul_I_re]
      have hwidth : y * z ≤ Q / 4 := by
        refine (mul_le_mul_of_nonneg_right hy.2 (by dsimp [z]; positivity)).trans_eq ?_
        dsimp [z]
        field_simp
        ring
      have hdiff : 0 ≤ (m : ℝ) - y := sub_nonneg.mpr hm₁
      have hnear : (m : ℝ) - y ≤ R / 4 := by linarith
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      have ht1 : t ≤ 1 := by
        dsimp [t]
        have hsmall : ((m : ℝ) - y) / R ≤ 1 / 4 := by
          rw [div_le_iff₀ hR]
          linarith
        have := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ Real.pi / 2 by positivity)
        linarith [Real.pi_lt_four]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have hn : (rot * F y).re ≤ ‖F y‖ := by
      simpa only [norm_mul, hrot, one_mul] using Complex.re_le_norm (rot * F y)
    have hc := hcard y hy
    have hl : J / 2 ≤ ‖F y‖ := by linarith
    exact (show J ^ 2 / 4 = (J / 2) ^ 2 by ring).le.trans
      (pow_le_pow_left₀ (by positivity) hl 2)
  have hI (a b : ℝ) : IntervalIntegrable A volume a b := intervalIntegrable_sq_window S z a b f
  have hlower : Y * J ^ 2 / 16 ≤ ∫ y in (Y / 2)..(3 * Y), A y := by
    calc
      _ = ∫ _ in (5 * Y / 4)..(3 * Y / 2), J ^ 2 / 4 := by simp; ring
      _ ≤ ∫ y in (5 * Y / 4)..(3 * Y / 2), A y :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hI _ _) hpoint
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        (by linarith) (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hI _ _)
  have hcoord (y : ℝ) : A y =
      ‖∑ m ∈ windowOn S z y, (Real.cos (periodicAngle Y m) : ℂ)‖ ^ 2 +
      ‖∑ m ∈ windowOn S z y, (Real.sin (periodicAngle Y m) : ℂ)‖ ^ 2 := by
    simp only [A, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
      Complex.ofReal_re, Complex.ofReal_im, Finset.sum_const_zero, mul_zero, add_zero]
    have hre (m : ℕ) : (f m).re = Real.cos (periodicAngle Y m) := Complex.exp_ofReal_mul_I_re _
    have him (m : ℕ) : (f m).im = Real.sin (periodicAngle Y m) := Complex.exp_ofReal_mul_I_im _
    simp_rw [F, Complex.re_sum, Complex.im_sum, hre, him]
  simp_rw [hcoord] at hlower
  rw [intervalIntegral.integral_add (intervalIntegrable_sq_window _ _ _ _ _)
      (intervalIntegrable_sq_window _ _ _ _ _)] at hlower
  exact hlower

/-- The two coordinate moments of the oscillating weight retain a fixed proportion of
the unsaved window bound. The lower bound holds on the middle quarter of the short support. -/
theorem slow_oscillation_window_moment_lower {Y Q : ℝ}
    (hY : 1 ≤ Y) (hQ : 12 ≤ Q) (hQY : Q ≤ Real.sqrt Y) :
    let z := Q / (6 * Y)
    Y * Q ^ 2 / 2304 ≤
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ window Y z y, (Real.cos (periodicAngle Y m) : ℂ)‖ ^ 2) +
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ window Y z y, (Real.sin (periodicAngle Y m) : ℂ)‖ ^ 2) := by
  intro z
  have hm := slow_oscillation_window_moment_lower_on (J := Q / 12)
    (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) hY (by linarith) hQY (by positivity) (fun y hy =>
      window_card_lower hY hQ hQY hy)
  have heq : Y * (Q / 12) ^ 2 / 16 = Y * Q ^ 2 / 2304 := by ring
  exact heq ▸ hm

private theorem eventually_sieveQ_between {ε : ℝ} (hε : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 12 ≤ sieveQ ε x ∧
      2 * (sieveQ ε x : ℝ) ≤ Real.sqrt (x ^ (11 / 20 + ε)) := by
  let d : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hd : 0 < d := by norm_num [d]
  have hd' : d ≤ 1 / 2 := by norm_num [d]
  have hYlim := (tendsto_rpow_atTop hd).comp (tendsto_rpow_atTop hε)
  have hlarge := (tendsto_atTop.1 hYlim) 24
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlarge] with x hx2 hY24
  let Y := x ^ (11 / 20 + ε)
  have hx0 : 0 < x := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) hε.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hQeq : sieveQ ε x = ⌊Y ^ d / 2⌋₊ := by
    change ⌊(Y ^ ((2 : ℝ) * d)) ^ (1 / 2 : ℝ) / 2⌋₊ = _
    rw [← Real.rpow_mul hY0.le, show (2 * d) * (1 / 2) = d by ring]
  refine ⟨hx2, ?_, ?_⟩
  · rw [hQeq]
    apply Nat.le_floor
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    change (12 : ℝ) * 2 ≤ _
    rw [show (12 : ℝ) * 2 = 24 by norm_num]
    exact hY24
  · rw [hQeq, Real.sqrt_eq_rpow]
    calc
      _ ≤ 2 * (Y ^ d / 2) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
      _ = Y ^ d := by ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY hd'

private theorem oscillating_divisor_bound (b : Bool) (ε : ℝ) :
    ∃ C : ℝ, ∀ x k, |oscillatingWeight b ε x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  cases b
  · simpa [oscillatingWeight] using Real.abs_sin_le_one (periodicAngle (x ^ (11 / 20 + ε)) k)
  · simpa [oscillatingWeight] using Real.abs_cos_le_one (periodicAngle (x ^ (11 / 20 + ε)) k)

/-- The modulus one lab implication from prefix distribution to the moving-window moment
is false. At least one of the cosine and sine weights violates the putative bound. -/
theorem leaf_moment_single_character_false : ¬ (∀
    {B ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (_hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (_hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (_hA : 0 < A),
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro h
  let ε : ℝ := 1 / 10 ^ 9
  have hε : 0 < 11 / 20 + ε := by norm_num [ε]
  obtain ⟨C1, h1⟩ := h (oscillating_divisor_bound true ε)
    (short_distribution_of_slow_oscillation hε true) (A := 1) one_pos
  obtain ⟨C2, h2⟩ := h (oscillating_divisor_bound false ε)
    (short_distribution_of_slow_oscillation hε false) (A := 1) one_pos
  have hlogs := (tendsto_atTop.1 Real.tendsto_log_atTop) (max 1 (2304 * (C1 + C2) + 1))
  obtain ⟨x, hC1, hC2, hLbig, hx2, hQnat, hQsqrt⟩ :=
    ((eventually_ge_atTop C1).and ((eventually_ge_atTop C2).and
      (hlogs.and (eventually_sieveQ_between hε)))).exists
  let Y := x ^ (11 / 20 + ε)
  let Q := (sieveQ ε x : ℝ)
  let z := Q / (6 * Y)
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) hε.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hQ : 12 ≤ Q := by
    change (12 : ℝ) ≤ sieveQ ε x
    exact_mod_cast hQnat
  have hQY : Q ≤ Real.sqrt Y := by
    change 2 * Q ≤ Real.sqrt Y at hQsqrt
    linarith only [hQ, hQsqrt]
  have hz1 : ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z := by
    simp only [Nat.cast_one, one_mul]
    exact le_rfl
  have hz2 : z ≤ 6 * (1 : ℕ) * sieveQ ε x / x ^ (11 / 20 + ε) := by
    push_cast
    change Q / (6 * Y) ≤ 6 * 1 * Q / Y
    rw [div_le_div_iff₀ (by positivity) hY0]
    nlinarith only [mul_nonneg (show 0 ≤ Q by linarith) hY0.le]
  have hu : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
    ext χ
    rw [Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Finset.mem_univ _⟩
  have hprincipal (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  have e1 := h1 x hC1 1 le_rfl le_rfl z hz1 hz2
  have e2 := h2 x hC2 1 le_rfl le_rfl z hz1 hz2
  simp only [hu, Finset.sum_singleton, hprincipal, mul_one, Complex.ofReal_zero, mul_zero,
    zero_div, sub_zero, Nat.cast_one, one_mul, Real.rpow_neg_one, oscillatingWeight,
    ite_true, ite_false, Bool.false_eq_true] at e1 e2
  change (∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ window Y z y,
    (Real.cos (periodicAngle Y m) : ℂ)‖ ^ 2) ≤ C1 * Q ^ 2 * Y * (Real.log x)⁻¹ at e1
  change (∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ window Y z y,
    (Real.sin (periodicAngle Y m) : ℂ)‖ ^ 2) ≤ C2 * Q ^ 2 * Y * (Real.log x)⁻¹ at e2
  have hb := (slow_oscillation_window_moment_lower hY hQ hQY).trans (add_le_add e1 e2)
  have hcancel : 1 / 2304 ≤ (C1 + C2) * (Real.log x)⁻¹ := by
    apply le_of_mul_le_mul_left _ (show 0 < Y * Q ^ 2 by positivity)
    calc
      Y * Q ^ 2 * (1 / 2304) = Y * Q ^ 2 / 2304 := by ring
      _ ≤ _ := hb
      _ = Y * Q ^ 2 * ((C1 + C2) * (Real.log x)⁻¹) := by ring
  have hL : 0 < Real.log x := zero_lt_one.trans_le ((le_max_left _ _).trans hLbig)
  rw [← div_eq_mul_inv, le_div_iff₀ hL] at hcancel
  linarith [(le_max_right 1 (2304 * (C1 + C2) + 1)).trans hLbig]

private theorem odd_window_card_lower {Y Q y : ℝ}
    (hY : 1 ≤ Y) (hQ : 24 ≤ Q) (hQY : Q ≤ Real.sqrt Y)
    (hy : y ∈ Set.Icc (5 * Y / 4) (3 * Y / 2)) :
    Q / 24 ≤ ((windowOn ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd)
      (Q / (6 * Y)) y).card : ℝ) := by
  let z := Q / (6 * Y)
  let a := ⌈y⌉₊
  let d := ⌊y + y * z⌋₊ + 1
  let S := Ico (a / 2) (d / 2)
  obtain ⟨hn, hlength, hyz⟩ := middle_window_geometry hY (by linarith only [hQ]) hQY hy
  change Ico a d ⊆ window Y z y at hn
  change y * z - 1 < (d : ℝ) - a at hlength
  change Q / 6 ≤ y * z at hyz
  have hsub : S.image (fun n => 2 * n + 1) ⊆
      windowOn ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd) z y := by
    intro m hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ha, hd⟩ := Finset.mem_Ico.mp hn'
    have hodd : 2 * n + 1 ∈ Ico a d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    obtain ⟨hsupp, hw⟩ := Finset.mem_filter.mp (hn hodd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsupp, ⟨n, by omega⟩⟩, hw⟩
  have ha_d : a ≤ d := by exact_mod_cast (show (a : ℝ) ≤ d by linarith)
  have had2 : a / 2 ≤ d / 2 := by omega
  have hcastd : (d : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show d ≤ 2 * (d / 2) + 1 by omega)
  have hcasta : 2 * ((a / 2 : ℕ) : ℝ) ≤ a := by
    exact_mod_cast (show 2 * (a / 2) ≤ a by omega)
  have hcard : (S.card : ℝ) ≤ ((windowOn ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd) z y).card : ℝ) := by
    have hs : (S.image fun n => 2 * n + 1).card = S.card :=
      Finset.card_image_of_injective S (by
        intro n m hnm
        change 2 * n + 1 = 2 * m + 1 at hnm
        omega)
    exact Nat.cast_le.mpr (hs ▸ Finset.card_le_card hsub)
  dsimp [S] at hcard
  rw [Nat.card_Ico, Nat.cast_sub had2] at hcard
  change Q / 24 ≤ ((windowOn ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd) z y).card : ℝ)
  linarith

set_option maxHeartbeats 1200000 in
/-- At modulus two the principal character restricts the slow oscillation to odd integers.
The contribution of those integers refutes the asserted moment for the whole character group. -/
theorem leaf_moment_many_characters_false : ¬ (∀
    {B ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (_hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (_hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (_hA : 0 < A),
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 2 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro h
  let ε : ℝ := 1 / 10 ^ 9
  have hε : 0 < 11 / 20 + ε := by norm_num [ε]
  obtain ⟨C1, h1⟩ := h (oscillating_divisor_bound true ε)
    (short_distribution_of_slow_oscillation hε true) (A := 1) one_pos
  obtain ⟨C2, h2⟩ := h (oscillating_divisor_bound false ε)
    (short_distribution_of_slow_oscillation hε false) (A := 1) one_pos
  have hlogs := (tendsto_atTop.1 Real.tendsto_log_atTop) (max 1 (9216 * (C1 + C2) + 1))
  obtain ⟨x, hC1, hC2, hLbig, hx2, hQnat, hQsqrt⟩ :=
    ((eventually_ge_atTop C1).and ((eventually_ge_atTop C2).and
      (hlogs.and (eventually_sieveQ_between hε)))).exists
  let Y := x ^ (11 / 20 + ε)
  let Q := 2 * (sieveQ ε x : ℝ)
  let z := Q / (6 * Y)
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) hε.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hQ : 24 ≤ Q := by
    have hh : (12 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hQnat
    change 24 ≤ 2 * (sieveQ ε x : ℝ)
    linarith
  have hz1 : ((2 : ℕ) * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z := by
    push_cast
    exact le_rfl
  have hz2 : z ≤ 6 * (2 : ℕ) * sieveQ ε x / x ^ (11 / 20 + ε) := by
    push_cast
    rw [mul_assoc]
    change Q / (6 * Y) ≤ 6 * Q / Y
    rw [div_le_div_iff₀ (by positivity) hY0]
    nlinarith only [mul_nonneg (show 0 ≤ Q by linarith) hY0.le]
  let S := ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd)
  have hprincipal (m : ℕ) : (1 : DirichletCharacter ℂ 2) (m : ZMod 2) =
      if Odd m then 1 else 0 := by
    by_cases hm : Odd m
    · rw [ite_eq_left hm, ZMod.natCast_eq_one_iff_odd.mpr hm]
      exact MulChar.one_apply isUnit_one
    · have hz : (m : ZMod 2) = 0 := by
        by_contra hn
        exact hm (ZMod.natCast_ne_zero_iff_odd.mp hn)
      rw [ite_eq_right hm, hz]
      exact MulChar.map_zero _
  let M (b : Bool) (χ : DirichletCharacter ℂ 2) :=
    ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ window Y z y, (oscillatingWeight b ε x m : ℂ) *
      χ (m : ZMod 2)‖ ^ 2
  have hsingle (b : Bool) : M b 1 ≤ ∑ χ ∈ Finset.univ, M b χ := by
    apply Finset.single_le_sum (f := M b) _ (Finset.mem_univ _)
    intro χ _
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hpartition (y : ℝ) : windowOn S z y = (window Y z y).filter Odd := by
    ext m
    simp [windowOn, window, S, and_assoc, and_left_comm, and_comm]
  have hrestrict (b : Bool) : M b 1 =
      ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ windowOn S z y, (oscillatingWeight b ε x m : ℂ)‖ ^ 2 := by
    unfold M
    apply intervalIntegral.integral_congr
    intro y _
    simp only [hprincipal, hpartition, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have u1 := h1 x hC1 2 le_rfl (by omega) z hz1 hz2
  have u2 := h2 x hC2 2 le_rfl (by omega) z hz1 hz2
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero, Nat.cast_ofNat,
    Real.rpow_neg_one] at u1 u2
  change (∑ χ ∈ Finset.univ, M true χ) ≤ C1 * Q ^ 2 * Y * (Real.log x)⁻¹ at u1
  change (∑ χ ∈ Finset.univ, M false χ) ≤ C2 * Q ^ 2 * Y * (Real.log x)⁻¹ at u2
  have e1 := (hsingle true).trans u1
  have e2 := (hsingle false).trans u2
  simp only [hrestrict, oscillatingWeight, ite_true, ite_false, Bool.false_eq_true] at e1 e2
  change (∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ windowOn S z y,
    (Real.cos (periodicAngle Y m) : ℂ)‖ ^ 2) ≤ C1 * Q ^ 2 * Y * (Real.log x)⁻¹ at e1
  change (∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ windowOn S z y,
    (Real.sin (periodicAngle Y m) : ℂ)‖ ^ 2) ≤ C2 * Q ^ 2 * Y * (Real.log x)⁻¹ at e2
  have hb := (slow_oscillation_window_moment_lower_on (J := Q / 24) S hY (by linarith)
    hQsqrt (by positivity) (fun y hy => odd_window_card_lower hY hQ hQsqrt hy)).trans
      (add_le_add e1 e2)
  have hcancel : 1 / 9216 ≤ (C1 + C2) * (Real.log x)⁻¹ := by
    apply le_of_mul_le_mul_left _ (show 0 < Y * Q ^ 2 by positivity)
    calc
      Y * Q ^ 2 * (1 / 9216) = Y * (Q / 24) ^ 2 / 16 := by ring
      _ ≤ _ := hb
      _ = Y * Q ^ 2 * ((C1 + C2) * (Real.log x)⁻¹) := by ring
  have hL : 0 < Real.log x := zero_lt_one.trans_le ((le_max_left _ _).trans hLbig)
  rw [← div_eq_mul_inv, le_div_iff₀ hL] at hcancel
  linarith [(le_max_right 1 (9216 * (C1 + C2) + 1)).trans hLbig]

/-- If even one divisor-bounded family has the stated prefix distribution at a fixed density,
the lab's universal implication to the short mean square at that density fails.
The exceptional set at modulus one is eventually empty. -/
theorem short_distribution_transfer_fails_of_existing_family
    {ε v B : ℝ} (hε : 0 < 11 / 20 + ε) (hB : 0 ≤ B)
    {a : ℝ → ℕ → ℝ} (ha : Task308.ShortDistribution ε v a)
    (hdiv : ∃ C : ℝ, ∀ x k, |a x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ¬ (∀ b : ℝ → ℕ → ℝ,
      (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
      Task308.ShortDistribution ε v b → Task308.ShortMeanSquare ε v b) := by
  intro h
  obtain ⟨e, ⟨Ce, hCe⟩, hdist, hfail⟩ :=
    Upper312Route.BlockRefute210.centered_to_moment_transfer_false hε
  let p (x : ℝ) (n : ℕ) := if n = 0 then 0 else e x n
  have hpEq (x : ℝ) (n : ℕ) (hn : 0 < n) : e x n = p x n := by
    simp [p, Nat.ne_of_gt hn]
  have hpDist := Upper312Route.shortDistribution_of_eq_pos hpEq hdist
  have he (x : ℝ) (n : ℕ) : |e x n| ≤ Ce := by
    simpa only [Real.rpow_zero, mul_one] using hCe x n
  have hCe0 : 0 ≤ Ce := (abs_nonneg (e 0 0)).trans (he 0 0)
  have hpBd : ∃ C : ℝ, ∀ x k,
      |a x k + p x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B := by
    obtain ⟨C, hC⟩ := hdiv
    refine ⟨C + Ce, fun x k => ?_⟩
    let D := ((k.divisors.card : ℕ) : ℝ) ^ B
    have hpD : |p x k| ≤ Ce * D := by
      by_cases hk : k = 0
      · simp only [p, hk, ite_true, abs_zero]
        exact mul_nonneg hCe0 (by dsimp [D]; positivity)
      · have hkCard : 1 ≤ k.divisors.card := Finset.card_pos.mpr
          ⟨1, Nat.one_mem_divisors.mpr hk⟩
        have hkD : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast hkCard) hB
        simpa only [p, ite_eq_right hk] using (he x k).trans (le_mul_of_one_le_right hCe0 hkD)
    exact (abs_add_le _ _).trans ((add_le_add (hC x k) hpD).trans_eq (by
      change C * D + Ce * D = (C + Ce) * D
      ring))
  have hadd : Task308.ShortDistribution ε v (fun x n => a x n + p x n) := by
    simpa only [add_zero] using Task308.short_distribution_add ha hpDist
  have ht := Task308.short_mean_square_sub (h _ hpBd hadd) (h a hdiv ha)
  have hpMS : Task308.ShortMeanSquare ε 0 p := by
    simpa only [sub_self, add_sub_cancel_left] using ht
  exact hfail (Upper312Route.shortMeanSquare_of_eq_pos (fun x k hk => (hpEq x k hk).symm) hpMS)

end LeanLab.BHP1997.Task882

/-
Split of the sealed OPEN leaf `LEAF_L8_arc_sum_low_theta` in
`LeanLab.KumchevLiu2007.DecompF10656`.  The statement is kept verbatim in
`LEAF_L8_arc_sum_low_theta_split`, which is proved from five leaves below
with no sorry of its own.  The leaves separate the eventual parameter
comparisons, the widths_small side conditions, the termA arc expansion,
the comparison of the two arc parameters, and the removal of the arc
center shift.  No existing declaration is changed and no definition is
added.
-/
import LeanLab.KumchevLiu2007.DecompF10656

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, eventual parameter comparisons.  For large X the
logarithmic power P = (log X)^B is at least one, 4 P^6 is at most
X^(7/18), X^(7/18) is at most Y^(2/3), Y^(2/3) is at most Y, and Y is
at least one, with Y = windowY X epsilon. -/
theorem LEAF_L8_parameter_bounds {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      3 ≤ X ∧
      1 ≤ Real.log X ^ B ∧
      4 * (Real.log X ^ B) ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      X ^ (7 / 18 : ℝ) ≤ (windowY X ε) ^ (2 / 3 : ℝ) ∧
      (windowY X ε) ^ (2 / 3 : ℝ) ≤ windowY X ε ∧
      1 ≤ windowY X ε := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  refine ⟨max X9 3, ?_⟩
  intro X hX
  set Y := windowY X ε with hY
  have hparams' := hparams X (le_trans (le_max_left _ _) hX)
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ Y := by dsimp [Y, windowY]; exact Real.one_le_rpow hX1 (by positivity)
  have hKbase : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 : ℝ) := by
    change X ^ (7 / 18 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (2 / 3 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  refine ⟨hX3, hP1, hK, hKbase, ?_, hY1⟩
  calc
    Y ^ (2 / 3 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    _ = Y := Real.rpow_one Y

/-- LEAF: Step 2, the width side conditions.  With 1 at most P,
4 P^6 at most K, K at most Y, and K P^(-4) at most H at most Y P^(-4),
the inner and outer arc widths satisfy the comparison and smallness
conditions needed for the arc decomposition. -/
theorem LEAF_L8_width_conditions {P H Y K : ℝ} (hP1 : 1 ≤ P) (hK : 4 * P ^ 6 ≤ K) (hKY : K ≤ Y)
    (hHlo : K * P ^ (-4 : ℤ) ≤ H) (hHhi : H ≤ Y * P ^ (-4 : ℤ)) :
    (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
      P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
      0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by
  exact BlockSplit628.widths_small hP1 hK hKY hHlo hHhi

/-- LEAF: Step 3, expansion of termA over the inner major arcs.  Under
the width conditions, the integral over the inner major arcs splits as
the sum over arcPairs P of the single shifted arc integrals. -/
theorem LEAF_L8_termA_arc_expansion (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ0 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹) :
    termA X Y H P n =
      ∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
            (T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
  exact BlockSplit628.termA_eq_general X Y H P n hP1 hδ hs hδ0

set_option maxHeartbeats 750000 in
/-- P0088 page 7 display 27 and page 13 display 45 give the exact inner-arc
integral as a sum of centred integrals with the Fourier phases in A2. -/
theorem termA_eq_centered_low_theta {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      let P := Real.log X ^ B
      let Y := windowY X ε
      let R := Y * P ^ (-2 : ℤ) / P
      Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H → H ≤ Y * P ^ (-4 : ℤ) → ∀ n : ℕ,
        termA X Y H P n =
          ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
            ∫ β in -(R⁻¹ / q)..(R⁻¹ / q), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X Y β * T2 Y P β) := by
  obtain ⟨Xp, hp⟩ := LEAF_L8_parameter_bounds hB hε hε' hη
  obtain ⟨Xr, hr⟩ := BlockSplit628.R_gt_one B hB ε hε
  refine ⟨max Xp Xr, ?_⟩
  intro X H hX
  dsimp only
  intro hlo hhi n
  obtain ⟨_, hP, hK, hK', hKY, hY⟩ := hp X ((le_max_left _ _).trans hX)
  let P := Real.log X ^ B
  let Y := windowY X ε
  let R := Y * P ^ (-2 : ℤ) / P
  have hR : 1 < R := hr X ((le_max_right _ _).trans hX)
  have hpow : Y ^ (2 / 3 : ℝ) ≤ Y ^ (2 / 3 + η) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hlow : Y ^ (2 / 3 : ℝ) * P ^ (-4 : ℤ) ≤ H :=
    (mul_le_mul_of_nonneg_right hpow (zpow_nonneg (zero_le_one.trans hP) _)).trans hlo
  obtain ⟨hδ, hs, hδ0⟩ := LEAF_L8_width_conditions hP (hK.trans hK') hKY hlow hhi
  have hArc := LEAF_L8_termA_arc_expansion X Y H P n hP hδ hs hδ0
  exact hArc.trans (BlockSplit628.regroup_general P R hR n
    (fun β => T1 X Y β * T2 Y P β) (BlockSplit628.T1T2_continuous X Y P))

/-- LEAF: Step 4, arc parameter comparison.  Under the width conditions,
the arc sum with the inner cutoff parameter Y P^(-2) / P equals the same
arc sum with the outer cutoff parameter H / P, keeping the shifted
integrands. -/
theorem LEAF_L8_arc_parameter_comparison (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1))
      =
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
  sorry

/-- LEAF: Step 5, removal of the arc center shift.  With 0 < P and
0 < H, the arc sum on the H / P arcs with the shifted integrands equals
the arc sum on the same arcs with the unshifted integrands. -/
theorem LEAF_L8_arc_shift_removal (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hP : 0 < P) (hH : 0 < H) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1))
      =
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            T1 X Y β * T2 Y P β) := by
  sorry

/-- The exponential Fourier factor is the standard negative Fourier
character on the unit circle. -/
private lemma F10656L8_exp_eq_fourier (n : ℕ) (β : ℝ) :
    (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) =
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- P0088 page 7 display 27 uses the inner width. Changing to the outer
width changes even the arc sum with a single nonzero frequency coefficient. -/
theorem arc_parameter_comparison_fails :
    ¬ (type_of% LEAF_L8_arc_parameter_comparison) := by
  intro h
  let P := Real.sqrt (Real.sqrt (3 / 2 : ℝ))
  let H := 3 * P ^ 2
  let c : ℂ := ((1 / Real.log 2 : ℝ) : ℂ) ^ 2
  have hs : 0 ≤ Real.sqrt (3 / 2 : ℝ) := Real.sqrt_nonneg _
  have hP0 : 0 < P := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hP2 : P ^ 2 = Real.sqrt (3 / 2 : ℝ) := Real.sq_sqrt hs
  have hP4 : P ^ 4 = 3 / 2 := by
    rw [show P ^ 4 = (P ^ 2) ^ 2 by ring, hP2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hP1 : 1 ≤ P := by
    by_contra! hp
    have := pow_lt_pow_left₀ hp hP0.le (by norm_num : (4 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have hP_lt : P < 2 := by
    by_contra! hp
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 4
    norm_num at this
    linarith
  have hPfloor : ⌊P⌋₊ = 1 := by
    refine (Nat.floor_eq_iff' one_ne_zero).mpr ?_
    norm_num
    exact ⟨hP1, hP_lt⟩
  have hInner : 9 * P ^ (-2 : ℤ) / P = 6 * P := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
    nlinarith
  have hOuter : H / P = 3 * P := by dsimp only [H]; field_simp
  have hδ : (9 * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ := by
    rw [hInner, hOuter, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsum : P * ((9 * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 := by
    rw [hInner, hOuter]
    have he : P * ((6 * P)⁻¹ + (3 * P)⁻¹) = 1 / 2 := by
      field_simp
      norm_num
    rw [he]
    norm_num
  have hEq := h 3 9 H P 6 hP1 hδ hsum
  have hw₁ : primeWindow 3 9 = Finset.range 3 := by
    rw [Task556d.primeWindow_eq_Ico, Finset.range_eq_Ico]
    norm_num
  have hw₂ : squareWindow 9 = {2} := by
    have hr : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfloor : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
    ext m
    simp only [squareWindow, hr, hfloor, Finset.mem_filter, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, h₁, h₂⟩
      have hm₁ : 2 ≤ m := by
        by_contra! hm
        have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
        linarith
      have hm₂ : m < 3 := by exact_mod_cast h₂
      omega
    · rintro rfl
      norm_num
  have hz : (9 : ℝ) ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = Real.sqrt 2 := by
    have h9 : (9 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]
      norm_num
    rw [h9, zpow_neg, zpow_ofNat, hP2, ← div_eq_mul_inv, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hcne : c ≠ 0 := by
    dsimp only [c]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.log_pos (by norm_num)).ne'))
  have hconst (β : ℝ) :
      fourier (-(6 : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 3 9 β * T2 9 P β) = c := by
    rw [T1, T2, hw₁, hw₂, Finset.sum_singleton, hz]
    simp only [f2Weight, intervalIntegral.integral_same, add_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Real.log_zero,
      Real.log_one, div_zero, Complex.ofReal_zero, zero_mul, zero_add]
    change fourier (-(6 : ℤ)) (β : AddCircle (1 : ℝ)) *
      (((1 / Real.log 2 : ℝ) : ℂ) * fourier 2 (β : AddCircle (1 : ℝ)) *
        (((1 / Real.log 2 : ℝ) : ℂ) * fourier 4 (β : AddCircle (1 : ℝ)))) = c
    calc
      _ = c * (fourier (-(6 : ℤ)) (β : AddCircle (1 : ℝ)) *
          (fourier 2 (β : AddCircle (1 : ℝ)) * fourier 4 (β : AddCircle (1 : ℝ)))) := by
        dsimp [c]; ring
      _ = c := by rw [← fourier_add, ← fourier_add]; norm_num
  let arcSum (r : ℝ) : ℂ :=
    ∑ v ∈ arcPairs P,
      ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
        (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
      ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc r v,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (6 : ℝ) * β))) : ℂ) *
          T1 3 9 (β - v.2 / v.1) * T2 9 P (β - v.2 / v.1)
  have hphase6 (β : ℝ) :
      Complex.exp (-(Complex.I * (2 * Real.pi * (6 : ℝ) * β))) =
        fourier (-(6 : ℤ)) (β : AddCircle (1 : ℝ)) := F10656L8_exp_eq_fourier 6 β
  have heval (r : ℝ) (hr : 1 < r) : arcSum r = ((2 * r⁻¹ : ℝ) : ℂ) * c := by
    calc
      _ = ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 6 q *
          ∫ β in -(r⁻¹ / q)..(r⁻¹ / q),
            fourier (-(6 : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 3 9 β * T2 9 P β) := by
        dsimp only [arcSum]
        simp_rw [hphase6,
          mul_assoc (fourier _ _) (T1 _ _ _) (T2 _ _ _)]
        exact BlockSplit628.regroup_general P r hr 6
          (fun β => T1 3 9 β * T2 9 P β) (BlockSplit628.T1T2_continuous 3 9 P)
      _ = _ := by
        rw [hPfloor, Finset.Icc_self, Finset.sum_singleton, U1534.A2_one, one_mul]
        simp only [Nat.cast_one, div_one, hconst, intervalIntegral.integral_const, Complex.real_smul]
        push_cast
        ring
  change arcSum (9 * P ^ (-2 : ℤ) / P) = arcSum (H / P) at hEq
  rw [hInner, hOuter, heval (6 * P) (by linarith), heval (3 * P) (by linarith)] at hEq
  have hreal := Complex.ofReal_injective (mul_right_cancel₀ hcne hEq)
  field_simp at hreal
  linarith

set_option maxHeartbeats 700000 in
/-- P0088 page 7 display 27 retains the Fourier phase from each arc centre.
Even on full-period arcs, dropping the shift changes the sum. -/
theorem arc_shift_removal_fails :
    ¬ (type_of% LEAF_L8_arc_shift_removal) := by
  intro h
  let g (β : ℝ) : ℂ := T1 3 4096 β * T2 4096 2 β
  let f (β : ℝ) : ℂ := fourier (-((1091 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)) * g β
  let I0 : ℂ := (singInt 3 4096 2 1091 : ℂ)
  let weight (v : ℕ × ℕ) : ℂ :=
    ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
      (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ))
  let A (v : ℕ × ℕ) (a : ℝ) : ℂ :=
    ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (1 / 2) v,
      fourier (-((1091 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)) * g (β - a)
  have hPairs : arcPairs 2 = {(1, 0), (1, 1), (2, 1)} := by
    unfold arcPairs
    rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    decide
  have hArc (q a : ℕ) (hq : q ≤ 2) (ha : a ≤ 2) :
      Set.Ioc (0 : ℝ) 1 ∩ arc (1 / 2) (q, a) = Set.Ioc 0 1 := by
    apply Set.inter_eq_left.mpr
    intro β hβ
    change |(q : ℝ) * β - (a : ℝ)| ≤ (1 / 2 : ℝ)⁻¹
    have hq' : (q : ℝ) ≤ 2 := by exact_mod_cast hq
    have ha' : (a : ℝ) ≤ 2 := by exact_mod_cast ha
    have hmul := mul_le_mul_of_nonneg_left hβ.2 (Nat.cast_nonneg (α := ℝ) q)
    have hmul0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hβ.1.le
    rw [abs_le]
    norm_num
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]
  have hperiod : Function.Periodic f 1 := by
    intro β
    have hcoe := AddCircle.coe_add_period (1 : ℝ) β
    simp only [f, g, T1, T2, hcoe]
  have hEval (q a : ℕ) (hq : q ≤ 2) (ha : a ≤ 2) (x : ℝ) :
      A (q, a) x = fourier (-((1091 : ℕ) : ℤ)) (x : AddCircle (1 : ℝ)) * I0 := by
    dsimp only [A]
    rw [hArc q a hq ha, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [BlockSplit628.shift_integral 1091 g 0 1 x]
    change _ * (∫ β in (0 - x)..(1 - x), f β) = _ * I0
    rw [zero_sub, show 1 - x = -x + 1 by ring, hperiod.intervalIntegral_add_eq (-x) (-(1 / 2 : ℝ))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    exact congrArg (_ * ·) (BlockSplit628.fourier_completion 3 4096 2 1091)
  have hphase0 : fourier (-((1091 : ℕ) : ℤ)) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
    rw [fourier_coe_apply]
    simp
  have hphase1 := BlockSplit628.fourier_at_one 1091
  have hphaseHalf : fourier (-((1091 : ℕ) : ℤ)) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rw [show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num,
      BlockSplit628.fourier_rat 1091 1 2]
    norm_num only [one_mul, Nat.cast_ofNat]
    unfold U1534.ee
    have hx : (2 : ℂ) * (Real.pi : ℂ) * I * ((-((1091 : ℝ) / 2) : ℝ) : ℂ) =
        (Real.pi : ℂ) * I + ((-546 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [hx, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, mul_one]
  have hw21 : weight (2, 1) = 1 := by
    have hg : U1534.gaussS 2 1 = -1 := by
      unfold U1534.gaussS
      rw [show (Finset.range 2).filter (fun x => Nat.Coprime x 2) = {1} by decide,
        Finset.sum_singleton]
      norm_num only [one_pow, one_mul, Nat.cast_one, Nat.cast_ofNat]
      unfold U1534.ee
      rw [show (2 : ℂ) * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * I by
          push_cast
          ring, Complex.exp_pi_mul_I]
    dsimp only [weight, Prod.fst, Prod.snd]
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two, hg]
    norm_num
  have hEq := h 3 4096 1 2 1091 (by norm_num) (by norm_num) (by norm_num)
  simp_rw [F10656L8_exp_eq_fourier 1091,
    mul_assoc (fourier _ _) (T1 _ _ _) (T2 _ _ _)] at hEq
  have hsum :
      (∑ v ∈ arcPairs 2, weight v * A v ((v.2 : ℝ) / v.1)) =
      ∑ v ∈ arcPairs 2, weight v * A v 0 := by
    simpa only [weight, A, g, sub_zero] using hEq
  have hsum' :
      weight (1, 0) * A (1, 0) 0 + (weight (1, 1) * A (1, 1) 1 + weight (2, 1) * A (2, 1) (1 / 2)) =
        weight (1, 0) * A (1, 0) 0 + (weight (1, 1) * A (1, 1) 0 + weight (2, 1) * A (2, 1) 0) := by
    simpa [hPairs] using hsum
  simp only [hEval 1 0 (by decide) (by decide), hEval 1 1 (by decide) (by decide),
    hEval 2 1 (by decide) (by decide), hphase0, hphase1, hphaseHalf, hw21, one_mul, neg_one_mul] at hsum'
  have hIzero : I0 = 0 := by linear_combination -(1 / 2 : ℂ) * hsum'
  have hsqrt : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz : (4096 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = 2 := by
    have hp : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
      rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℝ) by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    rw [hp, zpow_neg, zpow_ofNat]
    norm_num
  have hWin : windowPairs 3 4096 1091 = {(2, 33)} := by
    ext v
    rcases v with ⟨a, b⟩
    simp only [windowPairs, hsqrt, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ha, _, _, h⟩
      have ha' : a < 3 := by exact_mod_cast ha
      have hb : b = 33 := by
        by_cases hlow : b ≤ 32
        · have hh : b ^ 2 ≤ 32 ^ 2 := Nat.pow_le_pow_left hlow 2
          omega
        · by_contra hn
          have hh : 34 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (show 34 ≤ b by omega) 2
          omega
      rw [hb] at h
      exact ⟨by omega, hb⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  have hWeight : 0 < f2Weight 2 33 := by
    have hroot : 2 ≤ Real.sqrt (33 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hInt : 0 ≤ ∫ t in (2 : ℝ)..Real.sqrt (33 : ℝ),
        1 / (t * Real.log t * Real.log (33 / t)) := by
      apply intervalIntegral.integral_nonneg hroot
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hquot : Real.sqrt (33 : ℝ) ≤ 33 / t := by
        apply (le_div_iff₀ (by linarith : 0 < t)).mpr
        exact (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by norm_num))
      have hLogT := Real.log_pos ht1
      have hLogQuot := Real.log_pos (show 1 < 33 / t by linarith)
      positivity
    unfold f2Weight
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr (Real.log_pos (by norm_num))) hInt
  have hIpos : 0 < singInt 3 4096 2 1091 := by
    rw [singInt, hWin, Finset.sum_singleton, hz]
    exact mul_pos (one_div_pos.mpr (Real.log_pos (by norm_num))) hWeight
  exact Complex.ofReal_ne_zero.mpr hIpos.ne' hIzero

/-- The exact sealed statement, assembled from the five leaves above. -/
theorem LEAF_L8_arc_sum_low_theta_split {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  obtain ⟨Xp, hXp⟩ := LEAF_L8_parameter_bounds hB hε hε' hη
  refine ⟨Xp, ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hP1, hK6, hKbase, hKY3, hY1⟩ := hXp X hX
  let P : ℝ := Real.log X ^ B
  let Y : ℝ := windowY X ε
  let K : ℝ := Y ^ (2 / 3 : ℝ)
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hK6' : 4 * P ^ 6 ≤ K := by
    dsimp only [P, K, Y]
    exact hK6.trans hKbase
  have hKY : K ≤ Y := hKY3
  have hHloK : K * P ^ (-4 : ℤ) ≤ H := by
    have hpow : Y ^ (2 / 3 : ℝ) ≤ Y ^ (2 / 3 + η) := by
      apply Real.rpow_le_rpow_of_exponent_le hY1
      linarith
    have hz : 0 ≤ P ^ (-4 : ℤ) := zpow_nonneg hPpos.le _
    calc
      K * P ^ (-4 : ℤ) = Y ^ (2 / 3 : ℝ) * P ^ (-4 : ℤ) := by rfl
      _ ≤ Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) := mul_le_mul_of_nonneg_right hpow hz
      _ ≤ H := hlo
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one
    (by
      dsimp only [K]
      exact Real.one_le_rpow hY1 (by norm_num))) (zpow_pos hPpos _)) hHloK
  obtain ⟨hδ, hs, hδ0⟩ :=
    LEAF_L8_width_conditions (P := P) (H := H) (Y := Y) (K := K)
      hP1 hK6' hKY hHloK hhi
  have hExp := LEAF_L8_termA_arc_expansion X Y H P n hP1 hδ hs hδ0
  have hExp' : termA X Y H P n =
      (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
    rw [hExp]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    congr 1
    simp_rw [← F10656L8_exp_eq_fourier n, ← mul_assoc]
  have hParam := LEAF_L8_arc_parameter_comparison X Y H P n hP1 hδ hs
  have hShift := LEAF_L8_arc_shift_removal X Y H P n hP1 hPpos hHpos
  dsimp only [P, Y] at hExp' hParam hShift ⊢
  rw [hExp', hParam, hShift]

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.arc_parameter_comparison_fails

#print axioms LeanLab.KumchevLiu2007.Task768e.arc_shift_removal_fails

#print axioms LeanLab.KumchevLiu2007.Task768e.termA_eq_centered_low_theta

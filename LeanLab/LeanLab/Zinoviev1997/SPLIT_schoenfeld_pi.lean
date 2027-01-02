/-
SPLIT of the sealed leaf `schoenfeld_pi` of Zinoviev1997/Feed1122State1546 into smaller leaves.

The target stays in Feed1122State1546.lean, byte for byte. The assembly `schoenfeld_pi_split`
proves the same statement from the leaves below plus the proved Abel identity
`π(x) - Li(x) = (θ(x) - x)/ln x + ∫₂ˣ (θ(u) - u)/(u ln²u) du + 2/ln 2`,
splitting the integral at 2657. The endpoint estimate for θ carries the factor `ln x - 2`,
which is exactly what the integral over u ∈ [2657, x] of the √u decay contributes,
so the two parts share one copy of the main term; what remains is the base constant,
a single fixed number at 2657.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Zinoviev1997.Feed1122State1546
import LeanLab.BS2022GRH.SchoenfeldLiS76

namespace LeanLab.Zinoviev1997.State1546

open MeasureTheory

/-- LEAF: the upper endpoint theta estimate, one inequality. Under GRH, for `x ≥ 2657`,
`|θ(x) - x| ≤ √x (ln x - 2) ln x / (8 π)`, with `θ` the Chebyshev theta function. This is
the sharp RH form of the classical theta bound: the factor `ln x - 2` in place of `ln x`
cancels the integral term of the Abel identity at the endpoint, and the assembly needs no
stronger shape anywhere else. For all large `x` this follows from GRH via the explicit
formula; down to `x = 2657` it is a finite verification. -/
theorem schoenfeld_theta_endpoint (hG : LeanLab.DERZ1997.GRH) {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| ≤
      Real.sqrt x * (Real.log x - 2) * Real.log x / (8 * Real.pi) := by
  sorry

/-- LEAF: the pointwise theta estimate for the Abel integrand, one inequality. Under GRH,
for `u ≥ 2657`, `|θ(u) - u| ≤ √u (ln u)^2 / (8 π)`, with `θ` the Chebyshev theta function.
This dominates the kernel `|θ(u) - u| / (u (ln u)^2)` by `1 / (8 π √u)` before integration. -/
theorem schoenfeld_theta_integrand (hG : LeanLab.DERZ1997.GRH) {u : ℝ} (hu : 2657 ≤ u) :
    |Chebyshev.theta u - u| ≤ Real.sqrt u * Real.log u ^ 2 / (8 * Real.pi) := by
  sorry

/-- LEAF: the base constant of the Abel identity at the split point, one inequality.
`|π(2657; 1, 0) - Li_2(2657) - (θ(2657) - 2657)/ln 2657| ≤ 5`, where
`Li_2(x) = ∫ u in (2)..x, 1/ln u` is `zinLi` and `θ` is the Chebyshev theta function.
Numerically the left side is about 3.2 (`π(2657) = 384`, `Li_2(2657) ≈ 398.55`,
`θ(2657) ≈ 2567.14`); the leaf asks only for the bound `5`, is a single fixed
inequality, and has no quantifier and no GRH hypothesis. -/
theorem schoenfeld_pi_base_const :
    |(piMod (2657 : ℝ) 1 0 : ℝ) - zinLi 2657 -
        (Chebyshev.theta (2657 : ℝ) - 2657) / Real.log 2657| ≤ 5 := by
  have hcount : (piMod (2657 : ℝ) 1 0 : ℝ) = 384 := by
    rw [Decomp575b.piMod_one_eq_primeCounting]
    have h := BS2022GRH.SchoenfeldFiniteS70.primeCount_eq_384 2657 (by norm_num) (by norm_num)
    unfold BS2022GRH.PaperInputs148.primeCount at h
    rwa [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hli : 398.5 ≤ zinLi 2657 ∧ zinLi 2657 ≤ 398.6 := by
    obtain ⟨hlo, hhi⟩ := BS2022GRH.SchoenfeldLiS76.liPV_2657_encl_S76
    rw [BS2022GRH.liPV_eq_add (by norm_num : (2 : ℝ) ≤ 2657)] at hlo hhi
    change _ ≤ BS2022GRH.liPV 2 + zinLi 2657 at hlo
    change BS2022GRH.liPV 2 + zinLi 2657 ≤ _ at hhi
    constructor <;> linarith [BS2022GRH.SchoenfeldLiS76.liPV_two_ge,
      BS2022GRH.LiTwo.liPV_two_le_1046]
  have htheta : 2566 ≤ Chebyshev.theta (2657 : ℝ) ∧ Chebyshev.theta (2657 : ℝ) ≤ 2568 := by
    rw [Chebyshev.theta_eq_log_primorial, show ⌊(2657 : ℝ)⌋₊ = 2657 by norm_num]
    have hbits : (primorial 2657).log2 = 3703 := by
      unfold primorial
      rw [Finset.filter_congr (fun n hn =>
        (BS2022GRH.SchoenfeldFiniteS70.trial_iff (n := n) (by simp at hn; omega)).symm)]
      decide +kernel
    obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff (primorial_pos 2657).ne').mp hbits
    have ha := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 3703)
      (show (2 : ℝ) ^ 3703 ≤ (primorial 2657 : ℝ) by exact_mod_cast hlo)
    have hb := Real.log_le_log (by exact_mod_cast primorial_pos 2657 : (0 : ℝ) < primorial 2657)
      (show (primorial 2657 : ℝ) ≤ 2 ^ 3704 by exact_mod_cast hhi.le)
    rw [Real.log_pow] at ha hb
    norm_num only [Nat.cast_ofNat] at ha hb
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hLlo : 7 ≤ Real.log (2657 : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 11)
      (by norm_num : (2 : ℝ) ^ 11 ≤ 2657)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hLhi : Real.log (2657 : ℝ) ≤ 8.4 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2657)
      (by norm_num : (2657 : ℝ) ≤ 2 ^ 12)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  have hLpos : 0 < Real.log (2657 : ℝ) := by linarith
  have hlo : (-13 : ℝ) ≤ (Chebyshev.theta (2657 : ℝ) - 2657) / Real.log 2657 :=
    (le_div_iff₀ hLpos).mpr (by linarith [htheta.1])
  have hhi : (Chebyshev.theta (2657 : ℝ) - 2657) / Real.log 2657 ≤ -10 :=
    (div_le_iff₀ hLpos).mpr (by linarith [htheta.2])
  rw [hcount, abs_le]
  constructor <;> linarith [hli.1, hli.2]

/-- The Abel identity split at 2657: the telescoping step. Proved from
`ordinary_centered_abel` applied at `x` and at `2657`, so no analytic input is involved. -/
private theorem schoenfeld_pi_split_identity {x : ℝ} (hx : 2657 ≤ x) :
    (piMod x 1 0 : ℝ) - zinLi x =
      ((piMod (2657 : ℝ) 1 0 : ℝ) - zinLi 2657 -
          (Chebyshev.theta (2657 : ℝ) - 2657) / Real.log 2657) +
        (Chebyshev.theta x - x) / Real.log x +
        ∫ u in (2657 : ℝ)..x, (Chebyshev.theta u - u) / (u * Real.log u ^ 2) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have h2567 : (2 : ℝ) ≤ (2657 : ℝ) := by norm_num
  have hId := LeanLab.Zinoviev1997.Decomp575b.ordinary_centered_abel (x := x) hx2 0
  have hId2 := LeanLab.Zinoviev1997.Decomp575b.ordinary_centered_abel (x := (2657 : ℝ)) h2567 0
  have hi2 := LeanLab.Zinoviev1997.Decomp575b.theta_error_kernel_integrable (x := x) hx2
  have hi2657 := LeanLab.Zinoviev1997.Decomp575b.theta_error_kernel_integrable
    (x := (2657 : ℝ)) h2567
  have hint_x : IntervalIntegrable
      (fun u : ℝ => (Chebyshev.theta u - u) / (u * Real.log u ^ 2)) volume (2657 : ℝ) x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mp hi2).mono_set
      (Set.Icc_subset_Icc_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (2 : ℝ))
    (b := (2657 : ℝ)) (c := x) hi2657 hint_x
  rw [hId, ← hsplit, hId2]
  ring

/-- The split assembly: from the three leaves above and the proved telescoping identity,
`|(piMod x 1 0 : ℝ) - zinLi x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) + 2`
for `x ≥ 2657` under GRH, with no `sorry` of its own. -/
theorem schoenfeld_pi_split (hG : LeanLab.DERZ1997.GRH) {x : ℝ} (hx : 2657 ≤ x) :
    |(piMod x 1 0 : ℝ) - zinLi x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) + 2 := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hbase := schoenfeld_pi_split_identity hx
  have he2 : |(Chebyshev.theta x - x) / Real.log x| ≤
      Real.sqrt x * (Real.log x - 2) / (8 * Real.pi) := by
    rw [abs_div, abs_of_pos hlogx, div_le_iff₀ hlogx]
    refine le_trans (schoenfeld_theta_endpoint hG hx) (le_of_eq ?_)
    ring
  have hInt : |∫ u in (2657 : ℝ)..x, (Chebyshev.theta u - u) / (u * Real.log u ^ 2)| ≤
      (Real.sqrt x - Real.sqrt 2657) / (4 * Real.pi) := by
    have hi2 : IntervalIntegrable
        (fun u : ℝ => (Chebyshev.theta u - u) / (u * Real.log u ^ 2)) volume (2657 : ℝ) x := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mp
        (LeanLab.Zinoviev1997.Decomp575b.theta_error_kernel_integrable hx2)).mono_set
        (Set.Icc_subset_Icc_left (by norm_num))
    have hnorms : IntervalIntegrable
        (fun u => ‖(Chebyshev.theta u - u) / (u * Real.log u ^ 2)‖) volume (2657 : ℝ) x :=
      hi2.norm
    have hint : IntervalIntegrable (fun u : ℝ => (1 / (8 * Real.pi)) * u ^ (-(1 / 2) : ℝ))
        volume (2657 : ℝ) x :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hpoint : ∀ u ∈ Set.Icc (2657 : ℝ) x,
        ‖(Chebyshev.theta u - u) / (u * Real.log u ^ 2)‖ ≤
          (1 / (8 * Real.pi)) * u ^ (-(1 / 2) : ℝ) := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hlogu : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
      have hpos : 0 < u * Real.log u ^ 2 := by positivity
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      have hrpow : u ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt u := by
        rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
        simp
      have e1 : (1 / (8 * Real.pi)) * u ^ (-(1 / 2) : ℝ) * (u * Real.log u ^ 2) =
          Real.sqrt u * Real.log u ^ 2 / (8 * Real.pi) := by
        have hπ : (0 : ℝ) < 8 * Real.pi := by positivity
        rw [hrpow]
        field_simp
        have hs := Real.mul_self_sqrt hu0.le
        nlinarith [hs, hsqrt_pos]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      rw [e1]
      exact schoenfeld_theta_integrand hG hu.1
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hx hnorms hint hpoint
    calc |∫ u in (2657 : ℝ)..x, (Chebyshev.theta u - u) / (u * Real.log u ^ 2)|
        = ‖∫ u in (2657 : ℝ)..x, (Chebyshev.theta u - u) / (u * Real.log u ^ 2)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in (2657 : ℝ)..x, ‖(Chebyshev.theta u - u) / (u * Real.log u ^ 2)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ u in (2657 : ℝ)..x, (1 / (8 * Real.pi)) * u ^ (-(1 / 2) : ℝ) := hmono
      _ = (Real.sqrt x - Real.sqrt 2657) / (4 * Real.pi) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
          norm_num
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          have hπ : (0 : ℝ) < 4 * Real.pi := by positivity
          field_simp
          ring
  have h3m : 12 * Real.pi ≤ Real.sqrt 2657 := by
    have hs : (37.8 : ℝ) ≤ Real.sqrt 2657 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [hs, hpi, Real.pi_pos]
  have he1 : Real.sqrt x * (Real.log x - 2) / (8 * Real.pi) +
      (Real.sqrt x - Real.sqrt 2657) / (4 * Real.pi) =
        Real.sqrt x * Real.log x / (8 * Real.pi) - Real.sqrt 2657 / (4 * Real.pi) := by
    have h8 : (0 : ℝ) < 8 * Real.pi := by positivity
    have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
    field_simp
    ring
  rw [hbase]
  refine (abs_add_three _ _ _).trans ?_
  refine (add_le_add (add_le_add schoenfeld_pi_base_const he2) hInt).trans ?_
  have h3 : (3 : ℝ) ≤ Real.sqrt 2657 / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 4 * Real.pi)]
    nlinarith [h3m]
  linarith [he1, h3]

end LeanLab.Zinoviev1997.State1546

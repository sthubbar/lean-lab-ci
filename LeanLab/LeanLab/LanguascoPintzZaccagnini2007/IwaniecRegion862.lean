import LeanLab.LanguascoPintzZaccagnini2007.IwaniecCells1122
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanLab.PNTPort.DirichletZF.ZeroFree

/-!
Comparisons for the region in Iwaniec 1974 page 97 and P0045 page 6.
The Thorner and Zaman comparison uses display 3.1 with Theorem 2.3.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Filter Asymptotics Finset

noncomputable section

/-- Thorner and Zaman, display 3.1. The denominator at height `T` is positive and at most
the lab denominator if `3 ≤ T ≤ |t| + 3`. -/
theorem thorner_zaman_denom_le862 (r : ℕ) (hr : 3 ≤ r) (t T : ℝ)
    (hT : 3 ≤ T) (hTt : T ≤ |t| + 3) :
    let l := Real.log ((r : ℝ) * T)
    let D := 4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
      l ^ (3 / 4 : ℝ) * (max 0 (Real.log l)) ^ (3 / 4 : ℝ))
    0 < D ∧ D ≤ iwaniecDenom481 r t := by
  let l := Real.log ((r : ℝ) * T)
  let L := Real.log ((r : ℝ) * (|t| + 3))
  let d := (∏ p ∈ r.primeFactors, p : ℕ)
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hbase : (9 : ℝ) ≤ (r : ℝ) * T := by nlinarith
  have hl : 1 < l := by
    apply (Real.lt_log_iff_exp_lt (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hlL : l ≤ L := Real.log_le_log (by linarith)
    (mul_le_mul_of_nonneg_left hTt (by positivity))
  have hlog : 0 < Real.log l := Real.log_pos hl
  have hlogL : Real.log l ≤ Real.log (2 * L) :=
    Real.log_le_log (by linarith) (by linarith)
  have hp : 0 < d := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_of_lt hp)
  have hodd : (d : ℝ) ≤ 2 * (oddRad131 r : ℝ) := by
    exact_mod_cast iwaniec_radical_le_two_oddRad1122 r
  have hlogd := Real.log_le_log (show 0 < (d : ℝ) by linarith) hodd
  change 0 < 4 * 10 ^ 4 * (Real.log (d : ℝ) +
      l ^ (3 / 4 : ℝ) * (max 0 (Real.log l)) ^ (3 / 4 : ℝ)) ∧ _
  rw [max_eq_right hlog.le, ← Real.mul_rpow (show 0 ≤ l by linarith) hlog.le]
  constructor
  · exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (Real.log_nonneg hd)
      (Real.rpow_pos_of_pos (mul_pos (by linarith) hlog) _))
  · have hpow : (l * Real.log l) ^ (3 / 4 : ℝ) ≤ (L * Real.log (2 * L)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg (by linarith) hlog.le)
        (mul_le_mul hlL hlogL hlog.le (by linarith)) (by norm_num)
    change 4 * 10 ^ 4 * (Real.log (d : ℝ) + (l * Real.log l) ^ (3 / 4 : ℝ)) ≤
      4 * 10 ^ 4 * (Real.log (2 * (oddRad131 r : ℝ)) + (L * Real.log (2 * L)) ^ (3 / 4 : ℝ))
    exact mul_le_mul_of_nonneg_left (add_le_add hlogd hpow) (by norm_num)

/-- The lab region follows from the nonreal character case of Thorner and Zaman display 3.1.
CONDITIONAL on the cited rectangle zero free region. -/
theorem iwaniecStatement481_of_thorner_zaman862
    (hTZ : ∀ (r : ℕ), 3 ≤ r → ∀ (χ : DirichletCharacter ℂ r),
      (∃ a, (χ a).im ≠ 0) → ∀ (s : ℂ) (T : ℝ),
      Real.exp 1 ≤ T → |s.im| ≤ T →
      let l := Real.log ((r : ℝ) * T)
      1 - 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        l ^ (3 / 4 : ℝ) * (max 0 (Real.log l)) ^ (3 / 4 : ℝ))) ≤ s.re →
      Lfun481 χ s ≠ 0) :
    IwaniecStatement481 := by
  intro r hr χ _ hnonreal s hreg
  by_cases hr3 : 3 ≤ r
  · let T := max 3 |s.im|
    have hT : 3 ≤ T := le_max_left _ _
    obtain ⟨hpos, hle⟩ := thorner_zaman_denom_le862 r hr3 s.im T hT
      (max_le (by linarith [abs_nonneg s.im]) (by linarith))
    have hinv := one_div_le_one_div_of_le hpos hle
    exact hTZ r hr3 χ hnonreal s T (by linarith [Real.exp_one_lt_d9])
      (le_max_right _ _) (by linarith [hreg])
  · obtain ⟨a, ha⟩ := hnonreal
    exact (ha (iwaniec_not_nonreal_of_le_two1122 hr (by omega) χ a)).elim

/-- P0045 page 6 uses a smaller denominator than the lab for every positive modulus.
The two formulas differ in the height shift. -/
theorem lpz_printed_denom_lt_iwaniec862 (r : ℕ) (hr : 1 ≤ r) (t : ℝ) :
    let l := Real.log ((r : ℝ) * (|t| + 2))
    4 * 10 ^ 4 * (Real.log (2 * (oddRad131 r : ℝ)) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) < iwaniecDenom481 r t := by
  let l := Real.log ((r : ℝ) * (|t| + 2))
  let L := Real.log ((r : ℝ) * (|t| + 3))
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hbase : (2 : ℝ) ≤ (r : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hl : (1 / 2 : ℝ) < l :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hbase)
  have hlL : l < L := Real.log_lt_log (by linarith) (by nlinarith)
  have hlog : 0 < Real.log (2 * l) := Real.log_pos (by linarith)
  have hlogL : Real.log (2 * l) ≤ Real.log (2 * L) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul : l * Real.log (2 * l) < L * Real.log (2 * L) :=
    (mul_lt_mul_of_pos_right hlL hlog).trans_le
      (mul_le_mul_of_nonneg_left hlogL (by linarith))
  have hpow := Real.rpow_lt_rpow (show 0 ≤ l * Real.log (2 * l) by
    exact mul_nonneg (by linarith) hlog.le) hmul (by norm_num : (0 : ℝ) < 3 / 4)
  exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hpow) (by norm_num)

/-- For a fixed modulus the classical denominator with any fixed positive constant
eventually exceeds the denominator of Iwaniec's region. -/
theorem iwaniec_denom_lt_classical_eventually862 (r : ℕ) (hr : 1 ≤ r)
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ t : ℝ in atTop, iwaniecDenom481 r t < R * Real.log ((r : ℝ) * (|t| + 3)) := by
  have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
  have hlog := (isLittleO_log_rpow_rpow_atTop (3 / 4 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto h2
  have hlog' : (fun x : ℝ => Real.log (2 * x) ^ (3 / 4 : ℝ)) =o[atTop]
      fun x => x ^ (1 / 4 : ℝ) := by
    apply IsLittleO.of_const_mul_right (c := (2 : ℝ) ^ (1 / 4 : ℝ))
    refine hlog.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.mul_rpow (by norm_num) hx
  have hpower : (fun x : ℝ => (x * Real.log (2 * x)) ^ (3 / 4 : ℝ)) =o[atTop]
      (fun x => x) := by
    have h := hlog'.mul_isBigO (isBigO_refl (fun x : ℝ => x ^ (3 / 4 : ℝ)) atTop)
    refine h.congr' ?_ ?_
    · filter_upwards [Real.tendsto_log_atTop.comp h2 |>.eventually_ge_atTop 0,
        eventually_ge_atTop (0 : ℝ)] with x hlogx hx
      dsimp at hlogx ⊢
      rw [Real.mul_rpow hx hlogx, mul_comm]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hconst : (fun _ : ℝ => Real.log (2 * (oddRad131 r : ℝ))) =o[atTop]
      (fun x : ℝ => x) := by
    apply isLittleO_const_left.mpr
    right
    exact tendsto_abs_atTop_atTop
  have hD := (hconst.add hpower).const_mul_left (4 * 10 ^ 4 : ℝ)
  have hbound := hD.bound (c := R / 2) (by positivity)
  have hlogs : Tendsto (fun t : ℝ => Real.log ((r : ℝ) * (|t| + 3))) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    apply (tendsto_const_mul_atTop_of_pos (show 0 < (r : ℝ) by exact_mod_cast hr)).mpr
    exact tendsto_atTop_mono (fun t => le_trans (le_abs_self t) (by linarith)) tendsto_id
  filter_upwards [hlogs.eventually hbound, hlogs.eventually_gt_atTop 0] with t h ht
  have h' : iwaniecDenom481 r t ≤ R / 2 * Real.log ((r : ℝ) * (|t| + 3)) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos ht, iwaniecDenom481] using
      (le_trans (le_abs_self _) h)
  exact h'.trans_lt (by nlinarith)

/-- At even moduli the height shift alone gives points between the two printed edges. -/
theorem lpz_printed_strip_extends_iwaniec_at_even_moduli862 (r : ℕ) (hr : 3 ≤ r)
    (he : Even r) (t : ℝ) :
    let l := Real.log ((r : ℝ) * (|t| + 2))
    let L := Real.log ((r : ℝ) * (|t| + 3))
    let Dlpz := 4 * 10 ^ 4 * (Real.log (2 * (oddRad131 r : ℝ)) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))
    let Diw := 4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
      (L * Real.log (2 * L)) ^ (3 / 4 : ℝ))
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 - 1 / Dlpz < x ∧ x < 1 - 1 / Diw := by
  let l := Real.log ((r : ℝ) * (|t| + 2))
  let Dlpz := 4 * 10 ^ 4 * (Real.log (2 * (oddRad131 r : ℝ)) +
    (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))
  have hr1 : 1 ≤ r := by omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h2 : 2 ∈ r.primeFactors := Nat.prime_two.mem_primeFactors
    (even_iff_two_dvd.mp he) (by omega)
  have hfilter : r.primeFactors.filter (fun p => ¬ 2 < p) = {2} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hp
      have := (Nat.prime_of_mem_primeFactors hp.1).two_le
      omega
    · rintro rfl
      exact ⟨h2, lt_irrefl 2⟩
  have hrad : (∏ p ∈ r.primeFactors, p) = 2 * oddRad131 r := by
    conv_lhs => rw [← Finset.prod_filter_mul_prod_filter_not r.primeFactors (fun p => 2 < p), hfilter]
    simp [oddRad131, mul_comm]
  have hradR : ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) = 2 * (oddRad131 r : ℝ) := by
    exact_mod_cast hrad
  have hlt : Dlpz < iwaniecDenom481 r t := lpz_printed_denom_lt_iwaniec862 r hr1 t
  have hodd : (1 : ℝ) ≤ oddRad131 r := by
    have h : 0 < oddRad131 r := by
      unfold oddRad131
      exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    exact_mod_cast Nat.one_le_of_lt h
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : Real.log 2 ≤ Real.log (2 * (oddRad131 r : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hl : 1 / 2 < l := hlog2.trans_le (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))
  have hL : 0 ≤ Real.log (2 * l) := Real.log_nonneg (by linarith)
  have hpow : 0 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (by linarith) hL) _
  have hD : 1 < Dlpz := by dsimp only [Dlpz]; norm_num; linarith
  have hD0 : 0 < Dlpz := by linarith
  have hinv := one_div_lt_one_div_of_lt hD0 hlt
  have hinv0 := one_div_pos.mpr (hD0.trans hlt)
  have hinv1 : 1 / Dlpz < 1 := (div_lt_one hD0).mpr hD
  rw [hradR]
  change ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 - 1 / Dlpz < x ∧ x < 1 - 1 / iwaniecDenom481 r t
  refine ⟨((1 - 1 / Dlpz) + (1 - 1 / iwaniecDenom481 r t)) / 2, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The explicit width used in the lab proof of the classical region is also too small
at modulus five and height two, for every allowed principal character bound. -/
theorem pntport_classical_width_lt_iwaniec_at_five862 (A : ℝ) (hA : 1 ≤ A) :
    3 / (52 * (6 * LeanLab.PNTPort.DirichletZF.K0 + 3 * A + 16)) /
      Real.log (LeanLab.PNTPort.DirichletZF.Bt 5 2) < 1 / iwaniecDenom481 5 2 := by
  let l := Real.log 25
  let M := 6 * LeanLab.PNTPort.DirichletZF.K0 + 3 * A + 16
  let L := Real.log (LeanLab.PNTPort.DirichletZF.Bt 5 2)
  have hK : (15552 : ℝ) ≤ LeanLab.PNTPort.DirichletZF.K0 := by
    have hd : 0 < Real.log ((5 / 6 : ℝ) / (4 / 5)) := Real.log_pos (by norm_num)
    unfold LeanLab.PNTPort.DirichletZF.K0
    have h : (0 : ℝ) ≤ 1 / (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) *
      Real.log ((5 / 6) / (4 / 5))) := div_nonneg zero_le_one (mul_nonneg (by norm_num) hd.le)
    norm_num only [show (16 * (3 / 4 : ℝ) ^ 2 / (3 / 4 - 2 / 3) ^ 3) = 15552 by norm_num]
    linarith
  have hL : 1 ≤ L := LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := 5) 2
  have hM : (93312 : ℝ) ≤ M := by dsimp [M]; linarith
  have hDpos : 0 < iwaniecDenom481 5 2 := lt_of_lt_of_le (by norm_num) (iwaniec_denom_ge_one481 5 (by norm_num) 2)
  have hlog : l ≤ 4 := by
    rw [show l = Real.log 25 from rfl, Real.log_le_iff_le_exp (by norm_num)]
    rw [show Real.exp (4 : ℝ) = Real.exp 1 ^ (4 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
    exact (by norm_num : (25 : ℝ) ≤ (2.7 : ℝ) ^ (4 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4)
  have hl1 : 1 ≤ l := by
    rw [show l = Real.log 25 from rfl, Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog8 : Real.log (2 * l) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * l by linarith)
    linarith
  have hpow : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) ≤ 28 := by
    have hlog0 : 0 ≤ Real.log (2 * l) := Real.log_nonneg (by linarith)
    have hu : l * Real.log (2 * l) ≤ 28 := by
      calc
        _ ≤ (4 : ℝ) * 7 := mul_le_mul hlog hlog8 hlog0 (by norm_num)
        _ = _ := by norm_num
    calc
      _ ≤ (28 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hu (by norm_num)
      _ ≤ (28 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hD : iwaniecDenom481 5 2 ≤ 1480000 := by
    have hrad : oddRad131 5 = 5 := by
      rw [oddRad131, Nat.prime_five.primeFactors, Finset.filter_singleton,
        ite_eq_left (by decide : (2 : ℕ) < 5), Finset.prod_singleton]
    have hheight : Real.log (((5 : ℕ) : ℝ) * (|(2 : ℝ)| + 3)) = l := by norm_num [l]
    unfold iwaniecDenom481
    rw [hrad, hheight]
    have h10 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
      linarith
    norm_num
    linarith
  have hcmp : iwaniecDenom481 5 2 < (52 * M / 3) * L := by
    calc
      _ ≤ 1480000 := hD
      _ < 52 * M / 3 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  have hwidth := one_div_lt_one_div_of_lt hDpos hcmp
  change 3 / (52 * M) / L < 1 / iwaniecDenom481 5 2
  convert hwidth using 1
  have hM0 : M ≠ 0 := by linarith
  have hL0 : L ≠ 0 := by linarith
  field_simp

end

end LeanLab.LPZ2007

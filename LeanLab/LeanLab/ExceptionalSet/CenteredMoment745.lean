import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.IndexParity745
import LeanLab.ExceptionalSet.SubintervalSum745
import LeanLab.ExceptionalSet.SPLIT_leaf_moment_nu_succ
import LeanLab.ExceptionalSet.SPLIT_leaf_inner_high_j1

/-!
The centered adjacent coefficient obstruction for the legacy Lemma 7 inputs.
The same floor count gives a strict premise for the localization on page 368.
Brüdern and Perelli page 359 Lemma 4, page 362 Lemmas 6 and 7, and
page 367 displays 29 and 30.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.CenteredMoment745

open Filter Asymptotics Finset
open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

private theorem exp_sqrt_log_lt (c D η : ℝ) (hc : 0 < c) (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, D * Real.exp (-c * Real.log N ^ (1 / 2 : ℝ)) <
      η / Real.log N := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hN
  have hlroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hl
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-2)).bound
    (show 0 < η / (2 * D) by positivity)
  filter_upwards [hlroot.eventually hsmall, hl.eventually_gt_atTop 0] with N hNsmall hlog
  change 0 < Real.log (N : ℝ) at hlog
  change ‖Real.exp (-c * Real.log N ^ (1 / 2 : ℝ))‖ ≤
    η / (2 * D) * ‖(Real.log N ^ (1 / 2 : ℝ)) ^ (-2 : ℝ)‖ at hNsmall
  rw [← Real.rpow_mul hlog.le, show (1 / 2 : ℝ) * (-2) = -1 by norm_num,
    Real.rpow_neg_one, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity)] at hNsmall
  have hmul := mul_le_mul_of_nonneg_left hNsmall hD.le
  have hiden : D * (η / (2 * D) * (Real.log N)⁻¹) = (η / Real.log N) / 2 := by
    field_simp
  rw [hiden] at hmul
  exact hmul.trans_lt (half_lt_self (by positivity))

private theorem floor_window_745 :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, (N + 1) / 2 ≤ a ∧ a ≤ N ∧
      (N : ℝ) / (200 * Real.log N) ≤ ((N - a : ℕ) : ℝ) ∧
      ∀ n ∈ Ioc a N, F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogsmall := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 200 by norm_num)
  filter_upwards [(Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1,
    hN.eventually hlogsmall, eventually_ge_atTop (4 : ℕ)] with N hlog hslow hFour
  change 1 ≤ Real.log (N : ℝ) at hlog
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 < Real.log N := zero_lt_one.trans_le hlog
  change ‖Real.log N‖ ≤ (1 / 200 : ℝ) * ‖(N : ℝ)‖ at hslow
  rw [Real.norm_of_nonneg hlog0.le, Real.norm_of_nonneg hN0.le] at hslow
  let L : ℕ := ⌊(N : ℝ) / (100 * Real.log N)⌋₊
  have hLup : (L : ℝ) ≤ (N : ℝ) / (100 * Real.log N) := Nat.floor_le (by positivity)
  have hLlo : (N : ℝ) / (200 * Real.log N) ≤ (L : ℝ) := by
    have htwo : (2 : ℝ) ≤ (N : ℝ) / (100 * Real.log N) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h := Nat.lt_floor_add_one ((N : ℝ) / (100 * Real.log N))
    have hid : (N : ℝ) / (100 * Real.log N) = 2 * ((N : ℝ) / (200 * Real.log N)) := by ring
    change (N : ℝ) / (100 * Real.log N) < (L : ℝ) + 1 at h
    linarith
  have hLsmall : (L : ℝ) ≤ (N : ℝ) / 4 := by
    refine hLup.trans ?_
    exact div_le_div_of_nonneg_left hN0.le (by norm_num) (by linarith)
  have hLnat : 4 * L ≤ N := by exact_mod_cast (show 4 * (L : ℝ) ≤ N by linarith)
  have hLN : L ≤ N := by omega
  refine ⟨N - L, by omega, Nat.sub_le _ _, ?_, ?_⟩
  · rwa [Nat.sub_sub_self hLN]
  intro n hn
  obtain ⟨hnl, hnN⟩ := mem_Ioc.mp hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hnHalf : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * n)
  have hdiff : (N : ℝ) - n ≤ L := by
    have : N ≤ n + L := by omega
    have h := (show (N : ℝ) ≤ (n : ℝ) + L by exact_mod_cast this)
    linarith
  have hlogdiff : Real.log N - Real.log n ≤ 1 / (50 * Real.log N) := by
    rw [← Real.log_div hN0.ne' hn0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hN0 hn0)).trans ?_
    rw [show (N : ℝ) / n - 1 = ((N : ℝ) - n) / n by field_simp, div_le_iff₀ hn0]
    calc
      (N : ℝ) - n ≤ (L : ℝ) := hdiff
      _ ≤ (N : ℝ) / (100 * Real.log N) := hLup
      _ ≤ 1 / (50 * Real.log N) * (n : ℝ) := by
        rw [show (N : ℝ) / (100 * Real.log N) =
          (1 / (100 * Real.log N)) * N by ring,
          show (1 : ℝ) / (50 * Real.log N) = 2 * (1 / (100 * Real.log N)) by ring,
          mul_comm (2 : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hnHalf (by positivity)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogle : Real.log n ≤ Real.log N := Real.log_le_log hn0 hnNr
  have hpow : Real.log N ^ (5 / 4 : ℝ) - Real.log n ^ (5 / 4 : ℝ) ≤ 1 / 25 := by
    let t := Real.log n / Real.log N
    have ht0 : 0 ≤ t := div_nonneg hlogn hlog0.le
    have ht1 : t ≤ 1 := (div_le_one hlog0).mpr hlogle
    have ht5 : t ^ (2 : ℕ) ≤ t ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by norm_num) (by norm_num)
    have hs : Real.log n ^ (5 / 4 : ℝ) = Real.log N ^ (5 / 4 : ℝ) * t ^ (5 / 4 : ℝ) := by
      have heq : Real.log n = Real.log N * t := by
        dsimp [t]
        field_simp
      conv_lhs => rw [heq, Real.mul_rpow hlog0.le ht0]
    rw [hs, ← mul_one_sub]
    have htbound : 1 - t ^ (5 / 4 : ℝ) ≤ 2 * (1 - t) := by
      nlinarith [sq_nonneg (1 - t)]
    refine (mul_le_mul_of_nonneg_left htbound (Real.rpow_nonneg hlog0.le _)).trans ?_
    have htsmall : 1 - t ≤ (1 / (50 * Real.log N)) / Real.log N := by
      dsimp [t]
      rw [show 1 - Real.log n / Real.log N = (Real.log N - Real.log n) / Real.log N by
        field_simp]
      exact div_le_div_of_nonneg_right hlogdiff hlog0.le
    have hx : Real.log N ^ (5 / 4 : ℝ) ≤ Real.log N ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
    calc
      _ ≤ Real.log N ^ (2 : ℕ) * (2 * (1 - t)) := by
        exact mul_le_mul_of_nonneg_right hx (by linarith)
      _ ≤ Real.log N ^ (2 : ℕ) * (2 * ((1 / (50 * Real.log N)) / Real.log N)) := by
        gcongr
      _ = 1 / 25 := by field_simp; norm_num
  constructor
  · have hlog2 : (1 / 25 : ℝ) < Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h := Real.exp_lt_exp.mpr
      (show Real.log N ^ (5 / 4 : ℝ) - Real.log 2 <
        Real.log n ^ (5 / 4 : ℝ) by linarith)
    rw [Real.exp_sub, Real.exp_log (by norm_num : 0 < (2 : ℝ))] at h
    exact h
  · exact Real.exp_le_exp.mpr
      (Real.rpow_le_rpow hlogn hlogle (by norm_num : (0 : ℝ) ≤ 5 / 4))


private theorem floor_shift_parity (v : ℝ) (j : Bool) :
    (if j then (0 : ℝ) else 1 / 2) ≤ Int.fract ((1 / 2 : ℝ) * v) ∧
      Int.fract ((1 / 2 : ℝ) * v) < (if j then (0 : ℝ) else 1 / 2) + 1 / 2 ↔
      Odd (⌊v⌋ + if j then (1 : ℤ) else 0) := by
  let k : ℤ := ⌊(1 / 2 : ℝ) * v⌋
  let f : ℝ := Int.fract ((1 / 2 : ℝ) * v)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hv : v = 2 * (k : ℝ) + 2 * f := by
    change v = 2 * (k : ℝ) + 2 * ((1 / 2 : ℝ) * v - (k : ℝ))
    ring
  have hpiece : ⌊v⌋ = if f < 1 / 2 then 2 * k else 2 * k + 1 := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    · apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
  change (if j then (0 : ℝ) else 1 / 2) ≤ f ∧
    f < (if j then (0 : ℝ) else 1 / 2) + 1 / 2 ↔ Odd (⌊v⌋ + if j then (1 : ℤ) else 0)
  cases j
  · change (1 / 2 : ℝ) ≤ f ∧ f < 1 / 2 + 1 / 2 ↔ Odd (⌊v⌋ + 0)
    rw [add_zero, hpiece, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    by_cases hf : f < 1 / 2
    · rw [ite_eq_left hf]
      simp only [not_le.mpr hf, false_and, false_iff]
      rintro ⟨x, hx⟩
      omega
    · rw [ite_eq_right hf]
      exact iff_of_true ⟨le_of_not_gt hf, hf1⟩ ⟨k, rfl⟩
  · change (0 : ℝ) ≤ f ∧ f < 0 + 1 / 2 ↔ Odd (⌊v⌋ + 1)
    rw [zero_add, hpiece]
    by_cases hf : f < 1 / 2
    · rw [ite_eq_left hf]
      exact iff_of_true ⟨hf0, hf⟩ ⟨k, rfl⟩
    · rw [ite_eq_right hf]
      simp only [hf, and_false, false_iff]
      rintro ⟨x, hx⟩
      omega

private theorem shifted_floor_count (j : Bool) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ N →
      (N : ℝ) / (200 * Real.log N) ≤ ((N - a : ℕ) : ℝ) →
      (N : ℝ) / (1000 * Real.log N) ≤
        (((Ioc a N).filter (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0))).card : ℝ) := by
  classical
  let z : ℝ := if j then 0 else 1 / 2
  have hz0 : 0 ≤ z := by cases j <;> norm_num [z]
  have hz1 : z + 1 / 2 ≤ 1 := by cases j <;> norm_num [z]
  let p : ℕ → Prop := fun n =>
    z ≤ Int.fract ((1 / 2 : ℝ) * F (5 / 4) n) ∧
    Int.fract ((1 / 2 : ℝ) * F (5 / 4) n) < z + 1 / 2
  let f : ℕ → ℂ := fun n => ((if p n then (1 : ℝ) else 0) - 1 / 2 : ℝ)
  have hfunit : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    unfold f
    rw [Complex.norm_real, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hfcount (a b : ℕ) :
      ‖∑ n ∈ Ioc a b, f n‖ = |(((Ioc a b).filter p).card : ℝ) - ((b - a : ℕ) : ℝ) / 2| := by
    unfold f
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sum_sub_distrib,
      ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ioc]
    ring_nf
  obtain ⟨κ, B, hκ, hL4⟩ := KaracubaSplit.lemma4_proved (5 / 4) (by norm_num) (by norm_num)
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hN
  have htail := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / 80000 by norm_num)
  have hdecay := exp_sqrt_log_lt (κ / 2) (max B 0 + 1) (1 / 80000) (half_pos hκ)
    (by positivity) (by norm_num)
  filter_upwards [hlog.eventually_ge_atTop 8, hN.eventually htail, hdecay] with N hlogN htailN hdecayN
  change 8 ≤ Real.log (N : ℝ) at hlogN
  intro a ha haSize
  let L : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  let ε := max B 0 * Real.exp (-(κ / 2) * Real.log N ^ (1 / 2 : ℝ)) + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹
  have hN1 : (1 : ℝ) ≤ N := by
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := Real.exp_log (by
        have hne : (N : ℝ) ≠ 0 := by
          rintro h
          rw [h, Real.log_zero] at hlogN
          norm_num at hlogN
        positivity)
  have hlog0 : 0 < Real.log N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hrp : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN0.le _
  have hLt : (L : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le hrp
  change ‖Real.log N‖ ≤ (1 / 80000 : ℝ) * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at htailN
  rw [Real.norm_of_nonneg hlog0.le, Real.norm_of_nonneg hrp] at htailN
  have hRbudget : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (80000 * Real.log N) := by
    rw [le_div_iff₀ (by positivity)]
    have hr2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right htailN hrp]
  have hhalf (m : ℕ) (hmL : L < m) (_hmN : m ≤ N) :
      ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * ε := by
    have hrm : (N : ℝ) ^ (1 / 2 : ℝ) ≤ m := by
      have h := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 2 : ℝ))
      exact h.le.trans (by exact_mod_cast (show L + 1 ≤ m by omega))
    have hm0 : (0 : ℝ) < m := (Real.rpow_pos_of_pos hN0 _).trans_le hrm
    have hlogm : (1 / 2 : ℝ) * Real.log N ≤ Real.log m := by
      calc
        _ = Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := (Real.log_rpow hN0 _).symm
        _ ≤ _ := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hrm
    have hlogm4 : 4 ≤ Real.log m := by linarith
    have hF : F (5 / 4) m ^ (-(1 / 2 : ℝ)) < |(1 / 2 : ℝ)| := by
      rw [F, ← Real.exp_mul]
      have hpowm : Real.log m ≤ Real.log m ^ (5 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Real.log m)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      have hExp : Real.exp ((-2 : ℝ)) ≤ 1 / 3 := by
        rw [Real.exp_neg]
        have h := Real.add_one_le_exp (2 : ℝ)
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
      exact ((Real.exp_le_exp.mpr (by linarith)).trans hExp).trans_lt (by norm_num)
    have hm1 : 1 ≤ m := by
      by_contra! hm
      have hmz : m = 0 := by omega
      simp [hmz] at hm0
    have hdis := hL4 m hm1 (1 / 2) hF (by norm_num) (z + 1 / 2) z hz0
      (by linarith) hz1
    rw [show 3 - 2 * (5 / 4 : ℝ) = 1 / 2 by norm_num,
      show (z + 1 / 2 - z : ℝ) = 1 / 2 by ring] at hdis
    change |(((Ioc (m / 2) m).filter p).card : ℝ) - (1 / 2) * m / 2| ≤ _ at hdis
    have hexp : Real.exp (-κ * Real.log m ^ (1 / 2 : ℝ)) ≤
        Real.exp (-(κ / 2) * Real.log N ^ (1 / 2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hlogpow := Real.rpow_le_rpow (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.log N) hlogm
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog0.le] at hlogpow
      have htwo : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have hlow := (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hlog0.le _)).trans hlogpow
      linarith [mul_le_mul_of_nonneg_left hlow hκ.le]
    have hround : |(1 / 2 : ℝ) * m / 2 - ((m - m / 2 : ℕ) : ℝ) / 2| ≤ 1 / 2 := by
      rw [Nat.cast_sub (Nat.div_le_self _ _), abs_le]
      have h₁ : (2 : ℝ) * (m / 2 : ℕ) ≤ m := by exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
      have h₂ : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
      constructor <;> linarith
    have hroundBudget : (1 / 2 : ℝ) ≤ (m : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)]
      linarith
    rw [hfcount]
    calc
      _ ≤ |(((Ioc (m / 2) m).filter p).card : ℝ) - (1 / 2 : ℝ) * m / 2| +
          |(1 / 2 : ℝ) * m / 2 - ((m - m / 2 : ℕ) : ℝ) / 2| := abs_sub_le _ _ _
      _ ≤ B * m * Real.exp (-κ * Real.log m ^ (1 / 2 : ℝ)) + 1 / 2 :=
        add_le_add hdis hround
      _ ≤ (m : ℝ) * ε := by
        unfold ε
        have hconst := mul_le_mul_of_nonneg_right (le_max_left B 0)
          (show 0 ≤ (m : ℝ) * Real.exp (-κ * Real.log m ^ (1 / 2 : ℝ)) by positivity)
        have hprod := mul_le_mul_of_nonneg_left hexp
          (show 0 ≤ max B 0 * (m : ℝ) by positivity)
        nlinarith
  have hInt := SubintervalSum745.interval_norm_le_of_half_norm_le f N L ε
    (by unfold ε; positivity) hfunit hhalf a N ha le_rfl
  rw [hfcount] at hInt
  have haR : (a : ℝ) ≤ N := by exact_mod_cast ha
  have hε0 : 0 ≤ ε := by unfold ε; positivity
  have hε : ε ≤ 1 / (40000 * Real.log N) := by
    have hpow0 : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have hinv : ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 / (80000 * Real.log N) := by
      rw [inv_eq_one_div, div_le_div_iff_of_pos_left one_pos hpow0 (by positivity)]
      linarith
    have hExp : max B 0 * Real.exp (-(κ / 2) * Real.log N ^ (1 / 2 : ℝ)) ≤
      1 / (80000 * Real.log N) := by
      have := mul_le_mul_of_nonneg_right (show max B 0 ≤ max B 0 + 1 by linarith)
        (Real.exp_pos (-(κ / 2) * Real.log N ^ (1 / 2 : ℝ))).le
      refine this.trans ?_
      convert hdecayN.le using 1
      ring
    unfold ε
    have hadd := add_le_add hExp hinv
    convert hadd using 1
    ring
  have herr : 2 * (a + N : ℝ) * ε + (2 : ℝ) * L ≤ (N : ℝ) / (5000 * Real.log N) := by
    calc
      _ ≤ 4 * (N : ℝ) * ε + 2 * ((N : ℝ) / (40000 * Real.log N)) := by
        have hLbudget := hLt.trans hRbudget
        have hh : (N : ℝ) / (80000 * Real.log N) ≤ (N : ℝ) / (40000 * Real.log N) :=
          div_le_div_of_nonneg_left hN0.le (by positivity) (by linarith)
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hε0)
          (mul_le_mul_of_nonneg_left (hLbudget.trans hh) (by norm_num))
      _ ≤ 4 * (N : ℝ) * (1 / (40000 * Real.log N)) +
          2 * ((N : ℝ) / (40000 * Real.log N)) :=
        add_le_add (mul_le_mul_of_nonneg_left hε (by positivity)) le_rfl
      _ ≤ _ := by
        have hh : 0 ≤ (N : ℝ) / (40000 * Real.log N) := by positivity
        calc
          _ = 6 * ((N : ℝ) / (40000 * Real.log N)) := by ring
          _ ≤ 8 * ((N : ℝ) / (40000 * Real.log N)) := by linarith
          _ = _ := by ring
  have hpred : ∀ n, p n ↔ Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0) :=
    fun n => floor_shift_parity (F (5 / 4) n) j
  have hset : (Ioc a N).filter p = (Ioc a N).filter (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0)) := by
    ext n
    simp only [mem_filter, hpred]
  rw [← hset]
  have hlower := (abs_le.mp (hInt.trans herr)).1
  have hfact : (N : ℝ) / (200 * Real.log N) = 5 * (N / (1000 * Real.log N)) := by ring
  have hfact' : (N : ℝ) / (1000 * Real.log N) = 5 * (N / (5000 * Real.log N)) := by ring
  have hpos : 0 ≤ (N : ℝ) / (5000 * Real.log N) := by positivity
  linarith


/-- The density of odd frequencies in a restricted window gives its centered
moment lower bound through Lemma 6. -/
private theorem adjacent_centered_filter_lower (j : Bool) (p : ℕ → Prop) [DecidablePred p]
    (hcount : ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ N →
      (N : ℝ) / (200 * Real.log N) ≤ ((N - a : ℕ) : ℝ) →
      (N : ℝ) / (1000 * Real.log N) ≤
        ((((Ioc a N).filter p).filter
          (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0))).card : ℝ)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ N : ℕ in atTop,
        (N : ℝ) * F (5 / 4) N ^ 2 / (32000 * Real.log N) ≤
          ∑ n ∈ ((range (2 * N + 1)).filter
            (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N)).filter p,
            (F (5 / 4) N / 2 - (R1 (F (5 / 4) N ^ (6 * δ)) (F (5 / 4) N)
              (nu (5 / 4) n + if j then (1 : ℤ) else 0)).re) ^ 2 := by
  classical
  obtain ⟨d, hd, h6⟩ := KaracubaSplit.lemma6_proved (5 / 4) (by norm_num) (by norm_num)
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨κ, B, hκ, N₀, h6⟩ := h6 δ hδ hδd
  let D := max B 0 + 1
  have hD : 0 < D := by unfold D; positivity
  have hBD : B ≤ D := (le_max_left _ _).trans (by unfold D; linarith)
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hN
  have hone := exp_sqrt_log_lt (κ / 8) D (1 / 4) (by linarith) hD (by norm_num)
  have htwo := exp_sqrt_log_lt (κ / 12) D (1 / 2000) (by linarith) hD (by norm_num)
  filter_upwards [floor_window_745, hcount,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop N₀, hone, htwo]
    with N hwin hpar hlogN hN₀ honeN htwoN
  change (1 : ℝ) ≤ Real.log N at hlogN
  have hlog0 : 0 < Real.log N := zero_lt_one.trans_le hlogN
  let X := F (5 / 4) N
  let E := calE (5 / 4) κ N
  let u := fun n => R1 (X ^ (6 * δ)) X (nuOdd (5 / 4) n)
  let v := fun n => R1 (X ^ (6 * δ)) X (nu (5 / 4) n + if j then (1 : ℤ) else 0)
  have hX : 0 < X := Real.exp_pos _
  have heE (r : ℝ) :
      E ^ (-r) = Real.exp (-(κ * r) * Real.log N ^ (1 / 2 : ℝ)) := by
    unfold E calE
    rw [← Real.exp_mul, show 3 - 2 * (5 / 4 : ℝ) = 1 / 2 by norm_num]
    congr 1
    ring
  have honeB : B * E ^ (-(1 / 8 : ℝ)) ≤ 1 / 4 := by
    rw [heE (1 / 8), show κ * (1 / 8 : ℝ) = κ / 8 by ring]
    refine (mul_le_mul_of_nonneg_right hBD (Real.exp_pos _).le).trans ?_
    refine honeN.le.trans ?_
    simpa using (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) zero_lt_one hlogN)
  have htwoB : B * E ^ (-(1 / 12 : ℝ)) ≤ 1 / (2000 * Real.log N) := by
    rw [heE (1 / 12), show κ * (1 / 12 : ℝ) = κ / 12 by ring]
    refine (mul_le_mul_of_nonneg_right hBD (Real.exp_pos _).le).trans ?_
    convert htwoN.le using 1
    ring
  have hbad : (((Icc ((N + 1) / 2) N).filter (fun n => X / 4 < ‖u n‖)).card : ℝ) ≤
      (N : ℝ) / (2000 * Real.log N) := by
    have hsub : (Icc ((N + 1) / 2) N).filter (fun n => X / 4 < ‖u n‖) ⊆
        (Icc ((N + 1) / 2) N).filter (fun n => B * X * E ^ (-(1 / 8 : ℝ)) < ‖u n‖) := by
      intro n hn
      obtain ⟨hnI, hnL⟩ := mem_filter.mp hn
      apply mem_filter.mpr
      refine ⟨hnI, ?_⟩
      exact lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_right honeB hX.le]) hnL
    have hnat := card_le_card hsub
    refine (show (((Icc ((N + 1) / 2) N).filter
      (fun n => X / 4 < ‖u n‖)).card : ℝ) ≤
        (((Icc ((N + 1) / 2) N).filter
          (fun n => B * X * E ^ (-(1 / 8 : ℝ)) < ‖u n‖)).card : ℝ) by exact_mod_cast hnat).trans ?_
    have hlarge := h6 N hN₀
    change (((Icc ((N + 1) / 2) N).filter
      (fun n => B * X * E ^ (-(1 / 8 : ℝ)) < ‖u n‖)).card : ℝ) ≤ _ at hlarge
    refine hlarge.trans ?_
    calc
      B * (N : ℝ) * E ^ (-(1 / 12 : ℝ)) = (N : ℝ) * (B * E ^ (-(1 / 12 : ℝ))) := by ring
      _ ≤ (N : ℝ) * (1 / (2000 * Real.log N)) := mul_le_mul_of_nonneg_left htwoB (by positivity)
      _ = _ := by ring
  obtain ⟨a, haLow, haN, haSize, haF⟩ := hwin
  let s := ((Ioc a N).filter p).filter (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0))
  let t := s.filter (fun n => ¬ X / 4 < ‖u n‖)
  have hsCard : (N : ℝ) / (1000 * Real.log N) ≤ (s.card : ℝ) := hpar a haN haSize
  have hstBad : (s.filter (fun n => X / 4 < ‖u n‖)) ⊆
      (Icc ((N + 1) / 2) N).filter (fun n => X / 4 < ‖u n‖) := by
    intro n hn
    obtain ⟨hs, hsmall⟩ := mem_filter.mp hn
    obtain ⟨hnIp, -⟩ := mem_filter.mp hs
    obtain ⟨hnI, -⟩ := mem_filter.mp hnIp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨haLow.trans hlo.le, hhi⟩, hsmall⟩
  have htCard : (N : ℝ) / (2000 * Real.log N) ≤ (t.card : ℝ) := by
    have hsum : ((s.filter (fun n => X / 4 < ‖u n‖)).card : ℝ) + (t.card : ℝ) = s.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := s) (fun n => X / 4 < ‖u n‖))
    have hle : ((s.filter (fun n => X / 4 < ‖u n‖)).card : ℝ) ≤
      (((Icc ((N + 1) / 2) N).filter (fun n => X / 4 < ‖u n‖)).card : ℝ) := by
      exact_mod_cast card_le_card hstBad
    have hid : (N : ℝ) / (1000 * Real.log N) = 2 * (N / (2000 * Real.log N)) := by ring
    linarith
  have htv (n : ℕ) (hn : n ∈ t) : v n = u n := by
    obtain ⟨hs, -⟩ := mem_filter.mp hn
    obtain ⟨-, hodd⟩ := mem_filter.mp hs
    unfold v u nuOdd
    cases j
    · change Odd (nu (5 / 4) n + 0) at hodd
      rw [add_zero] at hodd
      simp [hodd]
    · change Odd (nu (5 / 4) n + 1) at hodd
      have hnOdd : ¬ Odd (nu (5 / 4) n) := by
        rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := hodd
        omega
      simp [hnOdd]
  have htLower (n : ℕ) (hn : n ∈ t) : (X / 4) ^ 2 ≤ (X / 2 - (v n).re) ^ 2 := by
    have hsmall := le_of_not_gt (mem_filter.mp hn).2
    rw [htv n hn]
    have hRe := (le_abs_self (u n).re).trans ((Complex.abs_re_le_norm _).trans hsmall)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  let w := ((range (2 * N + 1)).filter (fun n : ℕ => X / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ X)).filter p
  have htw : t ⊆ w := by
    intro n hn
    obtain ⟨hs, -⟩ := mem_filter.mp hn
    obtain ⟨hnip, -⟩ := mem_filter.mp hs
    obtain ⟨hni, hp⟩ := mem_filter.mp hnip
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by have := (mem_Ioc.mp hni).2; omega), haF n hni⟩, hp⟩
  change (N : ℝ) * X ^ 2 / (32000 * Real.log N) ≤ ∑ n ∈ w, (X / 2 - (v n).re) ^ 2
  calc
    _ = ((N : ℝ) / (2000 * Real.log N)) * (X / 4) ^ 2 := by ring
    _ ≤ (t.card : ℝ) * (X / 4) ^ 2 := mul_le_mul_of_nonneg_right htCard (sq_nonneg _)
    _ = ∑ _n ∈ t, (X / 4) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ t, (X / 2 - (v n).re) ^ 2 := sum_le_sum htLower
    _ ≤ ∑ n ∈ w, (X / 2 - (v n).re) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg htw (by intros; positivity)

/-- The logarithmic lower bound on a restricted window beats the proposed
subexponential saving. -/
private theorem adjacent_centered_filter_exceeds (j : Bool) (p : ℕ → Prop) [DecidablePred p]
    (hcount : ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ N →
      (N : ℝ) / (200 * Real.log N) ≤ ((N - a : ℕ) : ℝ) →
      (N : ℝ) / (1000 * Real.log N) ≤
        ((((Ioc a N).filter p).filter
          (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0))).card : ℝ)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ κ B : ℝ, 0 < κ → 0 < B →
        ∀ᶠ N : ℕ in atTop,
          B * N * F (5 / 4) N ^ 2 * calE (5 / 4) κ N ^ (-(17 / 60 : ℝ)) <
            ∑ n ∈ ((range (2 * N + 1)).filter
              (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N)).filter p,
              (F (5 / 4) N / 2 - (R1 (F (5 / 4) N ^ (6 * δ)) (F (5 / 4) N)
                (nu (5 / 4) n + if j then (1 : ℤ) else 0)).re) ^ 2 := by
  obtain ⟨d, hd, hlow⟩ := adjacent_centered_filter_lower j p hcount
  refine ⟨d, hd, fun δ hδ hδd κ B hκ hB => ?_⟩
  have hdecay := exp_sqrt_log_lt (κ * (17 / 60)) B (1 / 32000) (by positivity) hB (by norm_num)
  filter_upwards [hlow δ hδ hδd, hdecay, eventually_gt_atTop (0 : ℕ)] with N hN hdecayN hN0
  have hsize : 0 < (N : ℝ) * F (5 / 4) N ^ 2 :=
    mul_pos (by exact_mod_cast hN0) (sq_pos_of_pos (Real.exp_pos _))
  have hE : calE (5 / 4) κ N ^ (-(17 / 60 : ℝ)) =
      Real.exp (-(κ * (17 / 60)) * Real.log N ^ (1 / 2 : ℝ)) := by
    rw [calE, ← Real.exp_mul, show 3 - 2 * (5 / 4 : ℝ) = 1 / 2 by norm_num]
    congr 1
    ring
  refine lt_of_lt_of_le ?_ hN
  calc
    _ = (B * calE (5 / 4) κ N ^ (-(17 / 60 : ℝ))) * ((N : ℝ) * F (5 / 4) N ^ 2) := by ring
    _ < ((1 / 32000) / Real.log N) * ((N : ℝ) * F (5 / 4) N ^ 2) := by
      rw [hE]
      exact mul_lt_mul_of_pos_right hdecayN hsize
    _ = _ := by ring

/-- The centered moment on either adjacent frequency has a logarithmic lower
bound because a positive fraction of the short upper window has odd frequency. -/
theorem adjacent_centered_moment_lower (j : Bool) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ N : ℕ in atTop,
        (N : ℝ) * F (5 / 4) N ^ 2 / (32000 * Real.log N) ≤
          ∑ n ∈ (range (2 * N + 1)).filter
            (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N),
            (F (5 / 4) N / 2 - (R1 (F (5 / 4) N ^ (6 * δ)) (F (5 / 4) N)
              (nu (5 / 4) n + if j then (1 : ℤ) else 0)).re) ^ 2 := by
  simpa using adjacent_centered_filter_lower j (fun _ => True) (by
    simpa using shifted_floor_count j)

/-- The centered moment on either adjacent frequency eventually exceeds
every fixed positive multiple of the proposed subexponential upper bound. -/
theorem adjacent_centered_moment_exceeds (j : Bool) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ κ B : ℝ, 0 < κ → 0 < B →
        ∀ᶠ N : ℕ in atTop,
          B * N * F (5 / 4) N ^ 2 * calE (5 / 4) κ N ^ (-(17 / 60 : ℝ)) <
            ∑ n ∈ (range (2 * N + 1)).filter
              (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N),
              (F (5 / 4) N / 2 - (R1 (F (5 / 4) N ^ (6 * δ)) (F (5 / 4) N)
                (nu (5 / 4) n + if j then (1 : ℤ) else 0)).re) ^ 2 := by
  simpa using adjacent_centered_filter_exceeds j (fun _ => True) (by
    simpa using shifted_floor_count j)

/-- The stated full-window estimate centered at half of X for the floor frequency is false. -/
theorem not_leaf_moment_nu : ¬ (type_of% @U1539.leaf_moment_nu) := by
  intro h
  obtain ⟨d, hd, h⟩ := h (5 / 4) (by norm_num) (by norm_num)
  obtain ⟨d', hd', hlarge⟩ := adjacent_centered_moment_exceeds false
  let δ := min d d' / 2
  have hδ : 0 < δ := half_pos (lt_min hd hd')
  have hδd : δ < d := (half_lt_self (lt_min hd hd')).trans_le (min_le_left _ _)
  have hδd' : δ < d' := (half_lt_self (lt_min hd hd')).trans_le (min_le_right _ _)
  obtain ⟨κ, hκ, h⟩ := h δ hδ hδd
  obtain ⟨B, hB, N₀, h⟩ := h κ hκ le_rfl
  have hex := (hlarge δ hδ hδd' κ B hκ hB).and (eventually_ge_atTop N₀)
  obtain ⟨N, hN, hN₀⟩ := hex.exists
  exact (not_lt_of_ge (h N hN₀)) (by simpa only [Bool.false_eq_true, ite_false, add_zero] using hN)

/-- The stated full-window estimate centered at half of X for the successor frequency is false. -/
theorem not_leaf_moment_nu_succ : ¬ (type_of% @U1539.leaf_moment_nu_succ) := by
  intro h
  obtain ⟨d, hd, h⟩ := h (5 / 4) (by norm_num) (by norm_num)
  obtain ⟨d', hd', hlarge⟩ := adjacent_centered_moment_exceeds true
  let δ := min d d' / 2
  have hδ : 0 < δ := half_pos (lt_min hd hd')
  have hδd : δ < d := (half_lt_self (lt_min hd hd')).trans_le (min_le_left _ _)
  have hδd' : δ < d' := (half_lt_self (lt_min hd hd')).trans_le (min_le_right _ _)
  obtain ⟨κ, hκ, h⟩ := h δ hδ hδd
  obtain ⟨B, hB, N₀, h⟩ := h κ hκ le_rfl
  have hex := (hlarge δ hδ hδd' κ B hκ hB).and (eventually_ge_atTop N₀)
  obtain ⟨N, hN, hN₀⟩ := hex.exists
  exact (not_lt_of_ge (h N hN₀)) (by simpa only [ite_true] using hN)

/-- Each natural index parity has enough indices of either shifted floor
parity in the short upper window. -/
private theorem shifted_floor_count_on_index_parity (j evenIndex : Bool) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ N →
      (N : ℝ) / (200 * Real.log N) ≤ ((N - a : ℕ) : ℝ) →
      (N : ℝ) / (1000 * Real.log N) ≤
        ((((Ioc a N).filter (fun n => if evenIndex then Even n else ¬ Even n)).filter
          (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0))).card : ℝ) := by
  classical
  obtain ⟨σ, D, hσ, hD, hdisc⟩ := IndexParity745.parity_interval_discrepancy
    (5 / 4) (by norm_num) (by norm_num)
  have hdecay := exp_sqrt_log_lt σ D (1 / 8000) hσ hD (by norm_num)
  have hNreal : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 2000 by norm_num)
  filter_upwards [hdisc, hdecay, (Real.tendsto_log_atTop.comp hNreal).eventually_ge_atTop 1,
    hNreal.eventually hslow] with N hdiscN hdecayN hlog hslowN
  intro a ha hlen
  change 1 ≤ Real.log (N : ℝ) at hlog
  have hlog0 : 0 < Real.log N := zero_lt_one.trans_le hlog
  change ‖Real.log N‖ ≤ (1 / 2000 : ℝ) * ‖(N : ℝ)‖ at hslowN
  rw [Real.norm_of_nonneg hlog0.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hslowN
  let z : ℝ := if j then 0 else 1 / 2
  have hz0 : 0 ≤ z := by cases j <;> norm_num [z]
  have hz1 : z + 1 / 2 ≤ 1 := by cases j <;> norm_num [z]
  let s := (Ioc a N).filter (fun n => if evenIndex then Even n else ¬ Even n)
  let t := s.filter (fun n => Odd (nu (5 / 4) n + if j then (1 : ℤ) else 0))
  have hset : s.filter (fun n : ℕ => z ≤ Int.fract (F (5 / 4) n / 2) ∧
      Int.fract (F (5 / 4) n / 2) < z + 1 / 2) = t := by
    refine filter_congr (fun n _ => ?_)
    have hh : F (5 / 4) n / 2 = (1 / 2 : ℝ) * F (5 / 4) n := by ring
    rw [hh]
    exact floor_shift_parity (F (5 / 4) n) j
  have hdis := hdiscN a ha evenIndex z (z + 1 / 2) hz0 (by linarith) hz1
  change |((s.filter (fun n : ℕ => z ≤ Int.fract (F (5 / 4) n / 2) ∧
      Int.fract (F (5 / 4) n / 2) < z + 1 / 2)).card : ℝ) -
        (z + 1 / 2 - z) * s.card| ≤ _ at hdis
  rw [hset, show (z + 1 / 2 - z : ℝ) = 1 / 2 by ring] at hdis
  have hDdec : D * N / calE (5 / 4) σ N ≤ (N : ℝ) / (8000 * Real.log N) := by
    rw [calE, show 3 - 2 * (5 / 4 : ℝ) = 1 / 2 by norm_num]
    calc
      _ = (D * Real.exp (-σ * Real.log N ^ (1 / 2 : ℝ))) * N := by
        rw [show -σ * Real.log N ^ (1 / 2 : ℝ) = -(σ * Real.log N ^ (1 / 2 : ℝ)) by ring,
          Real.exp_neg]
        ring
      _ ≤ ((1 / 8000 : ℝ) / Real.log N) * N :=
        mul_le_mul_of_nonneg_right hdecayN.le (Nat.cast_nonneg _)
      _ = _ := by ring
  have hCount₁ : ((((N - a) / 2 : ℕ) : ℝ)) ≤ (s.card : ℝ) := by
    exact_mod_cast IndexParity745.card_index_parity a N evenIndex
  have hCount₂ : ((N - a : ℕ) : ℝ) ≤ 2 * ((((N - a) / 2 : ℕ) : ℝ)) + 1 := by
    exact_mod_cast (show N - a ≤ 2 * ((N - a) / 2) + 1 by omega)
  have hR : (1 / 4 : ℝ) ≤ (N : ℝ) / (8000 * Real.log N) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hthird := (abs_le.mp (hdis.trans hDdec)).1
  have hlen' : (N : ℝ) / (200 * Real.log N) = 40 * ((N : ℝ) / (8000 * Real.log N)) := by ring
  have htarget : (N : ℝ) / (1000 * Real.log N) = 8 * ((N : ℝ) / (8000 * Real.log N)) := by ring
  change (N : ℝ) / (1000 * Real.log N) ≤ (t.card : ℝ)
  linarith

/-- The centered successor estimate restricted to even natural indices is false. -/
theorem not_leaf_moment_nu_succ_even :
    ¬ (type_of% @U1539.MomentNuSuccSplit.leaf_moment_nu_succ_even) := by
  intro h
  obtain ⟨d, hd, h⟩ := h (5 / 4) (by norm_num) (by norm_num)
  obtain ⟨d', hd', hlarge⟩ := adjacent_centered_filter_exceeds true (fun n : ℕ => Even n)
    (by simpa using shifted_floor_count_on_index_parity true true)
  let δ := min d d' / 2
  have hδ : 0 < δ := half_pos (lt_min hd hd')
  have hδd : δ < d := (half_lt_self (lt_min hd hd')).trans_le (min_le_left _ _)
  have hδd' : δ < d' := (half_lt_self (lt_min hd hd')).trans_le (min_le_right _ _)
  obtain ⟨κ, hκ, h⟩ := h δ hδ hδd
  obtain ⟨B, hB, N₀, h⟩ := h κ hκ le_rfl
  obtain ⟨N, hN, hN₀⟩ := ((hlarge δ hδ hδd' κ B hκ hB).and (eventually_ge_atTop N₀)).exists
  exact (not_lt_of_ge (h N hN₀)) (by simpa only [ite_true] using hN)

/-- The centered successor estimate restricted to odd natural indices is false. -/
theorem not_leaf_moment_nu_succ_odd :
    ¬ (type_of% @U1539.MomentNuSuccSplit.leaf_moment_nu_succ_odd) := by
  intro h
  obtain ⟨d, hd, h⟩ := h (5 / 4) (by norm_num) (by norm_num)
  obtain ⟨d', hd', hlarge⟩ := adjacent_centered_filter_exceeds true (fun n : ℕ => ¬ Even n)
    (by simpa using shifted_floor_count_on_index_parity true false)
  let δ := min d d' / 2
  have hδ : 0 < δ := half_pos (lt_min hd hd')
  have hδd : δ < d := (half_lt_self (lt_min hd hd')).trans_le (min_le_left _ _)
  have hδd' : δ < d' := (half_lt_self (lt_min hd hd')).trans_le (min_le_right _ _)
  obtain ⟨κ, hκ, h⟩ := h δ hδ hδd
  obtain ⟨B, hB, N₀, h⟩ := h κ hκ le_rfl
  obtain ⟨N, hN, hN₀⟩ := ((hlarge δ hδ hδd' κ B hκ hB).and (eventually_ge_atTop N₀)).exists
  exact (not_lt_of_ge (h N hN₀)) (by simpa only [ite_true] using hN)

/-- The pair of bounds obtained by splitting the successor estimate on the parity
of the natural index is inconsistent. -/
theorem not_both_succ_index_parities :
    ¬ ((type_of% @U1539.MomentNuSuccSplit.leaf_moment_nu_succ_even) ∧
       (type_of% @U1539.MomentNuSuccSplit.leaf_moment_nu_succ_odd)) :=
  fun h => not_leaf_moment_nu_succ_even h.1

/-- The assigned upper odd-floor localization has a strict large phase on its
own domain for all large scales, at gamma five fourths. -/
theorem high_j1_large_phase_antecedent (δ κ : ℝ) (hδ : 0 < δ)
    (hδsmall : δ < 1 / 12) (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℝ,
      a ∈ UpJ200.Decomp539a.oddDomain
        (F (5 / 4) N ^ (6 * δ)) (F (5 / 4) N) (calE (5 / 4) κ N) ∧
      (N : ℝ) * calE (5 / 4) κ N ^ (-(5 / 6 : ℝ)) <
        ‖Decomp553a.blockPhase (Decomp553d.indices_high_j1 (5 / 4) N)
          (fun n => F (5 / 4) n - (1 : ℤ)) (a - a)‖ := by
  classical
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hN
  have hF : Tendsto (fun N : ℕ => F (5 / 4) N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hlog)
  have hscale := (tendsto_rpow_atTop (by linarith : 0 < 1 - 12 * δ)).comp hF
  have hdecay := exp_sqrt_log_lt (κ * (5 / 6)) 1 (1 / 1000) (by positivity) one_pos (by norm_num)
  filter_upwards [shifted_floor_count false, hscale.eventually_gt_atTop 2,
    hlog.eventually_ge_atTop 1, hdecay, eventually_gt_atTop (0 : ℕ)]
    with N hcount hscaleN hlogN hdecayN hN0
  change 1 ≤ Real.log (N : ℝ) at hlogN
  let X := F (5 / 4) N
  let P := X ^ (6 * δ)
  let E := calE (5 / 4) κ N
  have hX0 : 0 < X := Real.exp_pos _
  have hX : 1 ≤ X := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hP : 1 ≤ P := Real.one_le_rpow hX (by positivity)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hκ.le (Real.rpow_nonneg (by linarith) _))
  have hEwin : 1 ≤ E ^ (2 / 3 : ℝ) := Real.one_le_rpow hE (by norm_num)
  let a : ℝ := 1 / (2 * P)
  have ha0 : 0 < a := by unfold a; positivity
  have ha : a ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hsmall : 2 * P ^ (2 : ℕ) < X := by
    change 2 < X ^ (1 - 12 * δ) at hscaleN
    have hprod : X ^ (1 - 12 * δ) * P ^ (2 : ℕ) = X := by
      unfold P
      rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_add hX0]
      push_cast
      rw [show 1 - 12 * δ + 6 * δ * 2 = 1 by ring, Real.rpow_one]
    exact (mul_lt_mul_of_pos_right hscaleN (by positivity)).trans_eq hprod
  have hPX : P / X < a := by
    apply (div_lt_div_iff₀ hX0 (by positivity : 0 < 2 * P)).mpr
    nlinarith
  refine ⟨a, ⟨?_, by constructor <;> linarith⟩, ?_⟩
  · rintro ⟨q, z, hq, hqP, _, hnear⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqa : a ≤ (q : ℝ) * a := le_mul_of_one_le_left ha0.le hq1
    have hqaHalf : (q : ℝ) * a ≤ 1 / 2 := by
      unfold a
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      change (q : ℝ) ≤ P at hqP
      linarith
    have hdist : a ≤ |(q : ℝ) * a - (z : ℝ)| := by
      rcases le_or_gt z 0 with hz | hz
      · have hz0 : (z : ℝ) ≤ 0 := by exact_mod_cast hz
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
    exact (not_lt_of_ge hdist) (hnear.trans_lt hPX)
  let M : ℕ := 3 * N / 4
  have hMN : M ≤ N := by dsimp [M]; omega
  have hlower : (N : ℝ) / (200 * Real.log N) ≤ ((N - M : ℕ) : ℝ) := by
    have hM : (4 : ℝ) * (M : ℝ) ≤ 3 * (N : ℝ) := by
      exact_mod_cast (show 4 * M ≤ 3 * N by dsimp [M]; omega)
    calc
      (N : ℝ) / (200 * Real.log N) ≤ (N : ℝ) / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hMN]; linarith
  have hset : Decomp553d.indices_high_j1 (5 / 4) N =
      (Ioc M N).filter (fun n => Odd (nu (5 / 4) n)) := by
    ext n
    have hpar : Even (nu (5 / 4) n + 1) ↔ Odd (nu (5 / 4) n) := by
      rw [Int.even_add_one, Int.not_even_iff_odd]
    simp only [Decomp553d.indices_high_j1, mem_filter, mem_Ioc, hpar, M]
    constructor
    · rintro ⟨⟨⟨hn, hN⟩, hp⟩, hm⟩
      exact ⟨⟨by omega, hN⟩, hp⟩
    · rintro ⟨⟨hm, hN⟩, hp⟩
      exact ⟨⟨⟨by omega, hN⟩, hp⟩, by omega⟩
  have hc : (N : ℝ) / (1000 * Real.log N) ≤ (Decomp553d.indices_high_j1 (5 / 4) N).card := by
    rw [hset]
    simpa only [Bool.false_eq_true, ite_false, add_zero] using hcount M hMN hlower
  have hrate : E ^ (-(5 / 6 : ℝ)) < 1 / (1000 * Real.log N) := by
    have he : E ^ (-(5 / 6 : ℝ)) =
        Real.exp (-(κ * (5 / 6)) * Real.log N ^ (1 / 2 : ℝ)) := by
      unfold E calE
      rw [← Real.exp_mul, show 3 - 2 * (5 / 4 : ℝ) = 1 / 2 by norm_num]
      congr 1
      ring
    rw [he]
    rw [one_mul] at hdecayN
    convert hdecayN using 1
    ring
  have hamplitude :
      ‖Decomp553a.blockPhase (Decomp553d.indices_high_j1 (5 / 4) N)
        (fun n => F (5 / 4) n - (1 : ℤ)) (a - a)‖ =
          (Decomp553d.indices_high_j1 (5 / 4) N).card := by
    simp [Decomp553a.blockPhase, eC, nsmul_eq_mul]
  rw [hamplitude]
  calc
    _ < (N : ℝ) * (1 / (1000 * Real.log N)) :=
      mul_lt_mul_of_pos_left hrate (by exact_mod_cast hN0)
    _ = (N : ℝ) / (1000 * Real.log N) := by ring
    _ ≤ _ := hc

end LeanLab.ExceptionalSet.CenteredMoment745

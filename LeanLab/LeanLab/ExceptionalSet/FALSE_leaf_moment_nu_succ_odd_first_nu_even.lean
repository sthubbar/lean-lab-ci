import LeanLab.ExceptionalSet.SPLIT_leaf_moment_nu_succ_odd_first
import LeanLab.ExceptionalSet.IndexParity745

/-!
Refutation of `leaf_moment_nu_succ_odd_first_nu_even`.

On the even indices whose floor value `nu (5/4) n` is even, the successor
frequency `nu (5/4) n + 1` is odd. Lemma 6 of Brüdern and Perelli (the proved
`U1539.lemma6`) makes the real part of `R1` at that odd frequency small on a
positive density of those indices, so the stated shortfall from `F N / 2` grows
like `N * F N ^ 2 / log N`, faster than any subexponential `calE` saving.
-/

namespace LeanLab.ExceptionalSet.U1539.MomentNuSuccSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

private theorem exp_sqrt_log_lt_pow_q8m3 (c D η : ℝ) (hc : 0 < c) (hD : 0 < D)
    (hη : 0 < η) (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, D * Real.exp (-c * Real.log N ^ (1 / 2 : ℝ)) <
      η / Real.log N ^ K := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hN
  have hlroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hl
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-(2 * (K : ℝ)))).bound
    (show 0 < η / (2 * D) by positivity)
  filter_upwards [hlroot.eventually hsmall, hl.eventually_gt_atTop 0,
    hl.eventually_ge_atTop 1] with N hNsmall hlog hlog1
  change 0 < Real.log (N : ℝ) at hlog
  have hlog1' : (1 : ℝ) ≤ Real.log (N : ℝ) := hlog1
  change ‖Real.exp (-c * Real.log N ^ (1 / 2 : ℝ))‖ ≤
    η / (2 * D) * ‖(Real.log N ^ (1 / 2 : ℝ)) ^ (-(2 * (K : ℝ)))‖ at hNsmall
  rw [← Real.rpow_mul hlog.le,
    show (1 / 2 : ℝ) * (-(2 * (K : ℝ))) = -(K : ℝ) by ring,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hNsmall
  have hnorm2 : 0 ≤ (Real.log N) ^ (-(K : ℝ)) := Real.rpow_nonneg hlog.le _
  rw [Real.norm_of_nonneg hnorm2] at hNsmall
  have hpowinv : (Real.log N) ^ (-(K : ℝ)) = ((Real.log N) ^ K)⁻¹ := by
    rw [Real.rpow_neg hlog.le, ← Real.rpow_natCast]
  rw [hpowinv] at hNsmall
  have hmul := mul_le_mul_of_nonneg_left hNsmall hD.le
  have hfinal : D * (η / (2 * D) * ((Real.log N) ^ K)⁻¹) =
      (η / Real.log N ^ K) / 2 := by
    field_simp
  rw [hfinal] at hmul
  exact lt_of_le_of_lt hmul (half_lt_self (by positivity))

private theorem floor_window_q8m3 :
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

private theorem floor_shift_parity_q8m3 (v : ℝ) (j : Bool) :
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

set_option maxHeartbeats 2000000 in
private theorem deficit_exceeds_q8m3 :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d →
      ∀ κ B : ℝ, 0 < κ → 0 < B →
        ∀ᶠ N : ℕ in atTop,
          B * (N : ℝ) * F (5 / 4) N ^ 2 * calE (5 / 4) κ N ^ (-(17 / 60 : ℝ)) <
            F (5 / 4) N * ((((((range (2 * N + 1)).filter
              (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N)).filter
              (fun n : ℕ => ¬ Even n)).filter
              (fun n : ℕ => Even (nu (5 / 4) n))).card : ℝ) * (F (5 / 4) N / 2) -
            ∑ n ∈ (((range (2 * N + 1)).filter
              (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N)).filter
              (fun n : ℕ => ¬ Even n)).filter
              (fun n : ℕ => Even (nu (5 / 4) n)),
              (R1 (F (5 / 4) N ^ (6 * δ)) (F (5 / 4) N) (nu (5 / 4) n + 1)).re) := by
  classical
  obtain ⟨d6, hd6, h6⟩ := U1539.lemma6 (5 / 4) (by norm_num) (by norm_num)
  let d := min d6 (1 / 12 : ℝ)
  have hd : 0 < d := lt_min hd6 (by norm_num)
  refine ⟨d, hd, fun δ hδ hδd κ B hκ hB => ?_⟩
  have hδ6 : δ < d6 := hδd.trans_le (min_le_left _ _)
  obtain ⟨κ6, B6, hκ6, N6, h6N⟩ := h6 δ hδ hδ6
  obtain ⟨σ, D, hσ, hD, hdisc⟩ := IndexParity745.parity_interval_discrepancy
    (5 / 4) (by norm_num) (by norm_num)
  let B6p : ℝ := max B6 0
  have hB6p : 0 ≤ B6p := le_max_right _ _
  have hB6le : B6 ≤ B6p := le_max_left _ _
  let Dp : ℝ := B6p + 1
  have hDp : 0 < Dp := by dsimp [Dp]; linarith
  have hdecayBad := exp_sqrt_log_lt_pow_q8m3 (κ6 / 12) Dp 1 (by positivity) hDp one_pos 6 (by norm_num)
  have hdecayT := exp_sqrt_log_lt_pow_q8m3 (κ6 / 8) Dp (1 / 4) (by positivity) hDp (by norm_num) 1 (by norm_num)
  have hdecayDisc := exp_sqrt_log_lt_pow_q8m3 σ D (1 / 3200) hσ hD (by norm_num) 1 (by norm_num)
  have hdecayTarget := exp_sqrt_log_lt_pow_q8m3 (κ * (17 / 60)) B (1 / 100000) (by positivity) hB
    (by norm_num) 1 (by norm_num)
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNt : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hFtop : Tendsto (fun N : ℕ => F (5 / 4) N) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hlogN)
  have hlog4bound := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show (0 : ℝ) < 1 / 100000 by norm_num)
  have hF8bound := hFtop.eventually_ge_atTop (max (2 * F (5 / 4) 8) 2)
  filter_upwards [eventually_ge_atTop N6, hdisc, floor_window_q8m3, hdecayBad, hdecayT,
    hdecayDisc, hdecayTarget, hlogN.eventually_ge_atTop 200, hNt.eventually hlog4bound,
    hF8bound, eventually_ge_atTop 16] with N hN6 hdiscN hwin hdB hdT hdD hdTarget
    hlogN200 hlog4N hF8N hN16
  obtain ⟨a, haLow, haN, haSize, haF⟩ := hwin
  let X := F (5 / 4) N
  let P := X ^ (6 * δ)
  let E6 := calE (5 / 4) κ6 N
  let Eκ := calE (5 / 4) κ N
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hlog200 : (200 : ℝ) ≤ Real.log (N : ℝ) := hlogN200
  have hlog4N' : (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) / 100000 := by
    have h := hlog4N
    change ‖Real.log (N : ℝ) ^ 4‖ ≤ (1 / 100000 : ℝ) * ‖(N : ℝ)‖ at h
    rw [Real.norm_of_nonneg (pow_nonneg hlogpos.le _),
      Real.norm_of_nonneg hN0.le] at h
    linarith
  have hXgt2 : 2 < X := by
    have hpow1 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ (5 / 4 : ℝ) :=
      Real.one_le_rpow hlog1 (by norm_num)
    have hExp : Real.exp (1 : ℝ) ≤ X := by
      dsimp only [X, F]
      exact Real.exp_le_exp.mpr hpow1
    linarith [Real.exp_one_gt_d9]
  have hX2 : 2 ≤ X := le_of_lt hXgt2
  have hXpos : 0 < X := by linarith [hX2]
  have hlogXeq : Real.log X = Real.log (N : ℝ) ^ (5 / 4 : ℝ) := by
    dsimp only [X, F]
    exact Real.log_exp _
  have hlogXle : Real.log X ≤ Real.log (N : ℝ) ^ 2 := by
    rw [hlogXeq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith [hX2])
  have hE6neg (r : ℝ) : E6 ^ (-r) = Real.exp (-(κ6 * r) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) := by
    dsimp only [E6, calE]
    rw [← Real.exp_mul]
    congr 1
    norm_num
    ring
  have hEκneg : Eκ ^ (-(17 / 60 : ℝ)) =
      Real.exp (-(κ * (17 / 60)) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) := by
    dsimp only [Eκ, calE]
    rw [← Real.exp_mul]
    congr 1
    norm_num
    ring
  -- the value window set S and its cardinality lower bound
  let S : Finset ℕ := (((range (2 * N + 1)).filter
      (fun n : ℕ => F (5 / 4) N / 2 < F (5 / 4) n ∧ F (5 / 4) n ≤ F (5 / 4) N)).filter
      (fun n : ℕ => ¬ Even n)).filter (fun n : ℕ => Even (nu (5 / 4) n))
  let sI : Finset ℕ := (Ioc a N).filter (fun n : ℕ => ¬ Even n)
  let S0 : Finset ℕ := sI.filter (fun n : ℕ => Even (nu (5 / 4) n))
  have hS0sub : S0 ⊆ S := by
    intro n hn
    obtain ⟨hsI, hEvenNu⟩ := mem_filter.mp hn
    obtain ⟨hI, hEven⟩ := mem_filter.mp hsI
    have hrange : n ∈ range (2 * N + 1) := by
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
      exact mem_range.mpr (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hrange, haF n hI⟩, hEven⟩, hEvenNu⟩
  have hS0eq : sI.filter (fun n : ℕ => 0 ≤ Int.fract (F (5 / 4) n / 2) ∧
      Int.fract (F (5 / 4) n / 2) < 1 / 2) = S0 := by
    apply Finset.filter_congr
    intro n _
    have hhalf : F (5 / 4) n / 2 = (1 / 2 : ℝ) * F (5 / 4) n := by ring
    constructor
    · intro h
      rw [hhalf] at h
      have hspec : (0 : ℝ) ≤ Int.fract ((1 / 2 : ℝ) * F (5 / 4) n) ∧
          Int.fract ((1 / 2 : ℝ) * F (5 / 4) n) < 1 / 2 ↔
          Odd (⌊F (5 / 4) n⌋ + 1) := by
        simpa using floor_shift_parity_q8m3 (F (5 / 4) n) true
      have hodd : Odd (⌊F (5 / 4) n⌋ + 1) := hspec.mp h
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k, ?_⟩
      change ⌊F (5 / 4) n⌋ = k + k
      omega
    · intro hEven
      obtain ⟨k, hk⟩ := hEven
      have hk' : ⌊F (5 / 4) n⌋ = k + k := by simpa [nu] using hk
      have hodd : Odd (⌊F (5 / 4) n⌋ + 1) := ⟨k, by omega⟩
      have hspec : (0 : ℝ) ≤ Int.fract ((1 / 2 : ℝ) * F (5 / 4) n) ∧
          Int.fract ((1 / 2 : ℝ) * F (5 / 4) n) < 1 / 2 ↔
          Odd (⌊F (5 / 4) n⌋ + 1) := by
        simpa using floor_shift_parity_q8m3 (F (5 / 4) n) true
      have h := hspec.mpr hodd
      simpa [hhalf] using h
  have hsIcard : (N : ℝ) / (800 * Real.log N) ≤ (sI.card : ℝ) := by
    have hc := IndexParity745.card_index_parity a N false
    have hcR : (((N - a) / 2 : ℕ) : ℝ) ≤ (sI.card : ℝ) := by exact_mod_cast hc
    have hsub : ((N - a : ℕ) : ℝ) / 2 - 1 / 2 ≤ (((N - a) / 2 : ℕ) : ℝ) := by
      have hnat : 2 * ((N - a) / 2) + 1 ≥ N - a := by omega
      have hcast : (2 : ℝ) * (((N - a) / 2 : ℕ) : ℝ) + 1 ≥ ((N - a : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hNlog : (N : ℝ) / (200 * Real.log N) ≥ 2 := by
      change (2 : ℝ) ≤ (N : ℝ) / (200 * Real.log N)
      rw [le_div_iff₀ (by positivity)]
      have hlog3 : (400 : ℝ) ≤ (Real.log N) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hlog200 3
        norm_num at h
        linarith
      have hid : (Real.log N) ^ 4 = (Real.log N) ^ 3 * Real.log N := by ring
      have hpos3 : 0 ≤ (Real.log N) ^ 3 := pow_nonneg hlogpos.le 3
      nlinarith [hlog4N', hlog3, hlogpos, hid, hpos3]
    have hna2 : (2 : ℝ) ≤ ((N - a : ℕ) : ℝ) := le_trans hNlog haSize
    have hna4 : ((N - a : ℕ) : ℝ) / 4 ≤ ((N - a : ℕ) : ℝ) / 2 - 1 / 2 := by
      linarith [hna2]
    have hnaN : (N : ℝ) / (800 * Real.log N) ≤ ((N - a : ℕ) : ℝ) / 4 := by
      have h := mul_le_mul_of_nonneg_right haSize (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have e1 : ((N : ℝ) / (200 * Real.log N)) * (1 / 4) = (N : ℝ) / (800 * Real.log N) := by
        field_simp
        ring
      have e2 : (((N - a : ℕ) : ℝ)) * (1 / 4) = ((N - a : ℕ) : ℝ) / 4 := by ring
      linarith [h, e1, e2]
    linarith
  have hdisc' : |(S0.card : ℝ) - (1 / 2 : ℝ) * (sI.card : ℝ)| ≤
      D * (N : ℝ) / calE (5 / 4) σ N := by
    have h := hdiscN a haN false 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Bool.false_eq_true, ite_false, sub_zero, sI, hS0eq] using h
  have hEσ : calE (5 / 4) σ N = Real.exp (σ * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) := by
    dsimp only [calE]
    congr 1
    norm_num
  have hDerr : D * (N : ℝ) / calE (5 / 4) σ N ≤ (N : ℝ) / (3200 * Real.log N) := by
    rw [hEσ, div_eq_mul_inv, ← Real.exp_neg]
    have hmul : D * (N : ℝ) * Real.exp (-(σ * Real.log (N : ℝ) ^ (1 / 2 : ℝ))) =
        (N : ℝ) * (D * Real.exp (-σ * Real.log (N : ℝ) ^ (1 / 2 : ℝ))) := by ring
    rw [hmul]
    have hd' : D * Real.exp (-σ * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        1 / (3200 * Real.log (N : ℝ)) := by
      have hle : D * Real.exp (-σ * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) ≤
          (1 / 3200) / Real.log N ^ 1 := le_of_lt hdD
      rw [pow_one] at hle
      have heq : (1 / 3200 : ℝ) / Real.log N = 1 / (3200 * Real.log N) := by
        field_simp
      rwa [heq] at hle
    calc (N : ℝ) * (D * Real.exp (-σ * Real.log (N : ℝ) ^ (1 / 2 : ℝ)))
        ≤ (N : ℝ) * (1 / (3200 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hd' hN0.le
      _ = (N : ℝ) / (3200 * Real.log N) := by ring
  have hS0card : (N : ℝ) / (3200 * Real.log N) ≤ (S0.card : ℝ) := by
    have hlow := (abs_le.mp hdisc').1
    have hhalf : (1 / 2 : ℝ) * (sI.card : ℝ) ≥ (N : ℝ) / (1600 * Real.log N) := by
      have := mul_le_mul_of_nonneg_left hsIcard (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [show (1 / 2 : ℝ) * ((N : ℝ) / (800 * Real.log N)) =
        (N : ℝ) / (1600 * Real.log N) by ring]
    have heq : (N : ℝ) / (1600 * Real.log N) - (N : ℝ) / (3200 * Real.log N) =
        (N : ℝ) / (3200 * Real.log N) := by field_simp; ring
    linarith only [hlow, hhalf, hDerr, heq]
  -- boundary of the value window
  let Bnd : Finset ℕ := S.filter (fun n : ℕ => ¬ F (5 / 4) N / 2 < (nu (5 / 4) n : ℝ))
  let Wf : Finset ℕ := window (5 / 4) N
  have hSWfBnd : S ⊆ Wf ∪ Bnd := by
    intro n hn
    obtain ⟨hnOut, hEvenNu⟩ := mem_filter.mp hn
    obtain ⟨hnMid, hEven⟩ := mem_filter.mp hnOut
    obtain ⟨hnR, hFlo, hFhi⟩ := mem_filter.mp hnMid
    have hnN : n ≤ N := by
      by_contra hgt
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
      have h8N : (8 : ℝ) ≤ N := by exact_mod_cast (show 8 ≤ N by omega)
      have hgr := LeanLab.ExceptionalSet.UpJ200.Decomp371a.F_growth (5 / 4)
        (N : ℝ) (n : ℝ) (by norm_num) h8N hNn
      have hpos : (0 : ℝ) < (5 / 4 : ℝ) * ((n : ℝ) - (N : ℝ)) := by
        have : (N : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : N + 1 ≤ n)
        nlinarith
      have hlt : F (5 / 4) N < F (5 / 4) n := by linarith
      exact (not_lt_of_ge hFhi) hlt
    have hnu_le : (nu (5 / 4) n : ℝ) ≤ X := by
      have h1 : (nu (5 / 4) n : ℝ) ≤ F (5 / 4) n := Int.floor_le _
      have h2 : F (5 / 4) n ≤ X := hFhi
      linarith
    by_cases hhalf : F (5 / 4) N / 2 < (nu (5 / 4) n : ℝ)
    · apply mem_union_left
      exact mem_filter.mpr ⟨hnR, hhalf, hnu_le⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hn, hhalf⟩
  have hBcard : Bnd.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨haS, haNot⟩ := mem_filter.mp ha
    obtain ⟨hbS, hbNot⟩ := mem_filter.mp hb
    have haNu : (nu (5 / 4) a : ℝ) ≤ F (5 / 4) N / 2 := le_of_not_gt haNot
    have hbNu : (nu (5 / 4) b : ℝ) ≤ F (5 / 4) N / 2 := le_of_not_gt hbNot
    obtain ⟨haOut, _⟩ := mem_filter.mp haS
    obtain ⟨haMid, haEven⟩ := mem_filter.mp haOut
    obtain ⟨haR, haFlo, haFhi⟩ := mem_filter.mp haMid
    obtain ⟨hbOut, _⟩ := mem_filter.mp hbS
    obtain ⟨hbMid, hbEven⟩ := mem_filter.mp hbOut
    obtain ⟨hbR, hbFlo, hbFhi⟩ := mem_filter.mp hbMid
    have ha_lt : F (5 / 4) a < F (5 / 4) N / 2 + 1 := by
      have hlt := Int.lt_floor_add_one (F (5 / 4) a)
      change F (5 / 4) a < (nu (5 / 4) a : ℝ) + 1 at hlt
      linarith
    have hb_lt : F (5 / 4) b < F (5 / 4) N / 2 + 1 := by
      have hlt := Int.lt_floor_add_one (F (5 / 4) b)
      change F (5 / 4) b < (nu (5 / 4) b : ℝ) + 1 at hlt
      linarith
    have ha1 : 1 ≤ a := by
      by_contra h0
      have haz : a = 0 := by omega
      subst haz
      have := haFlo
      simp only [Nat.cast_zero] at this
      simp [F] at this
      have hXgt2' : (2 : ℝ) < Real.exp (Real.log (N : ℝ) ^ (5 / 4 : ℝ)) := by
        simpa [X, F] using hXgt2
      linarith [hXgt2']
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hbz : b = 0 := by omega
      subst hbz
      have := hbFlo
      simp only [Nat.cast_zero] at this
      simp [F] at this
      have hXgt2' : (2 : ℝ) < Real.exp (Real.log (N : ℝ) ^ (5 / 4 : ℝ)) := by
        simpa [X, F] using hXgt2
      linarith [hXgt2']
    have ha8 : 8 ≤ a := by
      by_contra hlt8
      have hle8 : a ≤ 8 := by omega
      have hFa8 : F (5 / 4) a ≤ F (5 / 4) 8 :=
        LeanLab.ExceptionalSet.BrudernPerelli1998.F_mono (by norm_num) ha1 hle8
      have hF8half : F (5 / 4) 8 ≤ F (5 / 4) N / 2 := by
        have := (max_le_iff.mp hF8N).1
        linarith
      linarith [haFlo, hFa8, hF8half]
    have hb8 : 8 ≤ b := by
      by_contra hlt8
      have hle8 : b ≤ 8 := by omega
      have hFb8 : F (5 / 4) b ≤ F (5 / 4) 8 :=
        LeanLab.ExceptionalSet.BrudernPerelli1998.F_mono (by norm_num) hb1 hle8
      have hF8half : F (5 / 4) 8 ≤ F (5 / 4) N / 2 := by
        have := (max_le_iff.mp hF8N).1
        linarith
      linarith [hbFlo, hFb8, hF8half]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hgr := LeanLab.ExceptionalSet.UpJ200.Decomp371a.F_growth (5 / 4)
        (a : ℝ) (b : ℝ) (by norm_num) (by exact_mod_cast ha8) (by exact_mod_cast hlt.le)
      have hbstep0 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
      have hbstep : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
      have hgt1 : (1 : ℝ) < F (5 / 4) b - F (5 / 4) a := by nlinarith
      linarith [haFlo, hb_lt]
    · exact heq
    · have hgr := LeanLab.ExceptionalSet.UpJ200.Decomp371a.F_growth (5 / 4)
        (b : ℝ) (a : ℝ) (by norm_num) (by exact_mod_cast hb8) (by exact_mod_cast hgt.le)
      have hbstep0 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
      have hast : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by linarith
      have hgt1 : (1 : ℝ) < F (5 / 4) a - F (5 / 4) b := by nlinarith
      linarith [hbFlo, ha_lt]
  -- bad indices inside the value window
  let badW : Finset ℕ := (Wf.filter (fun n : ℕ => Even (nu (5 / 4) n))).filter
    (fun n : ℕ => B6p * X * E6 ^ (-(1 / 8 : ℝ)) <
      ‖R1 P X (nu (5 / 4) n + 1)‖)
  let bad6 : Finset ℕ := (Icc ((N + 1) / 2) N).filter
    (fun n : ℕ => B6 * X * E6 ^ (-(1 / 8 : ℝ)) <
      ‖R1 P X (nuOdd (5 / 4) n)‖)
  have hbadWsub : badW ⊆ bad6 := by
    intro n hn
    obtain ⟨hWfEven, hnorm⟩ := mem_filter.mp hn
    obtain ⟨hWf, hEvenNu⟩ := mem_filter.mp hWfEven
    have hIoc := LeanLab.ExceptionalSet.UpJ200.Decomp371a.window_subset_Ioc
      (5 / 4) (by norm_num) N hN16 hWf
    have hIcc : n ∈ Icc ((N + 1) / 2) N := by
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
      exact mem_Icc.mpr ⟨by omega, hhi⟩
    have hnuOddEq : nuOdd (5 / 4) n = nu (5 / 4) n + 1 := by
      have hno : ¬ Odd (nu (5 / 4) n) := by
        rintro ⟨k, hk⟩; obtain ⟨l, hl⟩ := hEvenNu; omega
      simp [nuOdd, hno]
    have hthr : B6 * X * E6 ^ (-(1 / 8 : ℝ)) ≤ B6p * X * E6 ^ (-(1 / 8 : ℝ)) := by
      have hE : 0 ≤ E6 ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_nonneg (Real.exp_pos _).le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB6le hXpos.le) hE
    refine mem_filter.mpr ⟨hIcc, ?_⟩
    rw [hnuOddEq]
    exact lt_of_le_of_lt hthr hnorm
  have hbadWcard : (badW.card : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 := by
    calc
      (badW.card : ℝ) ≤ (bad6.card : ℝ) := Nat.cast_le.mpr (card_le_card hbadWsub)
      _ ≤ B6 * (N : ℝ) * E6 ^ (-(1 / 12 : ℝ)) := h6N N hN6
      _ ≤ B6p * (N : ℝ) * E6 ^ (-(1 / 12 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB6le hN0.le)
          (Real.rpow_nonneg (Real.exp_pos _).le _)
      _ = B6p * (N : ℝ) * Real.exp (-(κ6 / 12) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hE6neg (1 / 12)]
        congr 2
        ring
      _ ≤ Dp * (N : ℝ) * Real.exp (-(κ6 / 12) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) := by
        have hE : 0 ≤ Real.exp (-(κ6 / 12) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) :=
          (Real.exp_pos _).le
        have hle : B6p ≤ Dp := by dsimp [Dp]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hN0.le) hE
      _ = (N : ℝ) * (Dp * Real.exp (-(κ6 / 12) * Real.log (N : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ ≤ (N : ℝ) * (1 / (Real.log N) ^ 6) :=
        mul_le_mul_of_nonneg_left hdB.le hN0.le
      _ = (N : ℝ) / (Real.log N) ^ 6 := by ring
  -- split the target set into good and bad points
  let pbad : ℕ → Prop := fun n : ℕ =>
    B6p * X * E6 ^ (-(1 / 8 : ℝ)) < ‖R1 P X (nu (5 / 4) n + 1)‖
  let goodS : Finset ℕ := S.filter (fun n : ℕ => ¬ pbad n)
  let badS : Finset ℕ := S.filter (fun n : ℕ => pbad n)
  have hbadSsub : badS ⊆ badW ∪ Bnd := by
    intro n hn
    obtain ⟨hnS, hp⟩ := mem_filter.mp hn
    have hnOut := mem_filter.mp hnS
    have hEvenNu := hnOut.2
    rcases mem_union.mp (hSWfBnd hnS) with hW | hB
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hW, hEvenNu⟩, hp⟩
    · exact mem_union_right _ hB
  have hbadScard : (badS.card : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 + 1 := by
    have hnat := (card_le_card hbadSsub).trans (card_union_le badW Bnd)
    have hreal : (badS.card : ℝ) ≤ (badW.card : ℝ) + (Bnd.card : ℝ) := by
      exact_mod_cast hnat
    have hB1 : (Bnd.card : ℝ) ≤ 1 := by
      exact_mod_cast hBcard
    linarith [hbadWcard, hreal, hB1]
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun n : ℕ => pbad n)
  have hgoodCard : (N : ℝ) / (6400 * Real.log N) ≤ (goodS.card : ℝ) := by
    have hScard : (S.card : ℝ) ≥ (S0.card : ℝ) := by
      exact_mod_cast card_le_card hS0sub
    have hsum : (goodS.card : ℝ) + (badS.card : ℝ) = (S.card : ℝ) := by
      have h := hpart
      rw [add_comm] at h
      exact_mod_cast h
    have hlog3big : (25600 : ℝ) ≤ (Real.log N) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hlog200 3
      norm_num at h
      linarith
    have hneg1 : (N : ℝ) / (Real.log N) ^ 6 ≤ (N : ℝ) / (25600 * Real.log N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlog6 : (Real.log N) ^ 6 = (Real.log N) ^ 4 * (Real.log N) ^ 2 := by ring
      have h1 : (25600 : ℝ) * Real.log N ≤ (Real.log N) ^ 6 := by
        have hmul := mul_le_mul_of_nonneg_right hlog3big hlogpos.le
        have hL1 : (1 : ℝ) ≤ Real.log N := by linarith
        have h2 : (1 : ℝ) ≤ (Real.log N) ^ 2 := by
          have := mul_le_mul hL1 hL1 zero_le_one (le_trans zero_le_one hL1)
          simpa [pow_two] using this
        have h4 : 0 ≤ (Real.log N) ^ 4 := pow_nonneg hlogpos.le 4
        have h46 : (Real.log N) ^ 4 ≤ (Real.log N) ^ 6 := by
          rw [hlog6]
          exact le_mul_of_one_le_right h4 h2
        have h14 : (25600 : ℝ) * Real.log N ≤ (Real.log N) ^ 4 := by
          calc (25600 : ℝ) * Real.log N ≤ (Real.log N) ^ 3 * Real.log N := hmul
            _ = (Real.log N) ^ 4 := by ring
        exact h14.trans h46
      exact mul_le_mul_of_nonneg_left h1 hN0.le
    have hneg2 : (1 : ℝ) ≤ (N : ℝ) / (25600 * Real.log N) := by
      rw [le_div_iff₀ (by positivity)]
      rw [one_mul]
      have hmul := mul_le_mul_of_nonneg_right hlog3big hlogpos.le
      have hlog4le : (25600 : ℝ) * Real.log N ≤ (Real.log N) ^ 4 := by
        calc (25600 : ℝ) * Real.log N ≤ (Real.log N) ^ 3 * Real.log N := hmul
          _ = (Real.log N) ^ 4 := by ring
      have hN100000 : (Real.log N) ^ 4 ≤ (N : ℝ) / 100000 := hlog4N'
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := hN0.le
      calc (25600 : ℝ) * Real.log N ≤ (Real.log N) ^ 4 := hlog4le
        _ ≤ (N : ℝ) / 100000 := hN100000
        _ ≤ (N : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]
          linarith
    have hnegTot : (N : ℝ) / (Real.log N) ^ 6 + 1 ≤ (N : ℝ) / (12800 * Real.log N) := by
      calc (N : ℝ) / (Real.log N) ^ 6 + 1
          ≤ (N : ℝ) / (25600 * Real.log N) + (N : ℝ) / (25600 * Real.log N) :=
            add_le_add hneg1 hneg2
        _ = (N : ℝ) / (12800 * Real.log N) := by field_simp; ring
    have hS_ge : (N : ℝ) / (3200 * Real.log N) ≤ (S.card : ℝ) := le_trans hS0card hScard
    have hbad_le : (badS.card : ℝ) ≤ (N : ℝ) / (12800 * Real.log N) := le_trans hbadScard hnegTot
    have hfinal : (N : ℝ) / (3200 * Real.log N) - (N : ℝ) / (12800 * Real.log N) =
        (3 * (N : ℝ)) / (12800 * Real.log N) := by ring
    have h3 : (3 * (N : ℝ)) / (12800 * Real.log N) ≥ (N : ℝ) / (6400 * Real.log N) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hN0]
    linarith [hsum, hS_ge, hbad_le, hfinal, h3]
  -- bounds on the shortfall at good and bad indices
  have hthrX : B6p * X * E6 ^ (-(1 / 8 : ℝ)) ≤ X / 4 := by
    have hEeq : E6 ^ (-(1 / 8 : ℝ)) =
        Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ)) := by
      rw [hE6neg (1 / 8)]
      congr 2
      ring
    rw [hEeq]
    have h1 : B6p * Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ)) ≤
        Dp * Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by dsimp [Dp]; linarith) (Real.exp_pos _).le
    have h2 : Dp * Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ)) ≤
        (1 / 4) / Real.log N ^ 1 := le_of_lt hdT
    have h3 : (1 / 4) / Real.log N ^ 1 ≤ (1 / 4 : ℝ) := by
      rw [pow_one, div_le_iff₀ hlogpos]
      nlinarith [hlogpos]
    have hsmall : B6p * Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ)) ≤ (1 / 4 : ℝ) :=
      le_trans (le_trans h1 h2) h3
    calc B6p * X * Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ))
        = X * (B6p * Real.exp (-(κ6 / 8) * Real.log N ^ (1 / 2 : ℝ))) := by ring
      _ ≤ X * (1 / 4) := mul_le_mul_of_nonneg_left hsmall hXpos.le
      _ = X / 4 := by ring
  have htriv : ∀ m : ℤ, ‖R1 P X m‖ ≤ 2 * X * Real.log X := fun m =>
    LeanLab.ExceptionalSet.U1539.leaf_R1_trivial_bound_of_leaves P X hX2 m
  let fshort : ℕ → ℝ := fun n => X / 2 - (R1 P X (nu (5 / 4) n + 1)).re
  have hgoodTerm : ∀ n ∈ goodS, X / 4 ≤ fshort n := by
    intro n hn
    obtain ⟨hnS, hnot⟩ := mem_filter.mp hn
    have hle : ‖R1 P X (nu (5 / 4) n + 1)‖ ≤ B6p * X * E6 ^ (-(1 / 8 : ℝ)) :=
      le_of_not_gt hnot
    have hre : (R1 P X (nu (5 / 4) n + 1)).re ≤ X / 4 := by
      have h1 : (R1 P X (nu (5 / 4) n + 1)).re ≤ ‖R1 P X (nu (5 / 4) n + 1)‖ :=
        Complex.re_le_norm _
      linarith [hle, hthrX, h1]
    dsimp only [fshort]
    linarith [hre]
  have hbadTerm : ∀ n ∈ badS, -(2 * X * Real.log X) ≤ fshort n := by
    intro n hn
    have hnorm := htriv (nu (5 / 4) n + 1)
    have hre : (R1 P X (nu (5 / 4) n + 1)).re ≤ ‖R1 P X (nu (5 / 4) n + 1)‖ :=
      Complex.re_le_norm _
    dsimp only [fshort]
    linarith [hXpos, hnorm, hre]
  have hsumSplit : ∑ n ∈ S, fshort n =
      ∑ n ∈ goodS, fshort n + ∑ n ∈ badS, fshort n := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => pbad n) fshort
    have hgood : S.filter (fun n : ℕ => ¬ pbad n) = goodS := rfl
    have hbad : S.filter (fun n : ℕ => pbad n) = badS := rfl
    rw [hgood, hbad] at h
    rw [add_comm] at h
    exact h.symm
  have hsumLower : (N : ℝ) * X / (51200 * Real.log N) ≤ ∑ n ∈ S, fshort n := by
    have hg : ∑ n ∈ goodS, fshort n ≥ (goodS.card : ℝ) * (X / 4) := by
      calc ∑ n ∈ goodS, fshort n ≥ ∑ _n ∈ goodS, (X / 4) :=
            Finset.sum_le_sum hgoodTerm
        _ = (goodS.card : ℝ) * (X / 4) := by simp [nsmul_eq_mul]
    have hb : ∑ n ∈ badS, fshort n ≥ -((badS.card : ℝ) * (2 * X * Real.log X)) := by
      have := Finset.sum_le_sum hbadTerm
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have hgoodMain : (goodS.card : ℝ) * (X / 4) ≥ (N : ℝ) * X / (25600 * Real.log N) := by
      have hmul := mul_le_mul_of_nonneg_right hgoodCard (by positivity : (0 : ℝ) ≤ X / 4)
      calc (goodS.card : ℝ) * (X / 4) ≥ ((N : ℝ) / (6400 * Real.log N)) * (X / 4) := hmul
        _ = (N : ℝ) * X / (25600 * Real.log N) := by ring
    have hbadMain : ((badS.card : ℝ) * (2 * X * Real.log X)) ≤
        (N : ℝ) * X / (51200 * Real.log N) := by
      have hXle : Real.log X ≤ (Real.log N) ^ 2 := hlogXle
      have hlog3 : (204800 : ℝ) ≤ (Real.log N) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hlog200 3
        norm_num at h
        linarith
      have hterm1 : 2 * (N : ℝ) * X * (Real.log N) ^ 2 / (Real.log N) ^ 6 ≤
          (N : ℝ) * X / (102400 * Real.log N) := by
        have heq : 2 * (N : ℝ) * X * (Real.log N) ^ 2 / (Real.log N) ^ 6 =
            2 * (N : ℝ) * X / (Real.log N) ^ 4 := by
          field_simp
        rw [heq]
        rw [div_le_div_iff₀ (pow_pos hlogpos 4) (mul_pos (by norm_num) hlogpos)]
        have hmul := mul_le_mul_of_nonneg_right hlog3 hlogpos.le
        have hlog4 : (204800 : ℝ) * Real.log N ≤ (Real.log N) ^ 4 := by
          calc (204800 : ℝ) * Real.log N ≤ (Real.log N) ^ 3 * Real.log N := hmul
            _ = (Real.log N) ^ 4 := by ring
        have hmul2 := mul_le_mul_of_nonneg_left hlog4 (mul_nonneg hN0.le hXpos.le)
        ring_nf at hmul2 ⊢
        exact hmul2
      have hNbig3 : (204800 : ℝ) * (Real.log N) ^ 3 ≤ (N : ℝ) := by
        have hid : (Real.log N) ^ 4 = (Real.log N) ^ 3 * Real.log N := by ring
        have hlog3pos : 0 ≤ (Real.log N) ^ 3 := pow_nonneg hlogpos.le 3
        nlinarith [hlog4N', hid, hlog200, hlog3pos]
      have hterm2 : 2 * X * (Real.log N) ^ 2 ≤ (N : ℝ) * X / (102400 * Real.log N) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hlogpos)]
        have hmul3 := mul_le_mul_of_nonneg_left hNbig3 hXpos.le
        ring_nf at hmul3 ⊢
        exact hmul3
      have hstep : ((N : ℝ) / (Real.log N) ^ 6 + 1) * (2 * X * Real.log X) ≤
          ((N : ℝ) / (Real.log N) ^ 6 + 1) * (2 * X * (Real.log N) ^ 2) := by
        gcongr
      have hsplit : ((N : ℝ) / (Real.log N) ^ 6 + 1) * (2 * X * (Real.log N) ^ 2) =
          2 * (N : ℝ) * X * (Real.log N) ^ 2 / (Real.log N) ^ 6 +
            2 * X * (Real.log N) ^ 2 := by
        ring_nf
      calc ((badS.card : ℝ) * (2 * X * Real.log X))
          ≤ ((N : ℝ) / (Real.log N) ^ 6 + 1) * (2 * X * Real.log X) :=
            mul_le_mul_of_nonneg_right hbadScard (by positivity)
        _ ≤ ((N : ℝ) / (Real.log N) ^ 6 + 1) * (2 * X * (Real.log N) ^ 2) := hstep
        _ = 2 * (N : ℝ) * X * (Real.log N) ^ 2 / (Real.log N) ^ 6 +
            2 * X * (Real.log N) ^ 2 := hsplit
        _ ≤ (N : ℝ) * X / (102400 * Real.log N) +
            (N : ℝ) * X / (102400 * Real.log N) := add_le_add hterm1 hterm2
        _ = (N : ℝ) * X / (51200 * Real.log N) := by field_simp; ring
    have hg2 : ∑ n ∈ goodS, fshort n ≥ (N : ℝ) * X / (25600 * Real.log N) :=
      le_trans hgoodMain hg
    have hb2 : ∑ n ∈ badS, fshort n ≥ -((N : ℝ) * X / (51200 * Real.log N)) :=
      le_trans (neg_le_neg hbadMain) hb
    have hcombine : ∑ n ∈ S, fshort n ≥
        (N : ℝ) * X / (25600 * Real.log N) - (N : ℝ) * X / (51200 * Real.log N) := by
      calc ∑ n ∈ S, fshort n = ∑ n ∈ goodS, fshort n + ∑ n ∈ badS, fshort n := hsumSplit
        _ ≥ (N : ℝ) * X / (25600 * Real.log N) +
            -((N : ℝ) * X / (51200 * Real.log N)) := add_le_add hg2 hb2
        _ = (N : ℝ) * X / (25600 * Real.log N) -
            (N : ℝ) * X / (51200 * Real.log N) := by ring
    have heq : (N : ℝ) * X / (25600 * Real.log N) - (N : ℝ) * X / (51200 * Real.log N) =
        (N : ℝ) * X / (51200 * Real.log N) := by field_simp; ring
    rw [heq] at hcombine
    exact hcombine
  -- compare with the target right-hand side
  have htargetsmall : B * Eκ ^ (-(17 / 60 : ℝ)) < 1 / (51200 * Real.log N) := by
    rw [hEκneg]
    have hd := hdTarget
    have hd' : B * Real.exp (-(κ * (17 / 60)) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) <
        1 / (100000 * Real.log N) := by
      simpa [pow_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd
    have hfrac : (1 / 100000 : ℝ) / Real.log N ≤ 1 / (51200 * Real.log N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hlogpos]
    have hd2 : B * Real.exp (-(κ * (17 / 60)) * Real.log (N : ℝ) ^ (1 / 2 : ℝ)) <
        (1 / 100000 : ℝ) / Real.log N := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd
    exact lt_of_lt_of_le hd2 hfrac
  calc B * (N : ℝ) * X ^ 2 * Eκ ^ (-(17 / 60 : ℝ))
      = (B * Eκ ^ (-(17 / 60 : ℝ))) * ((N : ℝ) * X ^ 2) := by ring
    _ < (1 / (51200 * Real.log N)) * ((N : ℝ) * X ^ 2) :=
      mul_lt_mul_of_pos_right htargetsmall (mul_pos hN0 (pow_pos hXpos 2))
    _ = ((N : ℝ) * X / (51200 * Real.log N)) * X := by ring
    _ ≤ (∑ n ∈ S, fshort n) * X :=
      mul_le_mul_of_nonneg_right hsumLower hXpos.le
    _ = X * (∑ n ∈ S, fshort n) := by ring
    _ = X * ((((S.card : ℝ) * (X / 2)) - ∑ n ∈ S,
        (R1 P X (nu (5 / 4) n + 1)).re)) := by
      congr 1
      dsimp only [fshort]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

theorem not_leaf_moment_nu_succ_odd_first_nu_even :
    ¬ (type_of% @leaf_moment_nu_succ_odd_first_nu_even) := by
  intro h
  have h1 : (1 : ℝ) < 5 / 4 := by norm_num
  have h2 : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨d0, hd0, h0⟩ := h (5 / 4) h1 h2
  obtain ⟨d, hd, hD⟩ := deficit_exceeds_q8m3
  let δ := min d d0 / 2
  have hδ : 0 < δ := half_pos (lt_min hd hd0)
  have hδd : δ < d := (half_lt_self (lt_min hd hd0)).trans_le (min_le_left _ _)
  have hδd0 : δ < d0 := (half_lt_self (lt_min hd hd0)).trans_le (min_le_right _ _)
  obtain ⟨κ0, hκ0, hκ⟩ := h0 δ hδ hδd0
  obtain ⟨B, hB, N0, hN⟩ := hκ κ0 hκ0 le_rfl
  have hev := (hD δ hδ hδd κ0 B hκ0 hB).and (eventually_ge_atTop N0)
  obtain ⟨N, hNlt, hNN0⟩ := hev.exists
  exact (not_lt_of_ge (hN N hNN0)) hNlt

end LeanLab.ExceptionalSet.U1539.MomentNuSuccSplit

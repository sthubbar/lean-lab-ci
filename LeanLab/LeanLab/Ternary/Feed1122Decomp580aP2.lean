/-
Split of `prop52_finset`, burst-20261122 session S144.
Helfgott, The ternary Goldbach conjecture is true, arXiv 1312.7748v2, Proposition 5.2,
proof on pages 34 and 35. The proof has two stages:
* display (5.6) together with [Bom74, Thm. 7A] bounds the integral over the major arcs by
  the maximal quotient of `G_q` values times a sum over the Farey arcs of level `Q` and `2Q`;
* the Farey arcs of half width `δ₀Q/2qx` for odd `q ≤ Q` and `δ₀Q/qx` for even `q ≤ 2Q`
  do not overlap, so that sum is at most `∫_{R/Z} |S|² = Σ |a_n|²`.
The glue `prop52_finset_of_leaves` is sorry free.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp580a
import LeanLab.Ternary.CharDecomp580a

namespace LeanLab.Ternary.Task580
open MeasureTheory

set_option maxHeartbeats 1000000

private lemma exp_natCast_eq_one_p2_k7q2 (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨(n : ℤ), by push_cast; ring⟩
/-- `e(s + n) = e(s)` for a natural number `n`. -/
private lemma mmsE_add_natCast_p2_k7q2 (s : ℝ) (n : ℕ) :
    LeanLab.Ternary.MMS.e (s + (n : ℝ)) = LeanLab.Ternary.MMS.e s := by
  unfold LeanLab.Ternary.MMS.e
  rw [show ((s + (n : ℝ) : ℝ) : ℂ) = (s : ℂ) + (n : ℂ) by push_cast; ring,
    mul_add, Complex.exp_add, exp_natCast_eq_one_p2_k7q2, mul_one]
/-- The exponential sum `S(α) = Σ_{n∈A} a n e(nα)` is `1`-periodic. -/
private lemma expSum_add_one_p2_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) (α : ℝ) :
    (∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + 1))) =
      ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) by ring,
    mmsE_add_natCast_p2_k7q2]
/-- The exponential sum `S` is continuous. -/
private lemma continuous_expSum_p2_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun α : ℝ => ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
  refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
  unfold LeanLab.Ternary.MMS.e
  fun_prop
private lemma integral_Ioo_split_p2_k7q2 (f : ℝ → ℝ) (hfcont : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in Set.Ioo a c, f x = (∫ x in Set.Ioo a b, f x) + ∫ x in Set.Ioo b c, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := c),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := b),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := b) (y := c),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (le_trans hab hbc)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hfcont.intervalIntegrable (μ := volume) a b) (hfcont.intervalIntegrable (μ := volume) b c)).symm
private lemma moebius_sq_real580_k7q2 (r : ℕ) :
    ((ArithmeticFunction.moebius r : ℝ)) ^ 2 = if Squarefree r then (1 : ℝ) else 0 := by
  have h1 : ((ArithmeticFunction.moebius r : ℝ)) ^ 2
      = (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2) := by rfl
  rw [h1, ← Int.cast_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> norm_num
private lemma gcd_two_odd580_k7q2 {q : ℕ} (hq : Odd q) : Nat.gcd q 2 = 1 :=
  Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_two_right.mpr hq)
private lemma gcd_two_even580_k7q2 {q : ℕ} (hq : Even q) : Nat.gcd q 2 = 2 := by
  have h2dvdg : 2 ∣ Nat.gcd q 2 := Nat.dvd_gcd (even_iff_two_dvd.mp hq) dvd_rfl
  have hgle : Nat.gcd q 2 ≤ 2 := Nat.gcd_le_right q (by norm_num : 0 < 2)
  have hgpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by norm_num : 0 < 2)
  omega
private lemma continuous_F580_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun α : ℝ =>
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 :=
  (continuous_expSum_p2_k7q2 A a).norm.pow 2
private lemma periodic_F580_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (t + 1))‖ ^ 2
      = ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * t)‖ ^ 2 := by
  rw [expSum_add_one_p2_k7q2]
private lemma width_nonneg580_k7q2 {x δ Y : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hY : 0 ≤ Y) (q : ℕ) :
    0 ≤ (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x) := by
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le) hY
  · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) hx.le
private lemma width_le_inv580_k7q2 {x δ Y : ℝ} (hx : 0 < x) (hδ : 1 ≤ δ) (hY : 1 ≤ Y)
    (hYQ : δ * Y ^ 2 ≤ x / 2) {q : ℕ} (hq : 1 ≤ q) :
    (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x) ≤ 1 / (2 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hδpos : 0 < δ := by linarith
  have hYpos : 0 < Y := by linarith
  have hg : (Nat.gcd q 2 : ℝ) ≤ 2 := by exact_mod_cast Nat.gcd_le_right q (by norm_num : 0 < 2)
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hgx : (Nat.gcd q 2 : ℝ) * δ * Y ≤ x := by
    calc (Nat.gcd q 2 : ℝ) * δ * Y ≤ 2 * δ * Y := by
          have : 0 ≤ δ * Y := mul_nonneg hδpos.le hYpos.le
          nlinarith
      _ ≤ 2 * δ * Y ^ 2 := by nlinarith
      _ ≤ x := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hgx (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
  nlinarith
private lemma integral_biUnion_finset_le580_k7q2 {ι : Type*} (S : Finset ι) (U : ι → Set ℝ)
    (f : ℝ → ℝ) (hfcont : Continuous f) (hfnn : ∀ x, 0 ≤ f x)
    (hmeas : ∀ i ∈ S, MeasurableSet (U i))
    (hsub : ∀ i ∈ S, U i ⊆ Set.Icc (0 : ℝ) 1) :
    ∫ x in (⋃ i ∈ S, U i), f x ≤ ∑ i ∈ S, ∫ x in U i, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hfcont.integrableOn_Icc
      have hUa_sub : U a ⊆ Set.Icc (0 : ℝ) 1 := hsub a (Finset.mem_insert_self a s)
      have hUs_sub : ∀ i ∈ s, U i ⊆ Set.Icc (0 : ℝ) 1 :=
        fun i hi => hsub i (Finset.mem_insert_of_mem hi)
      have hV_sub : (⋃ i ∈ s, U i) ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨i, hi, hxi⟩
        exact hUs_sub i hi hxi
      have hUa_int : IntegrableOn f (U a) volume := hIcc.mono_set hUa_sub
      have hdiff_sub : (⋃ i ∈ s, U i) \ U a ⊆ Set.Icc (0 : ℝ) 1 :=
        fun x hx => hV_sub hx.1
      have hdiff_int : IntegrableOn f ((⋃ i ∈ s, U i) \ U a) volume :=
        hIcc.mono_set hdiff_sub
      have hVmeas : MeasurableSet (⋃ i ∈ s, U i) :=
        Finset.measurableSet_biUnion s (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
      have hUameas : MeasurableSet (U a) := hmeas a (Finset.mem_insert_self a s)
      have hdiff_meas : MeasurableSet ((⋃ i ∈ s, U i) \ U a) := hVmeas.diff hUameas
      have hdisj : Disjoint (U a) ((⋃ i ∈ s, U i) \ U a) := by
        rw [Set.disjoint_left]
        intro x hx hx'
        exact hx'.2 hx
      have hunion : U a ∪ ((⋃ i ∈ s, U i) \ U a) = U a ∪ (⋃ i ∈ s, U i) := by
        ext x
        by_cases hx : x ∈ U a <;> simp [hx]
      have hle : ∫ x in ((⋃ i ∈ s, U i) \ U a), f x ≤ ∫ x in (⋃ i ∈ s, U i), f x := by
        apply MeasureTheory.setIntegral_mono_set (hIcc.mono_set hV_sub)
          (Filter.Eventually.of_forall hfnn)
          (Filter.Eventually.of_forall fun x hx => hx.1)
      have ih' := ih (fun i hi => hmeas i (Finset.mem_insert_of_mem hi)) hUs_sub
      calc ∫ x in U a ∪ (⋃ i ∈ s, U i), f x
          = ∫ x in U a ∪ ((⋃ i ∈ s, U i) \ U a), f x := by rw [hunion]
        _ = (∫ x in U a, f x) + ∫ x in ((⋃ i ∈ s, U i) \ U a), f x := by
              rw [MeasureTheory.setIntegral_union (μ := volume) hdisj hdiff_meas hUa_int hdiff_int]
        _ ≤ (∫ x in U a, f x) + ∫ x in (⋃ i ∈ s, U i), f x := add_le_add le_rfl hle
        _ ≤ (∫ x in U a, f x) + ∑ i ∈ s, ∫ x in U i, f x := add_le_add le_rfl ih'
private lemma integral_shift_Ioo580_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) (q b : ℕ) (W : ℝ)
    (hW : 0 ≤ W) :
    (∫ α in (-W)..W,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      = ∫ x in Set.Ioo ((b : ℝ) / (q : ℝ) - W) ((b : ℝ) / (q : ℝ) + W),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * x)‖ ^ 2 := by
  set f : ℝ → ℝ := fun x =>
    ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * x)‖ ^ 2 with hf
  have hpoint : ∀ α : ℝ,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2
      = f (α + (b : ℝ) / (q : ℝ)) := by
    intro α
    have hsum : (∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α)))
        = ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + (b : ℝ) / (q : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by
        rw [show (n : ℝ) * ((b : ℝ) / (q : ℝ) + α)
            = (n : ℝ) * (α + (b : ℝ) / (q : ℝ)) by ring]
    simp only [hf, hsum]
  rw [intervalIntegral.integral_congr fun α _ => hpoint α]
  rw [intervalIntegral.integral_comp_add_right (f := f) (a := -W) (b := W)
    (d := (b : ℝ) / (q : ℝ))]
  rw [show -W + (b : ℝ) / (q : ℝ) = (b : ℝ) / (q : ℝ) - W by ring,
      show W + (b : ℝ) / (q : ℝ) = (b : ℝ) / (q : ℝ) + W by ring]
  rw [intervalIntegral.integral_of_le
      (by linarith : (b : ℝ) / (q : ℝ) - W ≤ (b : ℝ) / (q : ℝ) + W),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
private lemma integral_Ioo_shift_one580_k7q2 (f : ℝ → ℝ) (hf : ∀ t, f (t + 1) = f t)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo (a + 1) (b + 1), f x = ∫ x in Set.Ioo a b, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a + 1) (y := b + 1),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := b),
    ← intervalIntegral.integral_of_le (by linarith : a + 1 ≤ b + 1),
    ← intervalIntegral.integral_of_le hab]
  rw [← intervalIntegral.integral_comp_add_right (f := f) (a := a) (b := b) (d := 1)]
  exact intervalIntegral.integral_congr fun x _ => hf x
private lemma q1_interval_split580_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hcont : Continuous fun x =>
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * x)‖ ^ 2)
    (hper : ∀ t, ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (t + 1))‖ ^ 2
      = ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * t)‖ ^ 2) :
    (∫ α in (-W)..W,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((1 : ℝ) / 1 + α))‖ ^ 2)
      = (∫ x in Set.Ioo (0 : ℝ) W,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * x)‖ ^ 2)
        + (∫ x in Set.Ioo (1 - W) (1 : ℝ),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * x)‖ ^ 2) := by
  have hfun : (fun α : ℝ =>
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((1 : ℝ) / 1 + α))‖ ^ 2)
      = fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + 1))‖ ^ 2 := by
    funext α
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    ring
  rw [hfun]
  have hint : (∫ α in (-W)..W,
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + 1))‖ ^ 2)
      = ∫ α in (-W)..W,
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 := by
    exact intervalIntegral.integral_congr fun α _ => hper α
  rw [hint]
  set f : ℝ → ℝ := fun x =>
    ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * x)‖ ^ 2 with hf
  have hfcont : Continuous f := by simpa [hf] using hcont
  have hfper : ∀ t, f (t + 1) = f t := by simpa [hf] using hper
  rw [intervalIntegral.integral_of_le (by linarith : -W ≤ W),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [integral_Ioo_split_p2_k7q2 f hfcont (by linarith : -W ≤ 0) (by linarith : 0 ≤ W)]
  have hshift := integral_Ioo_shift_one580_k7q2 f hfper (a := -W) (b := 0) (by linarith : -W ≤ 0)
  rw [show -W + 1 = 1 - W by ring, zero_add] at hshift
  rw [hshift, add_comm]
private lemma arc_subset_Icc580_k7q2 {x δ Y : ℝ} (hx : 0 < x) (hδ : 1 ≤ δ) (hY : 1 ≤ Y)
    (hYQ : δ * Y ^ 2 ≤ x / 2) {q b : ℕ} (hq : 2 ≤ q)
    (hb : b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q)) :
    Set.Ioo ((b : ℝ) / (q : ℝ) - (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x))
        ((b : ℝ) / (q : ℝ) + (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x))
      ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro t ⟨ht1, ht2⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  have hbq0 : b ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
  have hbcop : Nat.Coprime b q := (Finset.mem_filter.mp hb).2
  have hbne : b ≠ q := by
    intro hbq_eq
    have hc' : Nat.Coprime q q := by simpa [hbq_eq] using hbcop
    have : q = 1 := by simpa [Nat.Coprime] using hc'
    omega
  have hbq : b ≤ q - 1 := by omega
  have hw := width_le_inv580_k7q2 hx hδ hY hYQ (by omega : 1 ≤ q)
  have hbge : (1 : ℝ) / (q : ℝ) ≤ (b : ℝ) / (q : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb1) hqpos.le
  have hbqR : (b : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    have hble : (b : ℝ) ≤ (q : ℝ) - 1 := by
      have hq1le : 1 ≤ q := by omega
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq1le, Nat.cast_one]
      have : (b : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hbq
      linarith
    have := div_le_div_of_nonneg_right hble hqpos.le
    rw [show ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) by field_simp] at this
    exact this
  have hlower : 0 < (1 : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) := by
    have : (1 : ℝ) / (2 * (q : ℝ)) < 1 / (q : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hqpos]
      nlinarith
    linarith
  constructor
  · have h1 : (1 : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ))
        ≤ (b : ℝ) / (q : ℝ) - (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x) := by
      have hcast : ((Nat.gcd q 2 : ℕ) : ℝ) = (Nat.gcd q 2 : ℝ) := rfl
      linarith [hbge, hw]
    linarith [ht1, h1, hlower]
  · have h1 : (b : ℝ) / (q : ℝ) + (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x) ≤ 1 := by
      linarith [hbqR, hw]
    linarith [ht2, h1]
private lemma sum_arc_eq_interval_general580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) (hq : 1 ≤ q) (W : ℝ) (hW : 0 ≤ W) :
    (∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ∫ t in Set.Ioo ((b : ℝ) / (q : ℝ) - W) ((b : ℝ) / (q : ℝ) + W),
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * t)‖ ^ 2)
    = ∫ α in (-W)..W,
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
  classical
  have hcont_shift : ∀ b : ℕ, Continuous fun α : ℝ =>
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
    intro b
    exact ((continuous_expSum_p2_k7q2 A a).comp
      (continuous_const.add continuous_id)).norm.pow 2
  calc (∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        ∫ t in Set.Ioo ((b : ℝ) / (q : ℝ) - W) ((b : ℝ) / (q : ℝ) + W),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * t)‖ ^ 2)
      = ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ∫ α in (-W)..W,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
              ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro b _
        exact (integral_shift_Ioo580_k7q2 A a q b W hW).symm
    _ = ∫ α in (-W)..W,
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
            ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
        rw [← intervalIntegral.integral_finsetSum]
        intro b _
        exact (hcont_shift b).intervalIntegrable _ _
private lemma majorArcs_integral_le_sum580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (x δ Y : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hY : 1 ≤ Y) (hYQ : δ * Y ^ 2 ≤ x / 2) :
    (∫ α in majorArcs x δ Y ∩ Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
    ≤ (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => Odd q),
          ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      + (∑ q ∈ (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun q => Even q),
          ∫ α in (-(δ * Y / ((q : ℝ) * x)))..(δ * Y / ((q : ℝ) * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2) := by
  classical
  have hδ0 : 0 < δ := by linarith
  have hY0 : 0 < Y := by linarith
  let w : ℕ → ℝ := fun q => (Nat.gcd q 2 : ℝ) * δ * Y / (2 * (q : ℝ) * x)
  let F : ℝ → ℝ := fun α =>
    ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2
  let B : ℕ → Finset ℕ := fun q => (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q)
  let Sodd : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => Odd q)
  let Seven : Finset ℕ := (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun q => Even q)
  let Sodd' : Finset ℕ := Sodd.erase 1
  let arc : (Σ _ : ℕ, ℕ) → Set ℝ := fun z =>
    Set.Ioo ((z.2 : ℝ) / (z.1 : ℝ) - w z.1) ((z.2 : ℝ) / (z.1 : ℝ) + w z.1)
  let U1 : Set ℝ := Set.Ioo (0 : ℝ) (w 1) ∪ Set.Ioc (1 - w 1) 1
  let Uodd : Set ℝ := ⋃ z ∈ Sodd'.sigma B, arc z
  let Ueven : Set ℝ := ⋃ z ∈ Seven.sigma B, arc z
  have hFcont : Continuous F := continuous_F580_k7q2 A a
  have hFper : ∀ t, F (t + 1) = F t := periodic_F580_k7q2 A a
  have hFnn : ∀ t, 0 ≤ F t := fun t => sq_nonneg _
  have hw_nonneg : ∀ q : ℕ, 0 ≤ w q := fun q => width_nonneg580_k7q2 hx hδ0 (by linarith) q
  have hw_le : ∀ q : ℕ, 1 ≤ q → w q ≤ 1 / (2 * (q : ℝ)) :=
    fun q hq => width_le_inv580_k7q2 hx hδ hY hYQ hq
  have hsubMaj : majorArcs x δ Y ∩ Set.Ioc (0 : ℝ) 1 ⊆ U1 ∪ (Uodd ∪ Ueven) := by
    intro t ht
    rcases ht with ⟨htM, htIoc⟩
    have ht0 : 0 < t := htIoc.1
    have ht1 : t ≤ 1 := htIoc.2
    rw [majorArcs] at htM
    simp only [Set.mem_iUnion, Set.mem_Ioo] at htM
    rcases htM with ⟨q, ⟨hq1, hq2⟩, a0, ha0, hta⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hwq_le := hw_le q hq1
    have hta_w : (a0 : ℝ) / (q : ℝ) - w q < t ∧ t < (a0 : ℝ) / (q : ℝ) + w q := by
      simpa [w] using hta
    set R : ℝ := 1 / (2 * (q : ℝ)) with hRdef
    have hwR : w q ≤ R := by rw [hRdef]; exact hwq_le
    have ha0_ge : (0 : ℤ) ≤ a0 := by
      have h1 : -R < (a0 : ℝ) / (q : ℝ) := by
        have hA : (a0 : ℝ) / (q : ℝ) > t - w q := by linarith [hta_w.2]
        have hB : t - w q > -w q := by linarith [ht0]
        have hC : -w q ≥ -R := by linarith [hwR]
        linarith
      have h2 : -(1 / 2 : ℝ) < (a0 : ℝ) := by
        have := mul_lt_mul_of_pos_right h1 hqpos
        have e1 : ((a0 : ℝ) / (q : ℝ)) * (q : ℝ) = (a0 : ℝ) := by field_simp
        have e2 : (-R) * (q : ℝ) = -(1 / 2 : ℝ) := by
          rw [hRdef]; field_simp
        linarith
      have h3 : ((-1 : ℤ) : ℝ) < (a0 : ℝ) := by norm_num; linarith
      have h4 : (-1 : ℤ) < a0 := by exact_mod_cast h3
      omega
    have ha0_le : a0 ≤ (q : ℤ) := by
      have h1 : (a0 : ℝ) / (q : ℝ) < 1 + R := by
        have hA : (a0 : ℝ) / (q : ℝ) < t + w q := by linarith [hta_w.1]
        have hC : w q ≤ R := hwR
        linarith
      have h2 : (a0 : ℝ) < (q : ℝ) + 1 := by
        have := mul_lt_mul_of_pos_right h1 hqpos
        have e1 : ((a0 : ℝ) / (q : ℝ)) * (q : ℝ) = (a0 : ℝ) := by field_simp
        have e2 : (1 + R) * (q : ℝ) = (q : ℝ) + 1 / 2 := by
          rw [hRdef]; field_simp
        linarith
      have h3 : a0 < (q : ℤ) + 1 := by exact_mod_cast h2
      omega
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      left
      have ha_cases : a0 = 0 ∨ a0 = 1 := by omega
      rcases ha_cases with rfl | rfl
      · left
        refine ⟨ht0, ?_⟩
        have hw1 : w 1 = δ * Y / (2 * x) := by simp [w]
        rw [hw1]
        have h' : t < w 1 := by simpa using hta_w.2
        rwa [hw1] at h'
      · right
        refine ⟨?_, ht1⟩
        have hw1 : w 1 = δ * Y / (2 * x) := by simp [w]
        rw [hw1]
        have h' : 1 - w 1 < t := by simpa using hta_w.1
        rwa [hw1] at h'
    · have hq2le : 2 ≤ q := by omega
      have ha0ne0 : a0 ≠ 0 := by
        intro h0
        subst h0
        have hg : Int.gcd 0 (q : ℤ) = 1 := ha0
        have : (q : ℤ) = 1 := by simpa [Int.gcd] using hg
        exact hq_eq1 (by exact_mod_cast this)
      have ha0neq : a0 ≠ (q : ℤ) := by
        intro hqe
        subst hqe
        have hg : Int.gcd (q : ℤ) (q : ℤ) = 1 := ha0
        have : (q : ℤ) = 1 := by simpa [Int.gcd] using hg
        exact hq_eq1 (by exact_mod_cast this)
      have ha0_1 : (1 : ℤ) ≤ a0 := by omega
      have ha0_q1 : a0 ≤ (q : ℤ) - 1 := by omega
      let b : ℕ := a0.toNat
      have hb_a : (b : ℤ) = a0 := Int.toNat_of_nonneg ha0_ge
      have hb1 : 1 ≤ b := by omega
      have hbq' : b ≤ q - 1 := by omega
      have hbB : b ∈ B q := by
        simp only [B, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hb1, by omega⟩, ?_⟩
        rw [← Nat.isCoprime_iff_coprime]
        have hcopInt : IsCoprime a0 (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha0
        have hbq'' : IsCoprime (b : ℤ) (q : ℤ) := by simpa [hb_a] using hcopInt
        simpa using hbq''
      have hbcenter : (b : ℝ) / (q : ℝ) = (a0 : ℝ) / (q : ℝ) := by
        have : (b : ℝ) = (a0 : ℝ) := by exact_mod_cast hb_a
        rw [this]
      have ht_arc : t ∈ arc ⟨q, b⟩ := by
        refine ⟨?_, ?_⟩
        · change (b : ℝ) / (q : ℝ) - w q < t
          rw [hbcenter]; exact hta_w.1
        · change t < (b : ℝ) / (q : ℝ) + w q
          rw [hbcenter]; exact hta_w.2
      rcases Nat.even_or_odd q with hEven | hOdd
      · right; right
        have hq_le : (q : ℝ) ≤ 2 * Y := by
          have hg := gcd_two_even580_k7q2 hEven
          have h := hq2
          rw [hg] at h
          simpa using h
        have hqmem : q ∈ Seven := by
          simp only [Seven, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hq1, Nat.le_floor hq_le⟩, hEven⟩
        refine Set.mem_iUnion.mpr ⟨⟨q, b⟩, ?_⟩
        exact Set.mem_iUnion.mpr ⟨Finset.mem_sigma.mpr ⟨hqmem, hbB⟩, ht_arc⟩
      · right; left
        have hq_le : (q : ℝ) ≤ Y := by
          have hg := gcd_two_odd580_k7q2 hOdd
          have h := hq2
          rw [hg] at h
          simpa using h
        have hqmem : q ∈ Sodd' := by
          simp only [Sodd', Sodd, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨hq_eq1, ⟨⟨hq1, Nat.le_floor hq_le⟩, hOdd⟩⟩
        refine Set.mem_iUnion.mpr ⟨⟨q, b⟩, ?_⟩
        exact Set.mem_iUnion.mpr ⟨Finset.mem_sigma.mpr ⟨hqmem, hbB⟩, ht_arc⟩
  have hU1_sub : U1 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have hw1le := hw_le 1 (by norm_num)
    have hw1nn := hw_nonneg 1
    have hw1le' : w 1 ≤ 1 / 2 := by simpa using hw1le
    rcases ht with h | h
    · exact ⟨le_of_lt h.1, by linarith [h.2, hw1le']⟩
    · exact ⟨by linarith [h.1, hw1le'], h.2⟩
  have hUodd_sub : Uodd ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [Uodd, Set.mem_iUnion] at ht
    rcases ht with ⟨z, hz, htz⟩
    have hzS := (Finset.mem_sigma.mp hz).1
    have hzB := (Finset.mem_sigma.mp hz).2
    have hzS' := Finset.mem_erase.mp hzS
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hzS'.2).1).1
    exact arc_subset_Icc580_k7q2 hx hδ hY hYQ (by omega) hzB htz
  have hUeven_sub : Ueven ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [Ueven, Set.mem_iUnion] at ht
    rcases ht with ⟨z, hz, htz⟩
    have hzS := (Finset.mem_sigma.mp hz).1
    have hzB := (Finset.mem_sigma.mp hz).2
    have hzE := (Finset.mem_filter.mp hzS).2
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hzS).1).1
    rcases hzE with ⟨k, hk⟩
    exact arc_subset_Icc580_k7q2 hx hδ hY hYQ (by omega) hzB htz
  have hU1_meas : MeasurableSet U1 := measurableSet_Ioo.union measurableSet_Ioc
  have hUodd_meas : MeasurableSet Uodd :=
    Finset.measurableSet_biUnion _ (fun z _ => measurableSet_Ioo)
  have hUeven_meas : MeasurableSet Ueven :=
    Finset.measurableSet_biUnion _ (fun z _ => measurableSet_Ioo)
  have hTwo : ∀ (S T : Set ℝ), MeasurableSet S → MeasurableSet T →
      S ∪ T ⊆ Set.Icc (0 : ℝ) 1 →
      ∫ x in S ∪ T, F x ≤ (∫ x in S, F x) + (∫ x in T, F x) := by
    intro S T hS hT hST
    let V : Bool → Set ℝ := fun b => if b then T else S
    have hVeq : (⋃ b ∈ (Finset.univ : Finset Bool), V b) = S ∪ T := by
      ext x
      simp [V, or_comm]
    have hVmeas : ∀ b ∈ (Finset.univ : Finset Bool), MeasurableSet (V b) := by
      intro b _
      cases b
      · simpa [V] using hS
      · simpa [V] using hT
    have hVsub : ∀ b ∈ (Finset.univ : Finset Bool), V b ⊆ Set.Icc (0 : ℝ) 1 := by
      intro b _
      cases b
      · intro x hx; exact hST (Or.inl hx)
      · intro x hx; exact hST (Or.inr hx)
    have h := integral_biUnion_finset_le580_k7q2 (Finset.univ : Finset Bool) V F
      hFcont hFnn hVmeas hVsub
    rw [hVeq] at h
    rw [add_comm]
    simpa [V] using h
  have hUall_sub : U1 ∪ (Uodd ∪ Ueven) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with h | h
    · exact hU1_sub h
    · rcases h with h | h
      · exact hUodd_sub h
      · exact hUeven_sub h
  have hmaj_le : (∫ x in majorArcs x δ Y ∩ Set.Ioc (0 : ℝ) 1, F x)
      ≤ ∫ x in U1 ∪ (Uodd ∪ Ueven), F x :=
    MeasureTheory.setIntegral_mono_set
      (hFcont.integrableOn_Icc.mono_set hUall_sub)
      (Filter.Eventually.of_forall hFnn)
      (Filter.Eventually.of_forall fun x hx => hsubMaj hx)
  have hU1_le : ∫ x in U1, F x ≤
      ∫ α in (-(δ * Y / (2 * (1 : ℝ) * x)))..(δ * Y / (2 * (1 : ℝ) * x)),
        ∑ b ∈ B 1,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (1 : ℝ) + α))‖ ^ 2 := by
    have hw1eq : w 1 = δ * Y / (2 * (1 : ℝ) * x) := by
      simp [w]
    have hB1 : B 1 = {1} := by
      ext b
      simp [B, Finset.mem_Icc, Nat.Coprime]
    have hsplit := hTwo (Set.Ioo (0 : ℝ) (w 1)) (Set.Ioc (1 - w 1) 1)
      measurableSet_Ioo measurableSet_Ioc (by simpa [U1] using hU1_sub)
    have hIoc_eq : ∫ x in Set.Ioc (1 - w 1) 1, F x
        = ∫ x in Set.Ioo (1 - w 1) 1, F x :=
      MeasureTheory.integral_Ioc_eq_integral_Ioo
    rw [hIoc_eq] at hsplit
    have hq1 := q1_interval_split580_k7q2 A a (w 1) (hw_nonneg 1)
      (by simpa [F] using hFcont) (by simpa [F] using hFper)
    have hq1sum : ∀ α : ℝ,
        (∑ b ∈ B 1,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (1 : ℝ) + α))‖ ^ 2)
        = ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
            ((n : ℝ) * ((1 : ℝ) / 1 + α))‖ ^ 2 := by
      intro α
      rw [hB1]
      simp
    have hint_eq : (∫ α in (-(w 1))..(w 1),
          ∑ b ∈ B 1,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (1 : ℝ) + α))‖ ^ 2)
        = ∫ α in (-(w 1))..(w 1),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
              ((n : ℝ) * ((1 : ℝ) / 1 + α))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro α _
      exact hq1sum α
    calc ∫ x in U1, F x
        ≤ (∫ x in Set.Ioo (0 : ℝ) (w 1), F x) + ∫ x in Set.Ioo (1 - w 1) 1, F x := hsplit
      _ = ∫ α in (-(w 1))..(w 1),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
              ((n : ℝ) * ((1 : ℝ) / 1 + α))‖ ^ 2 := by simpa [F] using hq1.symm
      _ = ∫ α in (-(w 1))..(w 1),
            ∑ b ∈ B 1,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
                ((n : ℝ) * ((b : ℝ) / (1 : ℝ) + α))‖ ^ 2 := by rw [hint_eq]
      _ = ∫ α in (-(δ * Y / (2 * (1 : ℝ) * x)))..(δ * Y / (2 * (1 : ℝ) * x)),
            ∑ b ∈ B 1,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
                ((n : ℝ) * ((b : ℝ) / (1 : ℝ) + α))‖ ^ 2 := by rw [hw1eq]
  have hterm_odd : ∀ q ∈ Sodd',
      (∑ b ∈ B q, ∫ x in arc ⟨q, b⟩, F x)
      = ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
    intro q hqS'
    have hqS := Finset.mem_erase.mp hqS'
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS.2).1).1
    have hqOdd := (Finset.mem_filter.mp hqS.2).2
    have hq2 : 2 ≤ q := by omega
    have hwq : w q = δ * Y / (2 * (q : ℝ) * x) := by
      simp [w, gcd_two_odd580_k7q2 hqOdd]
    have h := sum_arc_eq_interval_general580_k7q2 A a q hq1 (w q) (hw_nonneg q)
    simpa [arc, F, B, hwq] using h
  have hterm_even : ∀ q ∈ Seven,
      (∑ b ∈ B q, ∫ x in arc ⟨q, b⟩, F x)
      = ∫ α in (-(δ * Y / ((q : ℝ) * x)))..(δ * Y / ((q : ℝ) * x)),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
    intro q hqS
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).1
    have hqEven := (Finset.mem_filter.mp hqS).2
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hwq : w q = δ * Y / ((q : ℝ) * x) := by
      simp only [w, gcd_two_even580_k7q2 hqEven]
      norm_num
      field_simp
    have h := sum_arc_eq_interval_general580_k7q2 A a q hq1 (w q) (hw_nonneg q)
    simpa [arc, F, B, hwq] using h
  have hUodd_le : ∫ x in Uodd, F x ≤
      ∑ q ∈ Sodd', ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
        ∑ b ∈ B q,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
    have hraw := integral_biUnion_finset_le580_k7q2 (Sodd'.sigma B) arc F hFcont hFnn
      (fun z _ => measurableSet_Ioo)
      (fun z hz => by
        have hzS := (Finset.mem_sigma.mp hz).1
        have hzB := (Finset.mem_sigma.mp hz).2
        have hzS' := Finset.mem_erase.mp hzS
        have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hzS'.2).1).1
        exact arc_subset_Icc580_k7q2 hx hδ hY hYQ
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hq1 (Ne.symm hzS'.1))) hzB)
    calc ∫ x in Uodd, F x
        ≤ ∑ z ∈ Sodd'.sigma B, ∫ x in arc z, F x := by simpa [Uodd] using hraw
      _ = ∑ q ∈ Sodd', ∑ b ∈ B q, ∫ x in arc ⟨q, b⟩, F x := by
            rw [Finset.sum_sigma]
      _ = _ := Finset.sum_congr rfl (fun q hq => hterm_odd q hq)
  have hUeven_le : ∫ x in Ueven, F x ≤
      ∑ q ∈ Seven, ∫ α in (-(δ * Y / ((q : ℝ) * x)))..(δ * Y / ((q : ℝ) * x)),
        ∑ b ∈ B q,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
    have hraw := integral_biUnion_finset_le580_k7q2 (Seven.sigma B) arc F hFcont hFnn
      (fun z _ => measurableSet_Ioo)
      (fun z hz => by
        have hzS := (Finset.mem_sigma.mp hz).1
        have hzB := (Finset.mem_sigma.mp hz).2
        have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hzS).1).1
        have hzE := (Finset.mem_filter.mp hzS).2
        have hqne : z.1 ≠ 1 := by
          intro h1
          rw [h1] at hzE
          rcases hzE with ⟨k, hk⟩
          omega
        exact arc_subset_Icc580_k7q2 hx hδ hY hYQ
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hq1 (Ne.symm hqne))) hzB)
    calc ∫ x in Ueven, F x
        ≤ ∑ z ∈ Seven.sigma B, ∫ x in arc z, F x := by simpa [Ueven] using hraw
      _ = ∑ q ∈ Seven, ∑ b ∈ B q, ∫ x in arc ⟨q, b⟩, F x := by
            rw [Finset.sum_sigma]
      _ = _ := Finset.sum_congr rfl (fun q hq => hterm_even q hq)
  have hstep : ∫ x in U1 ∪ (Uodd ∪ Ueven), F x
      ≤ (∫ x in U1, F x) + (∫ x in Uodd, F x) + (∫ x in Ueven, F x) := by
    have h1 := hTwo U1 (Uodd ∪ Ueven) hU1_meas (hUodd_meas.union hUeven_meas)
      (by simpa [Set.union_assoc] using hUall_sub)
    have h2 := hTwo Uodd Ueven hUodd_meas hUeven_meas
      (fun x hx => by
        rcases hx with h | h
        · exact hUodd_sub h
        · exact hUeven_sub h)
    calc ∫ x in U1 ∪ (Uodd ∪ Ueven), F x
        ≤ (∫ x in U1, F x) + ∫ x in Uodd ∪ Ueven, F x := h1
      _ ≤ (∫ x in U1, F x) + ((∫ x in Uodd, F x) + (∫ x in Ueven, F x)) := add_le_add le_rfl h2
      _ = (∫ x in U1, F x) + (∫ x in Uodd, F x) + (∫ x in Ueven, F x) := by ring
  have h1mem : 1 ∈ Sodd := by
    simp only [Sodd, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.le_floor (by simpa using hY)⟩, odd_one⟩
  have hfinal : ((∫ x in U1, F x) + (∫ x in Uodd, F x) + (∫ x in Ueven, F x))
      ≤ (∑ q ∈ Sodd,
          ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
            ∑ b ∈ B q,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
        + (∑ q ∈ Seven,
          ∫ α in (-(δ * Y / ((q : ℝ) * x)))..(δ * Y / ((q : ℝ) * x)),
            ∑ b ∈ B q,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2) := by
    have hsumodd : (∑ q ∈ Sodd,
          ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
            ∑ b ∈ B q,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
        = (∫ α in (-(δ * Y / (2 * (1 : ℝ) * x)))..(δ * Y / (2 * (1 : ℝ) * x)),
            ∑ b ∈ B 1,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (1 : ℝ) + α))‖ ^ 2)
          + ∑ q ∈ Sodd',
            ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
              ∑ b ∈ B q,
                ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
      rw [← Finset.sum_erase_add Sodd (fun q =>
          ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
            ∑ b ∈ B q,
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2) h1mem]
      rw [add_comm]
      simp [Sodd']
    rw [hsumodd]
    have hU1' := hU1_le
    have hUodd' := hUodd_le
    have hUeven' := hUeven_le
    linarith [hU1', hUodd', hUeven']
  calc (∫ α in majorArcs x δ Y ∩ Set.Ioc (0 : ℝ) 1,
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
      = ∫ x in majorArcs x δ Y ∩ Set.Ioc (0 : ℝ) 1, F x := rfl
    _ ≤ ∫ x in U1 ∪ (Uodd ∪ Ueven), F x := hmaj_le
    _ ≤ (∫ x in U1, F x) + (∫ x in Uodd, F x) + (∫ x in Ueven, F x) := hstep
    _ ≤ _ := hfinal
private lemma mmsE_add580_k7q2 (s t : ℝ) :
    LeanLab.Ternary.MMS.e (s + t)
      = LeanLab.Ternary.MMS.e s * LeanLab.Ternary.MMS.e t := by
  unfold LeanLab.Ternary.MMS.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma stdAddChar_mul_natCast_div580_k7q2 {q : ℕ} [NeZero q] (n b : ℕ) :
    ZMod.stdAddChar (((n : ZMod q) * (b : ZMod q)))
      = LeanLab.Ternary.MMS.e (((n : ℝ) * (b : ℝ)) / (q : ℝ)) := by
  have hz : ((n : ZMod q) * (b : ZMod q)) = (((n * b : ℕ) : ℤ) : ZMod q) := by
    push_cast
    ring
  rw [hz, ZMod.stdAddChar_coe]
  unfold LeanLab.Ternary.MMS.e
  congr 1
  push_cast
  field_simp
private lemma sum_B_charSum_eq_F580_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) (α : ℝ) (q : ℕ)
    [NeZero q] :
    (∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ A, (a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)) *
        ZMod.stdAddChar (((n : ZMod q) * (b : ZMod q)))‖ ^ 2)
    = ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e
          ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  rw [stdAddChar_mul_natCast_div580_k7q2 n b]
  have harg : (n : ℝ) * α + (n : ℝ) * (b : ℝ) / (q : ℝ)
      = (n : ℝ) * ((b : ℝ) / (q : ℝ) + α) := by ring
  rw [mul_assoc, ← mmsE_add580_k7q2, harg]
private lemma sum_sqfree_coprime_phi_eq_sieveG580_k7q2 (d : ℕ) (R : ℝ) :
    (∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter
        (fun r : ℕ => Squarefree r ∧ Nat.Coprime r d), (1 : ℝ) / (Nat.totient r : ℝ))
      = sieveG d R := by
  unfold sieveG
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  rw [moebius_sq_real580_k7q2 r]
  by_cases hsf : Squarefree r <;> by_cases hcop : Nat.Coprime r d <;> simp [hsf, hcop]
private lemma sum_sqfree_coprime_odd_phi_eq_sieveG580_k7q2 (d : ℕ) (R : ℝ) :
    (∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter
        (fun r : ℕ => Odd r ∧ Squarefree r ∧ Nat.Coprime r d), (1 : ℝ) / (Nat.totient r : ℝ))
      = sieveG (2 * d) R := by
  unfold sieveG
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  rw [moebius_sq_real580_k7q2 r]
  have hcop2 : Nat.Coprime r (2 * d) ↔ Odd r ∧ Nat.Coprime r d := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.coprime_comm]
  by_cases hodd : Odd r <;> by_cases hsf : Squarefree r <;>
    by_cases hcop : Nat.Coprime r d <;> simp [hodd, hsf, hcop, hcop2]
private lemma sum_divisors_antidiag_reindex580_k7q2
    (Q : Finset ℕ) (N : ℕ) (hQsub : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ N)
    (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Q, ∑ d ∈ q.divisors, f d (q / d))
      = ∑ pr ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun pr => pr.1 * pr.2 ∈ Q), f pr.1 pr.2 := by
  classical
  have hsig : (∑ q ∈ Q, ∑ d ∈ q.divisors, f d (q / d))
      = ∑ x ∈ Q.sigma (fun q => q.divisorsAntidiagonal), f x.2.1 x.2.2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Nat.sum_divisorsAntidiagonal]
  rw [hsig]
  refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨q, pr⟩ := x
    simp only [Finset.mem_sigma] at hx
    obtain ⟨hqQ, hpr⟩ := hx
    have hpr' := Nat.mem_divisorsAntidiagonal.mp hpr
    have hq := hQsub q hqQ
    have hq0 : q ≠ 0 := by omega
    have hpos1 : 1 ≤ pr.1 := by
      by_contra h0
      have : pr.1 = 0 := by omega
      simp [this] at hpr'
      omega
    have hpos2 : 1 ≤ pr.2 := by
      by_contra h0
      have : pr.2 = 0 := by omega
      simp [this] at hpr'
      omega
    have hle1 : pr.1 ≤ N := by
      have hprod : pr.1 ≤ pr.1 * pr.2 := by
        have := Nat.le_mul_of_pos_right pr.1 (by omega : 0 < pr.2)
        simpa using this
      omega
    have hle2 : pr.2 ≤ N := by
      have hprod : pr.2 ≤ pr.1 * pr.2 := by
        have := Nat.le_mul_of_pos_left pr.2 (by omega : 0 < pr.1)
        simpa [mul_comm] using this
      omega
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hpos1, hle1⟩, ⟨hpos2, hle2⟩⟩, ?_⟩
    rw [hpr'.1]
    exact hqQ
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨q₁, pr₁⟩ := x₁
    obtain ⟨q₂, pr₂⟩ := x₂
    simp only at heq
    have hpr : pr₁ = pr₂ := heq
    subst hpr
    have h1' : pr₁.1 * pr₁.2 = q₁ := by
      simpa using (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx₁).2).1
    have h2' : pr₁.1 * pr₁.2 = q₂ := by
      simpa using (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx₂).2).1
    have hq : q₁ = q₂ := by rw [← h1', ← h2']
    subst hq
    rfl
  · intro pr hpr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpr
    obtain ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hmem⟩ := hpr
    have hq0 : pr.1 * pr.2 ≠ 0 := by positivity
    refine ⟨⟨pr.1 * pr.2, pr⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma]
    exact ⟨hmem, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hq0⟩⟩
  · intro x _
    rfl
private lemma inner_odd_d580_k7q2
    (N d : ℕ) (Y s0 Pd : ℝ)
    (hNY : N = ⌊Y⌋₊) (hs0 : 1 ≤ s0) (hY : 0 ≤ Y)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    (∑ r ∈ Finset.Icc 1 N,
      if d * r ∈ (Finset.Icc 1 N).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Y) then
        (if Squarefree r ∧ Nat.Coprime r d then
          (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd else 0)
      else 0)
    = if Odd d ∧ (d : ℝ) * s0 ≤ Y then
        (d : ℝ) / (Nat.totient d : ℝ) * Pd * sieveG (2 * d) (Y / ((d : ℝ) * s0))
      else 0 := by
  classical
  by_cases hcond : Odd d ∧ (d : ℝ) * s0 ≤ Y
  · rw [if_pos hcond]
    obtain ⟨hOddd, hds⟩ := hcond
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hs0pos : (0 : ℝ) < s0 := by linarith
    have hfloor_le : ⌊Y / ((d : ℝ) * s0)⌋₊ ≤ N := by
      rw [hNY]
      apply Nat.floor_mono
      have h1 : (1 : ℝ) ≤ (d : ℝ) * s0 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith
      exact div_le_self hY h1
    have hmem_eq : ∀ r ∈ Finset.Icc 1 N,
        (d * r ∈ (Finset.Icc 1 N).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Y))
        ↔ (r ≤ ⌊Y / ((d : ℝ) * s0)⌋₊ ∧ Odd r) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hOddq, hqle⟩
        refine ⟨?_, (Nat.odd_mul.mp hOddq).2⟩
        apply Nat.le_floor
        rw [le_div_iff₀ (by positivity)]
        have hqle' : ((d : ℝ) * (r : ℝ)) * s0 ≤ Y := by
          have := hqle
          push_cast at this
          simpa [mul_assoc] using this
        nlinarith
      · rintro ⟨hrR, hOddr⟩
        have hrle : (r : ℝ) ≤ Y / ((d : ℝ) * s0) :=
          (Nat.le_floor_iff (by positivity)).mp hrR
        have hrle' : (r : ℝ) * ((d : ℝ) * s0) ≤ Y := by
          rwa [le_div_iff₀ (by positivity)] at hrle
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · exact Nat.mul_pos (by omega) (by omega)
        · rw [hNY]
          apply Nat.le_floor
          push_cast
          have hdrnn : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) := by positivity
          nlinarith [hrle', hs0, hdrnn]
        · exact Nat.odd_mul.mpr ⟨hOddd, hOddr⟩
        · push_cast
          nlinarith
    have hfil : (Finset.Icc 1 N).filter
        (fun r : ℕ => d * r ∈ (Finset.Icc 1 N).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Y))
        = (Finset.Icc 1 ⌊Y / ((d : ℝ) * s0)⌋₊).filter (fun r : ℕ => Odd r) := by
      ext r
      constructor
      · intro hr
        have hrN := (Finset.mem_filter.mp hr).1
        have h2 := (hmem_eq r hrN).mp (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrN).1, h2.1⟩, h2.2⟩
      · intro hr
        have hr' := Finset.mem_filter.mp hr
        have hIcc := Finset.mem_Icc.mp hr'.1
        have hmemIcc : r ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨hIcc.1, by omega⟩
        exact Finset.mem_filter.mpr
          ⟨hmemIcc, (hmem_eq r hmemIcc).mpr ⟨hIcc.2, hr'.2⟩⟩
    rw [← Finset.sum_filter, hfil]
    rw [← Finset.sum_filter]
    have hfilter_combine :
        ((Finset.Icc 1 ⌊Y / ((d : ℝ) * s0)⌋₊).filter (fun r : ℕ => Odd r)).filter
          (fun r : ℕ => Squarefree r ∧ Nat.Coprime r d)
        = (Finset.Icc 1 ⌊Y / ((d : ℝ) * s0)⌋₊).filter
          (fun r : ℕ => Odd r ∧ Squarefree r ∧ Nat.Coprime r d) := by
      rw [Finset.filter_filter]
    rw [hfilter_combine]
    have hterm : ∀ r : ℕ,
        (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd
          = ((d : ℝ) / (Nat.totient d : ℝ) * Pd) * (1 / (Nat.totient r : ℝ)) := by
      intro r
      field_simp
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    rw [sum_sqfree_coprime_odd_phi_eq_sieveG580_k7q2 d (Y / ((d : ℝ) * s0))]
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro r hr
    have hrmem := Finset.mem_Icc.mp hr
    have hnot : d * r ∉ (Finset.Icc 1 N).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Y) := by
      intro hmem
      apply hcond
      have hf := Finset.mem_filter.mp hmem
      have hodd := (Nat.odd_mul.mp hf.2.1).1
      have hle := hf.2.2
      have hdr : (d * r : ℕ) = d * r := rfl
      have hds' : (d : ℝ) * s0 ≤ Y := by
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrmem.1
        have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
        have hs0pos : (0 : ℝ) < s0 := by linarith
        have hcast : ((d * r : ℕ) : ℝ) = (d : ℝ) * (r : ℝ) := by push_cast; ring
        rw [hcast] at hle
        nlinarith
      exact ⟨hodd, hds'⟩
    simp [hnot]
private lemma inner_even_d_even580_k7q2
    (N2 d : ℕ) (Y s0 Pd : ℝ)
    (hNY : N2 = ⌊2 * Y⌋₊) (hs0 : 1 ≤ s0) (hY : 0 ≤ Y)
    (hd1 : 1 ≤ d) (hEven : Even d) (hdN : d ≤ N2) :
    (∑ r ∈ Finset.Icc 1 N2,
      if d * r ∈ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y) then
        (if Squarefree r ∧ Nat.Coprime r d then
          (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd else 0)
      else 0)
    = if (d : ℝ) * s0 ≤ 2 * Y then
        (d : ℝ) / (Nat.totient d : ℝ) * Pd * sieveG d (2 * Y / ((d : ℝ) * s0))
      else 0 := by
  classical
  by_cases hcond : (d : ℝ) * s0 ≤ 2 * Y
  · rw [if_pos hcond]
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hs0pos : (0 : ℝ) < s0 := by linarith
    have hfloor_le : ⌊2 * Y / ((d : ℝ) * s0)⌋₊ ≤ N2 := by
      rw [hNY]
      apply Nat.floor_mono
      have h1 : (1 : ℝ) ≤ (d : ℝ) * s0 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith
      exact div_le_self (by positivity) h1
    have hmem_eq : ∀ r ∈ Finset.Icc 1 N2,
        (d * r ∈ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y))
        ↔ (r ≤ ⌊2 * Y / ((d : ℝ) * s0)⌋₊) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hEvenq, hqle⟩
        apply Nat.le_floor
        rw [le_div_iff₀ (by positivity)]
        have hqle' : ((d : ℝ) * (r : ℝ)) * s0 ≤ 2 * Y := by
          have := hqle
          push_cast at this
          simpa [mul_assoc] using this
        nlinarith
      · intro hrR
        have hrle : (r : ℝ) ≤ 2 * Y / ((d : ℝ) * s0) :=
          (Nat.le_floor_iff (by positivity)).mp hrR
        have hrle' : (r : ℝ) * ((d : ℝ) * s0) ≤ 2 * Y := by
          rwa [le_div_iff₀ (by positivity)] at hrle
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · exact Nat.mul_pos (by omega) (by omega)
        · rw [hNY]
          apply Nat.le_floor
          push_cast
          have hdrnn : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) := by positivity
          nlinarith [hrle', hs0, hdrnn]
        · exact hEven.mul_right r
        · push_cast
          nlinarith
    have hfil : (Finset.Icc 1 N2).filter
        (fun r : ℕ => d * r ∈ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y))
        = (Finset.Icc 1 ⌊2 * Y / ((d : ℝ) * s0)⌋₊) := by
      ext r
      constructor
      · intro hr
        have hrN := (Finset.mem_filter.mp hr).1
        have h := (hmem_eq r hrN).mp (Finset.mem_filter.mp hr).2
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrN).1, h⟩
      · intro hr
        have hr' := Finset.mem_Icc.mp hr
        have hmemIcc : r ∈ Finset.Icc 1 N2 := by
          exact Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩
        exact Finset.mem_filter.mpr ⟨hmemIcc, (hmem_eq r hmemIcc).mpr hr'.2⟩
    rw [← Finset.sum_filter, hfil]
    rw [← Finset.sum_filter]
    have hfilter_combine :
        (Finset.Icc 1 ⌊2 * Y / ((d : ℝ) * s0)⌋₊).filter
          (fun r : ℕ => Squarefree r ∧ Nat.Coprime r d)
        = (Finset.Icc 1 ⌊2 * Y / ((d : ℝ) * s0)⌋₊).filter
          (fun r : ℕ => Squarefree r ∧ Nat.Coprime r d) := rfl
    have hterm : ∀ r : ℕ,
        (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd
          = ((d : ℝ) / (Nat.totient d : ℝ) * Pd) * (1 / (Nat.totient r : ℝ)) := by
      intro r
      field_simp
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    rw [sum_sqfree_coprime_phi_eq_sieveG580_k7q2 d (2 * Y / ((d : ℝ) * s0))]
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro r hr
    have hrmem := Finset.mem_Icc.mp hr
    have hnot : d * r ∉ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y) := by
      intro hmem
      apply hcond
      have hf := Finset.mem_filter.mp hmem
      have hle := hf.2.2
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrmem.1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hs0pos : (0 : ℝ) < s0 := by linarith
      have hcast : ((d * r : ℕ) : ℝ) = (d : ℝ) * (r : ℝ) := by push_cast; ring
      rw [hcast] at hle
      nlinarith
    simp [hnot]
private lemma inner_even_d_odd580_k7q2
    (N2 d : ℕ) (Y s0 Pd : ℝ)
    (hNY : N2 = ⌊2 * Y⌋₊) (hs0 : 1 ≤ s0) (hY : 0 ≤ Y)
    (hd1 : 1 ≤ d) (hOdd : Odd d) (hdN : d ≤ N2) :
    (∑ r ∈ Finset.Icc 1 N2,
      if d * r ∈ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y) then
        (if Squarefree r ∧ Nat.Coprime r d then
          (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd else 0)
      else 0)
    = if (d : ℝ) * s0 ≤ Y then
        (d : ℝ) / (Nat.totient d : ℝ) * Pd * sieveG (2 * d) (Y / ((d : ℝ) * s0))
      else 0 := by
  classical
  by_cases hcond : (d : ℝ) * s0 ≤ Y
  · rw [if_pos hcond]
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hs0pos : (0 : ℝ) < s0 := by linarith
    have hfloor_le : ⌊Y / ((d : ℝ) * s0)⌋₊ ≤ N2 := by
      rw [hNY]
      apply Nat.floor_mono
      have h1 : (1 : ℝ) ≤ (d : ℝ) * s0 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith
      have h2 : Y / ((d : ℝ) * s0) ≤ Y := div_le_self hY h1
      nlinarith
    have hmem_eq : ∀ r ∈ Finset.Icc 1 N2,
        (d * r ∈ Finset.Icc 1 N2 ∧ Even (d * r) ∧ ((d * r : ℕ) : ℝ) * s0 ≤ 2 * Y)
        ↔ (r ∈ Finset.Icc 1 N2 ∧ Even r ∧ (d : ℝ) * (r : ℝ) * s0 ≤ 2 * Y) := by
      intro r hr
      simp only [Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hEvenq, hqle⟩
        have hEvenr : Even r := by
          by_contra hnr
          have hro : Odd r := Nat.not_even_iff_odd.mp hnr
          exact (Nat.not_odd_iff_even.mpr hEvenq) (Nat.odd_mul.mpr ⟨hOdd, hro⟩)
        have hrI := Finset.mem_Icc.mp hr
        refine ⟨⟨hrI.1, hrI.2⟩, hEvenr, ?_⟩
        have := hqle
        push_cast at this
        simpa [mul_assoc] using this
      · rintro ⟨⟨hr1, hrN⟩, hEvenr, hqle⟩
        have hdrle : ((d * r : ℕ) : ℝ) ≤ 2 * Y := by
          push_cast
          have hm : ((d : ℝ) * (r : ℝ)) * s0 ≤ 2 * Y := by simpa [mul_assoc] using hqle
          have hdnn : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
          have hrnn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.zero_le r
          nlinarith
        have hdrN : d * r ≤ N2 := by
          rw [hNY]
          apply Nat.le_floor
          exact hdrle
        refine ⟨⟨?_, hdrN⟩, ?_, ?_⟩
        · exact Nat.mul_pos (by omega) (by omega)
        · simpa [Nat.mul_comm] using hEvenr.mul_right d
        · push_cast
          simpa [mul_assoc] using hqle
    have hstep1 : (∑ r ∈ Finset.Icc 1 N2,
        if d * r ∈ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y) then
          (if Squarefree r ∧ Nat.Coprime r d then
            (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd else 0)
        else 0)
        = ∑ r ∈ (Finset.Icc 1 N2).filter
            (fun r : ℕ => Even r ∧ (d : ℝ) * (r : ℝ) * s0 ≤ 2 * Y ∧
              Squarefree r ∧ Nat.Coprime r d),
            (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd := by
      rw [← Finset.sum_filter]
      have hf : (Finset.Icc 1 N2).filter
          (fun r : ℕ => d * r ∈ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y))
          = (Finset.Icc 1 N2).filter (fun r : ℕ => Even r ∧ (d : ℝ) * (r : ℝ) * s0 ≤ 2 * Y) := by
        ext r
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hrI, hcond⟩
          obtain ⟨-, hEvenr, hle⟩ := (hmem_eq r hrI).mp hcond
          exact ⟨hrI, hEvenr, hle⟩
        · rintro ⟨hrI, hcond⟩
          exact ⟨hrI, (hmem_eq r hrI).mpr ⟨hrI, hcond.1, hcond.2⟩⟩
      rw [hf, ← Finset.sum_filter]
      have hf2 : ((Finset.Icc 1 N2).filter
            (fun r : ℕ => Even r ∧ (d : ℝ) * (r : ℝ) * s0 ≤ 2 * Y)).filter
            (fun r : ℕ => Squarefree r ∧ Nat.Coprime r d)
          = (Finset.Icc 1 N2).filter
            (fun r : ℕ => Even r ∧ (d : ℝ) * (r : ℝ) * s0 ≤ 2 * Y ∧
              Squarefree r ∧ Nat.Coprime r d) := by
        rw [Finset.filter_filter]
        congr 1
        ext r
        tauto
      rw [hf2]
    rw [hstep1]
    let Rset : Finset ℕ := (Finset.Icc 1 ⌊Y / ((d : ℝ) * s0)⌋₊).filter
      (fun s : ℕ => Odd s ∧ Squarefree s ∧ Nat.Coprime s d)
    have hRbig : ((Finset.Icc 1 N2).filter
        (fun r : ℕ => Even r ∧ (d : ℝ) * (r : ℝ) * s0 ≤ 2 * Y ∧
          Squarefree r ∧ Nat.Coprime r d)) = Rset.image (fun s : ℕ => 2 * s) := by
      ext r
      simp only [Rset, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hr1, hrN⟩, hEvenr, hrle, hsq, hcop⟩
        obtain ⟨s, hs⟩ := hEvenr
        have hr2 : r = 2 * s := by rw [hs]; ring
        refine ⟨s, ?_, hr2.symm⟩
        have hsodd : Odd s := by
          rw [hr2] at hsq
          exact Nat.coprime_two_left.mp (Nat.squarefree_mul_iff.mp hsq).1
        have hsqs : Squarefree s := by
          rw [hr2] at hsq
          exact (Nat.squarefree_mul_iff.mp hsq).2.2
        have hcops : Nat.Coprime s d := by
          rw [hr2] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).2
        have hsle' : (d : ℝ) * ((2 * s : ℕ) : ℝ) * s0 ≤ 2 * Y := by
          simpa [hr2] using hrle
        have hsds : (d : ℝ) * (s : ℝ) * s0 ≤ Y := by
          push_cast at hsle'
          nlinarith
        have hsfloor : s ≤ ⌊Y / ((d : ℝ) * s0)⌋₊ := by
          apply Nat.le_floor
          rw [le_div_iff₀ (by positivity)]
          nlinarith [hsds]
        refine ⟨⟨?_, hsfloor⟩, hsodd, hsqs, hcops⟩
        omega
      · rintro ⟨s, ⟨⟨hs1, hsN⟩, hsodd, hsqs, hcops⟩, rfl⟩
        have hsq2s : Squarefree (2 * s) := by
          rw [Nat.squarefree_mul_iff]
          exact ⟨Nat.coprime_two_left.mpr hsodd, Nat.squarefree_two, hsqs⟩
        have hcop2s : Nat.Coprime (2 * s) d := by
          rw [Nat.coprime_mul_iff_left]
          exact ⟨Nat.coprime_two_left.mpr hOdd, hcops⟩
        have hsle : (s : ℝ) ≤ Y / ((d : ℝ) * s0) :=
          (Nat.le_floor_iff (by positivity)).mp hsN
        have hsle' : (s : ℝ) * ((d : ℝ) * s0) ≤ Y := by
          rwa [le_div_iff₀ (by positivity)] at hsle
        have h1 : (1 : ℝ) ≤ (d : ℝ) * s0 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          nlinarith
        have hsY : (s : ℝ) ≤ Y := by
          have := div_le_self hY h1
          linarith
        have h2sN : 2 * s ≤ N2 := by
          rw [hNY]
          apply Nat.le_floor
          push_cast
          nlinarith
        refine ⟨⟨by omega, h2sN⟩, even_two_mul s, ?_, hsq2s, hcop2s⟩
        push_cast
        nlinarith
    have hinj2 : Set.InjOn (fun s : ℕ => 2 * s) (Rset : Set ℕ) := by
      intro a _ b _ h
      exact Nat.mul_left_cancel (by norm_num : 0 < 2) h
    have hsum_img : (∑ r ∈ Rset.image (fun s : ℕ => 2 * s),
        (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pd)
        = ∑ s ∈ Rset,
            (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient (2 * s) : ℝ)) * Pd :=
      Finset.sum_image hinj2
    rw [hRbig, hsum_img]
    · have hsum_term : ∀ s ∈ Rset,
          (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient (2 * s) : ℝ)) * Pd
            = ((d : ℝ) / (Nat.totient d : ℝ) * Pd) * (1 / (Nat.totient s : ℝ)) := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsodd := hs'.2.1
        have hphi : Nat.totient (2 * s) = Nat.totient s := by
          rw [Nat.totient_mul (Nat.coprime_two_left.mpr hsodd)]
          norm_num
        rw [hphi]
        field_simp
      calc ∑ s ∈ Rset,
              (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient (2 * s) : ℝ)) * Pd
          = ∑ s ∈ Rset, ((d : ℝ) / (Nat.totient d : ℝ) * Pd) * (1 / (Nat.totient s : ℝ)) :=
              Finset.sum_congr rfl hsum_term
        _ = ((d : ℝ) / (Nat.totient d : ℝ) * Pd) * ∑ s ∈ Rset, (1 / (Nat.totient s : ℝ)) := by
              rw [Finset.mul_sum]
        _ = (d : ℝ) / (Nat.totient d : ℝ) * Pd * sieveG (2 * d) (Y / ((d : ℝ) * s0)) := by
              rw [sum_sqfree_coprime_odd_phi_eq_sieveG580_k7q2 d (Y / ((d : ℝ) * s0))]
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro r hr
    have hrmem := Finset.mem_Icc.mp hr
    have hnot : d * r ∉ (Finset.Icc 1 N2).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y) := by
      intro hmem
      apply hcond
      have hf := Finset.mem_filter.mp hmem
      have hle := hf.2.2
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrmem.1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hs0pos : (0 : ℝ) < s0 := by linarith
      have hcast : ((d * r : ℕ) : ℝ) = (d : ℝ) * (r : ℝ) := by push_cast; ring
      rw [hcast] at hle
      have hrEven : Even r := by
        by_contra hnr
        have hro : Odd r := Nat.not_even_iff_odd.mp hnr
        exact (Nat.not_odd_iff_even.mpr hf.2.1) (Nat.odd_mul.mpr ⟨hOdd, hro⟩)
      have hr2 : (2 : ℝ) ≤ r := by
        rcases hrEven with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this] at hk
          simp at hk
          omega
        have : 2 ≤ r := by rw [hk]; omega
        exact_mod_cast this
      nlinarith
    simp [hnot]
private lemma odd_q_sum_reindex580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (α x δ Y s0 : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hs0 : 1 ≤ s0) (hY : 1 ≤ Y)
    (hcop : ∀ n ∈ A, a n ≠ 0 → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Y → Odd q → Nat.Coprime n q) :
    (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Y),
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
    = ∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y),
        (d : ℝ) / (Nat.totient d : ℝ) *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            (fun χ => χ.IsPrimitive),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2) *
          sieveG (2 * d) (Y / ((d : ℝ) * s0)) := by
  classical
  let Pfun : ℕ → ℝ := fun d =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.IsPrimitive),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2
  let Q : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => Odd q ∧ (q : ℝ) * s0 ≤ Y)
  let f : ℕ → ℕ → ℝ := fun d r =>
    if Squarefree r ∧ Nat.Coprime r d then
      (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pfun d else 0
  have hQsub : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ ⌊Y⌋₊ := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hq
    exact hq.1
  have hstep : ∀ q ∈ Q,
      (∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      = ∑ d ∈ q.divisors, f d (q / d) := by
    intro q hq
    have hq1 : 1 ≤ q := (hQsub q hq).1
    have hqs := (Finset.mem_filter.mp hq).2.2
    haveI : NeZero q := ⟨by omega⟩
    have hqleY : (q : ℝ) ≤ Y := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
      have : (q : ℝ) ≤ (q : ℝ) * s0 := by nlinarith
      linarith
    have hOdd : Odd q := (Finset.mem_filter.mp hq).2.1
    rw [← sum_B_charSum_eq_F580_k7q2 A a α q]
    rw [char_decomp_pointwise q hq1 A
      (fun n => a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α))
      (fun n hn hbn => by
        have han : a n ≠ 0 := by
          intro h0; apply hbn; simp [h0]
        exact hcop n hn han q hq1 hqleY hOdd)]
  calc (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Y),
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      = ∑ q ∈ Q, ∑ d ∈ q.divisors, f d (q / d) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hstep q hq
    _ = ∑ pr ∈ ((Finset.Icc 1 ⌊Y⌋₊) ×ˢ (Finset.Icc 1 ⌊Y⌋₊)).filter
          (fun pr => pr.1 * pr.2 ∈ Q), f pr.1 pr.2 :=
        sum_divisors_antidiag_reindex580_k7q2 Q ⌊Y⌋₊ hQsub f
    _ = ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Y⌋₊,
          if d * r ∈ Q then f d r else 0 := by
        rw [Finset.sum_filter, Finset.sum_product]
    _ = ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          if Odd d ∧ (d : ℝ) * s0 ≤ Y then
            (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG (2 * d) (Y / ((d : ℝ) * s0))
          else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdN := Finset.mem_Icc.mp hd
        have h := inner_odd_d580_k7q2 ⌊Y⌋₊ d Y s0 (Pfun d) rfl hs0 (by linarith) hdN.1 hdN.2
        simpa [Q, f] using h
    _ = ∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y),
          (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG (2 * d) (Y / ((d : ℝ) * s0)) := by
        rw [← Finset.sum_filter]
private lemma even_q_sum_reindex580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (α x δ Y s0 : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hs0 : 1 ≤ s0) (hY : 1 ≤ Y)
    (hcop : ∀ n ∈ A, a n ≠ 0 → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Y → Even q → Nat.Coprime n q) :
    (∑ q ∈ (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y),
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
    = (∑ d ∈ (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Y),
        (d : ℝ) / (Nat.totient d : ℝ) *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            (fun χ => χ.IsPrimitive),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2) *
          sieveG d (2 * Y / ((d : ℝ) * s0)))
      + (∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y),
        (d : ℝ) / (Nat.totient d : ℝ) *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            (fun χ => χ.IsPrimitive),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2) *
          sieveG (2 * d) (Y / ((d : ℝ) * s0))) := by
  classical
  let Pfun : ℕ → ℝ := fun d =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.IsPrimitive),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2
  let N2 : ℕ := ⌊2 * Y⌋₊
  let Q : Finset ℕ := (Finset.Icc 1 N2).filter (fun q => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y)
  let f : ℕ → ℕ → ℝ := fun d r =>
    if Squarefree r ∧ Nat.Coprime r d then
      (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient r : ℝ)) * Pfun d else 0
  have hQsub : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ N2 := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hq
    exact hq.1
  have hstep : ∀ q ∈ Q,
      (∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      = ∑ d ∈ q.divisors, f d (q / d) := by
    intro q hq
    have hq1 : 1 ≤ q := (hQsub q hq).1
    have hqs := (Finset.mem_filter.mp hq).2.2
    haveI : NeZero q := ⟨by omega⟩
    have hqleY : (q : ℝ) ≤ 2 * Y := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
      have : (q : ℝ) ≤ (q : ℝ) * s0 := by nlinarith
      linarith
    have hEven : Even q := (Finset.mem_filter.mp hq).2.1
    rw [← sum_B_charSum_eq_F580_k7q2 A a α q]
    rw [char_decomp_pointwise q hq1 A
      (fun n => a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α))
      (fun n hn hbn => by
        have han : a n ≠ 0 := by
          intro h0; apply hbn; simp [h0]
        exact hcop n hn han q hq1 hqleY hEven)]
  calc (∑ q ∈ (Finset.Icc 1 ⌊2 * Y⌋₊).filter
        (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Y),
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      = ∑ q ∈ Q, ∑ d ∈ q.divisors, f d (q / d) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hstep q hq
    _ = ∑ pr ∈ ((Finset.Icc 1 N2) ×ˢ (Finset.Icc 1 N2)).filter
          (fun pr => pr.1 * pr.2 ∈ Q), f pr.1 pr.2 :=
        sum_divisors_antidiag_reindex580_k7q2 Q N2 hQsub f
    _ = ∑ d ∈ Finset.Icc 1 N2, ∑ r ∈ Finset.Icc 1 N2,
          if d * r ∈ Q then f d r else 0 := by
        rw [Finset.sum_filter, Finset.sum_product]
    _ = ∑ d ∈ Finset.Icc 1 N2,
          if Even d then
            (if (d : ℝ) * s0 ≤ 2 * Y then
              (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG d (2 * Y / ((d : ℝ) * s0))
             else 0)
          else
            (if Odd d ∧ (d : ℝ) * s0 ≤ Y then
              (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG (2 * d) (Y / ((d : ℝ) * s0))
             else 0) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdN := Finset.mem_Icc.mp hd
        by_cases hEven : Even d
        · have h := inner_even_d_even580_k7q2 N2 d Y s0 (Pfun d) rfl hs0 (by linarith) hdN.1 hEven hdN.2
          rw [if_pos hEven]
          simpa [Q, f, N2] using h
        · have hOdd : Odd d := Nat.not_even_iff_odd.mp hEven
          have h := inner_even_d_odd580_k7q2 N2 d Y s0 (Pfun d) rfl hs0 (by linarith) hdN.1 hOdd hdN.2
          rw [if_neg hEven]
          simpa [Q, f, N2, hOdd] using h
    _ = (∑ d ∈ (Finset.Icc 1 N2).filter (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Y),
          (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG d (2 * Y / ((d : ℝ) * s0)))
        + ∑ d ∈ (Finset.Icc 1 N2).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y),
          (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG (2 * d) (Y / ((d : ℝ) * s0)) := by
        have hsplit : ∀ d ∈ Finset.Icc 1 N2,
            (if Even d then
              (if (d : ℝ) * s0 ≤ 2 * Y then
                (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG d (2 * Y / ((d : ℝ) * s0))
               else 0)
             else
              (if Odd d ∧ (d : ℝ) * s0 ≤ Y then
                (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG (2 * d) (Y / ((d : ℝ) * s0))
               else 0))
            = (if Even d ∧ (d : ℝ) * s0 ≤ 2 * Y then
                (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG d (2 * Y / ((d : ℝ) * s0))
               else 0)
              + (if Odd d ∧ (d : ℝ) * s0 ≤ Y then
                (d : ℝ) / (Nat.totient d : ℝ) * Pfun d * sieveG (2 * d) (Y / ((d : ℝ) * s0))
               else 0) := by
          intro d _
          by_cases hE : Even d
          · have hO : ¬ Odd d := (Nat.not_odd_iff_even.mpr hE)
            simp [hE, hO, and_assoc]
          · have hO : Odd d := Nat.not_even_iff_odd.mp hE
            simp [hE, hO]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
        · rw [← Finset.sum_filter]
    _ = (∑ d ∈ (Finset.Icc 1 ⌊2 * Y⌋₊).filter
            (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Y),
          (d : ℝ) / (Nat.totient d : ℝ) *
            (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2) *
            sieveG d (2 * Y / ((d : ℝ) * s0)))
      + (∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y),
          (d : ℝ) / (Nat.totient d : ℝ) *
            (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2) *
            sieveG (2 * d) (Y / ((d : ℝ) * s0))) := by
        dsimp only [Pfun, N2]
        have hFilter : (Finset.Icc 1 ⌊2 * Y⌋₊).filter
              (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y)
            = (Finset.Icc 1 ⌊Y⌋₊).filter
              (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Y) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hHo, hle⟩
            refine ⟨⟨h1, ?_⟩, hHo, hle⟩
            apply Nat.le_floor
            have hds : (d : ℝ) ≤ (d : ℝ) * s0 := by
              have hdnn : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
              simpa using mul_le_mul_of_nonneg_left hs0 hdnn
            linarith
          · rintro ⟨⟨h1, h2⟩, hHo, hle⟩
            refine ⟨⟨h1, ?_⟩, hHo, hle⟩
            apply Nat.le_floor
            have hdle : (d : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast h2
            have hfloor : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Y := Nat.floor_le (by linarith)
            linarith
        rw [hFilter]
private lemma one_le_sieveG580_k7q2 (q : ℕ) (R : ℝ) (hR : 1 ≤ R) : 1 ≤ sieveG q R := by
  unfold sieveG
  have hmem : 1 ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.one_le_floor_iff R |>.mpr hR⟩, by simp⟩
  have h := Finset.single_le_sum (f := fun r : ℕ =>
      ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / (Nat.totient r : ℝ))
    (fun r _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hmem
  simpa using h
private lemma support_coprime580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (x δ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ)
    (hsupport : ∀ n ∈ A, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0)
    (hx4 : 4 ≤ x) :
    (∀ n ∈ A, a n ≠ 0 → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt (x / (2 * δ)) →
      Odd q → Nat.Coprime n q)
    ∧ (∀ n ∈ A, a n ≠ 0 → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Real.sqrt (x / (2 * δ)) →
      Even q → Nat.Coprime n q) := by
  have hxpos : 0 < x := hx
  have hδpos : 0 < δ := by linarith
  have hsqrtx : (2 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hQlt : Real.sqrt (x / (2 * δ)) < Real.sqrt x := by
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hdata : ∀ n ∈ A, a n ≠ 0 → n.Prime ∧ Real.sqrt x < (n : ℝ) ∧ Odd n := by
    intro n hn han
    have hnot : ¬(¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x) := fun h => han (hsupport n hn h)
    have hnp : n.Prime := by by_contra h; exact hnot (Or.inl h)
    have hngt : Real.sqrt x < (n : ℝ) := by
      by_contra h; exact hnot (Or.inr (le_of_not_gt h))
    have hn2 : n ≠ 2 := by
      intro h; subst h; norm_num at hngt; linarith
    exact ⟨hnp, hngt, hnp.odd_of_ne_two hn2⟩
  constructor
  · intro n hn han q hq hqQ hqOdd
    obtain ⟨hnp, hngt, hnodd⟩ := hdata n hn han
    by_contra hcop
    have hndvd : n ∣ q := by
      by_contra h
      exact hcop (hnp.coprime_iff_not_dvd.mpr h)
    have hnle : n ≤ q := Nat.le_of_dvd (by omega) hndvd
    have hqlt : (q : ℝ) < (n : ℝ) := by linarith
    have : q < n := by exact_mod_cast hqlt
    omega
  · intro n hn han q hq hqQ hqEven
    obtain ⟨hnp, hngt, hnodd⟩ := hdata n hn han
    by_contra hcop
    have hndvd : n ∣ q := by
      by_contra h
      exact hcop (hnp.coprime_iff_not_dvd.mpr h)
    have h2dvd : 2 ∣ q := even_iff_two_dvd.mp hqEven
    have h2ndvd : 2 * n ∣ q :=
      (Nat.coprime_two_left.mpr hnodd).mul_dvd_of_dvd_of_dvd h2dvd hndvd
    have h2nle : 2 * n ≤ q := Nat.le_of_dvd (by omega) h2ndvd
    have h2nR : (2 : ℝ) * (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2nle
    have hQ2 : 2 * Real.sqrt (x / (2 * δ)) < 2 * (n : ℝ) := by
      have : Real.sqrt (x / (2 * δ)) < (n : ℝ) := by linarith
      linarith
    linarith
private lemma q_mul_max_le_iff580_k7q2 {x δ Y q α : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hq : 0 < q) (hY : 0 < Y) :
    q * max 1 (2 * |α| * x / δ) ≤ Y ↔ q ≤ Y ∧ |α| ≤ δ * Y / (2 * q * x) := by
  constructor
  · intro h
    have hqle : q ≤ Y := by
      have h1 : (1 : ℝ) ≤ max 1 (2 * |α| * x / δ) := le_max_left _ _
      have := mul_le_mul_of_nonneg_left h1 hq.le
      simpa using le_trans this h
    have h2 : 2 * |α| * x / δ ≤ max 1 (2 * |α| * x / δ) := le_max_right _ _
    have hq2 : q * (2 * |α| * x / δ) ≤ Y :=
      le_trans (mul_le_mul_of_nonneg_left h2 hq.le) h
    have hq2' : 2 * q * |α| * x ≤ δ * Y := by
      have e : q * (2 * |α| * x / δ) = (2 * q * |α| * x) / δ := by ring
      rw [e] at hq2
      have := (div_le_iff₀ hδ).mp hq2
      linarith
    refine ⟨hqle, ?_⟩
    rw [le_div_iff₀ (by positivity : 0 < 2 * q * x)]
    nlinarith [hq2']
  · rintro ⟨hqle, hαle⟩
    have hmax : max 1 (2 * |α| * x / δ) ≤ Y / q := by
      apply max_le
      · rw [le_div_iff₀ hq]; linarith
      · rw [div_le_div_iff₀ hδ hq]
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * q * x)).mp hαle
        nlinarith [h2]
    calc q * max 1 (2 * |α| * x / δ) ≤ q * (Y / q) :=
        mul_le_mul_of_nonneg_left hmax hq.le
      _ = Y := by field_simp
private lemma continuous_Fq580_k7q2 (A : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) :
    Continuous fun α : ℝ =>
      ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
  apply continuous_finsetSum
  intro b _
  exact ((continuous_expSum_p2_k7q2 A a).comp
    (continuous_const.add continuous_id)).norm.pow 2
private lemma indicator_cond_Fq580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) (x δ Y : ℝ)
    (hx : 0 < x) (hδ : 0 < δ) (hY : 0 < Y) (hq1 : 1 ≤ q) (hqY : (q : ℝ) ≤ Y) :
    (∫ α : ℝ, if (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y then
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2
      else 0)
      = ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)),
          ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let W : ℝ := δ * Y / (2 * (q : ℝ) * x)
  have hW : 0 ≤ W := by
    apply div_nonneg (mul_nonneg hδ.le hY.le)
    positivity
  let Fq : ℝ → ℝ := fun α =>
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2
  have hiff : ∀ α : ℝ, ((q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y) ↔ |α| ≤ W := by
    intro α
    rw [q_mul_max_le_iff580_k7q2 hx hδ hqpos hY]
    exact and_iff_right hqY
  have hcongr : (fun α : ℝ => if (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y then Fq α else 0)
      = Set.indicator (Set.Icc (-W) W) Fq := by
    funext α
    by_cases h : |α| ≤ W
    · have hP : (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y := (hiff α).mpr h
      rw [if_pos hP]
      have hmem : α ∈ Set.Icc (-W) W := by
        rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp h]
      rw [Set.indicator_of_mem hmem]
    · have hP : ¬ ((q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y) := fun h' => h ((hiff α).mp h')
      rw [if_neg hP]
      exact (Set.indicator_of_notMem (by
        intro hmem
        apply h
        have := Set.mem_Icc.mp hmem
        rw [abs_le]; constructor <;> linarith) Fq).symm
  change (∫ α : ℝ, if (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y then Fq α else 0)
      = ∫ α in (-(δ * Y / (2 * (q : ℝ) * x)))..(δ * Y / (2 * (q : ℝ) * x)), Fq α
  rw [hcongr, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -W ≤ W)]
private lemma integrable_cond_Fq580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) (x δ Y : ℝ)
    (hx : 0 < x) (hδ : 0 < δ) (hY : 0 < Y) (hq1 : 1 ≤ q) (hqY : (q : ℝ) ≤ Y) :
    Integrable (fun α : ℝ => if (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y then
        ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2
      else 0) volume := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let W : ℝ := δ * Y / (2 * (q : ℝ) * x)
  let Fq : ℝ → ℝ := fun α =>
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2
  have hiff : ∀ α : ℝ, ((q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y) ↔ |α| ≤ W := by
    intro α
    rw [q_mul_max_le_iff580_k7q2 hx hδ hqpos hY]
    exact and_iff_right hqY
  have hcongr : (fun α : ℝ => if (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y then Fq α else 0)
      = Set.indicator (Set.Icc (-W) W) Fq := by
    funext α
    by_cases h : |α| ≤ W
    · have hP : (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y := (hiff α).mpr h
      rw [if_pos hP]
      have hmem : α ∈ Set.Icc (-W) W := by
        rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp h]
      rw [Set.indicator_of_mem hmem]
    · have hP : ¬ ((q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y) := fun h' => h ((hiff α).mp h')
      rw [if_neg hP]
      exact (Set.indicator_of_notMem (by
        intro hmem
        apply h
        have := Set.mem_Icc.mp hmem
        rw [abs_le]; constructor <;> linarith) Fq).symm
  change Integrable (fun α : ℝ => if (q : ℝ) * max 1 (2 * |α| * x / δ) ≤ Y
    then Fq α else 0) volume
  rw [hcongr]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((continuous_Fq580_k7q2 A a q).integrableOn_Icc)
/-- `G_q(R) ≥ 0`, immediate from (5.5) since every summand `μ²(r)/φ(r)` is nonnegative. -/
private lemma sieveG_nonneg_580_k7q2 (q : ℕ) (R : ℝ) : 0 ≤ sieveG q R := by
  unfold sieveG
  exact Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
private lemma T_G_compare580_k7q2
    (x δ Q₀ M s0 : ℝ) (T : ℕ → ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2)
    (hs0 : 1 ≤ s0) (hT : ∀ d, 0 ≤ T d)
    (hM : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Q₀ → Even q → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * Q₀ / q →
        sieveG q (2 * Q₀ / (s * q)) / sieveG q (2 * Real.sqrt (x / (2 * δ)) / (s * q)) ≤ M) :
    2 * (∑ d ∈ (Finset.Icc 1 ⌊Q₀⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q₀),
       T d * sieveG (2 * d) (Q₀ / ((d : ℝ) * s0)))
    + (∑ d ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter
        (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q₀),
       T d * sieveG d (2 * Q₀ / ((d : ℝ) * s0)))
    ≤ M * (2 * (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter
        (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Real.sqrt (x / (2 * δ))),
       T d * sieveG (2 * d) (Real.sqrt (x / (2 * δ)) / ((d : ℝ) * s0)))
      + (∑ d ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter
        (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Real.sqrt (x / (2 * δ))),
       T d * sieveG d (2 * Real.sqrt (x / (2 * δ)) / ((d : ℝ) * s0)))) := by
  classical
  have hδ0 : 0 < δ := by linarith
  set Q := Real.sqrt (x / (2 * δ)) with hQdef
  have hQ0le : Q₀ ≤ Q := by
    have hsq : Q₀ ^ 2 ≤ x / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := Real.le_sqrt_of_sq_le hsq
    simpa [hQdef] using this
  have hM0 : 0 ≤ M := by
    have h2le : ((2 : ℕ) : ℝ) ≤ 2 * Q₀ := by
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]; linarith
    have hs2 : (1 : ℝ) ≤ 2 * Q₀ / ((2 : ℕ) : ℝ) := by
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2, le_div_iff₀ (by norm_num)]
      linarith
    have h := hM 2 (by norm_num) h2le even_two 1 le_rfl hs2
    have hQ : 2 * Q₀ / (1 * ((2 : ℕ) : ℝ)) = Q₀ := by
      push_cast; field_simp
    have hQ' : 2 * Q / (1 * ((2 : ℕ) : ℝ)) = Q := by
      push_cast; field_simp
    rw [hQ, hQ'] at h
    exact le_trans (div_nonneg (sieveG_nonneg_580_k7q2 _ _) (sieveG_nonneg_580_k7q2 _ _)) h
  have hterm_odd : ∀ d ∈ (Finset.Icc 1 ⌊Q₀⌋₊).filter
      (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q₀),
      T d * sieveG (2 * d) (Q₀ / ((d : ℝ) * s0))
        ≤ M * (T d * sieveG (2 * d) (Q / ((d : ℝ) * s0))) := by
    intro d hd
    have hdI := Finset.mem_filter.mp hd
    have hdIcc := Finset.mem_Icc.mp hdI.1
    have hds := hdI.2.2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hs0pos : (0 : ℝ) < s0 := by linarith
    have hdQ0 : (d : ℝ) ≤ Q₀ := by
      have h1 : (d : ℝ) ≤ (d : ℝ) * s0 := by nlinarith
      linarith
    have h2d_le : ((2 * d : ℕ) : ℝ) ≤ 2 * Q₀ := by
      push_cast; linarith
    have hsle : s0 ≤ 2 * Q₀ / ((2 * d : ℕ) : ℝ) := by
      have h2dpos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * d by omega)
      rw [le_div_iff₀ h2dpos]
      push_cast
      linarith
    have h := hM (2 * d) (by omega) h2d_le (even_two_mul d) s0 hs0 hsle
    have harg1 : 2 * Q₀ / (s0 * ((2 * d : ℕ) : ℝ)) = Q₀ / ((d : ℝ) * s0) := by
      field_simp; push_cast; ring
    have harg2 : 2 * Q / (s0 * ((2 * d : ℕ) : ℝ)) = Q / ((d : ℝ) * s0) := by
      field_simp; push_cast; ring
    rw [harg1, harg2] at h
    have hQds : 1 ≤ Q / ((d : ℝ) * s0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hden : 0 < sieveG (2 * d) (Q / ((d : ℝ) * s0)) :=
      lt_of_lt_of_le zero_lt_one (one_le_sieveG580_k7q2 _ _ hQds)
    have hGle : sieveG (2 * d) (Q₀ / ((d : ℝ) * s0)) ≤
        M * sieveG (2 * d) (Q / ((d : ℝ) * s0)) := by
      rwa [div_le_iff₀ hden] at h
    calc T d * sieveG (2 * d) (Q₀ / ((d : ℝ) * s0))
        ≤ T d * (M * sieveG (2 * d) (Q / ((d : ℝ) * s0))) :=
          mul_le_mul_of_nonneg_left hGle (hT d)
      _ = M * (T d * sieveG (2 * d) (Q / ((d : ℝ) * s0))) := by ring
  have hterm_even : ∀ d ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter
      (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q₀),
      T d * sieveG d (2 * Q₀ / ((d : ℝ) * s0))
        ≤ M * (T d * sieveG d (2 * Q / ((d : ℝ) * s0))) := by
    intro d hd
    have hdI := Finset.mem_filter.mp hd
    have hdIcc := Finset.mem_Icc.mp hdI.1
    have hdEven := hdI.2.1
    have hds := hdI.2.2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hs0pos : (0 : ℝ) < s0 := by linarith
    have hdQ0 : (d : ℝ) ≤ 2 * Q₀ := by
      have h1 : (d : ℝ) ≤ (d : ℝ) * s0 := by nlinarith
      linarith
    have hsle : s0 ≤ 2 * Q₀ / d := by
      rw [le_div_iff₀ hdpos]; linarith
    have h := hM d (by omega) hdQ0 hdEven s0 hs0 hsle
    have hQds : 1 ≤ (2 * Q) / ((d : ℝ) * s0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hQ0le, hdQ0]
    have hden : 0 < sieveG d (2 * Q / ((d : ℝ) * s0)) :=
      lt_of_lt_of_le zero_lt_one (one_le_sieveG580_k7q2 _ _ hQds)
    have hGle : sieveG d (2 * Q₀ / ((d : ℝ) * s0)) ≤
        M * sieveG d (2 * Q / ((d : ℝ) * s0)) := by
      have h' := h
      simp only [mul_comm s0 (d : ℝ)] at h'
      rwa [div_le_iff₀ hden] at h'
    calc T d * sieveG d (2 * Q₀ / ((d : ℝ) * s0))
        ≤ T d * (M * sieveG d (2 * Q / ((d : ℝ) * s0))) :=
          mul_le_mul_of_nonneg_left hGle (hT d)
      _ = M * (T d * sieveG d (2 * Q / ((d : ℝ) * s0))) := by ring
  have hsubOdd : (Finset.Icc 1 ⌊Q₀⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q₀)
      ⊆ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q) := by
    intro d hd
    have hf := Finset.mem_filter.mp hd
    have hI := Finset.mem_Icc.mp hf.1
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hI.1, ?_⟩, hf.2.1, ?_⟩
    · apply Nat.le_floor
      have hdQ0 : (d : ℝ) ≤ Q₀ := by
        have h1 : (d : ℝ) ≤ (d : ℝ) * s0 := by
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          nlinarith
        linarith
      linarith
    · linarith [hf.2.2]
  have hsubEven : (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter
      (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q₀)
      ⊆ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q) := by
    intro d hd
    have hf := Finset.mem_filter.mp hd
    have hI := Finset.mem_Icc.mp hf.1
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hI.1, ?_⟩, hf.2.1, ?_⟩
    · apply Nat.le_floor
      have hdQ0 : (d : ℝ) ≤ 2 * Q₀ := by
        have h1 : (d : ℝ) ≤ (d : ℝ) * s0 := by
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          nlinarith
        linarith
      linarith
    · linarith [hf.2.2]
  have hsOdd := Finset.sum_le_sum hterm_odd
  have hsEven := Finset.sum_le_sum hterm_even
  have hsumOdd := hsOdd.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubOdd
    (fun d _ _ => mul_nonneg hM0 (mul_nonneg (hT d) (sieveG_nonneg_580_k7q2 _ _))))
  have hsumEven := hsEven.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubEven
    (fun d _ _ => mul_nonneg hM0 (mul_nonneg (hT d) (sieveG_nonneg_580_k7q2 _ _))))
  have h1 : (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q),
      M * (T d * sieveG (2 * d) (Q / ((d : ℝ) * s0))))
      = M * ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q),
        T d * sieveG (2 * d) (Q / ((d : ℝ) * s0)) := by rw [Finset.mul_sum]
  have h2 : (∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q),
      M * (T d * sieveG d (2 * Q / ((d : ℝ) * s0))))
      = M * ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q),
        T d * sieveG d (2 * Q / ((d : ℝ) * s0)) := by rw [Finset.mul_sum]
  simp only [Q] at hsumOdd hsumEven h1 h2 ⊢
  linarith [hsumOdd, hsumEven]
private lemma integrable_finset_sum580_k7q2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ => ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma stepA_le_M_farey580_k7q2
    (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ M : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2)
    (hx4 : 4 ≤ x)
    (hsupport : ∀ n ∈ A, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0)
    (hM : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Q₀ → Even q → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * Q₀ / q →
        sieveG q (2 * Q₀ / (s * q)) / sieveG q (2 * Real.sqrt (x / (2 * δ)) / (s * q)) ≤ M) :
    (∑ q ∈ (Finset.Icc 1 ⌊Q₀⌋₊).filter (fun q : ℕ => Odd q),
        ∫ α in (-(δ * Q₀ / (2 * (q : ℝ) * x)))..(δ * Q₀ / (2 * (q : ℝ) * x)),
          ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      + (∑ q ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q : ℕ => Even q),
        ∫ α in (-(δ * Q₀ / ((q : ℝ) * x)))..(δ * Q₀ / ((q : ℝ) * x)),
          ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
    ≤ M * ((∑ q ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter (fun q : ℕ => Odd q),
        ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (2 * (q : ℝ) * x)))..
          (δ * Real.sqrt (x / (2 * δ)) / (2 * (q : ℝ) * x)),
          ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)
      + (∑ q ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter (fun q : ℕ => Even q),
        ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / ((q : ℝ) * x)))..
          (δ * Real.sqrt (x / (2 * δ)) / ((q : ℝ) * x)),
          ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2)) := by
  classical
  have hδ0 : 0 < δ := by linarith
  set Q := Real.sqrt (x / (2 * δ)) with hQdef
  have hQ0le : Q₀ ≤ Q := by
    have hsq : Q₀ ^ 2 ≤ x / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    simpa [hQdef] using Real.le_sqrt_of_sq_le hsq
  let s : ℝ → ℝ := fun α => max 1 (2 * |α| * x / δ)
  let Fq : ℕ → ℝ → ℝ := fun q α =>
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + α))‖ ^ 2
  let Sod : ℝ → Finset ℕ := fun Y => (Finset.Icc 1 ⌊Y⌋₊).filter (fun q : ℕ => Odd q)
  let Sev : ℝ → Finset ℕ := fun Y => (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun q : ℕ => Even q)
  let L : ℝ → ℝ := fun α =>
    (∑ q ∈ Sod Q₀, if (q : ℝ) * s α ≤ Q₀ then Fq q α else 0)
    + (∑ q ∈ Sev Q₀, if (q : ℝ) * s α ≤ 2 * Q₀ then Fq q α else 0)
  let R : ℝ → ℝ := fun α =>
    (∑ q ∈ Sod Q, if (q : ℝ) * s α ≤ Q then Fq q α else 0)
    + (∑ q ∈ Sev Q, if (q : ℝ) * s α ≤ 2 * Q then Fq q α else 0)
  have hOddEq : ∀ q ∈ Sod Q₀,
      (∫ α in (-(δ * Q₀ / (2 * (q : ℝ) * x)))..(δ * Q₀ / (2 * (q : ℝ) * x)), Fq q α)
      = ∫ α : ℝ, if (q : ℝ) * s α ≤ Q₀ then Fq q α else 0 := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqY : (q : ℝ) ≤ Q₀ := by
      have h1 : (q : ℝ) ≤ (⌊Q₀⌋₊ : ℝ) := by exact_mod_cast hqI.2
      have h2 : ((⌊Q₀⌋₊ : ℕ) : ℝ) ≤ Q₀ := Nat.floor_le (by linarith)
      linarith
    simpa [Fq, s] using
      (indicator_cond_Fq580_k7q2 A a q x δ Q₀ hx hδ0 (by linarith) hqI.1 hqY).symm
  have hEvenEq : ∀ q ∈ Sev Q₀,
      (∫ α in (-(δ * Q₀ / ((q : ℝ) * x)))..(δ * Q₀ / ((q : ℝ) * x)), Fq q α)
      = ∫ α : ℝ, if (q : ℝ) * s α ≤ 2 * Q₀ then Fq q α else 0 := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqY : (q : ℝ) ≤ 2 * Q₀ := by
      have h1 : (q : ℝ) ≤ (⌊2 * Q₀⌋₊ : ℝ) := by exact_mod_cast hqI.2
      have h2 : ((⌊2 * Q₀⌋₊ : ℕ) : ℝ) ≤ 2 * Q₀ := Nat.floor_le (by linarith)
      linarith
    have hw : δ * (2 * Q₀) / (2 * ((q : ℝ) * x)) = δ * Q₀ / ((q : ℝ) * x) := by
      field_simp
    simpa [Fq, s, hw, mul_assoc] using
      (indicator_cond_Fq580_k7q2 A a q x δ (2 * Q₀) hx hδ0 (by linarith) hqI.1 hqY).symm
  have hOddQ : ∀ q ∈ Sod Q,
      (∫ α in (-(δ * Q / (2 * (q : ℝ) * x)))..(δ * Q / (2 * (q : ℝ) * x)), Fq q α)
      = ∫ α : ℝ, if (q : ℝ) * s α ≤ Q then Fq q α else 0 := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqY : (q : ℝ) ≤ Q := by
      have h1 : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hqI.2
      have h2 : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le (by linarith [hQ0le, hQ₀])
      linarith
    simpa [Fq, s, Q] using
      (indicator_cond_Fq580_k7q2 A a q x δ Q hx hδ0 (by linarith) hqI.1 hqY).symm
  have hEvenQ : ∀ q ∈ Sev Q,
      (∫ α in (-(δ * Q / ((q : ℝ) * x)))..(δ * Q / ((q : ℝ) * x)), Fq q α)
      = ∫ α : ℝ, if (q : ℝ) * s α ≤ 2 * Q then Fq q α else 0 := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqY : (q : ℝ) ≤ 2 * Q := by
      have h1 : (q : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hqI.2
      have h2 : ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith [hQ0le, hQ₀])
      linarith
    have hw : δ * (2 * Q) / (2 * ((q : ℝ) * x)) = δ * Q / ((q : ℝ) * x) := by
      field_simp
    simpa [Fq, s, hw, mul_assoc] using
      (indicator_cond_Fq580_k7q2 A a q x δ (2 * Q) hx hδ0 (by linarith) hqI.1 hqY).symm
  have hCondInt : ∀ (Y : ℝ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Y → 0 < Y →
      Integrable (fun α : ℝ => if (q : ℝ) * s α ≤ Y then Fq q α else 0) volume := by
    intro Y q hq1 hqY hY
    simpa [Fq, s] using integrable_cond_Fq580_k7q2 A a q x δ Y hx hδ0 hY hq1 hqY
  have hqLeFloor : ∀ (Y : ℝ) (q : ℕ), 0 ≤ Y → q ∈ (Finset.Icc 1 ⌊Y⌋₊) → (q : ℝ) ≤ Y := by
    intro Y q hY0 hq
    have hqI := Finset.mem_Icc.mp hq
    have h1 : (q : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hqI.2
    have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Y := Nat.floor_le hY0
    linarith
  have hIntOdd : ∀ Y : ℝ, 0 < Y →
      Integrable (fun α : ℝ => ∑ q ∈ Sod Y, if (q : ℝ) * s α ≤ Y then Fq q α else 0) volume := by
    intro Y hY
    exact integrable_finset_sum580_k7q2 (Sod Y) (fun q hq => by
      have hqI := Finset.mem_filter.mp hq
      have hqle := hqLeFloor Y q hY.le hqI.1
      exact hCondInt Y q (Finset.mem_Icc.mp hqI.1).1 hqle hY)
  have hIntEven : ∀ Y : ℝ, 0 < Y →
      Integrable (fun α : ℝ => ∑ q ∈ Sev Y, if (q : ℝ) * s α ≤ 2 * Y then Fq q α else 0) volume := by
    intro Y hY
    exact integrable_finset_sum580_k7q2 (Sev Y) (fun q hq => by
      have hqI := Finset.mem_filter.mp hq
      have hqle := hqLeFloor (2 * Y) q (by linarith) hqI.1
      exact hCondInt (2 * Y) q (Finset.mem_Icc.mp hqI.1).1 hqle (by linarith))
  have hL_int : (∑ q ∈ Sod Q₀,
        ∫ α in (-(δ * Q₀ / (2 * (q : ℝ) * x)))..(δ * Q₀ / (2 * (q : ℝ) * x)), Fq q α)
      + (∑ q ∈ Sev Q₀,
        ∫ α in (-(δ * Q₀ / ((q : ℝ) * x)))..(δ * Q₀ / ((q : ℝ) * x)), Fq q α)
      = ∫ α : ℝ, L α := by
    simp only [L]
    rw [MeasureTheory.integral_add (hIntOdd Q₀ (by linarith)) (hIntEven Q₀ (by linarith))]
    congr 1
    · rw [Finset.sum_congr rfl hOddEq]
      exact (MeasureTheory.integral_finsetSum (Sod Q₀) (fun q hq => by
        have hqI := Finset.mem_filter.mp hq
        have hqle := hqLeFloor Q₀ q (by linarith) hqI.1
        exact hCondInt Q₀ q (Finset.mem_Icc.mp hqI.1).1 hqle (by linarith))).symm
    · rw [Finset.sum_congr rfl hEvenEq]
      exact (MeasureTheory.integral_finsetSum (Sev Q₀) (fun q hq => by
        have hqI := Finset.mem_filter.mp hq
        have hqle := hqLeFloor (2 * Q₀) q (by linarith) hqI.1
        exact hCondInt (2 * Q₀) q (Finset.mem_Icc.mp hqI.1).1 hqle (by linarith))).symm
  have hR_int : (∑ q ∈ Sod Q,
        ∫ α in (-(δ * Q / (2 * (q : ℝ) * x)))..(δ * Q / (2 * (q : ℝ) * x)), Fq q α)
      + (∑ q ∈ Sev Q,
        ∫ α in (-(δ * Q / ((q : ℝ) * x)))..(δ * Q / ((q : ℝ) * x)), Fq q α)
      = ∫ α : ℝ, R α := by
    simp only [R]
    have hQpos : 0 < Q := by linarith [hQ0le, hQ₀]
    rw [MeasureTheory.integral_add (hIntOdd Q hQpos) (hIntEven Q hQpos)]
    congr 1
    · rw [Finset.sum_congr rfl hOddQ]
      exact (MeasureTheory.integral_finsetSum (Sod Q) (fun q hq => by
        have hqI := Finset.mem_filter.mp hq
        have hqle := hqLeFloor Q q hQpos.le hqI.1
        exact hCondInt Q q (Finset.mem_Icc.mp hqI.1).1 hqle hQpos)).symm
    · rw [Finset.sum_congr rfl hEvenQ]
      exact (MeasureTheory.integral_finsetSum (Sev Q) (fun q hq => by
        have hqI := Finset.mem_filter.mp hq
        have hqle := hqLeFloor (2 * Q) q (by linarith) hqI.1
        exact hCondInt (2 * Q) q (Finset.mem_Icc.mp hqI.1).1 hqle (by linarith))).symm
  obtain ⟨hcopOdd, hcopEven⟩ := support_coprime580_k7q2 A a x δ hx hδ hsupport hx4
  have hpoint : ∀ α : ℝ, L α ≤ M * R α := by
    intro α
    set s0 : ℝ := s α with hs0def
    have hs0 : 1 ≤ s0 := le_max_left _ _
    let Pfun : ℕ → ℝ := fun d =>
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) * χ (n : ZMod d)‖ ^ 2
    have hOddL : (∑ q ∈ Sod Q₀, if (q : ℝ) * s0 ≤ Q₀ then Fq q α else 0)
        = ∑ q ∈ (Finset.Icc 1 ⌊Q₀⌋₊).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Q₀),
            Fq q α := by
      simp only [Sod, Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hqO : Odd q <;> by_cases hqs : (q : ℝ) * s0 ≤ Q₀ <;> simp [hqO, hqs]
    have hEvenL : (∑ q ∈ Sev Q₀, if (q : ℝ) * s0 ≤ 2 * Q₀ then Fq q α else 0)
        = ∑ q ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter
            (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Q₀), Fq q α := by
      simp only [Sev, Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hqE : Even q <;> by_cases hqs : (q : ℝ) * s0 ≤ 2 * Q₀ <;> simp [hqE, hqs]
    have hOddR : (∑ q ∈ Sod Q, if (q : ℝ) * s0 ≤ Q then Fq q α else 0)
        = ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Odd q ∧ (q : ℝ) * s0 ≤ Q),
            Fq q α := by
      simp only [Sod, Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hqO : Odd q <;> by_cases hqs : (q : ℝ) * s0 ≤ Q <;> simp [hqO, hqs]
    have hEvenR : (∑ q ∈ Sev Q, if (q : ℝ) * s0 ≤ 2 * Q then Fq q α else 0)
        = ∑ q ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
            (fun q : ℕ => Even q ∧ (q : ℝ) * s0 ≤ 2 * Q), Fq q α := by
      simp only [Sev, Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hqE : Even q <;> by_cases hqs : (q : ℝ) * s0 ≤ 2 * Q <;> simp [hqE, hqs]
    have hro := odd_q_sum_reindex580_k7q2 A a α x δ Q₀ s0 hx hδ hs0 hQ₀
      (fun n hn han (q : ℕ) hq hqY hqo => hcopOdd n hn han q hq (le_trans hqY hQ0le) hqo)
    have hre := even_q_sum_reindex580_k7q2 A a α x δ Q₀ s0 hx hδ hs0 hQ₀
      (fun n hn han (q : ℕ) hq hqY hqe => hcopEven n hn han q hq (by linarith [hQ0le]) hqe)
    have hroQ := odd_q_sum_reindex580_k7q2 A a α x δ Q s0 hx hδ hs0 (by linarith)
      (fun n hn han (q : ℕ) hq hqY hqo => hcopOdd n hn han q hq hqY hqo)
    have hreQ := even_q_sum_reindex580_k7q2 A a α x δ Q s0 hx hδ hs0 (by linarith)
      (fun n hn han (q : ℕ) hq hqY hqe => hcopEven n hn han q hq hqY hqe)
    have hLform : L α =
        2 * (∑ d ∈ (Finset.Icc 1 ⌊Q₀⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q₀),
          ((d : ℝ) / (Nat.totient d : ℝ)) * Pfun d * sieveG (2 * d) (Q₀ / ((d : ℝ) * s0)))
        + (∑ d ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter
            (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q₀),
          ((d : ℝ) / (Nat.totient d : ℝ)) * Pfun d * sieveG d (2 * Q₀ / ((d : ℝ) * s0))) := by
      simp only [L, ← hs0def, hOddL, hEvenL]
      rw [congrArg (· + _) (by simpa [Fq, Pfun] using hro),
        congrArg (_ + ·) (by simpa [Fq, Pfun] using hre)]
      ring
    have hRform : R α =
        2 * (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => Odd d ∧ (d : ℝ) * s0 ≤ Q),
          ((d : ℝ) / (Nat.totient d : ℝ)) * Pfun d * sieveG (2 * d) (Q / ((d : ℝ) * s0)))
        + (∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
            (fun d : ℕ => Even d ∧ (d : ℝ) * s0 ≤ 2 * Q),
          ((d : ℝ) / (Nat.totient d : ℝ)) * Pfun d * sieveG d (2 * Q / ((d : ℝ) * s0))) := by
      simp only [R, ← hs0def, hOddR, hEvenR]
      rw [congrArg (· + _) (by simpa [Fq, Pfun] using hroQ),
        congrArg (_ + ·) (by simpa [Fq, Pfun] using hreQ)]
      ring
    have hTnonneg : ∀ d : ℕ, 0 ≤ ((d : ℝ) / (Nat.totient d : ℝ)) * Pfun d := by
      intro d
      apply mul_nonneg
      · apply div_nonneg (Nat.cast_nonneg _)
        by_cases hd0 : d = 0
        · subst hd0; simp
        · exact Nat.cast_nonneg _
      · exact Finset.sum_nonneg (fun χ _ => sq_nonneg _)
    have hTG := T_G_compare580_k7q2 x δ Q₀ M s0
      (fun d => ((d : ℝ) / (Nat.totient d : ℝ)) * Pfun d) hx hδ hQ₀ hsize hs0 hTnonneg hM
    have hM0 : 0 ≤ M := by
      have h2le : ((2 : ℕ) : ℝ) ≤ 2 * Q₀ := by
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2]; linarith
      have hs2 : (1 : ℝ) ≤ 2 * Q₀ / ((2 : ℕ) : ℝ) := by
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2, le_div_iff₀ (by norm_num)]
        linarith
      have h := hM 2 (by norm_num) h2le even_two 1 le_rfl hs2
      have hQ1 : 2 * Q₀ / (1 * ((2 : ℕ) : ℝ)) = Q₀ := by
        push_cast; field_simp
      have hQ2 : 2 * Real.sqrt (x / (2 * δ)) / (1 * ((2 : ℕ) : ℝ)) = Q := by
        rw [← hQdef]
        push_cast
        field_simp
      rw [hQ1, hQ2] at h
      exact le_trans (div_nonneg (sieveG_nonneg_580_k7q2 _ _) (sieveG_nonneg_580_k7q2 _ _)) h
    rw [hLform, hRform]
    calc _ ≤ M * _ := by simpa [Q] using hTG
      _ ≤ M * _ := by
        apply mul_le_mul_of_nonneg_left _ hM0
        -- actually equality; hTG already M *; just rfl
        rfl
  have hint_le : ∫ α : ℝ, L α ≤ ∫ α : ℝ, M * R α := by
    have hQpos : 0 < Q := by linarith [hQ0le, hQ₀]
    apply MeasureTheory.integral_mono
    · simp only [L]
      exact (hIntOdd Q₀ (by linarith)).add (hIntEven Q₀ (by linarith))
    · simp only [R]
      exact ((hIntOdd Q hQpos).add (hIntEven Q hQpos)).const_mul M
    · exact hpoint
  have hMconst : ∫ α : ℝ, M * R α = M * ∫ α : ℝ, R α := MeasureTheory.integral_const_mul M R
  -- rewrite goal using hL_int hR_int
  simp only [Q] at hL_int hR_int hMconst ⊢
  rw [hL_int, hR_int, ← hMconst]
  exact hint_le

/-- LEAF: Proposition 5.2 proof, Helfgott 1312.7748v2 pages 34 and 35, display (5.6)
followed by the two bounds from [Bom74, Thm. 7A] on page 35. Class HARD.
The integral of `|S|²` over the arcs `M_{δ₀,Q₀}` is at most the maximal quotient `M` times
`Σ_{q ≤ Q odd} ∫_{|α| ≤ δ₀Q/2qx} Σ_{(b,q)=1} |S(b/q+α)|² dα
 + Σ_{q ≤ 2Q even} ∫_{|α| ≤ δ₀Q/qx} Σ_{(b,q)=1} |S(b/q+α)|² dα`, with `Q = √(x/2δ₀)`. -/
theorem prop52_majorArcs_le_farey (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2)
    (hsupport : ∀ n ∈ A, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0)
    (M : ℝ)
    (hM : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Q₀ → Even q → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * Q₀ / q →
        sieveG q (2 * Q₀ / (s * q)) / sieveG q (2 * Real.sqrt (x / (2 * δ)) / (s * q)) ≤ M) :
    (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2) ≤
      M * ((∑ q ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Odd q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Even q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)) := by
  classical
  have hδ0 : 0 < δ := by linarith
  by_cases hx4 : 4 ≤ x
  · have hA := majorArcs_integral_le_sum580_k7q2 A a x δ Q₀ hx hδ hQ₀ hsize
    have hB := stepA_le_M_farey580_k7q2 A a x δ Q₀ M hx hδ hQ₀ hsize hx4 hsupport hM
    exact le_trans hA hB
  · set Q := Real.sqrt (x / (2 * δ)) with hQdef
    have hQge : Q₀ ≤ Q := by
      have hsq : Q₀ ^ 2 ≤ x / (2 * δ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      simpa [Q] using Real.le_sqrt_of_sq_le hsq
    have hQ1 : 1 ≤ Q := le_trans hQ₀ hQge
    have hQeq : δ * Q ^ 2 = x / 2 := by
      rw [hQdef]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hsub : majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1 ⊆
        majorArcs x δ Q ∩ Set.Ioc (0 : ℝ) 1 :=
      fun t ht => ⟨majorArcs_mono hx (by linarith) hQge ht.1, ht.2⟩
    have hFcont : Continuous fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 := continuous_F580_k7q2 A a
    have hIcc : IntegrableOn (fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
        (Set.Icc (0 : ℝ) 1) volume := hFcont.integrableOn_Icc
    have hmono_int : (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
        ≤ ∫ α in majorArcs x δ Q ∩ Set.Ioc (0 : ℝ) 1,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set
        (hIcc.mono_set fun t ht => Set.Ioc_subset_Icc_self ht.2)
        (Filter.Eventually.of_forall fun α => sq_nonneg _)
        (Filter.Eventually.of_forall fun t ht => hsub ht)
    have hAq := majorArcs_integral_le_sum580_k7q2 A a x δ Q hx hδ hQ1 (le_of_eq hQeq)
    have hM1 : 1 ≤ M := by
      have h2le : ((2 : ℕ) : ℝ) ≤ 2 * Q₀ := by
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2]; linarith
      have hs2 : (1 : ℝ) ≤ 2 * Q₀ / ((2 : ℕ) : ℝ) := by
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2, le_div_iff₀ (by norm_num)]
        linarith
      have h := hM 2 (by norm_num) h2le even_two 1 le_rfl hs2
      have hQ2 : Q ^ 2 = x / (2 * δ) := Real.sq_sqrt (by positivity)
      have hQnn : 0 ≤ Q := Real.sqrt_nonneg _
      have hxlt : x / (2 * δ) < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hQlt2 : Q < 2 := by nlinarith
      have hQ0lt2 : Q₀ < 2 := lt_of_le_of_lt hQge hQlt2
      have hsieve2 : ∀ R : ℝ, 1 ≤ R → R < 2 → sieveG 2 R = 1 := by
        intro R h1 h2
        unfold sieveG
        have hfloor : ⌊R⌋₊ = 1 := by
          rw [Nat.floor_eq_iff (by linarith)]
          exact ⟨by simpa using h1, by push_cast; linarith⟩
        rw [hfloor]
        have hset : (Finset.Icc 1 (1 : ℕ)).filter (fun r : ℕ => Nat.Coprime r 2) = {1} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨ha, hb⟩, hc⟩
            omega
          · intro h
            subst h
            refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
            norm_num
        rw [hset]
        simp [ArithmeticFunction.moebius]
      have e1 : 2 * Q₀ / (1 * ((2 : ℕ) : ℝ)) = Q₀ := by
        push_cast; field_simp
      have e2 : 2 * Q / (1 * ((2 : ℕ) : ℝ)) = Q := by
        push_cast; field_simp
      rw [e1, e2, hsieve2 Q₀ hQ₀ hQ0lt2, hsieve2 Q hQ1 hQlt2] at h
      norm_num at h
      exact h
    set R : ℝ :=
      ((∑ q ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Odd q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Even q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)) with hRdef
    have hAqR : (∫ α in majorArcs x δ Q ∩ Set.Ioc (0 : ℝ) 1,
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2) ≤ R := by
      simpa [R, Q] using hAq
    have hR0 : 0 ≤ R := by
      rw [hRdef]
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro q hq
        apply intervalIntegral.integral_nonneg (by
          have hW : 0 ≤ δ * Real.sqrt (x / (2 * δ)) / (2 * (q : ℝ) * x) := by
            positivity
          linarith)
        intro α _
        apply Finset.sum_nonneg
        intro b hb
        positivity
      · apply Finset.sum_nonneg
        intro q hq
        apply intervalIntegral.integral_nonneg (by
          have hW : 0 ≤ δ * Real.sqrt (x / (2 * δ)) / ((q : ℝ) * x) := by
            positivity
          linarith)
        intro α _
        apply Finset.sum_nonneg
        intro b hb
        positivity
    change (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2) ≤ M * R
    calc
      (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
          ≤ ∫ α in majorArcs x δ Q ∩ Set.Ioc (0 : ℝ) 1,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 := hmono_int
      _ ≤ R := hAqR
      _ ≤ M * R := le_mul_of_one_le_left hR0 hM1

/-! ### Preliminaries for the Farey arc step, page 35 -/

/-- `δQ² = x/2` for `Q = √(x/2δ)`, Helfgott 1312.7748v2 page 33. -/
private lemma delta_Q_sq580 (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    δ * Real.sqrt (x / (2 * δ)) ^ 2 = x / 2 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- `e(n) = 1` for a natural number `n`, Helfgott 1312.7748v2 page 10 equation (3.1). -/
private lemma exp_natCast_eq_one (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨(n : ℤ), by push_cast; ring⟩

/-- `e(s + n) = e(s)` for a natural number `n`. -/
private lemma mmsE_add_natCast (s : ℝ) (n : ℕ) :
    LeanLab.Ternary.MMS.e (s + (n : ℝ)) = LeanLab.Ternary.MMS.e s := by
  unfold LeanLab.Ternary.MMS.e
  rw [show ((s + (n : ℝ) : ℝ) : ℂ) = (s : ℂ) + (n : ℂ) by push_cast; ring,
    mul_add, Complex.exp_add, exp_natCast_eq_one, mul_one]

/-- The exponential sum `S(α) = Σ_{n∈A} a n e(nα)` is `1`-periodic. -/
private lemma expSum_add_one (A : Finset ℕ) (a : ℕ → ℂ) (α : ℝ) :
    (∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + 1))) =
      ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) by ring,
    mmsE_add_natCast]

/-- The exponential sum `S` is continuous. -/
private lemma continuous_expSum (A : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun α : ℝ => ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
  refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
  unfold LeanLab.Ternary.MMS.e
  fun_prop

/-- A finite family of pairwise disjoint subsets of `(0,1]` carries at most the mass of a
nonnegative continuous `f` over `(0,1]`. Helfgott 1312.7748v2 page 35. -/
private lemma sum_setIntegral_le_of_disjoint {ι : Type*} (f : ℝ → ℝ)
    (hfnn : ∀ t, 0 ≤ f t) (hfcont : Continuous f)
    (S : Finset ι) (I : ι → Set ℝ)
    (hmeas : ∀ z ∈ S, MeasurableSet (I z))
    (hdisj : ((S : Set ι)).Pairwise (Function.onFun Disjoint I))
    (hsub : ∀ z ∈ S, I z ⊆ Set.Ioc (0 : ℝ) 1) :
    ∑ z ∈ S, ∫ x in I z, f x ≤ ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
  classical
  have hIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hfcont.integrableOn_Icc
  have hInt : ∀ z ∈ S, IntegrableOn f (I z) volume := fun z hz =>
    hIcc.mono_set fun x hx => Set.Ioc_subset_Icc_self (hsub z hz hx)
  have hIntU : IntegrableOn f (⋃ z ∈ S, I z) volume :=
    MeasureTheory.integrableOn_finset_iUnion.2 hInt
  rw [← MeasureTheory.integral_biUnion_finset S hmeas hdisj hInt]
  refine MeasureTheory.setIntegral_mono_set (hIcc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hfnn) ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨z, hzS, hxz⟩ := hx
  exact hsub z hzS hxz

/-- The same bound with two extra subintervals of `(0,1]` disjoint from the family: the mass of
`f` over the family and the two extra sets is at most the mass over `(0,1]`. -/
private lemma sum_setIntegral_add_le {ι : Type*} (f : ℝ → ℝ)
    (hfnn : ∀ t, 0 ≤ f t) (hfcont : Continuous f)
    (S : Finset ι) (I : ι → Set ℝ) (B C : Set ℝ)
    (hmeas : ∀ z ∈ S, MeasurableSet (I z))
    (hdisj : ((S : Set ι)).Pairwise (Function.onFun Disjoint I))
    (hsub : ∀ z ∈ S, I z ⊆ Set.Ioc (0 : ℝ) 1)
    (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hBsub : B ⊆ Set.Ioc (0 : ℝ) 1) (hCsub : C ⊆ Set.Ioc (0 : ℝ) 1)
    (hdSB : ∀ z ∈ S, Disjoint (I z) B) (hdSC : ∀ z ∈ S, Disjoint (I z) C)
    (hdBC : Disjoint B C) :
    (∑ z ∈ S, ∫ x in I z, f x) + (∫ x in B, f x) + (∫ x in C, f x) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
  classical
  have hIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hfcont.integrableOn_Icc
  set U : Set ℝ := ⋃ z ∈ S, I z with hU
  have hbounded : ∀ T : Set ℝ, T ⊆ Set.Ioc (0 : ℝ) 1 → IntegrableOn f T volume :=
    fun T hT => hIcc.mono_set fun x hx => Set.Ioc_subset_Icc_self (hT hx)
  have hInt : ∀ z ∈ S, IntegrableOn f (I z) volume := fun z hz =>
    hbounded _ fun x hx => hsub z hz hx
  have hIntU : IntegrableOn f U volume := by
    rw [hU]
    exact MeasureTheory.integrableOn_finset_iUnion.2 hInt
  have hB : IntegrableOn f B volume := hbounded B hBsub
  have hC : IntegrableOn f C volume := hbounded C hCsub
  have hdUC : Disjoint U C := by
    rw [hU, Set.disjoint_iUnion_left]
    exact fun z => Set.disjoint_iUnion_left.2 fun hz => hdSC z hz
  have hdUB : Disjoint U B := by
    rw [hU, Set.disjoint_iUnion_left]
    exact fun z => Set.disjoint_iUnion_left.2 fun hz => hdSB z hz
  have hunion : ∫ x in U ∪ B ∪ C, f x =
      (∑ z ∈ S, ∫ x in I z, f x) + (∫ x in B, f x) + (∫ x in C, f x) := by
    have hUC : Disjoint (U ∪ B) C := by
      rw [Set.disjoint_union_left]
      exact ⟨hdUC, hdBC⟩
    rw [MeasureTheory.setIntegral_union hUC hCm (hIntU.union hB) hC,
      MeasureTheory.setIntegral_union hdUB hBm hIntU hB,
      MeasureTheory.integral_biUnion_finset S hmeas hdisj hInt]
  rw [← hunion]
  refine MeasureTheory.setIntegral_mono_set (hIcc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hfnn) ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  rcases hx with (⟨hxU | hxB⟩ | hxC)
  · rw [hU] at hxU
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨z, hzS, hxz⟩ := hxU
    exact hsub z hzS hxz
  · exact hBsub hxB
  · exact hCsub hxC

/-- The width of the arcs of Helfgott 1312.7748v2 page 35 in the form `1/(4Qq)`, odd `q`. -/
private lemma width_odd580 {x δ Q : ℝ} (hx : 0 < x) (hQ2 : δ * Q ^ 2 = x / 2) (q : ℕ) :
    δ * Q / (2 * (q : ℝ) * x) = 1 / (4 * Q * (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
  have hx2 : x = 2 * (δ * Q ^ 2) := by linarith
  have hδ : δ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hQ2; linarith
  have hQ : Q ≠ 0 := by
    rintro rfl; simp only [pow_two, mul_zero] at hQ2; linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (q : ℝ) ≠ 0 := hq'.ne'
  rw [hx2]
  field_simp
  norm_num

/-- The width of the arcs of Helfgott 1312.7748v2 page 35 in the form `1/(2Qq)`, even `q`. -/
private lemma width_even580 {x δ Q : ℝ} (hx : 0 < x) (hQ2 : δ * Q ^ 2 = x / 2) (q : ℕ) :
    δ * Q / ((q : ℝ) * x) = 1 / (2 * Q * (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
  have hx2 : x = 2 * (δ * Q ^ 2) := by linarith
  have hδ : δ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hQ2; linarith
  have hQ : Q ≠ 0 := by
    rintro rfl; simp only [pow_two, mul_zero] at hQ2; linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (q : ℝ) ≠ 0 := hq'.ne'
  rw [hx2]
  field_simp

/-- Splitting an integral over an open interval at an interior point. -/
private lemma integral_Ioo_split (f : ℝ → ℝ) (hfcont : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in Set.Ioo a c, f x = (∫ x in Set.Ioo a b, f x) + ∫ x in Set.Ioo b c, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := c),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := b),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := b) (y := c),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (le_trans hab hbc)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hfcont.intervalIntegrable (μ := volume) a b) (hfcont.intervalIntegrable (μ := volume) b c)).symm

/-- A `1`-periodic function has the same integral over `(1, 1+w)` and over `(0, w)`. -/
private lemma integral_Ioo_one_add (f : ℝ → ℝ) (hf : ∀ t, f (t + 1) = f t) {w : ℝ}
    (hw : 0 ≤ w) :
    ∫ x in Set.Ioo (1 : ℝ) (1 + w), f x = ∫ x in Set.Ioo (0 : ℝ) w, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := (1 : ℝ)) (y := 1 + w),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := (0 : ℝ)) (y := w),
    ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ 1 + w),
    ← intervalIntegral.integral_of_le hw]
  have h3 : (∫ x in (1 : ℝ)..(1 + w), f x) = ∫ x in (0 : ℝ) + 1..w + 1, f x := by
    rw [show (0 : ℝ) + 1 = 1 by norm_num, show w + 1 = 1 + w by ring]
  rw [h3, ← intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := w) (d := 1)]
  exact intervalIntegral.integral_congr fun x _ => hf x

/-- Separation of distinct fractions, Helfgott 1312.7748v2 page 35: `|u/q − v/q'| ≥ 1/qq'`. -/
private lemma farey_sep580 (u v : ℤ) {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hne : u * q' ≠ v * q) :
    1 / ((q : ℝ) * q') ≤ |(u : ℝ) / q - (v : ℝ) / q'| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hd : (u : ℝ) / q - (v : ℝ) / q' = ((u * q' - v * q : ℤ) : ℝ) / ((q : ℝ) * q') := by
    push_cast; field_simp
  have hint : (1 : ℝ) ≤ |((u * q' - v * q : ℤ) : ℝ)| := by
    have h0 : u * q' - v * q ≠ 0 := sub_ne_zero.mpr hne
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  rw [hd, abs_div, abs_of_pos (mul_pos hqr hqr')]
  exact div_le_div_of_nonneg_right hint (mul_pos hqr hqr').le

/-- Separation of distinct fractions with even denominators, Helfgott 1312.7748v2 page 35:
`|u/q − v/q'| ≥ 2/qq'` when `q, q'` are even and `uq' ≠ vq`. -/
private lemma farey_sep_even580 (u v : ℤ) {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (he : Even q) (he' : Even q') (hne : u * q' ≠ v * q) :
    2 / ((q : ℝ) * q') ≤ |(u : ℝ) / q - (v : ℝ) / q'| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hd : (u : ℝ) / q - (v : ℝ) / q' = ((u * q' - v * q : ℤ) : ℝ) / ((q : ℝ) * q') := by
    push_cast; field_simp
  have hint : (2 : ℝ) ≤ |((u * q' - v * q : ℤ) : ℝ)| := by
    have h0 : u * q' - v * q ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨r, hr⟩ := he
    obtain ⟨r', hr'⟩ := he'
    have hev : u * q' - v * q = 2 * (u * r' - v * r) := by
      rw [hr, hr']; push_cast; ring
    have h1 : u * r' - v * r ≠ 0 := by
      intro h; apply h0; rw [hev, h]; ring
    rw [← Int.cast_abs, hev, abs_mul]
    have h2 : (2 : ℤ) ≤ |(2 : ℤ)| * |u * r' - v * r| := by
      rw [abs_two]; linarith [Int.one_le_abs h1]
    exact_mod_cast h2
  rw [hd, abs_div, abs_of_pos (mul_pos hqr hqr')]
  exact div_le_div_of_nonneg_right hint (mul_pos hqr hqr').le

/-- Reduced fractions with numerators at most the denominator and coprime data inject into `ℚ`. -/
private lemma frac_pair_eq580 {q b q' b' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hcop : Nat.Coprime b q) (hcop' : Nat.Coprime b' q')
    (heq : b * q' = b' * q) : q = q' ∧ b = b' := by
  have h1 : q ∣ q' := by
    have hcop' : Nat.Coprime q b := Nat.Coprime.symm hcop
    have : q ∣ b * q' := ⟨b', by rw [heq, mul_comm (b') (q)]⟩
    exact hcop'.dvd_of_dvd_mul_left this
  have h2 : q' ∣ q := by
    have hcop' : Nat.Coprime q' b' := Nat.Coprime.symm hcop'
    have : q' ∣ b' * q := ⟨b, by rw [← heq, mul_comm (b) (q')]⟩
    exact hcop'.dvd_of_dvd_mul_left this
  have hqq : q = q' := Nat.dvd_antisymm h1 h2
  refine ⟨hqq, ?_⟩
  have h := heq
  rw [hqq] at h
  exact Nat.eq_of_mul_eq_mul_right hq' h

/-- `1/(4Qq) + 1/(4Qq') ≤ 1/(qq')` for `q, q' ≤ Q`. -/
private lemma wsum_odd_odd {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ Q) (hqQ' : (q' : ℝ) ≤ Q) :
    1 / (4 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : (q : ℝ) + q' ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) =
      ((q : ℝ) + q') / (4 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using mul_le_mul_of_nonneg_right hkey hqq'.le

/-- `1/(4Qq) + 1/(2Qq') ≤ 1/(qq')` for `q ≤ Q`, `q' ≤ 2Q`. -/
private lemma wsum_odd_even {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ Q) (hqQ' : (q' : ℝ) ≤ 2 * Q) :
    1 / (4 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : (q' : ℝ) + 2 * q ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) =
      ((q' : ℝ) + 2 * q) / (4 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using mul_le_mul_of_nonneg_right hkey hqq'.le

/-- `1/(2Qq) + 1/(4Qq') ≤ 1/(qq')` for `q ≤ 2Q`, `q' ≤ Q`. -/
private lemma wsum_even_odd {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ 2 * Q) (hqQ' : (q' : ℝ) ≤ Q) :
    1 / (2 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : 2 * (q' : ℝ) + q ≤ 4 * Q := by linarith
  have step : 1 / (2 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) =
      (2 * (q' : ℝ) + q) / (4 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using mul_le_mul_of_nonneg_right hkey hqq'.le

/-- `1/(2Qq) + 1/(2Qq') ≤ 2/(qq')` for `q, q' ≤ 2Q`. -/
private lemma wsum_even_even {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ 2 * Q) (hqQ' : (q' : ℝ) ≤ 2 * Q) :
    1 / (2 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) ≤ 2 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : (q : ℝ) + q' ≤ 4 * Q := by linarith
  have step : 1 / (2 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) =
      ((q : ℝ) + q') / (2 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hkey, hqq']

/-- `1/(4Q) + 1/(4Qq) ≤ 1/q` and `1/(4Q) + 1/(2Qq) ≤ 1/q` for `q ≤ 2Q`, `Q ≥ 1`. -/
private lemma wsum_w1 {Q : ℝ} (hQ1 : 1 ≤ Q) {q : ℕ} (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ 2 * Q) :
    1 / (4 * Q) + 1 / (4 * Q * (q : ℝ)) ≤ 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkey : (q : ℝ) + 1 ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q) + 1 / (4 * Q * (q : ℝ)) = ((q : ℝ) + 1) / (4 * Q * q) := by
    field_simp
  rw [step, div_le_div_iff₀ (by positivity) hq0]
  nlinarith [hkey, hq0]

/-- `1/(4Q) + 1/(2Qq) ≤ 1/q` for `q ≤ 2Q`, `Q ≥ 1`. -/
private lemma wsum_w1' {Q : ℝ} (hQ1 : 1 ≤ Q) {q : ℕ} (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ 2 * Q) :
    1 / (4 * Q) + 1 / (2 * Q * (q : ℝ)) ≤ 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkey : (q : ℝ) + 2 ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q) + 1 / (2 * Q * (q : ℝ)) = ((q : ℝ) + 2) / (4 * Q * q) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) hq0]
  nlinarith [hkey, hq0]

/-- LEAF: Proposition 5.2 proof, Helfgott 1312.7748v2 page 35, the non overlap of the
intervals `(b/q − δ₀Q/2qx, b/q + δ₀Q/2qx)` for odd `q ≤ Q` and `(b/q − δ₀Q/qx, b/q + δ₀Q/qx)`
for even `q ≤ 2Q`, together with `∫_{R/Z} |S(α)|² dα = Σ |a_n|²`, last display of page 35.
Class MEDIUM. -/
theorem prop52_farey_le_parseval (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2) :
    (∑ q ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Odd q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Even q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) ≤
      ∑ n ∈ A, ‖a n‖ ^ 2 := by
  classical
  have hδ0 : 0 < δ := by linarith
  have hQ₀2 : (1 : ℝ) ≤ Q₀ ^ 2 := by
    have h := mul_le_mul hQ₀ hQ₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith)
    simpa [pow_two] using h
  have h2δ : 2 * δ ≤ x := by nlinarith [hsize, hQ₀2, hδ0]
  set Q : ℝ := Real.sqrt (x / (2 * δ)) with hQ
  have hQ2 : δ * Q ^ 2 = x / 2 := by rw [hQ]; exact delta_Q_sq580 x δ hx hδ0
  have hQpos : 0 < Q := by rw [hQ]; exact Real.sqrt_pos.2 (by positivity)
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ x / (2 * δ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [hQ, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  -- the exponential sum and its square
  set f : ℝ → ℝ := fun α => ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 with hf
  have hfnn : ∀ t, 0 ≤ f t := fun t => by rw [hf]; exact sq_nonneg _
  have hfcont : Continuous f := by
    rw [hf]; exact (continuous_expSum A a).norm.pow 2
  have hfper : ∀ t, f (t + 1) = f t := fun t => by
    change ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (t + 1))‖ ^ 2
      = ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * t)‖ ^ 2
    rw [expSum_add_one]
  -- finite Parseval, Helfgott page 35 last display
  have hpars : (∫ α in Set.Ioc (0 : ℝ) 1, f α) = ∑ n ∈ A, ‖a n‖ ^ 2 := by
    set a' : ℕ → ℂ := fun n => if n ∈ A then a n else 0 with ha'
    have hsupp : ∀ n ∉ A, a' n = 0 := fun n hn => by simp [ha', hn]
    have hsum : Summable fun n => ‖a' n‖ :=
      summable_of_ne_finset_zero (s := A) (fun n hn => by simp [hsupp n hn])
    have hp := charSeries_parseval a' hsum
    have hser : ∀ α : ℝ, LeanLab.Ternary.Task420.charSeries a' α =
        ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
      intro α
      unfold LeanLab.Ternary.Task420.charSeries
      rw [tsum_eq_sum (s := A) (fun n hn => by simp [hsupp n hn])]
      exact Finset.sum_congr rfl (fun n hn => by simp [ha', hn])
    have hrhs : ∑' n, ‖a' n‖ ^ 2 = ∑ n ∈ A, ‖a n‖ ^ 2 := by
      rw [tsum_eq_sum (s := A) (fun n hn => by simp [hsupp n hn])]
      exact Finset.sum_congr rfl (fun n hn => by simp [ha', hn])
    have heq : (∫ α in Set.Ioc (0 : ℝ) 1,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
        = ∫ α in Set.Ioc (0 : ℝ) 1, ‖LeanLab.Ternary.Task420.charSeries a' α‖ ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun α _ => ?_)
      exact congrArg (fun z => ‖z‖ ^ 2) (hser α).symm
    simp only [hf]
    rw [heq, hp, hrhs]
  -- index sets and arcs
  set B : ℕ → Finset ℕ := fun q => (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q) with hB
  set Sodd0 : Finset ℕ := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Odd q) with hSodd0
  set Seven : Finset ℕ := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => Even q) with hSeven
  set Sodd : Finset ℕ := Sodd0.erase 1 with hSodd
  set w : ℕ → ℝ := fun q => if Odd q then 1 / (4 * Q * (q : ℝ)) else 1 / (2 * Q * (q : ℝ)) with hw
  set arc : (Σ _ : ℕ, ℕ) → Set ℝ := fun z => Set.Ioo ((z.2 : ℝ) / (z.1 : ℝ) - w z.1)
    ((z.2 : ℝ) / (z.1 : ℝ) + w z.1) with harc
  set F : ℕ → ℝ := fun q => ∑ b ∈ B q, ∫ x in arc ⟨q, b⟩, f x with hFn
  set S : Finset (Σ _ : ℕ, ℕ) := Sodd.sigma B ∪ Seven.sigma B with hS
  have hwpos : ∀ q : ℕ, 0 ≤ w q := by
    intro q
    simp only [hw]
    split_ifs
    · exact div_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) hQpos.le) (Nat.cast_nonneg q))
    · exact div_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) hQpos.le) (Nat.cast_nonneg q))
  -- the shift `α ↦ α + b/q`
  have hpoint : ∀ (q b : ℕ) (α : ℝ),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2
        = f (α + (b : ℝ) / q) := by
    intro q b α
    have hsum : (∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α)))
        = ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + (b : ℝ) / q)) :=
      Finset.sum_congr rfl fun n _ => by
        rw [show (n : ℝ) * ((b : ℝ) / q + α) = (n : ℝ) * (α + (b : ℝ) / q) by ring]
    rw [hsum, hf]
  have hterm : ∀ (q b : ℕ) (W : ℝ), 0 ≤ W →
      (∫ α in (-W)..W,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = ∫ x in Set.Ioo ((b : ℝ) / q - W) ((b : ℝ) / q + W), f x := by
    intro q b W hW
    rw [intervalIntegral.integral_congr fun α _ => hpoint q b α]
    rw [intervalIntegral.integral_comp_add_right (f := f) (a := -W) (b := W)
      (d := (b : ℝ) / q)]
    rw [show -W + (b : ℝ) / q = (b : ℝ) / q - W by ring,
      show W + (b : ℝ) / q = (b : ℝ) / q + W by ring]
    rw [intervalIntegral.integral_of_le (by linarith : (b : ℝ) / q - W ≤ (b : ℝ) / q + W),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcont_shift : ∀ (q b : ℕ),
      Continuous fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2 := by
    intro q b
    rw [show (fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = fun α => f (α + (b : ℝ) / q) from funext fun α => hpoint q b α]
    exact hfcont.comp (by continuity)
  have hodd_term : ∀ q ∈ Sodd0, (∫ α in (-(1 / (4 * Q * (q : ℝ))))..(1 / (4 * Q * (q : ℝ))),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = F q := by
    intro q hq
    have hodd : Odd q := (Finset.mem_filter.1 hq).2
    have hweq : 1 / (4 * Q * (q : ℝ)) = w q := by
      rw [hw]; exact (ite_eq_left hodd).symm
    rw [hweq, hFn]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hterm q b (w q) (hwpos q)]
    · intro b _
      exact (hcont_shift q b).intervalIntegrable (μ := volume) _ _
  have heven_term : ∀ q ∈ Seven,
        (∫ α in (-(1 / (2 * Q * (q : ℝ))))..(1 / (2 * Q * (q : ℝ))),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = F q := by
    intro q hq
    have heven : Even q := (Finset.mem_filter.1 hq).2
    have hne : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
    have hweq : 1 / (2 * Q * (q : ℝ)) = w q := by
      rw [hw]; exact (ite_eq_right hne).symm
    rw [hweq, hFn]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hterm q b (w q) (hwpos q)]
    · intro b _
      exact (hcont_shift q b).intervalIntegrable (μ := volume) _ _
  have hgoal_eq : (∑ q ∈ Sodd0, ∫ α in (-(δ * Q / (2 * q * x)))..(δ * Q / (2 * q * x)),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ Seven, ∫ α in (-(δ * Q / (q * x)))..(δ * Q / (q * x)),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = (∑ q ∈ Sodd0, F q) + (∑ q ∈ Seven, F q) := by
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [width_odd580 hx hQ2]
      exact hodd_term q hq
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [width_even580 hx hQ2]
      exact heven_term q hq
  -- membership facts for an index of the family
  have hmemS : ∀ z ∈ S,
      (1 ≤ z.1 ∧ Odd z.1 ∧ z.1 ≤ ⌊Q⌋₊ ∧ 1 ≤ z.2 ∧ z.2 ≤ z.1 ∧ Nat.Coprime z.2 z.1 ∧
        z.1 ≠ 1)
      ∨ (1 ≤ z.1 ∧ Even z.1 ∧ z.1 ≤ ⌊2 * Q⌋₊ ∧ 1 ≤ z.2 ∧ z.2 ≤ z.1 ∧
          Nat.Coprime z.2 z.1) := by
    intro z hz
    rw [hS] at hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨hq, hb⟩ := Finset.mem_sigma.1 hz
      obtain ⟨hq1, hq2⟩ := Finset.mem_erase.1 hq
      obtain ⟨hq3, hodd⟩ := Finset.mem_filter.1 hq2
      obtain ⟨hq4, hq5⟩ := Finset.mem_Icc.1 hq3
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      obtain ⟨hb3, hb4⟩ := Finset.mem_Icc.1 hb1
      exact Or.inl ⟨hq4, hodd, hq5, hb3, hb4, hb2, hq1⟩
    · obtain ⟨hq, hb⟩ := Finset.mem_sigma.1 hz
      obtain ⟨hq3, hev⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq4, hq5⟩ := Finset.mem_Icc.1 hq3
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      obtain ⟨hb3, hb4⟩ := Finset.mem_Icc.1 hb1
      exact Or.inr ⟨hq4, hev, hq5, hb3, hb4, hb2⟩
  have hfloorQ : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQpos.le
  have hfloor2Q : ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have hz1 : ∀ z ∈ S, 1 ≤ z.1 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.1, h.1]
  have hz2 : ∀ z ∈ S, 1 ≤ z.2 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.2.2.2.1, h.2.2.2.1]
  have hz2q : ∀ z ∈ S, z.2 ≤ z.1 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.2.2.2.2.1, h.2.2.2.2.1]
  have hzcop : ∀ z ∈ S, Nat.Coprime z.2 z.1 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.2.2.2.2.2.1, h.2.2.2.2.2]
  have hzne : ∀ z ∈ S, z.1 ≠ 1 := by
    intro z hz
    rcases hmemS z hz with h | h
    · exact h.2.2.2.2.2.2
    · intro h1
      have hev : Even z.1 := h.2.1
      rw [h1] at hev
      exact absurd hev (by decide)
  have hzlt : ∀ z ∈ S, z.2 + 1 ≤ z.1 := by
    intro z hz
    have hbq := hz2q z hz
    have hcop := hzcop z hz
    rcases lt_or_eq_of_le hbq with h | h
    · omega
    · exfalso
      have hq_dvd : z.1 ∣ z.2 := h.symm ▸ dvd_rfl
      have hdvd : z.1 ∣ Nat.gcd z.2 z.1 := Nat.dvd_gcd hq_dvd dvd_rfl
      rw [show Nat.gcd z.2 z.1 = 1 from hcop] at hdvd
      exact hzne z hz (Nat.dvd_one.1 hdvd)
  have hz1R : ∀ z ∈ S, (0 : ℝ) < z.1 := by
    intro z hz
    have h : (1 : ℝ) ≤ z.1 := by exact_mod_cast hz1 z hz
    linarith
  -- the width of an arc is at most `1/q`
  have hwle : ∀ q : ℕ, 1 ≤ q → w q ≤ 1 / (q : ℝ) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have h : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    simp only [hw]
    by_cases hodd : Odd q
    · rw [ite_eq_left hodd, div_le_div_iff₀ (by nlinarith [hQpos, hq0]) hq0]
      have h4 : (1 : ℝ) ≤ 4 * Q := by linarith
      nlinarith [hq0]
    · rw [ite_eq_right hodd, div_le_div_iff₀ (by nlinarith [hQpos, hq0]) hq0]
      have h2 : (1 : ℝ) ≤ 2 * Q := by linarith
      nlinarith [hq0]
  have hw1 : w 1 = 1 / (4 * Q) := by
    simp only [hw, ite_eq_left odd_one]
    norm_num
  have hw1le : w 1 ≤ 1 := by
    rw [hw1, div_le_one (by linarith : (0 : ℝ) < 4 * Q)]
    linarith
  have hw1pos : 0 ≤ w 1 := by
    rw [hw1]
    exact div_nonneg zero_le_one (by linarith)
  -- the arcs lie in `(0,1]`
  have hS_sub : ∀ z ∈ S, arc z ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro z hz
    have hq0 := hz1R z hz
    have hb1 : (1 : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hz2 z hz
    have hlt : (z.2 : ℝ) + 1 ≤ (z.1 : ℝ) := by exact_mod_cast hzlt z hz
    have hw := hwle z.1 (hz1 z hz)
    have hcq : (1 : ℝ) / z.1 ≤ (z.2 : ℝ) / z.1 := by
      rw [div_le_div_iff₀ hq0 hq0]
      nlinarith
    have hcq' : (z.2 : ℝ) / z.1 + 1 / (z.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hq0]
      linarith
    rintro x hx
    simp only [harc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by linarith, by linarith⟩
  have hS_meas : ∀ z ∈ S, MeasurableSet (arc z) := fun z _ => by
    simp only [harc]
    exact measurableSet_Ioo
  -- the width of an arc in closed form
  have hwval : ∀ z ∈ S,
      (w z.1 = 1 / (4 * Q * (z.1 : ℝ)) ∧ Odd z.1 ∧ (z.1 : ℝ) ≤ Q) ∨
      (w z.1 = 1 / (2 * Q * (z.1 : ℝ)) ∧ Even z.1 ∧ (z.1 : ℝ) ≤ 2 * Q) := by
    intro z hz
    rcases hmemS z hz with h | h
    · refine Or.inl ⟨?_, h.2.1, ?_⟩
      · simp only [hw, ite_eq_left h.2.1]
      · have hle : (z.1 : ℝ) ≤ ((⌊Q⌋₊ : ℕ) : ℝ) := by exact_mod_cast h.2.2.1
        linarith
    · refine Or.inr ⟨?_, h.2.1, ?_⟩
      · simp only [hw, ite_eq_right (Nat.not_odd_iff_even.mpr h.2.1)]
      · have hle : (z.1 : ℝ) ≤ ((⌊2 * Q⌋₊ : ℕ) : ℝ) := by exact_mod_cast h.2.2.1
        linarith
  -- Farey separation beats the sum of the widths
  have hsep : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' →
      w z.1 + w z'.1 ≤ |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| := by
    intro z hz z' hz' hne
    have hpq : z.2 * z'.1 ≠ z'.2 * z.1 := by
      intro heq
      have h := frac_pair_eq580 (by have := hz1 z hz; omega)
        (by have := hz1 z' hz'; omega) (hzcop z hz) (hzcop z' hz') heq
      obtain ⟨h1, h2⟩ := h
      rcases z with ⟨q, b⟩
      rcases z' with ⟨q', b'⟩
      simp only at h1 h2 hne
      subst h1
      subst h2
      exact hne rfl
    have hneZ : (z.2 : ℤ) * (z'.1 : ℤ) ≠ (z'.2 : ℤ) * (z.1 : ℤ) := by
      intro h
      apply hpq
      have h' : ((z.2 * z'.1 : ℕ) : ℤ) = ((z'.2 * z.1 : ℕ) : ℤ) := by
        push_cast
        exact h
      exact_mod_cast h'
    have hq0 : (0 : ℝ) < z.1 := hz1R z hz
    have hq0' : (0 : ℝ) < z'.1 := hz1R z' hz'
    have hfrac1 : 1 / ((z.1 : ℝ) * z'.1) ≤
        |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| := by
      have h := farey_sep580 (z.2 : ℤ) (z'.2 : ℤ) (by have := hz1 z hz; omega)
        (by have := hz1 z' hz'; omega) hneZ
      simpa using h
    have hfrac2 : Even z.1 → Even z'.1 → 2 / ((z.1 : ℝ) * z'.1) ≤
        |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| := by
      intro he he'
      have h := farey_sep_even580 (z.2 : ℤ) (z'.2 : ℤ) (by have := hz1 z hz; omega)
        (by have := hz1 z' hz'; omega) he he' hneZ
      simpa using h
    rcases hwval z hz with ⟨hwz, hoz, hQz⟩ | ⟨hwz, hez, hQz⟩ <;>
      rcases hwval z' hz' with ⟨hwz', hoz', hQz'⟩ | ⟨hwz', hez', hQz'⟩
    · rw [hwz, hwz']
      exact le_trans (wsum_odd_odd hQpos (hz1 z hz) (hz1 z' hz') hQz hQz') hfrac1
    · rw [hwz, hwz']
      exact le_trans (wsum_odd_even hQpos (hz1 z hz) (hz1 z' hz') hQz hQz') hfrac1
    · rw [hwz, hwz']
      exact le_trans (wsum_even_odd hQpos (hz1 z hz) (hz1 z' hz') hQz hQz') hfrac1
    · rw [hwz, hwz']
      exact le_trans (wsum_even_even hQpos (hz1 z hz) (hz1 z' hz') hQz hQz')
        (hfrac2 hez hez')
  -- the family is pairwise disjoint
  have hS_disj : ((S : Set (Σ _ : ℕ, ℕ))).Pairwise (Function.onFun Disjoint arc) := by
    intro z hz z' hz' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x hx hx'
    simp only [harc] at hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    have hlt : |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| < w z.1 + w z'.1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [hsep z hz z' hz' hne]
  have hwq : ∀ z ∈ S, w z.1 + w 1 ≤ 1 / (z.1 : ℝ) := by
    intro z hz
    rcases hwval z hz with ⟨hwz, -, hQz⟩ | ⟨hwz, -, hQz⟩
    · rw [hwz, hw1]
      simpa [add_comm] using wsum_w1 hQ1 (hz1 z hz) (le_trans hQz (by linarith [hQpos]))
    · rw [hwz, hw1]
      simpa [add_comm] using wsum_w1' hQ1 (hz1 z hz) hQz
  have hB_disj : ∀ z ∈ S, Disjoint (arc z) (Set.Ioo (1 - w 1) 1) := by
    intro z hz
    have hq0 := hz1R z hz
    have hltR : (z.2 : ℝ) + 1 ≤ (z.1 : ℝ) := by exact_mod_cast hzlt z hz
    have hcq' : (z.2 : ℝ) / z.1 + 1 / (z.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hq0]
      linarith
    have hkey : (z.2 : ℝ) / z.1 + w z.1 ≤ 1 - w 1 := by
      have h := hwq z hz
      linarith
    rw [Set.disjoint_left]
    rintro x hx hx'
    simp only [harc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    linarith [hx2, hx3, hkey]
  have hC_disj : ∀ z ∈ S, Disjoint (arc z) (Set.Ioo (0 : ℝ) (w 1)) := by
    intro z hz
    have hq0 := hz1R z hz
    have hb1R : (1 : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hz2 z hz
    have hcq : (1 : ℝ) / z.1 ≤ (z.2 : ℝ) / z.1 := by
      rw [div_le_div_iff₀ hq0 hq0]
      nlinarith
    have hkey : w 1 + w z.1 ≤ (z.2 : ℝ) / z.1 := by
      have h := hwq z hz
      linarith
    rw [Set.disjoint_left]
    rintro x hx hx'
    simp only [harc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    linarith [hx1, hx4, hkey]
  have hBC : Disjoint (Set.Ioo (1 - w 1) 1) (Set.Ioo (0 : ℝ) (w 1)) := by
    have h2 : w 1 ≤ 1 / 2 := by
      rw [hw1, div_le_div_iff₀ (by linarith : (0 : ℝ) < 4 * Q) (by norm_num)]
      linarith
    rw [Set.disjoint_left]
    rintro x hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    linarith
  have hBsub : Set.Ioo (1 - w 1) 1 ⊆ Set.Ioc (0 : ℝ) 1 := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨by linarith, le_of_lt hx2⟩
  have hCsub : Set.Ioo (0 : ℝ) (w 1) ⊆ Set.Ioc (0 : ℝ) 1 := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1, by linarith [hw1le]⟩
  have hmain := sum_setIntegral_add_le f hfnn hfcont S arc (Set.Ioo (1 - w 1) 1)
    (Set.Ioo (0 : ℝ) (w 1)) hS_meas hS_disj hS_sub measurableSet_Ioo measurableSet_Ioo
    hBsub hCsub hB_disj hC_disj hBC
  -- the family equals the odd family without `q = 1` plus the even family
  have hdisjS : Disjoint (Sodd.sigma B) (Seven.sigma B) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨hq1, -⟩ := Finset.mem_sigma.1 hz1
    obtain ⟨hq2, -⟩ := Finset.mem_sigma.1 hz2
    have hodd : Odd z.1 := by
      rw [hSodd] at hq1
      exact (Finset.mem_filter.1 (Finset.mem_of_mem_erase hq1)).2
    have hev : Even z.1 := (Finset.mem_filter.1 hq2).2
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hev
    omega
  have hsumS : (∑ z ∈ S, ∫ x in arc z, f x) = (∑ q ∈ Sodd, F q) + (∑ q ∈ Seven, F q) := by
    rw [hS, Finset.sum_union hdisjS, Finset.sum_sigma, Finset.sum_sigma]
  have h1mem : 1 ∈ Sodd0 := by
    rw [hSodd0]
    refine Finset.mem_filter.2 ⟨?_, odd_one⟩
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.one_le_floor_iff Q |>.mpr hQ1⟩
  have hsplit : (∑ q ∈ Sodd0, F q) = (∑ b ∈ B 1, ∫ x in arc ⟨1, b⟩, f x) +
      (∑ q ∈ Sodd, F q) := by
    have h := Finset.sum_erase_add Sodd0 (fun q => F q) h1mem
    rw [← hSodd] at h
    rw [← h]
    simp only [hFn]
    ring
  have hB1 : B 1 = {1} := by
    rw [hB]
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, by decide⟩
  have hq1term : (∑ b ∈ B 1, ∫ x in arc ⟨1, b⟩, f x) = ∫ x in arc ⟨1, 1⟩, f x := by
    rw [hB1]
    simp
  have harc11 : arc ⟨1, 1⟩ = Set.Ioo (1 - w 1) (1 + w 1) := by
    simp only [harc]
    norm_num
  have hq1split : (∫ x in arc ⟨1, 1⟩, f x) = (∫ x in Set.Ioo (1 - w 1) 1, f x) +
      ∫ x in Set.Ioo (0 : ℝ) (w 1), f x := by
    have h1 : 1 - w 1 ≤ 1 := by linarith [hw1pos]
    have h2 : 1 ≤ 1 + w 1 := by linarith [hw1pos]
    rw [harc11, integral_Ioo_split f hfcont h1 h2, integral_Ioo_one_add f hfper hw1pos]
  have hfinal : (∑ q ∈ Sodd0, F q) + (∑ q ∈ Seven, F q) =
      (∑ z ∈ S, ∫ x in arc z, f x) + (∫ x in Set.Ioo (1 - w 1) 1, f x) +
        (∫ x in Set.Ioo (0 : ℝ) (w 1), f x) := by
    rw [hsumS, hsplit, hq1term, hq1split]
    ring
  rw [hgoal_eq, hfinal]
  calc (∑ z ∈ S, ∫ x in arc z, f x) + (∫ x in Set.Ioo (1 - w 1) 1, f x) +
        (∫ x in Set.Ioo (0 : ℝ) (w 1), f x)
      ≤ ∫ x in Set.Ioc (0 : ℝ) 1, f x := hmain
    _ = ∑ n ∈ A, ‖a n‖ ^ 2 := hpars

/-- `G_q(R) ≥ 0`, immediate from (5.5) since every summand `μ²(r)/φ(r)` is nonnegative. -/
theorem sieveG_nonneg (q : ℕ) (R : ℝ) : 0 ≤ sieveG q R := by
  unfold sieveG
  exact Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Proposition 5.2, Helfgott 1312.7748v2 page 33, for finitely supported coefficients.
This is the statement of `prop52_finset`, copied verbatim.
CONDITIONAL ON `prop52_majorArcs_le_farey` and `prop52_farey_le_parseval`. -/
theorem prop52_finset_of_leaves (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2)
    (hsupport : ∀ n ∈ A, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0)
    (M : ℝ)
    (hM : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Q₀ → Even q → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * Q₀ / q →
        sieveG q (2 * Q₀ / (s * q)) / sieveG q (2 * Real.sqrt (x / (2 * δ)) / (s * q)) ≤ M) :
    (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2) ≤
      M * ∑ n ∈ A, ‖a n‖ ^ 2 := by
  have hM0 : 0 ≤ M := by
    have h := hM 2 (by norm_num) (by push_cast; linarith) even_two 1 le_rfl
      (by push_cast; rw [le_div_iff₀ (by norm_num)]; linarith)
    exact le_trans (div_nonneg (sieveG_nonneg _ _) (sieveG_nonneg _ _)) h
  refine le_trans (prop52_majorArcs_le_farey A a x δ Q₀ hx hδ hQ₀ hsize hsupport M hM) ?_
  exact mul_le_mul_of_nonneg_left
    (prop52_farey_le_parseval A a x δ Q₀ hx hδ hQ₀ hsize) hM0

end LeanLab.Ternary.Task580

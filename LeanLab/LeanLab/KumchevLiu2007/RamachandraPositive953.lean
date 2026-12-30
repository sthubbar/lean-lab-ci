import LeanLab.KumchevLiu2007.P15ZeroCount947
import LeanLab.KumchevLiu2007.SPLIT_leaf_montgomery_high_density

/-!
Ramachandra 1973, pages 169 and 170, Remark 1.
Use the total zero count when the density power pays for the height.
Above that range, Montgomery covers thresholds from five sixths up.
In the remaining range, remove the low ordinates by the total zero count.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open scoped Classical

private theorem ramachandra_log_one_le_task953 {q T : ℝ} (hT : 2 ≤ T) (hq : T ≤ q) :
    1 ≤ Real.log (q * T) := by
  have hbase : 4 ≤ q * T := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ q * T := mul_le_mul (hT.trans hq) hT (by norm_num) (by linarith)
  exact (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans (by linarith))

/-- LEAF: EASY. Davenport chapter 16 page 102 display 3 and Ramachandra
page 170 Remark 1. The total zero count supplies the required density
bound whenever the power of the modulus-height product dominates the height. -/
theorem leaf_ramachandra_height_budget_task953 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, T ≤ ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD, hcount⟩ := Task556a.p15_L_zero_count
  refine ⟨D, hD.le, ?_⟩
  intro q _ χ hχ T hT hq Z hZ σ hpower
  let F := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => 0 ≤ ρ.im)
  have hF : F ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hbound := hcount q χ hχ T hT F (fun ρ hρ => (hZ ρ).mp (hF hρ))
  have hlog := ramachandra_log_one_le_task953 hT hq
  have hpowlog : Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * T) ^ (22 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1 : ℝ) ≤ 22))
  change (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ _
  refine hbound.trans ?_
  rw [mul_assoc, mul_comm T]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hpowlog hpower (by linarith) (Real.rpow_nonneg (by linarith) _)) hD.le

/-- LEAF: EASY. Davenport chapter 16 page 102 display 3. The contribution
of ordinates between zero and log qT is bounded by a constant times log qT
squared. This part of Ramachandra page 170 fits the target density budget
at every threshold below one. -/
theorem leaf_ramachandra_low_ordinates_task953 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ≤ 1 →
          (∑ ρ ∈ ((Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im)).filter (fun ρ => ρ.im ≤ Real.log ((q : ℝ) * T)),
                (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨C, hC, hcount⟩ := Task556a.p15_L_zero_count
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ hχ T hT hq Z hZ σ hσ
  let L := Real.log ((q : ℝ) * T)
  let H := min T (max 2 L)
  let F := ((Z.filter (fun ρ => σ ≤ ρ.re)).filter
    (fun ρ => 0 ≤ ρ.im)).filter (fun ρ => ρ.im ≤ L)
  have hL : 1 ≤ L := ramachandra_log_one_le_task953 hT hq
  have hH : 2 ≤ H := le_min hT (le_max_left _ _)
  have hHlog : H ≤ 2 * L :=
    (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  have hq2 : (2 : ℝ) ≤ q := hT.trans hq
  have hH2 : 0 < (q : ℝ) * H := mul_pos (by linarith) (by linarith)
  have hlog : Real.log ((q : ℝ) * H) ≤ L := by
    apply Real.log_le_log hH2
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg q)
  have hzeros (ρ : ℂ) (hρ : ρ ∈ F) :
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ H := by
    obtain ⟨hmem, him⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hmem, him0⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hz, hleft, hright, hTρ⟩ := (hZ ρ).mp (Finset.mem_filter.mp hmem).1
    refine ⟨hz, hleft, hright, le_min hTρ ?_⟩
    exact (by simpa only [abs_of_nonneg him0] using him : |ρ.im| ≤ L).trans
      (le_max_right _ _)
  have hLpow : L ^ (2 : ℕ) ≤ L ^ (22 : ℝ) := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hR : 1 ≤ ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
    Real.one_le_rpow (by nlinarith) (by linarith)
  change (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ _
  calc
    _ ≤ C * H * Real.log ((q : ℝ) * H) := hcount q χ hχ H hH F hzeros
    _ ≤ C * (2 * L * L) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hHlog hlog (Real.log_nonneg (by nlinarith)) (by linarith)) hC.le
    _ = (2 * C) * L ^ (2 : ℕ) := by ring
    _ ≤ (2 * C) * (L ^ (22 : ℝ) * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
      exact mul_le_mul_of_nonneg_left
        (hLpow.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hR))
        (by positivity)

/-- LEAF: HARD. Ramachandra 1973 page 170 Remark 1. The remaining density
estimate is for ordinates above log qT, below the five sixths threshold
and where the power factor is strictly smaller than the height. -/
theorem leaf_ramachandra_middle_task953 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ioo (19 / 24 : ℝ) (5 / 6 : ℝ) →
          ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) < T →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => Real.log ((q : ℝ) * T) < ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- LEAF: MEDIUM. Montgomery 1971 page 98 Theorem 12.1 display 12.10.
CONDITIONAL on the displayed Montgomery estimate. At thresholds at least
five sixths its power of qT is at most the Ramachandra power, and its
fourteenth logarithm power is at most the twenty-second. -/
theorem leaf_ramachandra_high_task953
    (hMontgomery : type_of% @leaf_montgomery_high_density) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD, hcount⟩ := hMontgomery
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hq Z hZ σ hσ
  have hσpos : 0 < σ := by linarith [hσ.1]
  have hσgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2.le
  have hExp : 2 * (1 - σ) / σ ≤ (12 / 5) * (1 - σ) := by
    rw [div_le_iff₀ hσpos]
    nlinarith [mul_nonneg hσgap (show 0 ≤ (12 / 5) * σ - 2 by linarith [hσ.1])]
  have hL := ramachandra_log_one_le_task953 hT hq
  have hbase : 1 ≤ (q : ℝ) * T := by nlinarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ρ _ _ => Nat.cast_nonneg (mult χ ρ))).trans ?_
  refine (hcount q χ hχ T hT Z hZ σ ⟨hσ.1, hσ.2.le⟩).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le hbase hExp)
    (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

/-- At equal conductor and height the total count alone misses the target
power at threshold thirteen sixteenths. This checks the height comparison
used for Ramachandra page 170 Remark 1. -/
theorem ramachandra_height_budget_strict_failure_task953 {T : ℝ} (hT : 1 < T) :
    (T * T) ^ ((12 / 5) * (1 - (13 / 16 : ℝ))) < T := by
  have hT0 : 0 < T := by linarith
  rw [Real.mul_rpow hT0.le hT0.le, ← Real.rpow_add hT0]
  calc
    _ = T ^ (9 / 10 : ℝ) := by
      congr 1
      norm_num
    _ < T := by
      simpa only [Real.rpow_one] using
        (Real.rpow_lt_rpow_of_exponent_lt hT (by norm_num : (9 / 10 : ℝ) < 1))

/-- Montgomery 1971 page 98 displays 12.9 and 12.10. Each exponent
coefficient exceeds twelve fifths at an interior point of its printed range
inside the interval between nineteen twenty-fourths and five sixths. -/
theorem ramachandra_montgomery_exponent_gap_task953 :
    (12 / 5 : ℝ) < 3 / (2 - (79 / 100 : ℝ)) ∧
      (12 / 5 : ℝ) < 2 / (13 / 16 : ℝ) := by
  norm_num

/-- CONDITIONAL on the remaining middle range of Ramachandra page 170
and on Montgomery page 98 display 12.10.
The total count covers the height budget and the low ordinates. -/
theorem ramachandra_large_conductor_positive_of_inputs_task953
    (hMid : type_of% @leaf_ramachandra_middle_task953)
    (hMontgomery : type_of% @leaf_montgomery_high_density) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨A, hA, hHeight⟩ := leaf_ramachandra_height_budget_task953
  obtain ⟨B, hB, hLow⟩ := leaf_ramachandra_low_ordinates_task953
  obtain ⟨C, hC, hMiddle⟩ := hMid
  obtain ⟨D, hD, hHigh⟩ := leaf_ramachandra_high_task953 hMontgomery
  refine ⟨max A (max (B + C) D), by positivity, ?_⟩
  intro q _ χ hχ T hT hq hqT Z hZ σ hσ
  let U : ℝ := (q : ℝ) * T
  let L := Real.log U
  let R := U ^ ((12 / 5) * (1 - σ))
  let E := L ^ (22 : ℝ) * R
  let F := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => 0 ≤ ρ.im)
  have hL : 1 ≤ L := ramachandra_log_one_le_task953 hT hq
  have hU : 1 ≤ U := by dsimp [U]; nlinarith
  have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)
  change (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ max A (max (B + C) D) * E
  by_cases hTR : T ≤ R
  · exact (hHeight q χ hχ T hT hq Z hZ σ hTR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  by_cases hσHigh : 5 / 6 ≤ σ
  · exact (hHigh q χ hχ T hT hq Z hZ σ ⟨hσHigh, hσ.2⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hE)
  have hσMiddle : σ ∈ Set.Ioo (19 / 24 : ℝ) (5 / 6 : ℝ) := by
    refine ⟨?_, lt_of_not_ge hσHigh⟩
    by_contra! hσLow
    apply hTR
    have hTroot : T ≤ U ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by linarith) (by linarith)).2 (by dsimp [U]; nlinarith)
    exact hTroot.trans (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
  have hsplit : (∑ ρ ∈ F, (mult χ ρ : ℝ)) =
      (∑ ρ ∈ F.filter (fun ρ => ρ.im ≤ L), (mult χ ρ : ℝ)) +
        ∑ ρ ∈ F.filter (fun ρ => L < ρ.im), (mult χ ρ : ℝ) := by
    simpa only [not_le] using
      (Finset.sum_filter_add_sum_filter_not F (fun ρ => ρ.im ≤ L)
        (fun ρ => (mult χ ρ : ℝ))).symm
  have hsubset : F.filter (fun ρ => L < ρ.im) ⊆
      (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => L < ρ.im) := by
    intro ρ hρ
    obtain ⟨hρF, hρL⟩ := Finset.mem_filter.mp hρ
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρF).1, hρL⟩
  rw [hsplit]
  calc
    _ ≤ B * E + C * E := add_le_add (hLow q χ hχ T hT hq Z hZ σ hσ.2.le)
      ((Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun ρ _ _ =>
        Nat.cast_nonneg (mult χ ρ))).trans
          (hMiddle q χ hχ T hT hq hqT Z hZ σ hσMiddle (lt_of_not_ge hTR)))
    _ = (B + C) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE

/-- CONDITIONAL on the remaining middle-range leaf and the existing
Montgomery separated count. This assembles the exact positive-ordinate
statement of Ramachandra page 170 used by the sealed route. -/
theorem leaf_ramachandra_large_conductor_positive_task953 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) :=
  ramachandra_large_conductor_positive_of_inputs_task953 leaf_ramachandra_middle_task953
    leaf_montgomery_high_density_split

/-- For the fixed-modulus detector at moderate conductor, the polynomial
length scale is the square root of qT and the smoothing scale is qT
to the six fifths. These comparisons are the power budget for the finite
sum and integral alternatives of the density argument. -/
theorem ramachandra_moderate_detector_power_budget_task953 {q T σ : ℝ}
    (hT : 2 ≤ T) (hq : T ≤ q) (hσ : σ ≤ 1) :
    T ≤ (q * T) ^ (1 / 2 : ℝ) ∧
      ((q * T) ^ (6 / 5 : ℝ)) ^ (2 - 2 * σ) =
        (q * T) ^ ((12 / 5) * (1 - σ)) ∧
      (q * T) ^ (2 / 15 : ℝ) * (q * T) ^ (2 / 3 : ℝ) *
        ((q * T) ^ (6 / 5 : ℝ)) ^ ((2 / 3) * (1 - 2 * σ)) ≤
        (q * T) ^ ((12 / 5) * (1 - σ)) := by
  have hU : 1 ≤ q * T := by nlinarith
  have hUpos : 0 < q * T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by linarith) hUpos.le).2 (by nlinarith)
  · rw [← Real.rpow_mul hUpos.le]
    congr 1
    ring
  · rw [← Real.rpow_mul hUpos.le, ← Real.rpow_add hUpos, ← Real.rpow_add hUpos]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)

/-- Montgomery 1971 page 103, the truncated Möbius coefficients in the
zero detector. For n at most the cutoff this coefficient is the unit
coefficient, and its absolute value is always bounded by the divisor count. -/
theorem ramachandra_detector_moebius_budget_task953 (X n : ℕ) :
    (n ≤ X →
      (∑ d ∈ n.divisors.filter (fun d => d ≤ X), ArithmeticFunction.moebius d) =
        if n = 1 then 1 else 0) ∧
    |∑ d ∈ n.divisors.filter (fun d => d ≤ X), ArithmeticFunction.moebius d| ≤
      (n.divisors.card : ℤ) := by
  constructor
  · intro hn
    have hfilter : n.divisors.filter (fun d => d ≤ X) = n.divisors := by
      refine Finset.filter_eq_self.mpr (fun d hd => ?_)
      obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans hn
    rw [hfilter, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  · calc
      _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ X), |ArithmeticFunction.moebius d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ n.divisors.filter (fun d => d ≤ X), (1 : ℤ) :=
        Finset.sum_le_sum (fun _ _ => ArithmeticFunction.abs_moebius_le_one)
      _ = ((n.divisors.filter (fun d => d ≤ X)).card : ℤ) := by simp
      _ ≤ (n.divisors.card : ℤ) := by
        exact_mod_cast Finset.card_filter_le n.divisors (fun d => d ≤ X)

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

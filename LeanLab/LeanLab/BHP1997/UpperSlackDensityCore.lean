/-
P0069 pages 3 and 51 to 53. Shared estimates for the upper weight and its
deleted density. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.RoughDensity517e
import LeanLab.BHP1997.FourDensityMain517
import LeanLab.BHP1997.S64PerronBase

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b


/-! ### Helpers for the two density leaves

The density leaves are the paper's display 5.17 for the raw page 53 weight. The rough-number
input is `LowerShortC165.rough_density_strip`, the family
`|sum_{a<n<=b} (psi(n,z) - w(log n / log z)/log z)| <= C b L^-A` for `z >= X^c` and `b < z^(k+1)`,
which is the paper's 5.17 without a character, proved in the library. The helpers below connect
the lab's real-level sifting indicator `upperRough` to the integer-level `Task308.roughIndicator`,
split a prefix of `rightInterval` into one interval, and supply the elementary bounds on
`Y = x^(11/20+eps)` and on `z = floor (Y^c4)`.

Goldbach is open. AI wrote the Lean code. -/

/-- `m <= floor t` and `(m : ℝ) <= t` agree for positive integers. -/
private theorem upslack_le_floor_iff {m : ℕ} {t : ℝ} (hm : 1 ≤ m) :
    ((m : ℝ) ≤ t ↔ m ≤ ⌊t⌋₊) := by
  constructor
  · intro h
    exact Nat.le_floor h
  · intro h
    have ht0 : 0 ≤ t := by
      by_contra hneg
      push Not at hneg
      have hzero : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    exact (Nat.le_floor_iff ht0).mp h

/-- A prefix of `rightInterval` is a single integer interval. -/
private theorem upslack_prefix_filter (ε x t : ℝ) :
    ((rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)) =
      Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ (min ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊) := by
  unfold rightInterval
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_min h2 ((upslack_le_floor_iff (by omega)).mp h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.trans (min_le_left ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊)⟩,
      (upslack_le_floor_iff (by omega)).mpr (h2.trans (min_le_right ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊))⟩

/-- The integer-level sifting indicator takes only the values zero and one. -/
private theorem roughIndicator_zero_or_one (n z : ℕ) :
    Task308.roughIndicator n z = 0 ∨ Task308.roughIndicator n z = 1 := by
  unfold Task308.roughIndicator
  split_ifs <;> simp

/-- The integer-level sifting indicator is antitone in the level. -/
private theorem roughIndicator_mono {n z z' : ℕ} (h : z ≤ z') :
    Task308.roughIndicator n z' ≤ Task308.roughIndicator n z := by
  have key : Task308.roughIndicator n z' = 1 → Task308.roughIndicator n z = 1 := by
    intro h1
    refine (Task308.rough_indicator_support n z).mpr fun p hp hpz => ?_
    exact (Task308.rough_indicator_support n z').mp h1 p hp (lt_of_lt_of_le hpz h)
  rcases roughIndicator_zero_or_one n z' with h0 | h1
  · rw [h0]
    rcases roughIndicator_zero_or_one n z with h2 | h2 <;> rw [h2] <;> norm_num
  · rw [h1, key h1]

/-- The lab's real-level sifting indicator is below the integer-level one as soon as the level
is not smaller. -/
private theorem upperRough_le_roughIndicator {n z : ℕ} {w : ℝ} (hn : 1 ≤ n) (hzw : (z : ℝ) ≤ w) :
    upperRough n w ≤ Task308.roughIndicator n z := by
  have hnn : n ≠ 0 := by omega
  by_cases h : ∀ p ∈ n.primeFactors, w ≤ (p : ℝ)
  · have hri : Task308.roughIndicator n z = 1 := by
      refine (Task308.rough_indicator_support n z).mpr ?_
      intro p hp hpz hpn
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hnn⟩
      have h1 : w ≤ (p : ℝ) := h p hmem
      have h2 : (p : ℝ) < (z : ℝ) := by exact_mod_cast hpz
      linarith
    unfold upperRough
    rw [if_pos h, hri]
  · unfold upperRough
    rw [if_neg h]
    rcases roughIndicator_zero_or_one n z with h0 | h0 <;> rw [h0] <;> norm_num

/-- The integer-level indicator at the larger level is below the real-level one. -/
private theorem roughIndicator_le_upperRough {n z : ℕ} {w : ℝ} (hz1 : 1 ≤ z) (hzw : w < (z : ℝ)) :
    Task308.roughIndicator n z ≤ upperRough n w := by
  rcases roughIndicator_zero_or_one n z with h0 | h1
  · rw [h0]; exact upperRough_nonneg n w
  · rw [h1]
    have hmain : ∀ p ∈ n.primeFactors, w ≤ (p : ℝ) := by
      intro p hp
      obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
      have hpz : (z : ℝ) ≤ (p : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hpz' : p < z := by exact_mod_cast hcon
        exact ((Task308.rough_indicator_support n z).mp h1 p hpp hpz') hpn
      linarith
    unfold upperRough
    rw [if_pos hmain]

/-- The excess of the integer-level indicator over the real-level one is carried by the
divisibility by the level itself. -/
private theorem roughIndicator_sub_upperRough_le {n Z : ℕ} {W : ℝ} (hZW : W < ((Z + 1 : ℕ) : ℝ)) :
    Task308.roughIndicator n Z - upperRough n W ≤ if Z ∣ n then (1 : ℝ) else 0 := by
  have h2 : Task308.roughIndicator n (Z + 1) ≤ upperRough n W :=
    roughIndicator_le_upperRough (by omega) hZW
  have h3 : Task308.roughIndicator n Z - Task308.roughIndicator n (Z + 1) ≤
      if Z ∣ n then (1 : ℝ) else 0 := by
    by_cases hdvd : Z ∣ n
    · rw [if_pos hdvd]
      have hmono := roughIndicator_mono (n := n) (z := Z) (z' := Z + 1) (by omega)
      have hle1 : Task308.roughIndicator n Z ≤ 1 := by
        rcases roughIndicator_zero_or_one n Z with h | h <;> rw [h] <;> norm_num
      have hge0 : (0:ℝ) ≤ Task308.roughIndicator n (Z + 1) := by
        rcases roughIndicator_zero_or_one n (Z + 1) with h | h <;> rw [h] <;> norm_num
      linarith
    · rw [if_neg hdvd]
      have key : Task308.roughIndicator n Z = 1 → Task308.roughIndicator n (Z + 1) = 1 := by
        intro h1
        refine (Task308.rough_indicator_support n (Z + 1)).mpr fun p hp hpz => ?_
        rcases Nat.lt_or_ge p Z with hlt | hge
        · exact (Task308.rough_indicator_support n Z).mp h1 p hp hlt
        · have hpeq : p = Z := by omega
          rw [hpeq]; exact hdvd
      rcases roughIndicator_zero_or_one n Z with h0 | h1
      · rw [h0]
        rcases roughIndicator_zero_or_one n (Z + 1) with h4 | h4 <;> rw [h4] <;> norm_num
      · rw [h1, key h1]; norm_num
  linarith

/-- The real power at a negative base is negative for exponents in `(1/2, 1)`, so the small
interval of the statement is empty there. -/
private theorem upslack_rpow_neg {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {x : ℝ}
    (hx : x < 0) : x ^ (11 / 20 + ε) < 0 := by
  rw [Real.rpow_def_of_neg hx]
  have hcos : Real.cos ((11 / 20 + ε) * Real.pi) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hexp : 0 < Real.exp (Real.log x * (11 / 20 + ε)) := Real.exp_pos _
  exact mul_neg_of_pos_of_neg hexp hcos

/-- `log 2` is at least one half. -/
private theorem upslack_log_two_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_three]

/-- The level against the logarithm, as it appears in the local constancy of the density. -/
private theorem upslack_log_ratio_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {Y : ℝ} (hY1 : 1 ≤ Y) {Z : ℕ} (hZ2 : 2 ≤ Z) (hZle : (Z : ℝ) ≤ Y ^ upperC4 ε)
    (hZgt : Y ^ upperC4 ε - 1 < (Z : ℝ)) :
    Real.log Y / (Real.log (Z : ℝ)) ^ 2 ≤ 64 := by
  have hY0 : 0 < Y := by linarith
  have hp := upper_grid_parameters hε.le hε8
  obtain ⟨-, -, -, -, hc4lo, hc4hi⟩ := hp
  have hc4lo' : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := by simpa only [upperC4] using hc4lo
  have hc4hi' : upperC4 ε ≤ 1 / 2 := by simpa only [upperC4] using hc4hi
  have hW2 : 2 ≤ Y ^ upperC4 ε := le_trans (by exact_mod_cast hZ2) hZle
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := upslack_log_two_ge
  have hlogZ2 : Real.log 2 ≤ Real.log (Z : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hZ2
  have hlogZ0 : 0 < Real.log (Z : ℝ) := by linarith
  have hL0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hWpos : 0 < Y ^ upperC4 ε := Real.rpow_pos_of_pos hY0 _
  have hlogZlow : upperC4 ε * Real.log Y - Real.log 2 ≤ Real.log (Z : ℝ) := by
    have hhalf : Y ^ upperC4 ε / 2 ≤ (Z : ℝ) := by linarith
    have hpos : 0 < Y ^ upperC4 ε / 2 := by positivity
    calc upperC4 ε * Real.log Y - Real.log 2
        = Real.log (Y ^ upperC4 ε) - Real.log 2 := by rw [Real.log_rpow hY0]
      _ = Real.log (Y ^ upperC4 ε / 2) := by
          rw [Real.log_div hWpos.ne' (by norm_num)]
      _ ≤ Real.log (Z : ℝ) := Real.log_le_log hpos hhalf
  rcases le_total (Real.log Y) 8 with hL | hL
  · have hsq : (Real.log 2) ^ 2 ≤ (Real.log (Z : ℝ)) ^ 2 := by nlinarith
    have h1 : Real.log Y / (Real.log (Z : ℝ)) ^ 2 ≤ 8 / (Real.log (Z : ℝ)) ^ 2 := by
      gcongr
    have h2 : 8 / (Real.log (Z : ℝ)) ^ 2 ≤ 8 / (Real.log 2) ^ 2 := by
      gcongr
    have h3 : 8 / (Real.log 2) ^ 2 ≤ 64 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have hL0' : 0 ≤ Real.log Y := by linarith
    have h1 : Real.log Y / 8 + 1 ≤ (26562249 / 10 ^ 8 : ℝ) * Real.log Y := by linarith
    have h2 : (26562249 / 10 ^ 8 : ℝ) * Real.log Y ≤ upperC4 ε * Real.log Y := by
      apply mul_le_mul_of_nonneg_right _ hL0'
      linarith
    have hlow : Real.log Y / 8 ≤ Real.log (Z : ℝ) := by linarith
    have hpos : 0 < Real.log Y / 8 := by linarith
    have hsq : (Real.log Y) ^ 2 / 64 ≤ (Real.log (Z : ℝ)) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The density profile is at least one half wherever the Buchstab factor is at least one. -/
private theorem upslack_profile_ge_half {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) {Y : ℝ} {Z n : ℕ}
    (hU1 : 1 ≤ Real.log Y / Real.log (Z : ℝ))
    (ha : 1 ≤ Real.log (n : ℝ) / Real.log (Z : ℝ)) :
    (1 / 2 : ℝ) ≤ Real.log Y / Real.log (Z : ℝ) * ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) := by
  have h1 : (1 / 2 : ℝ) ≤ ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) :=
    LowerShortC165.buchstab_half_le hω ha
  have hU0 : 0 ≤ Real.log Y / Real.log (Z : ℝ) := by linarith
  exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 * (1 / 2))
    (mul_le_mul hU1 h1 (by norm_num) hU0)

/-- The density profile varies by at most `64 / Y` per unit step of `n`. -/
private theorem upslack_profile_lipschitz {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {Y : ℝ} (hY1 : 1 ≤ Y) {Z : ℕ} (hZpos : 0 < Real.log (Z : ℝ))
    (hUlog : Real.log (Z : ℝ) ≤ Real.log Y)
    (hratio : Real.log Y / (Real.log (Z : ℝ)) ^ 2 ≤ 64)
    {m m' : ℕ} (hm : Y ≤ (m : ℝ)) (hm1 : 1 ≤ m) (hm' : Y ≤ (m' : ℝ)) (hm1' : 1 ≤ m') :
    |Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) -
      Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m' : ℝ) / Real.log (Z : ℝ))|
      ≤ 64 * |(m : ℝ) - (m' : ℝ)| / Y := by
  have hY0 : 0 < Y := by linarith
  have hU0 : 0 ≤ Real.log Y / Real.log (Z : ℝ) := by
    apply div_nonneg _ hZpos.le
    exact Real.log_nonneg hY1
  have ha : 1 ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) := by
    rw [le_div_iff₀ hZpos]
    simpa using le_trans hUlog (Real.log_le_log hY0 hm)
  have ha' : 1 ≤ Real.log (m' : ℝ) / Real.log (Z : ℝ) := by
    rw [le_div_iff₀ hZpos]
    simpa using le_trans hUlog (Real.log_le_log hY0 hm')
  have hlip := LowerShortC165.buchstab_lipschitz_abs hω hz ha ha'
  have hdiff : |Real.log (m : ℝ) / Real.log (Z : ℝ) - Real.log (m' : ℝ) / Real.log (Z : ℝ)|
      = |Real.log (m : ℝ) - Real.log (m' : ℝ)| / Real.log (Z : ℝ) := by
    rw [div_sub_div_same, abs_div, abs_of_pos hZpos]
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hm'0 : 0 < (m' : ℝ) := by exact_mod_cast hm1'
  have hlogdiff : |Real.log (m : ℝ) - Real.log (m' : ℝ)| ≤ |(m : ℝ) - (m' : ℝ)| / Y := by
    rcases le_total (m : ℝ) (m' : ℝ) with hle | hle
    · have hquot : 0 < (m' : ℝ) / (m : ℝ) := by positivity
      have h1 : Real.log ((m' : ℝ) / (m : ℝ)) ≤ (m' : ℝ) / (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hquot
      have h2 : Real.log ((m' : ℝ) / (m : ℝ)) = Real.log (m' : ℝ) - Real.log (m : ℝ) :=
        Real.log_div (by positivity) hm0.ne'
      have h3 : (m' : ℝ) / (m : ℝ) - 1 = ((m' : ℝ) - (m : ℝ)) / (m : ℝ) := by
        field_simp
      have h4 : ((m' : ℝ) - (m : ℝ)) / (m : ℝ) ≤ ((m' : ℝ) - (m : ℝ)) / Y :=
        div_le_div_of_nonneg_left (by linarith) hY0 hm
      have h5 : Real.log (m' : ℝ) - Real.log (m : ℝ) ≤ ((m' : ℝ) - (m : ℝ)) / Y := by
        linarith
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (m' : ℝ) := Real.log_le_log hm0 hle
      rw [abs_of_nonpos (by linarith : Real.log (m : ℝ) - Real.log (m' : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (m : ℝ) - (m' : ℝ) ≤ 0)]
      simp only [neg_sub]
      exact h5
    · have hquot : 0 < (m : ℝ) / (m' : ℝ) := by positivity
      have h1 : Real.log ((m : ℝ) / (m' : ℝ)) ≤ (m : ℝ) / (m' : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hquot
      have h2 : Real.log ((m : ℝ) / (m' : ℝ)) = Real.log (m : ℝ) - Real.log (m' : ℝ) :=
        Real.log_div (by positivity) hm'0.ne'
      have h3 : (m : ℝ) / (m' : ℝ) - 1 = ((m : ℝ) - (m' : ℝ)) / (m' : ℝ) := by
        field_simp
      have h4 : ((m : ℝ) - (m' : ℝ)) / (m' : ℝ) ≤ ((m : ℝ) - (m' : ℝ)) / Y :=
        div_le_div_of_nonneg_left (by linarith) hY0 hm'
      have h5 : Real.log (m : ℝ) - Real.log (m' : ℝ) ≤ ((m : ℝ) - (m' : ℝ)) / Y := by
        linarith
      have hlog_le : Real.log (m' : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hm'0 hle
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ) - Real.log (m' : ℝ)),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - (m' : ℝ))]
      exact h5
  have hstep : |Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) -
      Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m' : ℝ) / Real.log (Z : ℝ))|
      = Real.log Y / Real.log (Z : ℝ) *
        |ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) -
          ω (Real.log (m' : ℝ) / Real.log (Z : ℝ))| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hU0]
  rw [hstep]
  have h2 : Real.log Y / Real.log (Z : ℝ) *
      |ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) -
        ω (Real.log (m' : ℝ) / Real.log (Z : ℝ))|
      ≤ Real.log Y / Real.log (Z : ℝ) * |(m : ℝ) - (m' : ℝ)| / Y / Real.log (Z : ℝ) := by
    calc Real.log Y / Real.log (Z : ℝ) *
        |ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) -
          ω (Real.log (m' : ℝ) / Real.log (Z : ℝ))|
        ≤ Real.log Y / Real.log (Z : ℝ) *
          |Real.log (m : ℝ) / Real.log (Z : ℝ) - Real.log (m' : ℝ) / Real.log (Z : ℝ)| :=
            mul_le_mul_of_nonneg_left hlip hU0
      _ = Real.log Y / Real.log (Z : ℝ) *
          (|Real.log (m : ℝ) - Real.log (m' : ℝ)| / Real.log (Z : ℝ)) := by rw [hdiff]
      _ ≤ Real.log Y / Real.log (Z : ℝ) *
          ((|(m : ℝ) - (m' : ℝ)| / Y) / Real.log (Z : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hU0
            exact div_le_div_of_nonneg_right hlogdiff hZpos.le
      _ = Real.log Y / Real.log (Z : ℝ) * |(m : ℝ) - (m' : ℝ)| / Y / Real.log (Z : ℝ) := by
            first
              | (field_simp; ring)
              | field_simp
  refine h2.trans ?_
  have h3 : Real.log Y / Real.log (Z : ℝ) * |(m : ℝ) - (m' : ℝ)| / Y / Real.log (Z : ℝ)
      = (Real.log Y / (Real.log (Z : ℝ)) ^ 2) * |(m : ℝ) - (m' : ℝ)| / Y := by
    first
      | (field_simp; ring)
      | field_simp
  rw [h3]
  have h4 : (0 : ℝ) ≤ |(m : ℝ) - (m' : ℝ)| / Y := by positivity
  calc (Real.log Y / (Real.log (Z : ℝ)) ^ 2) * |(m : ℝ) - (m' : ℝ)| / Y
      = (Real.log Y / (Real.log (Z : ℝ)) ^ 2) * (|(m : ℝ) - (m' : ℝ)| / Y) := by ring
    _ ≤ 64 * (|(m : ℝ) - (m' : ℝ)| / Y) := mul_le_mul_of_nonneg_right hratio h4
    _ = 64 * |(m : ℝ) - (m' : ℝ)| / Y := by ring

/-- The conservative deleted integral is nonnegative. -/
private theorem upperDeletedIntegral_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ upperDeletedIntegral ω ε := by
  have hmono : Monotone upperGridReal := by
    intro i j hij
    norm_num [upperGridReal, upperGridPoint, Nat.cast_add, Nat.cast_mul]
    have hR : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : upperGridReal 0 ≤ upperGridReal 64 := hmono (Nat.zero_le 64)
  unfold upperDeletedIntegral
  refine intervalIntegral.integral_nonneg_of_forall hle (fun a => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun b => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun c => ?_)
  exact upper_deleted_nonneg hω hε hε8 a b c

/-- The ratio `log Y / log Z` with `Z = floor (Y^c4)` exceeds `1 / c4` by at most `32 / log Y`:
`Z ≥ Y^c4 / 2` once `Z ≥ 2`. -/
private theorem upslack_ratio_bound {c4 L : ℝ} (hc4ge : (1 / 4 : ℝ) ≤ c4) (hc4pos : 0 < c4)
    (hL : 100 ≤ L) : L / (c4 * L - Real.log 2) ≤ 1 / c4 + 32 / L := by
  have hlogtwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hden : 0 < c4 * L - Real.log 2 := by nlinarith
  rw [div_le_iff₀ hden]
  have hLpos : 0 < L := by linarith
  rw [show (1 / c4 + 32 / L) * (c4 * L - Real.log 2)
      = L - Real.log 2 / c4 + 32 * c4 - 32 * Real.log 2 / L from by
    field_simp; ring]
  have hA : Real.log 2 / c4 ≤ 4 := by rw [div_le_iff₀ hc4pos]; nlinarith
  have hB : 32 * Real.log 2 / L ≤ 1 := by rw [div_le_iff₀ hLpos]; nlinarith
  nlinarith [hA, hB, hc4ge]

/-- The page 53 density profile of `psi(m, Y^c4)` on `J` is `log Y / log Z` times
`w(log m / log Z)` at `Z = floor (Y^c4)`. Both factors are within `O(1 / log Y)` of their values
at the left edge `1 / c4` of `J`, so the profile is at most `w(1/c4)/c4` up to any `eta`, by
continuity of the Buchstab function at `1 / c4`. -/
private theorem upslack_profile_cap {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {c4 : ℝ} (hc4ge : (1 / 4 : ℝ) ≤ c4) (hc4le : c4 ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ L0 : ℝ, 100 ≤ L0 ∧ ∀ Y : ℝ, 1 ≤ Y → L0 ≤ Real.log Y → ∀ Z : ℕ, Z = ⌊(Y ^ c4 : ℝ)⌋₊ →
      ∀ m : ℕ, Y < (m : ℝ) → (m : ℝ) ≤ 2 * Y →
        max (1 / 2) (Real.log Y / Real.log (Z : ℝ) *
            ω (Real.log (m : ℝ) / Real.log (Z : ℝ))) ≤ ω (1 / c4) / c4 + η := by
  have hc4pos : 0 < c4 := by linarith
  have hu0 : 1 ≤ 1 / c4 := by rw [le_div_iff₀ hc4pos]; linarith
  have hw0half : (1 / 2 : ℝ) ≤ ω (1 / c4) := LowerShortC165.buchstab_half_le hω hu0
  have hw0one : ω (1 / c4) ≤ 1 := LowerShortC165.buchstab_le_one_of_one_le hω hu0
  have hcap : (1 : ℝ) ≤ ω (1 / c4) / c4 := by rw [le_div_iff₀ hc4pos]; nlinarith
  have hcont : ContinuousWithinAt ω (Set.Ici 1) (1 / c4) :=
    hω.1.continuousWithinAt (by rw [Set.mem_Ici]; linarith)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont (η / 8) (by linarith)
  refine ⟨max (max (100 / δ) (128 / η)) 100, le_max_right _ _,
    fun Y hYge hLY Z hZ m hm1 hm2 => ?_⟩
  have hL100 : 100 ≤ Real.log Y := le_trans (le_max_right _ _) hLY
  have hLδ : 100 / δ ≤ Real.log Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLY
  have hLη : 128 / η ≤ Real.log Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLY
  have hLpos : 0 < Real.log Y := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le (by norm_num) hYge
  have hY1 : 1 < Y := (Real.log_pos_iff hYpos.le).mp hLpos
  have hm0 : 0 < (m : ℝ) := lt_trans hYpos hm1
  refine max_le (by linarith) ?_
  have hYc4pos : (0 : ℝ) < Y ^ c4 := Real.rpow_pos_of_pos hYpos _
  have hYc4nn : (0 : ℝ) ≤ Y ^ c4 := hYc4pos.le
  have hZle : (Z : ℝ) ≤ Y ^ c4 := by rw [hZ]; exact Nat.floor_le hYc4nn
  have hZgt : Y ^ c4 - 1 < (Z : ℝ) := by
    rw [hZ]; linarith [Nat.lt_floor_add_one (Y ^ c4)]
  have hlogtwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  by_cases hZ1 : Z ≤ 1
  · have hlogZ : Real.log (Z : ℝ) = 0 := by interval_cases Z <;> norm_num
    have hzero : Real.log Y / Real.log (Z : ℝ) *
        ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) = 0 := by
      rw [hlogZ, div_zero, div_zero, zero_mul]
    rw [hzero]
    linarith [hcap, hη]
  · have hZ2 : 2 ≤ Z := by omega
    have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hZone : (1 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 1 < Z)
    have hlogZpos : 0 < Real.log (Z : ℝ) := Real.log_pos hZone
    have hW2 : (2 : ℝ) ≤ Y ^ c4 := le_trans (by exact_mod_cast hZ2) hZle
    have hc4L : (25 : ℝ) ≤ c4 * Real.log Y := by
      have h := mul_le_mul hc4ge hL100 (by norm_num : (0 : ℝ) ≤ (100 : ℝ)) hc4pos.le
      linarith
    have hden : 0 < c4 * Real.log Y - Real.log 2 := by linarith
    have hhalf : Y ^ c4 / 2 ≤ (Z : ℝ) := by linarith
    have hlogZlow : c4 * Real.log Y - Real.log 2 ≤ Real.log (Z : ℝ) := by
      calc c4 * Real.log Y - Real.log 2 = Real.log (Y ^ c4) - Real.log 2 := by
            rw [Real.log_rpow hYpos c4]
        _ = Real.log (Y ^ c4 / 2) := by rw [Real.log_div hYc4pos.ne' (by norm_num)]
        _ ≤ Real.log (Z : ℝ) := Real.log_le_log (by linarith) hhalf
    have hZleW : Real.log (Z : ℝ) ≤ c4 * Real.log Y := by
      calc Real.log (Z : ℝ) ≤ Real.log (Y ^ c4) := Real.log_le_log hZpos hZle
        _ = c4 * Real.log Y := Real.log_rpow hYpos c4
    have hUle : Real.log Y / Real.log (Z : ℝ) ≤ 1 / c4 + 32 / Real.log Y := by
      have h1 : Real.log Y / Real.log (Z : ℝ) ≤ Real.log Y / (c4 * Real.log Y - Real.log 2) :=
        div_le_div_of_nonneg_left hLpos.le hden hlogZlow
      exact h1.trans (upslack_ratio_bound hc4ge hc4pos hL100)
    have hUpos : (0 : ℝ) ≤ Real.log Y / Real.log (Z : ℝ) := by positivity
    have hU1 : 1 ≤ Real.log Y / Real.log (Z : ℝ) := by
      rw [le_div_iff₀ hlogZpos]
      have h2 : c4 * Real.log Y ≤ 1 * Real.log Y :=
        mul_le_mul_of_nonneg_right (hc4le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hLpos.le
      linarith
    have hune1 : 1 ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) :=
      hU1.trans (div_le_div_of_nonneg_right (Real.log_le_log hYpos hm1.le) hlogZpos.le)
    have hlogm : Real.log (m : ℝ) ≤ Real.log 2 + Real.log Y := by
      calc Real.log (m : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hm0 hm2
        _ = Real.log 2 + Real.log Y := Real.log_mul (by norm_num) hYpos.ne'
    have hlog2div : Real.log 2 / Real.log Y ≤ 4 / Real.log Y :=
      div_le_div_of_nonneg_right (hlogtwo.trans (by norm_num : (1 : ℝ) ≤ 4)) hLpos.le
    have hu : Real.log (m : ℝ) / Real.log (Z : ℝ) ≤ 1 / c4 + 50 / Real.log Y := by
      have hsplit : Real.log (m : ℝ) / Real.log (Z : ℝ)
          ≤ (Real.log 2 + Real.log Y) / Real.log (Z : ℝ) :=
        div_le_div_of_nonneg_right hlogm hlogZpos.le
      have hexp : (Real.log 2 + Real.log Y) / Real.log (Z : ℝ)
          = (Real.log Y / Real.log (Z : ℝ)) * (1 + Real.log 2 / Real.log Y) := by
        field_simp; ring
      rw [hexp] at hsplit
      have hb1 : (1 : ℝ) + Real.log 2 / Real.log Y ≤ 1 + 4 / Real.log Y := by linarith
      have hprod := mul_le_mul hUle hb1 (by positivity) (by positivity)
      have hexp2 : (1 / c4 + 32 / Real.log Y) * (1 + 4 / Real.log Y)
          ≤ 1 / c4 + 50 / Real.log Y := by
        have hcL : (25 : ℝ) ≤ c4 * Real.log Y := by
          have h := mul_le_mul hc4ge hL100 (by norm_num : (0 : ℝ) ≤ (100 : ℝ)) hc4pos.le
          linarith
        field_simp
        nlinarith [hcL]
      linarith
    have hudiff : |Real.log (m : ℝ) / Real.log (Z : ℝ) - 1 / c4| < δ := by
      have hge : 1 / c4 ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) := by
        rw [le_div_iff₀ hlogZpos]
        have hYm : Real.log Y ≤ Real.log (m : ℝ) := Real.log_le_log hYpos hm1.le
        have hstep : c4 * Real.log Y ≤ c4 * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_left hYm hc4pos.le
        have h3 : (1 / c4) * Real.log (Z : ℝ) ≤ (1 / c4) * (c4 * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hZleW.trans hstep) (by positivity)
        have h2 : (1 / c4) * (c4 * Real.log (m : ℝ)) = Real.log (m : ℝ) := by field_simp
        linarith
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) - 1 / c4)]
      have hstep : 50 / Real.log Y ≤ δ / 2 := by
        have hd : (100 : ℝ) ≤ Real.log Y * δ := (div_le_iff₀ hδpos).mp hLδ
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        linarith
      linarith
    have hnear := hδ (x := Real.log (m : ℝ) / Real.log (Z : ℝ))
      (by rw [Set.mem_Ici]; exact hune1) (by rw [Real.dist_eq]; exact hudiff)
    rw [Real.dist_eq] at hnear
    have hwu : ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) ≤ ω (1 / c4) + η / 8 := by
      have := abs_lt.mp hnear; linarith [this.2]
    have hwunn : (0 : ℝ) ≤ ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) := buchstab_nonneg hω hune1
    have h1 : Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m : ℝ) / Real.log (Z : ℝ))
        ≤ (1 / c4 + 32 / Real.log Y) * (ω (1 / c4) + η / 8) :=
      mul_le_mul hUle hwu hwunn (by positivity)
    have e1 : (1 / c4 + 32 / Real.log Y) * (ω (1 / c4) + η / 8)
        = ω (1 / c4) / c4 + η / 8 / c4 + 32 * ω (1 / c4) / Real.log Y
          + 32 * (η / 8) / Real.log Y := by
      field_simp; ring
    have e2 : η / 8 / c4 ≤ η / 2 := by
      have h8 : (1 : ℝ) / (8 * c4) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2 : η / 8 / c4 = η * (1 / (8 * c4)) := by field_simp
      rw [h2]
      have := mul_le_mul_of_nonneg_left h8 hη.le
      linarith
    have e3 : 32 * ω (1 / c4) / Real.log Y ≤ η / 4 := by
      have h3 : 32 * ω (1 / c4) / Real.log Y ≤ 32 / Real.log Y := by
        have h32 : 32 * ω (1 / c4) ≤ 32 := by linarith [hw0one]
        exact div_le_div_of_nonneg_right h32 hLpos.le
      have h4 : 32 / Real.log Y ≤ η / 4 := by
        have hd : (128 : ℝ) ≤ Real.log Y * η := (div_le_iff₀ hη).mp hLη
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        linarith
      linarith
    have e4 : 32 * (η / 8) / Real.log Y ≤ η / 4 := by
      have h4 : 32 * (η / 8) / Real.log Y = 4 * η / Real.log Y := by field_simp; ring
      rw [h4, div_le_iff₀ hLpos]
      have hmul : η * 16 ≤ η * Real.log Y :=
        mul_le_mul_of_nonneg_left (by linarith : (16 : ℝ) ≤ Real.log Y) hη.le
      linarith
    rw [e1] at h1
    linarith


/-- Every fixed power of `log x` is eventually below `Y^{1/4}` with `Y = x^(11/20+eps)`. -/
private theorem upslack_log_pow_le {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → Real.log x ^ A ≤ x ^ ((11 / 20 + ε) / 4) := by
  set c : ℝ := 11 / 20 + ε with hcdef
  have hcpos : 0 < c := by rw [hcdef]; linarith
  set δ : ℝ := c / (8 * A) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδA : δ * A = c / 8 := by rw [hδdef]; field_simp
  refine ⟨max 2 ((1 / δ) ^ (8 * A / c)), le_trans (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog := Real.log_le_rpow_div hx0.le hδpos
  have hstep1 : Real.log x ^ A ≤ (x ^ δ / δ) ^ A := Real.rpow_le_rpow hlog0 hlog hA.le
  have hstep2 : (x ^ δ / δ) ^ A = x ^ (c / 8) / δ ^ A := by
    rw [Real.div_rpow (Real.rpow_nonneg hx0.le δ) hδpos.le, ← Real.rpow_mul hx0.le, hδA]
  have hxbig : (1 / δ) ^ (8 * A / c) ≤ x := le_trans (le_max_right _ _) hx
  have hpowbig : (1 / δ) ^ A ≤ x ^ (c / 8) := by
    have hexp : (8 * A / c) * (c / 8) = A := by field_simp
    calc (1 / δ) ^ A = ((1 / δ) ^ (8 * A / c)) ^ (c / 8) := by
          rw [← Real.rpow_mul (by positivity), hexp]
      _ ≤ x ^ (c / 8) := Real.rpow_le_rpow (by positivity) hxbig (by rw [hcdef]; positivity)
  have hdelta : (1 : ℝ) / δ ^ A = (1 / δ) ^ A := by
    rw [one_div, one_div, Real.inv_rpow hδpos.le]
  have hfinal : x ^ (c / 8) / δ ^ A ≤ x ^ (c / 4) := by
    have hre : x ^ (c / 8) / δ ^ A = x ^ (c / 8) * (1 / δ ^ A) := by ring
    rw [hre, hdelta]
    calc x ^ (c / 8) * (1 / δ) ^ A ≤ x ^ (c / 8) * x ^ (c / 8) :=
          mul_le_mul_of_nonneg_left hpowbig (Real.rpow_nonneg hx0.le _)
      _ = x ^ (c / 8 + c / 8) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (c / 4) := by ring_nf
  calc Real.log x ^ A ≤ (x ^ δ / δ) ^ A := hstep1
    _ = x ^ (c / 8) / δ ^ A := hstep2
    _ ≤ x ^ (c / 4) := hfinal

/-- The number of multiples of `Z ≥ 1` in an interval `(a, b]` is at most `b / Z`. -/
private theorem upslack_multiples_le (a b Z : ℕ) (hZ : 0 < Z) :
    ((Finset.Ioc a b).filter (fun m => Z ∣ m)).card ≤ b / Z := by
  have hsub : (Finset.Ioc a b).filter (fun m => Z ∣ m) ⊆
      (Finset.Icc 1 (b / Z)).image (fun k => k * Z) := by
    intro m hm
    obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hmem
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; rw [mul_zero] at hk; omega
      · exact h
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkpos, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hZ, mul_comm k Z, ← hk]; exact hb
    · rw [hk, mul_comm]
  calc ((Finset.Ioc a b).filter (fun m => Z ∣ m)).card
      ≤ ((Finset.Icc 1 (b / Z)).image (fun k => k * Z)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (b / Z)).card := Finset.card_image_le
    _ = b / Z := by rw [Nat.card_Icc]; simp

set_option maxHeartbeats 1200000 in
/-- LEAF: P0069 page 53, the display for v1 "from the prime number theorem", its first summand
w(1/c4)/c4, with 5.17 on page 51: the sifted indicator psi(m, Y^c4) on J has a local density
profile `D x m` over `log Y`, the Buchstab density w(log m / log Y^c4) / c4 up to the prime
number theorem error. `D` is at least some `c > 0`, varies by at most `K / Y` per unit step on J,
is at most w(1/c4)/c4 plus any `eta > 0` uniformly on J for large x, and the prefix sums of
psi(m, Y^c4) minus `D / log Y` over J are `O(Y L^-A)` for every `A`. Buchstab's theorem with the
prime number theorem with error term `Y exp(-eps L^(1/2))`. HARD. -/
theorem upslack_rough_c4_density {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (c K : ℝ), 0 < c ∧ (∀ x m, c ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRough m ((x ^ (11 / 20 + ε)) ^ upperC4 ε) -
            D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  let Yf : ℝ → ℝ := fun x => x ^ (11 / 20 + ε)
  let Zf : ℝ → ℕ := fun x => ⌊(Yf x) ^ upperC4 ε⌋₊
  let Df : ℝ → ℕ → ℝ := fun x m =>
    max (1 / 2) (Real.log (Yf x) / Real.log (Zf x : ℝ) *
      ω (Real.log (m : ℝ) / Real.log (Zf x : ℝ)))
  refine ⟨Df, 1 / 2, 64, by norm_num, ?_, ?_, ?_, ?_⟩
  · -- the lower bound on the density is built in
    intro x m
    exact le_max_left _ _
  · -- local constancy in `m`
    intro x m hm m' hm'
    simp only [Df, Yf, Zf]
    rw [rightInterval] at hm hm'
    rcases lt_or_ge x 0 with hxneg | hxnonneg
    · -- no integer lies in the interval at a negative base
      exfalso
      have hYneg : x ^ (11 / 20 + ε) < 0 := upslack_rpow_neg hε hε8 hxneg
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
      have hz0 : ⌊x ^ (11 / 20 + ε)⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]; linarith
      have hz0' : ⌊2 * x ^ (11 / 20 + ε)⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]; linarith
      omega
    rcases lt_or_eq_of_le hxnonneg with hxpos | hxzero
    swap
    · -- likewise at the base zero
      exfalso
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
      have hY0 : x ^ (11 / 20 + ε) = 0 := by
        rw [← hxzero]
        exact Real.zero_rpow (by positivity)
      rw [hY0] at h1 h2
      have hfl : ⌊2 * (0:ℝ)⌋₊ = 0 := by norm_num
      rw [hfl] at h2
      omega
    set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
    set Z : ℕ := ⌊Y ^ upperC4 ε⌋₊ with hZdef
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hm1', hm2'⟩ := Finset.mem_Ioc.mp hm'
    have hm1n : 1 ≤ m := by omega
    have hm1n' : 1 ≤ m' := by omega
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hxpos _
    have hmY : Y ≤ (m : ℝ) := by
      have hlt : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2' : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hm1
      linarith
    have hmY' : Y ≤ (m' : ℝ) := by
      have hlt : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2' : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (m' : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hm1'
      linarith
    rcases lt_or_ge Z 2 with hZlt | hZge
    · -- a level of at most one makes the profile vanish
      have hZle1 : Z ≤ 1 := by omega
      have hlogZ : Real.log (Z : ℝ) = 0 := by
        interval_cases Z <;> norm_num
      have hzero : ∀ n : ℕ,
          Real.log Y / Real.log (Z : ℝ) * ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) = 0 := by
        intro n
        rw [hlogZ, div_zero, div_zero, hz 0 (by norm_num), mul_zero]
      rw [hzero m, hzero m']
      have hnn : (0 : ℝ) ≤ 64 * |(m : ℝ) - (m' : ℝ)| / Y := by positivity
      simpa using hnn
    · -- the level is at least two: the profile is the Buchstab density
      have hZ2 : 2 ≤ Z := hZge
      have hZle : (Z : ℝ) ≤ Y ^ upperC4 ε := Nat.floor_le (by positivity)
      have hY1 : 1 ≤ Y := by
        by_contra hcon
        push Not at hcon
        have hc4pos : 0 < upperC4 ε := by
          have hp := upper_grid_parameters hε.le hε8
          obtain ⟨-, -, -, -, h, -⟩ := hp
          have h' : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := by simpa only [upperC4] using h
          linarith
        have hle1 : Y ^ upperC4 ε ≤ 1 :=
          Real.rpow_le_one hYpos.le hcon.le hc4pos.le
        have h2 : (2:ℝ) ≤ Y ^ upperC4 ε := le_trans (by exact_mod_cast hZ2) hZle
        linarith
      have hc4hi : upperC4 ε ≤ 1 / 2 := by
        have hp := upper_grid_parameters hε.le hε8
        obtain ⟨-, -, -, -, -, h⟩ := hp
        simpa only [upperC4] using h
      have hZgt : Y ^ upperC4 ε - 1 < (Z : ℝ) := by
        have h := Nat.lt_floor_add_one (Y ^ upperC4 ε)
        rw [← hZdef] at h
        linarith
      have hlogZ2 : Real.log 2 ≤ Real.log (Z : ℝ) := by
        apply Real.log_le_log (by norm_num)
        exact_mod_cast hZ2
      have hlogZpos : 0 < Real.log (Z : ℝ) := by
        have h := upslack_log_two_ge
        linarith
      have hUlog : Real.log (Z : ℝ) ≤ Real.log Y := by
        apply Real.log_le_log (by positivity)
        calc (Z : ℝ) ≤ Y ^ upperC4 ε := hZle
          _ ≤ Y ^ (1 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le hY1
              linarith
          _ = Y := Real.rpow_one Y
      have hratio := upslack_log_ratio_le hε hε8 hY1 hZ2 hZle hZgt
      have hU1 : 1 ≤ Real.log Y / Real.log (Z : ℝ) := by
        rw [le_div_iff₀ hlogZpos]
        simpa using hUlog
      have ha : 1 ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) := by
        rw [le_div_iff₀ hlogZpos]
        simpa using le_trans hUlog (Real.log_le_log hYpos hmY)
      have ha' : 1 ≤ Real.log (m' : ℝ) / Real.log (Z : ℝ) := by
        rw [le_div_iff₀ hlogZpos]
        simpa using le_trans hUlog (Real.log_le_log hYpos hmY')
      rw [max_eq_right (upslack_profile_ge_half hω hU1 ha),
        max_eq_right (upslack_profile_ge_half hω hU1 ha')]
      exact upslack_profile_lipschitz hω hz hY1 hlogZpos hUlog hratio hmY hm1n hmY' hm1n'
  · -- the density tends to the paper's `v1`
    intro η hη
    set c4 : ℝ := upperC4 ε with hc4def
    rw [show (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε : ℝ) = c4 from by rw [hc4def, upperC4]]
    have hp := upper_grid_parameters hε.le hε8
    obtain ⟨-, -, -, -, hlo, hhi⟩ := hp
    have hlo' : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := by simpa only [upperC4] using hlo
    have hhi' : upperC4 ε ≤ 1 / 2 := by simpa only [upperC4] using hhi
    have hc4ge : (1 / 4 : ℝ) ≤ c4 := by rw [hc4def]; linarith
    have hc4le : c4 ≤ 1 / 2 := by rw [hc4def]; linarith
    obtain ⟨L0, hL0, hcap⟩ := upslack_profile_cap hω hc4ge hc4le hη
    refine ⟨Real.exp (max 100 ((20 / 11) * L0)), fun x hx m hm => ?_⟩
    simp only [Df, Yf, Zf]
    rw [rightInterval] at hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlogx : max 100 ((20 / 11) * L0) ≤ Real.log x :=
      (Real.le_log_iff_exp_le hxpos).mpr hx
    have hε0 : (0 : ℝ) < 11 / 20 + ε := by linarith
    have hYlog : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x :=
      Real.log_rpow hxpos _
    have hLY : L0 ≤ Real.log (x ^ (11 / 20 + ε)) := by
      rw [hYlog]
      have h1 : (20 / 11 : ℝ) * L0 ≤ Real.log x := le_trans (le_max_right _ _) hlogx
      have h2 : (100 : ℝ) ≤ Real.log x := le_trans (le_max_left _ _) hlogx
      have h3 : (11 / 20 : ℝ) * ((20 / 11 : ℝ) * L0) ≤ (11 / 20 : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h4 : (11 / 20 : ℝ) * ((20 / 11 : ℝ) * L0) = L0 := by field_simp
      have h5 : (0 : ℝ) ≤ ε * Real.log x := by
        have h6 : (0 : ℝ) ≤ Real.log x := by linarith
        exact mul_nonneg hε.le h6
      linarith
    have hYpos : (0 : ℝ) < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
    have hYm : x ^ (11 / 20 + ε) < (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
      have h2 : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hm1
      linarith
    have hm2' : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : ((m : ℕ) : ℝ) ≤ ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) by positivity)]
    have hx1 : (1 : ℝ) ≤ x := by
      have h0 : Real.exp 0 ≤ x := le_trans (Real.exp_le_exp.mpr (by positivity)) hx
      simpa using h0
    have hYx1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 hε0.le
    exact hcap (x ^ (11 / 20 + ε)) hYx1 hLY ⌊(x ^ (11 / 20 + ε)) ^ c4⌋₊ rfl m hYm hm2'
  · -- the prefix sums of the rough count
    intro A hA
    simp only [Df, Yf, Zf]
    set c4 : ℝ := upperC4 ε with hc4def
    have hp := upper_grid_parameters hε.le hε8
    obtain ⟨-, -, -, -, hlo, hhi⟩ := hp
    have hlo' : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := by simpa only [upperC4] using hlo
    have hhi' : upperC4 ε ≤ 1 / 2 := by simpa only [upperC4] using hhi
    have hc4ge : (1 / 4 : ℝ) ≤ c4 := by rw [hc4def]; linarith
    have hc4pos : 0 < c4 := by linarith
    have hc4le : c4 ≤ 1 / 2 := by linarith
    have hε0 : (0 : ℝ) < 11 / 20 + ε := by linarith
    have hc : 0 < c4 / 2 := by linarith
    obtain ⟨C₁, hC₁pos, hC₁⟩ := LowerShortC165.rough_interval_density ω hω hz hc A hA
    obtain ⟨Xl, hXl1, hXl⟩ := upslack_log_pow_le hε hA
    have hKpos : (0 : ℝ) < (20 / 11 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
    refine ⟨max (max (max (max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4))
        ((max C₁ 1) ^ 2)) (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A)) 1,
      fun x hx t ht => ?_⟩
    have hb0 : max (max (max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4))
        ((max C₁ 1) ^ 2)) (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A) ≤ x :=
      le_trans (le_max_left _ _) hx
    have hb1 : max (max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4)) ((max C₁ 1) ^ 2) ≤ x :=
      le_trans (le_max_left _ _) hb0
    have hb2 : max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4) ≤ x := le_trans (le_max_left _ _) hb1
    have hb3 : max C₁ ((2 : ℝ) ^ (48:ℝ)) ≤ x := le_trans (le_max_left _ _) hb2
    have hxC₁ : C₁ ≤ x := le_trans (le_max_left _ _) hb3
    have hx48 : (2 : ℝ) ^ (48:ℝ) ≤ x := le_trans (le_max_right _ _) hb3
    have hb4 : max Xl 4 ≤ x := le_trans (le_max_right _ _) hb2
    have hxXl : Xl ≤ x := le_trans (le_max_left _ _) hb4
    have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hb4
    have hsq : (max C₁ 1) ^ 2 ≤ x := le_trans (le_max_right _ _) hb1
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hlogx1 : (1 : ℝ) ≤ Real.log x := by
      have h4 : (1 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [upslack_log_two_ge]
      exact h4.trans (Real.log_le_log (by norm_num) hx4)
    set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
    set Z : ℕ := ⌊Y ^ c4⌋₊ with hZdef
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
    have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 hε0.le
    have hY24 : (2 : ℝ) ^ (24:ℝ) ≤ Y := by
      have h1 : ((2 : ℝ) ^ (48:ℝ)) ^ (11 / 20 + ε) ≤ Y := by
        rw [hYdef]
        exact Real.rpow_le_rpow (by positivity) hx48 hε0.le
      have h2 : ((2 : ℝ) ^ (48:ℝ)) ^ (11 / 20 + ε) = (2 : ℝ) ^ ((48:ℝ) * (11 / 20 + ε)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (48:ℝ) (11 / 20 + ε)).symm
      have h3 : (2 : ℝ) ^ (24:ℝ) ≤ (2 : ℝ) ^ ((48:ℝ) * (11 / 20 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      linarith
    have hYc4ge : (2 : ℝ) ≤ Y ^ c4 := by
      have h1 : ((2 : ℝ) ^ (24:ℝ)) ^ c4 ≤ Y ^ c4 :=
        Real.rpow_le_rpow (by positivity) hY24 hc4pos.le
      have h2 : ((2 : ℝ) ^ (24:ℝ)) ^ c4 = (2 : ℝ) ^ ((24:ℝ) * c4) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (24:ℝ) c4).symm
      have h3 : (2 : ℝ) ^ ((24:ℝ) * (1 / 4)) ≤ (2 : ℝ) ^ ((24:ℝ) * c4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      have h4 : (2 : ℝ) ^ ((24:ℝ) * (1 / 4)) = (2 : ℝ) ^ (6:ℝ) := by norm_num
      have h5 : (2 : ℝ) ≤ (2 : ℝ) ^ (6:ℝ) := by norm_num
      linarith
    have hZle : (Z : ℝ) ≤ Y ^ c4 := by
      rw [hZdef]; exact Nat.floor_le (Real.rpow_pos_of_pos hYpos _).le
    have hZgt : Y ^ c4 - 1 < (Z : ℝ) := by
      rw [hZdef]; linarith [Nat.lt_floor_add_one (Y ^ c4)]
    have hZ2 : 2 ≤ Z := by
      have h1 : (1 : ℝ) < (Z : ℝ) := by linarith
      have h2 : 1 < Z := by exact_mod_cast h1
      omega
    have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hZlt : (1 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 1 < Z)
    have hlogZpos : 0 < Real.log (Z : ℝ) := Real.log_pos hZlt
    have hZhalf : Y ^ c4 / 2 ≤ (Z : ℝ) := by linarith
    have hYpow4 : (4 : ℝ) ≤ Y ^ (c4 / 2) := by
      have h1 : Y ^ ((1 : ℝ) / 8) ≤ Y ^ (c4 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      have h2 : ((2 : ℝ) ^ (24:ℝ)) ^ ((1 : ℝ) / 8) ≤ Y ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hY24 (by norm_num)
      have h3 : ((2 : ℝ) ^ (24:ℝ)) ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ ((24:ℝ) * (1 / 8)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (24:ℝ) (1/8)).symm
      have h4 : (2 : ℝ) ^ ((24:ℝ) * (1 / 8)) = (2 : ℝ) ^ (3:ℝ) := by norm_num
      have h5 : (4 : ℝ) ≤ (2 : ℝ) ^ (3:ℝ) := by norm_num
      linarith
    have h2pow : (2 : ℝ) ^ (c4 / 2) ≤ 2 := by
      have h1 : (2 : ℝ) ^ (c4 / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (1 : ℝ) = 2 := Real.rpow_one 2
      linarith
    have hZX : (2 * Y) ^ (c4 / 2) ≤ (Z : ℝ) := by
      have hmul : (2 * Y) ^ (c4 / 2) = (2 : ℝ) ^ (c4 / 2) * Y ^ (c4 / 2) :=
        Real.mul_rpow (by norm_num) hYpos.le
      rw [hmul]
      have hexpand : Y ^ c4 = Y ^ (c4 / 2) * Y ^ (c4 / 2) := by
        rw [← Real.rpow_add hYpos]; ring_nf
      have hpos : (0 : ℝ) < Y ^ (c4 / 2) := Real.rpow_pos_of_pos hYpos _
      have hstep1 : (2 : ℝ) ^ (c4 / 2) * Y ^ (c4 / 2) ≤ 2 * Y ^ (c4 / 2) :=
        mul_le_mul_of_nonneg_right h2pow hpos.le
      have hstep2 : 2 * Y ^ (c4 / 2) ≤ Y ^ c4 / 2 := by
        rw [hexpand]; nlinarith [hYpow4, hpos]
      linarith
    have hX2Y : C₁ ≤ 2 * Y := by
      have hCmax : C₁ ≤ max C₁ 1 := le_max_left _ _
      have hCnn : (0:ℝ) ≤ C₁ := hC₁pos.le
      have h1 : C₁ ≤ Real.sqrt x := by
        have h2 : C₁ ^ 2 ≤ x := by
          have h3 : C₁ ^ 2 ≤ (max C₁ 1) ^ 2 := by
            apply pow_le_pow_left₀ hCnn; exact le_max_left _ _
          linarith
        calc C₁ = Real.sqrt (C₁ ^ 2) := (Real.sqrt_sq hCnn).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h2
      have h2 : Real.sqrt x ≤ Y := by
        rw [hYdef, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    have hbX : ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) ≤ 2 * Y := by
      have h1 : ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) ≤ ((⌊2 * Y⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast min_le_left ⌊2 * Y⌋₊ ⌊t⌋₊
      have h2 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
      linarith
    have hfloor1 : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY1
    have hdens := hC₁ (2 * Y) hX2Y Z hZX ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) hfloor1 hbX
    have hprefixY : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) := by
      rw [upslack_prefix_filter ε x t]
    -- the density profile is the Buchstab density on `J`
    have hD : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        max (1 / 2) (Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m : ℝ) / Real.log (Z : ℝ)))
          / Real.log Y = ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
      have hmY : Y < (m : ℝ) := by
        have hlt := Nat.lt_floor_add_one Y
        have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm1
        linarith
      have hm0 : (0 : ℝ) < (m : ℝ) := lt_trans hYpos hmY
      have hYm : Real.log Y ≤ Real.log (m : ℝ) := Real.log_le_log hYpos hmY.le
      have hlogZpos' : 0 < Real.log (Z : ℝ) := hlogZpos
      have hZleW : Real.log (Z : ℝ) ≤ Real.log Y := by
        have h1 : Real.log (Z : ℝ) ≤ Real.log (Y ^ c4) := Real.log_le_log hZpos hZle
        have h2 : Real.log (Y ^ c4) = c4 * Real.log Y := Real.log_rpow hYpos c4
        rw [h2] at h1
        have h3 : c4 * Real.log Y ≤ 1 * Real.log Y :=
          mul_le_mul_of_nonneg_right (by linarith : c4 ≤ 1) (Real.log_nonneg hY1)
        linarith
      have hL0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
      have hU1 : 1 ≤ Real.log Y / Real.log (Z : ℝ) := by
        rw [le_div_iff₀ hlogZpos']
        have h2 : c4 * Real.log Y ≤ 1 * Real.log Y :=
          mul_le_mul_of_nonneg_right (by linarith : c4 ≤ 1) hL0
        linarith
      have hu1 : 1 ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) :=
        hU1.trans (div_le_div_of_nonneg_right hYm hlogZpos'.le)
      have hhalf : (1 / 2 : ℝ) ≤ Real.log Y / Real.log (Z : ℝ) *
          ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) := by
        have hw := LowerShortC165.buchstab_half_le hω hu1
        have hU0 : (0 : ℝ) ≤ Real.log Y / Real.log (Z : ℝ) := by positivity
        have h3 := mul_le_mul hU1 hw (by norm_num : (0 : ℝ) ≤ 1 / 2) hU0
        simpa using h3
      rw [max_eq_right hhalf]
      have key : Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m : ℝ) / Real.log (Z : ℝ))
          / Real.log Y = ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ) := by
        have hLY : Real.log Y ≠ 0 := (Real.log_pos (by linarith [hY24] : (1:ℝ) < Y)).ne'
        field_simp
      exact key
    have hcorr : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        Task308.roughIndicator m Z - upperRough m (Y ^ c4) ≤ if Z ∣ m then (1 : ℝ) else 0 := by
      intro m hm
      have hZW : Y ^ c4 < ((Z + 1 : ℕ) : ℝ) := by
        have h1 : Z = ⌊Y ^ c4⌋₊ := hZdef
        rw [h1]
        push_cast
        linarith [Nat.lt_floor_add_one (Y ^ c4)]
      exact roughIndicator_sub_upperRough_le hZW
    have hroughle : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        upperRough m (Y ^ c4) ≤ Task308.roughIndicator m Z := by
      intro m hm
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1; omega
      refine upperRough_le_roughIndicator hm1 ?_
      rw [hZdef]
      exact Nat.floor_le (Real.rpow_pos_of_pos hYpos _).le
    rw [hprefixY]
    have hsum_eq : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
          (upperRough m (Y ^ c4) - max (1 / 2) (Real.log Y / Real.log (Z : ℝ) * ω (Real.log (m : ℝ) / Real.log (Z : ℝ))) / Real.log Y)
        = ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
          (upperRough m (Y ^ c4)
            - ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro m hm
      rw [hD m hm]
    rw [hsum_eq]
    have hsplit2 : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
          (upperRough m (Y ^ c4)
            - ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ))
        = (∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
              (upperRough m (Y ^ c4) - Task308.roughIndicator m Z))
          + (∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
              (Task308.roughIndicator m Z
                - ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro m hm; ring
    rw [hsplit2]
    have hfirst : |∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
          (upperRough m (Y ^ c4) - Task308.roughIndicator m Z)| ≤ 2 * Y / (Z : ℝ) := by
      have h3 : (0 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
          (Task308.roughIndicator m Z - upperRough m (Y ^ c4)) := by
        refine Finset.sum_nonneg ?_
        intro m hm
        linarith [hroughle m hm]
      have h4 : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
            (Task308.roughIndicator m Z - upperRough m (Y ^ c4))
          ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
            (if Z ∣ m then (1 : ℝ) else 0) := Finset.sum_le_sum hcorr
      have h5 : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊), (if Z ∣ m then (1 : ℝ) else 0)
          = (((Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊)).filter (fun m => Z ∣ m)).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
      have h6 : ((((Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊)).filter (fun m => Z ∣ m)).card : ℕ) : ℝ)
          ≤ 2 * Y / (Z : ℝ) := by
        have hcard : ((Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊)).filter (fun m => Z ∣ m)).card
            ≤ (min ⌊2 * Y⌋₊ ⌊t⌋₊) / Z := upslack_multiples_le ⌊Y⌋₊ _ Z (by omega)
        have hle : (((min ⌊2 * Y⌋₊ ⌊t⌋₊) / Z : ℕ) : ℝ) ≤ 2 * Y / (Z : ℝ) := by
          have h1 : ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) ≤ 2 * Y := hbX
          calc (((min ⌊2 * Y⌋₊ ⌊t⌋₊) / Z : ℕ) : ℝ) ≤ ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) / Z :=
                Nat.cast_div_le
            _ ≤ 2 * Y / (Z : ℝ) := div_le_div_of_nonneg_right h1 hZpos.le
        have hstep : ((((Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊)).filter (fun m => Z ∣ m)).card : ℕ) : ℝ)
            ≤ (((min ⌊2 * Y⌋₊ ⌊t⌋₊) / Z : ℕ) : ℝ) := by exact_mod_cast hcard
        exact hstep.trans hle
      have hneg : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
            (upperRough m (Y ^ c4) - Task308.roughIndicator m Z)
          = -∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
            (Task308.roughIndicator m Z - upperRough m (Y ^ c4)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro m hm; ring
      rw [hneg, abs_neg, abs_of_nonneg h3]
      linarith
    have hbound2 : |(∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
            (upperRough m (Y ^ c4) - Task308.roughIndicator m Z))
          + (∑ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
            (Task308.roughIndicator m Z
              - ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)))|
        ≤ (2 * Y / (Z : ℝ)) + C₁ * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) * Real.log (2 * Y) ^ (-A) := by
      refine le_trans (abs_add_le _ _) ?_
      linarith [hfirst, hdens]
    have hlog2Y : (1 : ℝ) ≤ Real.log (2 * Y) := by
      have h2Y : (4 : ℝ) ≤ 2 * Y := by linarith
      have h4 : (1 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [upslack_log_two_ge]
      exact h4.trans (Real.log_le_log (by norm_num) h2Y)
    have hlogYeq : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
      Real.log_mul (by norm_num) hYpos.ne'
    have hYlog_ge : (11 / 20 : ℝ) * Real.log x ≤ Real.log Y := by
      have hYlog : Real.log Y = (11 / 20 + ε) * Real.log x := Real.log_rpow hx0 _
      nlinarith [Real.log_nonneg hx1]
    have hlogLpos : (0 : ℝ) < Real.log x := by linarith
    have hlogLin2Y : (0 : ℝ) < Real.log (2 * Y) := by linarith
    have hlogA : Real.log (2 * Y) ^ (-A) ≤ (20 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : Real.log Y ≤ Real.log (2 * Y) := by
        rw [hlogYeq]
        have h2 : (0 : ℝ) < Real.log 2 := by linarith [upslack_log_two_ge]
        linarith
      have h2 : Real.log (2 * Y) ^ (-A) ≤ Real.log Y ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
      have h3 : Real.log Y ^ (-A) ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hYlog_ge (by linarith)
      have h4 : ((11 / 20 : ℝ) * Real.log x) ^ (-A)
          = (11 / 20 : ℝ) ^ (-A) * Real.log x ^ (-A) :=
        Real.mul_rpow (by norm_num) hlogLpos.le
      have h5 : ((11 / 20 : ℝ) ^ (-A)) = (20 / 11 : ℝ) ^ A := by
        rw [show (11 / 20 : ℝ) = (20 / 11)⁻¹ from by norm_num, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num), inv_inv]
      calc Real.log (2 * Y) ^ (-A) ≤ Real.log Y ^ (-A) := h2
        _ ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) := h3
        _ = (11 / 20 : ℝ) ^ (-A) * Real.log x ^ (-A) := h4
        _ = (20 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by rw [h5]
    have hY3 : (2 * Y / (Z : ℝ)) ≤ 4 * Y ^ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ hZpos]
      have h1 : (2 : ℝ) * Y ^ (3 / 4 : ℝ) * (Y ^ c4 / 2) ≤ 2 * Y ^ (3 / 4 : ℝ) * (Z : ℝ) := by
        have hpos : (0 : ℝ) < Y ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
        nlinarith [hZhalf]
      have h2 : (2 : ℝ) * Y ^ (3 / 4 : ℝ) * (Y ^ c4 / 2) = Y ^ (3 / 4 : ℝ) * Y ^ c4 := by ring
      have h3 : Y ^ (3 / 4 : ℝ) * Y ^ c4 = Y ^ (3 / 4 + c4) := (Real.rpow_add hYpos _ _).symm
      have h4 : Y ≤ Y ^ ((3 / 4 : ℝ) + c4) := by
        calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
          _ ≤ Y ^ ((3 / 4 : ℝ) + c4) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      nlinarith
    have hY14 : Real.log x ^ A ≤ Y ^ (1 / 4 : ℝ) := by
      have h3 : Real.log x ^ A ≤ x ^ ((11 / 20 + ε) / 4) := hXl x hxXl
      have h4 : x ^ ((11 / 20 + ε) / 4) = Y ^ (1 / 4 : ℝ) := by
        rw [hYdef, ← Real.rpow_mul hx0.le]
        ring_nf
      linarith
    have hposA : (0 : ℝ) < Real.log x ^ A := Real.rpow_pos_of_pos hlogLpos A
    have hY34le : Y ^ (3 / 4 : ℝ) ≤ Y * Real.log x ^ (-A) := by
      have hmain : Y ^ (3 / 4 : ℝ) * Real.log x ^ A ≤ Y := by
        have h1 : Y ^ (3 / 4 : ℝ) * Real.log x ^ A ≤ Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hY14 (Real.rpow_nonneg hYpos.le _)
        have h2 : Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y := by
          rw [← Real.rpow_add hYpos]; norm_num
        linarith
      calc Y ^ (3 / 4 : ℝ)
          = (Y ^ (3 / 4 : ℝ) * Real.log x ^ A) * Real.log x ^ (-A) := by
            rw [mul_assoc, ← Real.rpow_add hlogLpos, show A + -A = 0 by ring, Real.rpow_zero,
              mul_one]
        _ ≤ Y * Real.log x ^ (-A) :=
            mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hlogLpos.le _)
    have hC₂ : C₁ * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) * Real.log (2 * Y) ^ (-A)
        ≤ (2 * C₁ * (20 / 11 : ℝ) ^ A) * (Y * Real.log x ^ (-A)) := by
      have hb0' : (0 : ℝ) ≤ ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) := by positivity
      have h1 : C₁ * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) ≤ 2 * C₁ * Y := by nlinarith [hbX]
      have h2 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-A) := Real.rpow_nonneg (by linarith) _
      have h3 := mul_le_mul h1 hlogA h2 (by positivity : (0 : ℝ) ≤ 2 * C₁ * Y)
      have h4 : (2 * C₁ * Y) * ((20 / 11 : ℝ) ^ A * Real.log x ^ (-A))
          = (2 * C₁ * (20 / 11 : ℝ) ^ A) * (Y * Real.log x ^ (-A)) := by ring
      linarith
    have hfin : (2 * Y / (Z : ℝ))
        + C₁ * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) * Real.log (2 * Y) ^ (-A)
        ≤ (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A) * (Y * Real.log x ^ (-A)) := by
      have h2 : (4 : ℝ) * Y ^ (3 / 4 : ℝ) ≤ 5 * Y * Real.log x ^ (-A) := by
        have hRY' : (0 : ℝ) ≤ Y * Real.log x ^ (-A) := by
          have h := Real.rpow_nonneg hlogLpos.le (-A)
          positivity
        nlinarith [hY34le, hRY']
      have h4 : (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A) * (Y * Real.log x ^ (-A))
          = 5 * (Y * Real.log x ^ (-A))
            + (2 * C₁ * (20 / 11 : ℝ) ^ A) * (Y * Real.log x ^ (-A)) := by ring
      linarith [hY3, hC₂, h2]
    have hRY : (0 : ℝ) ≤ Y * Real.log x ^ (-A) := by
      have h := Real.rpow_nonneg hlogLpos.le (-A)
      positivity
    have hCle : (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A)
        ≤ max (max (max (max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4)) ((max C₁ 1) ^ 2))
            (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A)) 1 :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    refine le_trans hbound2 ?_
    refine le_trans hfin ?_
    calc (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A) * (Y * Real.log x ^ (-A))
        ≤ (max (max (max (max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4)) ((max C₁ 1) ^ 2))
            (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A)) 1) * (Y * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hCle hRY
      _ = max (max (max (max (max C₁ ((2 : ℝ) ^ (48:ℝ))) (max Xl 4)) ((max C₁ 1) ^ 2))
            (5 + 2 * C₁ * (20 / 11 : ℝ) ^ A)) 1 * Y * Real.log x ^ (-A) := by ring


/-! ### The inner level of the deleted part

The deleted part of `k_m` is a sum over the three page 53 primes `p1 > p2 > p3` in the window
`[Y^c1, Y^c4)` of the sifted count of the cofactor `n4 = m / (p1 p2 p3)` at the level `p3`. The
two lemmas below discharge that inner count: display 5.17 at the level `p3`, uniformly in `p3`,
with every log power saved, for a cofactor range up to `Y`. What remains of the leaf is the outer
sum over the three primes, which the library does not have.

Goldbach is open. AI wrote the Lean code. -/

/-- Every fixed power of `log Y` is eventually below any positive power of `Y`. -/
private theorem upslack_log_pow_le_rpow {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ Y : ℝ, X ≤ Y → Real.log Y ^ A ≤ Y ^ c := by
  set δ : ℝ := c / (4 * A) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδA : δ * A = c / 4 := by rw [hδdef]; field_simp
  refine ⟨max 1 ((1 / δ) ^ (4 * A / c)), le_max_left _ _, fun Y hY => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlog := Real.log_le_rpow_div hY0.le hδpos
  have hstep1 : Real.log Y ^ A ≤ (Y ^ δ / δ) ^ A := Real.rpow_le_rpow hlog0 hlog hA.le
  have hstep2 : (Y ^ δ / δ) ^ A = Y ^ (c / 4) / δ ^ A := by
    rw [Real.div_rpow (Real.rpow_nonneg hY0.le δ) hδpos.le, ← Real.rpow_mul hY0.le, hδA]
  have hYbig : (1 / δ) ^ (4 * A / c) ≤ Y := le_trans (le_max_right _ _) hY
  have hpow : (1 / δ) ^ A ≤ Y ^ (c / 4) := by
    have hexp : (4 * A / c) * (c / 4) = A := by field_simp
    calc (1 / δ) ^ A = ((1 / δ) ^ (4 * A / c)) ^ (c / 4) := by
          rw [← Real.rpow_mul (by positivity), hexp]
      _ ≤ Y ^ (c / 4) := Real.rpow_le_rpow (by positivity) hYbig (by positivity)
  have hdelta : (1 : ℝ) / δ ^ A = (1 / δ) ^ A := by
    rw [one_div, one_div, Real.inv_rpow hδpos.le]
  have hfinal : Y ^ (c / 4) / δ ^ A ≤ Y ^ c := by
    have hre : Y ^ (c / 4) / δ ^ A = Y ^ (c / 4) * (1 / δ ^ A) := by ring
    rw [hre, hdelta]
    calc Y ^ (c / 4) * (1 / δ) ^ A ≤ Y ^ (c / 4) * Y ^ (c / 4) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (c / 4 + c / 4) := (Real.rpow_add hY0 _ _).symm
      _ = Y ^ (c / 2) := by ring_nf
      _ ≤ Y ^ c := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  calc Real.log Y ^ A ≤ (Y ^ δ / δ) ^ A := hstep1
    _ = Y ^ (c / 4) / δ ^ A := hstep2
    _ ≤ Y ^ c := hfinal

/-- Page 53, display 5.17 at the level of the third prime: for a level `Z ≥ Y^c1` and a cofactor
range up to `Y`, the sifted count of `n4` at the level `Z` equals the Buchstab density sum with
every log power saved, uniformly in the level and in the upper end of the range. The lab's
real-valued indicator `upperRough` and the integer-valued `roughIndicator` differ only on the
multiples of the level, which cost `b / Z`. -/
private theorem upslack_inner_rough_count {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ Z : ℕ, Y ^ upperC1 ε ≤ (Z : ℝ) →
      ∀ b : ℕ, (b : ℝ) ≤ Y →
        |∑ n ∈ Finset.Ioc 1 b,
            (upperRough n (Z : ℝ) -
              ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ))| ≤
          C * (b : ℝ) * Real.log Y ^ (-A) := by
  have hp := upper_grid_parameters hε.le hε8
  have hc1pos : (0 : ℝ) < upperC1 ε := by
    have h := hp.1
    simp only [upperC1] at h ⊢
    linarith
  obtain ⟨C₀, hC₀pos, hC₀⟩ := LowerShortC165.rough_interval_density ω hω hz hc1pos A hA
  obtain ⟨Xl, -, hXl⟩ := upslack_log_pow_le_rpow hc1pos hA
  refine ⟨max (max C₀ Xl) 2 + 1, by positivity, fun Y hY Z hZ b hb => ?_⟩
  have hY' : max (max C₀ Xl) 2 ≤ Y := by linarith
  have hY2 : (2 : ℝ) ≤ Y := le_trans (le_max_right (max C₀ Xl) 2) hY'
  have hY1 : (1 : ℝ) < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYC₀ : C₀ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY'
  have hYXl : Xl ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY'
  have hc1le1 : upperC1 ε ≤ 1 := by
    have h := hp.1
    simp only [upperC1] at h ⊢
    linarith
  have hYc1 : (1 : ℝ) ≤ Y ^ upperC1 ε := Real.one_le_rpow hY1.le hc1pos.le
  have hZ1 : 1 ≤ Z := by
    have h2 : (1 : ℝ) ≤ (Z : ℝ) := le_trans hYc1 hZ
    exact_mod_cast h2
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hZ1)
  have hZY : Y ^ upperC1 ε ≤ (Z : ℝ) := hZ
  have hlogY0 : 0 < Real.log Y := Real.log_pos hY1
  have hlogpowpos : (0 : ℝ) < Real.log Y ^ A := Real.rpow_pos_of_pos hlogY0 A
  have hlogpowZ : Real.log Y ^ A ≤ (Z : ℝ) := le_trans (hXl Y hYXl) hZY
  -- the strip at the level `Z`
  have hstrip := hC₀ Y hYC₀ Z hZY 1 b le_rfl hb
  -- the indicator correction is carried by the multiples of `Z`
  have hupper : ∀ n ∈ Finset.Ioc 1 b, upperRough n (Z : ℝ) ≤ Task308.roughIndicator n Z := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1.le
    exact upperRough_le_roughIndicator hn1 le_rfl
  have hcorr : ∀ n ∈ Finset.Ioc 1 b,
      Task308.roughIndicator n Z - upperRough n (Z : ℝ) ≤ if Z ∣ n then (1 : ℝ) else 0 := by
    intro n _
    refine roughIndicator_sub_upperRough_le ?_
    push_cast
    linarith
  have hsplit : ∑ n ∈ Finset.Ioc 1 b,
        (upperRough n (Z : ℝ) -
          ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)) =
      (∑ n ∈ Finset.Ioc 1 b, (upperRough n (Z : ℝ) - Task308.roughIndicator n Z)) +
        (∑ n ∈ Finset.Ioc 1 b,
          (Task308.roughIndicator n Z -
            ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hcount : ∑ n ∈ Finset.Ioc 1 b, (Task308.roughIndicator n Z - upperRough n (Z : ℝ))
      ≤ (b : ℝ) / (Z : ℝ) := by
    have h5 : ∑ n ∈ Finset.Ioc 1 b, (Task308.roughIndicator n Z - upperRough n (Z : ℝ))
        ≤ ∑ n ∈ Finset.Ioc 1 b, (if Z ∣ n then (1 : ℝ) else 0) := Finset.sum_le_sum hcorr
    have h6 : ∑ n ∈ Finset.Ioc 1 b, (if Z ∣ n then (1 : ℝ) else 0)
        = (((Finset.Ioc 1 b).filter (fun n => Z ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    have h7 : ((((Finset.Ioc 1 b).filter (fun n => Z ∣ n)).card : ℕ) : ℝ) ≤ (b : ℝ) / (Z : ℝ) := by
      have hcard := upslack_multiples_le 1 b Z (by omega)
      calc ((((Finset.Ioc 1 b).filter (fun n => Z ∣ n)).card : ℕ) : ℝ)
          ≤ ((b / Z : ℕ) : ℝ) := by exact_mod_cast hcard
        _ ≤ (b : ℝ) / (Z : ℝ) := Nat.cast_div_le
    rw [h6] at h5
    exact h5.trans h7
  have hfirst : |∑ n ∈ Finset.Ioc 1 b, (upperRough n (Z : ℝ) - Task308.roughIndicator n Z)|
      ≤ (b : ℝ) / (Z : ℝ) := by
    have h0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Ioc 1 b,
        (Task308.roughIndicator n Z - upperRough n (Z : ℝ)) :=
      Finset.sum_nonneg fun n hn => by linarith [hupper n hn]
    have hneg : ∑ n ∈ Finset.Ioc 1 b, (upperRough n (Z : ℝ) - Task308.roughIndicator n Z)
        = -∑ n ∈ Finset.Ioc 1 b, (Task308.roughIndicator n Z - upperRough n (Z : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    rw [hneg, abs_neg, abs_of_nonneg h0]
    exact hcount
  have hdiv : (b : ℝ) / (Z : ℝ) ≤ (b : ℝ) * Real.log Y ^ (-A) := by
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg b) hlogpowpos hlogpowZ
    calc (b : ℝ) / (Z : ℝ) ≤ (b : ℝ) / (Real.log Y ^ A) := h
      _ = (b : ℝ) * Real.log Y ^ (-A) := by
          rw [Real.rpow_neg hlogY0.le]; ring
  rw [hsplit]
  calc |(∑ n ∈ Finset.Ioc 1 b, (upperRough n (Z : ℝ) - Task308.roughIndicator n Z)) +
        (∑ n ∈ Finset.Ioc 1 b,
          (Task308.roughIndicator n Z -
            ω (Real.log (n : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)))|
      ≤ (b : ℝ) / (Z : ℝ) + C₀ * (b : ℝ) * Real.log Y ^ (-A) := le_trans (abs_add_le _ _)
        (add_le_add hfirst hstrip)
    _ ≤ (max (max C₀ Xl) 2 + 1) * (b : ℝ) * Real.log Y ^ (-A) := by
        have hC : C₀ ≤ max (max C₀ Xl) 2 := le_trans (le_max_left _ _) (le_max_left _ _)
        have hb1 : C₀ * (b : ℝ) ≤ max (max C₀ Xl) 2 * (b : ℝ) :=
          mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg b)
        have h1 : C₀ * (b : ℝ) * Real.log Y ^ (-A)
            ≤ max (max C₀ Xl) 2 * (b : ℝ) * Real.log Y ^ (-A) :=
          mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg hlogY0.le (-A))
        linarith [hdiv, h1]

/-- P0069 page 53, cofactor step for the deleted triples. Replacing each rough cofactor
by its Buchstab density costs at most a logarithmic saving times the sum of reciprocal
triple products. The cofactor intervals have the original prefix endpoints divided by
the respective products. -/
theorem upslack_deleted_cofactor_windows {ω : ℝ → ℝ} {ι : Type*}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ (S : Finset ι) (d Z : ι → ℕ),
      (∀ p ∈ S, 2 ≤ d p ∧ (d p : ℝ) ≤ Y ∧ Y ^ upperC1 ε ≤ (Z p : ℝ)) →
      ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ p ∈ S, ∑ n ∈ Finset.Ioc ⌊Y / (d p : ℝ)⌋₊ ⌊t / (d p : ℝ)⌋₊,
        (upperRough n (Z p : ℝ) -
          ω (Real.log (n : ℝ) / Real.log (Z p : ℝ)) / Real.log (Z p : ℝ))| ≤
        C * Y * Real.log Y ^ (-A) * ∑ p ∈ S, (d p : ℝ)⁻¹ := by
  obtain ⟨K, hK, hcount⟩ := upslack_inner_rough_count hω hz hε hε8 hA
  let C := max (2 : ℝ) (3 * K)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun Y hCY S d Z hdZ t htY ht₂Y => ?_⟩
  have hY : 2 ≤ Y := (le_max_left _ _).trans hCY
  have hKY : K ≤ Y := (show K ≤ C from
    (show K ≤ 3 * K by linarith).trans (le_max_right _ _)).trans hCY
  have hY0 : 0 ≤ Y := by linarith
  have ht0 : 0 ≤ t := hY0.trans htY
  let L := Real.log Y ^ (-A)
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  let err (r n : ℕ) := upperRough n (r : ℝ) -
    ω (Real.log (n : ℝ) / Real.log (r : ℝ)) / Real.log (r : ℝ)
  change |∑ p ∈ S, ∑ n ∈ Finset.Ioc ⌊Y / (d p : ℝ)⌋₊ ⌊t / (d p : ℝ)⌋₊,
    err (Z p) n| ≤ C * Y * L * ∑ p ∈ S, (d p : ℝ)⁻¹
  calc
    _ ≤ ∑ p ∈ S, |∑ n ∈ Finset.Ioc ⌊Y / (d p : ℝ)⌋₊ ⌊t / (d p : ℝ)⌋₊,
        err (Z p) n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (C * Y * L) * (d p : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hd₂, hdY, hZ⟩ := hdZ p hp
      have hd₂r : (2 : ℝ) ≤ d p := by exact_mod_cast hd₂
      have hd : 0 < (d p : ℝ) := by linarith
      let a := ⌊Y / (d p : ℝ)⌋₊
      let b := ⌊t / (d p : ℝ)⌋₊
      have ha : 1 ≤ a := Nat.le_floor (by
        simpa only [Nat.cast_one] using (le_div_iff₀ hd).mpr (show 1 * (d p : ℝ) ≤ Y by simpa using hdY))
      have hab : a ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right htY hd.le)
      have ha' : (a : ℝ) ≤ Y / (d p : ℝ) := Nat.floor_le (by positivity)
      have hb' : (b : ℝ) ≤ t / (d p : ℝ) := Nat.floor_le (by positivity)
      have hbY : (b : ℝ) ≤ Y := hb'.trans ((div_le_iff₀ hd).mpr
        (ht₂Y.trans (by simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hd₂r (show 0 ≤ Y by linarith))))
      have haY : (a : ℝ) ≤ Y := (Nat.cast_le.mpr hab).trans hbY
      have e : (∑ n ∈ Finset.Ioc a b, err (Z p) n) =
          (∑ n ∈ Finset.Ioc 1 b, err (Z p) n) - ∑ n ∈ Finset.Ioc 1 a, err (Z p) n := by
        linarith [Finset.sum_Ioc_consecutive (err (Z p)) ha hab]
      have hmass : (b : ℝ) + a ≤ 3 * Y / (d p : ℝ) := by
        calc
          _ ≤ t / (d p : ℝ) + Y / (d p : ℝ) := add_le_add hb' ha'
          _ = (t + Y) / (d p : ℝ) := by rw [add_div]
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hd.le
      calc
        _ ≤ |∑ n ∈ Finset.Ioc 1 b, err (Z p) n| +
            |∑ n ∈ Finset.Ioc 1 a, err (Z p) n| := by
          change |∑ n ∈ Finset.Ioc a b, err (Z p) n| ≤ _
          rw [e, sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        _ ≤ K * (b : ℝ) * L + K * (a : ℝ) * L :=
          add_le_add (hcount Y hKY (Z p) hZ b hbY) (hcount Y hKY (Z p) hZ a haY)
        _ = K * ((b : ℝ) + a) * L := by ring
        _ ≤ K * (3 * Y / (d p : ℝ)) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hK.le) hL
        _ = (3 * K * Y * L) * (d p : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right 2 (3 * K)) hY0) hL)
            (inv_nonneg.mpr hd.le)
    _ = _ := by rw [Finset.mul_sum]


/-- P0069, page 53 with Audit1624 and U-1624. The coefficient used for b1 in the lab: the raw
page 53 weight times a normalizing factor lam, on J, for Y = x^(11/20+eps) >= 2, and zero
elsewhere. -/
noncomputable def upperNormCoeff (ε : ℝ) (lam : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
    lam x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m
  else 0

/-- P0069 page 53. The upper roughness test uses the ceiling of its real cutoff. -/
private theorem upperRough_eq_ceil_indicator {n : ℕ} (hn : n ≠ 0) (w : ℝ) :
    upperRough n w = Task308.roughIndicator n ⌈w⌉₊ := by
  by_cases h : ∀ p ∈ n.primeFactors, w ≤ (p : ℝ)
  · unfold upperRough
    rw [ite_eq_left h]
    symm
    refine (Task308.rough_indicator_support _ _).mpr (fun p hp hpw hpn => ?_)
    exact (not_lt_of_ge (Nat.ceil_le.mpr (h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)))) hpw
  · unfold upperRough
    rw [ite_eq_right h]
    unfold Task308.roughIndicator
    rw [ite_eq_right]
    intro hok
    have h1 : Task308.roughIndicator n ⌈w⌉₊ = 1 := ite_eq_left hok
    apply h
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.ceil_le.mp (le_of_not_gt (fun hpw =>
      (Task308.rough_indicator_support _ _).mp h1 p hpp hpw hpn))

/-- P0069 page 53. The ordered deleted triples with frozen levels. -/
noncomputable def upperDeletedTriples (ε Y : ℝ) (N : ℕ) :
    Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  ((Finset.Icc 1 N).sigma fun _ => (Finset.Icc 1 N).sigma fun _ => Finset.Icc 1 N).filter
    fun p => p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧
      Y ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧
      (p.1 : ℝ) < Y ^ upperC4 ε ∧
      ¬upperPrimeCovered ε (Real.log p.1 / Real.log Y) (Real.log p.2.1 / Real.log Y)
        (Real.log p.2.2 / Real.log Y)

/-- P0069 page 53. Product divisibility is equivalent to the three successive
prime factor tests once the factors are prime and the integer is positive. -/
private theorem mem_primeFactors_div_chain {m p₁ p₂ p₃ : ℕ} (hm : m ≠ 0)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) :
    (p₁ ∈ m.primeFactors ∧ p₂ ∈ (m / p₁).primeFactors ∧ p₃ ∈ (m / p₁ / p₂).primeFactors) ↔
      p₁ * p₂ * p₃ ∣ m := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hd₁ := (Nat.mem_primeFactors.mp h₁).2.1
    have hd₁₂ := (Nat.dvd_div_iff_mul_dvd hd₁).mp (Nat.mem_primeFactors.mp h₂).2.1
    rw [Nat.div_div_eq_div_mul] at h₃
    exact (Nat.dvd_div_iff_mul_dvd hd₁₂).mp (Nat.mem_primeFactors.mp h₃).2.1
  · intro hd
    have hd₁₂ := (Nat.dvd_mul_right (p₁ * p₂) p₃).trans hd
    have hd₁ := (Nat.dvd_mul_right p₁ p₂).trans hd₁₂
    have hm₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd₁) hp₁.pos
    have hm₁₂ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd₁₂)
      (Nat.mul_pos hp₁.pos hp₂.pos)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp₁, hd₁, hm⟩,
      Nat.mem_primeFactors.mpr ⟨hp₂, (Nat.dvd_div_iff_mul_dvd hd₁).mpr hd₁₂, hm₁.ne'⟩, ?_⟩
    rw [Nat.div_div_eq_div_mul]
    exact Nat.mem_primeFactors.mpr ⟨hp₃, (Nat.dvd_div_iff_mul_dvd hd₁₂).mpr hd, hm₁₂.ne'⟩

/-- LEAF. Class EASY. P0069 page 53.
After selecting the deleted prime triples, only triples whose product divides the
integer contribute. The remaining factor is tested for roughness at the last prime. -/
theorem upper_deleted_eq_rough_family (ε Y : ℝ) {m N : ℕ} (hm : m ≠ 0)
    (hcut : ∀ p : ℕ, (p : ℝ) < Y ^ upperC4 ε → p ≤ N) :
    upperK ε Y m - upperKept ε Y m =
      ∑ p ∈ upperDeletedTriples ε Y N, if p.1 * p.2.1 * p.2.2 ∣ m then
        Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0 := by
  classical
  let S₁ := m.primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)
  let S₂ := fun p₁ => (m / p₁).primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p₁ : ℝ))
  let S₃ := fun p₁ p₂ => (m / p₁ / p₂).primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p₂ : ℝ))
  let deleted := fun p : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
    ¬upperPrimeCovered ε (Real.log p.1 / Real.log Y) (Real.log p.2.1 / Real.log Y)
      (Real.log p.2.2 / Real.log Y)
  let S := (S₁.sigma fun p₁ => (S₂ p₁).sigma fun p₂ => S₃ p₁ p₂).filter deleted
  have hmem {n p : ℕ} (hp : p ∈ n.primeFactors) (hh : (p : ℝ) < Y ^ upperC4 ε) :
      p ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.one_lt.le, hcut p hh⟩
  have hS : S = (upperDeletedTriples ε Y N).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ m) := by
    ext x
    rcases x with ⟨p₁, p₂, p₃⟩
    simp only [S, S₁, S₂, S₃, deleted, upperDeletedTriples, Finset.mem_filter, Finset.mem_sigma]
    constructor
    · rintro ⟨⟨⟨hp₁, hlo₁, hhi₁⟩, ⟨hp₂, hlo₂, hhi₂⟩, hp₃, hlo₃, hhi₃⟩, hdel⟩
      have pp₁ := (Nat.mem_primeFactors.mp hp₁).1
      have pp₂ := (Nat.mem_primeFactors.mp hp₂).1
      have pp₃ := (Nat.mem_primeFactors.mp hp₃).1
      exact ⟨⟨⟨hmem hp₁ hhi₁, hmem hp₂ (hhi₂.trans hhi₁), hmem hp₃ (hhi₃.trans (hhi₂.trans hhi₁))⟩, pp₁, pp₂, pp₃,
        hlo₃, by exact_mod_cast hhi₃, by exact_mod_cast hhi₂, hhi₁, hdel⟩,
        (mem_primeFactors_div_chain hm pp₁ pp₂ pp₃).mp ⟨hp₁, hp₂, hp₃⟩⟩
    · rintro ⟨⟨_, pp₁, pp₂, pp₃, hlo₃, hhi₃, hhi₂, hhi₁, hdel⟩, hd⟩
      obtain ⟨hp₁, hp₂, hp₃⟩ := (mem_primeFactors_div_chain hm pp₁ pp₂ pp₃).mpr hd
      have h₃₂ : (p₃ : ℝ) < p₂ := by exact_mod_cast hhi₃
      have h₂₁ : (p₂ : ℝ) < p₁ := by exact_mod_cast hhi₂
      exact ⟨⟨⟨hp₁, hlo₃.trans (h₃₂.trans h₂₁).le, hhi₁⟩,
        ⟨hp₂, hlo₃.trans h₃₂.le, h₂₁⟩, hp₃, hlo₃, h₃₂⟩, hdel⟩
  have heq : upperK ε Y m - upperKept ε Y m =
      ∑ p ∈ S, upperRough (m / p.1 / p.2.1 / p.2.2) p.2.2 := by
    unfold upperK upperKept
    simp only [← Finset.sum_sub_distrib]
    change (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂ p₁, ∑ p₃ ∈ S₃ p₁ p₂,
      (upperRough (m / p₁ / p₂ / p₃) (p₃ : ℝ) -
        (if upperPrimeCovered ε (Real.log p₁ / Real.log Y) (Real.log p₂ / Real.log Y)
            (Real.log p₃ / Real.log Y) then upperRough (m / p₁ / p₂ / p₃) (p₃ : ℝ) else 0)))
      = _
    change _ = ∑ p ∈ ((S₁.sigma fun p₁ => (S₂ p₁).sigma fun p₂ => S₃ p₁ p₂).filter deleted),
      upperRough (m / p.1 / p.2.1 / p.2.2) p.2.2
    conv_rhs =>
      rw [Finset.sum_filter]
      simp only [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => ?_
    split_ifs <;> simp_all
  rw [heq, hS, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hd := (Finset.mem_filter.mp hp).2
  have hpdata := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hprod : 0 < p.1 * p.2.1 * p.2.2 := by
    exact Nat.mul_pos (Nat.mul_pos hpdata.1.pos hpdata.2.1.pos) hpdata.2.2.1.pos
  have hdiv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hprod
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.mul_assoc,
    upperRough_eq_ceil_indicator hdiv.ne']
  simp

/-- P0069 page 53. On the deleted region the outer prime product is at most
Y and the roughness cutoff exceeds the twentieth power of 2Y. -/
private theorem upper_deleted_family_bounds {ε Y : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 2 ≤ Y) {p : Σ _ : ℕ, Σ _ : ℕ, ℕ} (hp : p ∈ upperDeletedTriples ε Y ⌊Y⌋₊) :
    1 ≤ p.1 * p.2.1 * p.2.2 ∧ p.1 * p.2.1 * p.2.2 ≤ ⌊Y⌋₊ ∧
      (2 * Y) ^ (1 / 20 : ℝ) ≤ (p.2.2 : ℝ) := by
  obtain ⟨_, hp₁, hp₂, hp₃, hlo, h₃₂, h₂₁, hhi, _⟩ := Finset.mem_filter.mp hp
  have h₂₁' : (p.2.1 : ℝ) ≤ p.1 := by exact_mod_cast h₂₁.le
  have h₃₂' : (p.2.2 : ℝ) ≤ p.2.1 := by exact_mod_cast h₃₂.le
  have hc : 3 * upperC4 ε ≤ 1 := by unfold upperC4; linarith
  have hc' : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos, Nat.le_floor ?_, ?_⟩
  · push_cast
    calc (p.1 : ℝ) * p.2.1 * p.2.2 ≤ Y ^ upperC4 ε * Y ^ upperC4 ε * Y ^ upperC4 ε := by
          exact mul_le_mul
            (mul_le_mul hhi.le (h₂₁'.trans hhi.le) (Nat.cast_nonneg _) (by positivity))
            (h₃₂'.trans (h₂₁'.trans hhi.le)) (Nat.cast_nonneg _) (by positivity)
      _ = (Y ^ upperC4 ε) ^ 3 := by ring
      _ = Y ^ (3 * upperC4 ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Y)]
        push_cast
        ring_nf
      _ ≤ Y := by
        conv_rhs => rw [← Real.rpow_one Y]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc
  · calc (2 * Y) ^ (1 / 20 : ℝ) ≤ (Y ^ (2 : ℝ)) ^ (1 / 20 : ℝ) := by
          rw [Real.rpow_two]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      _ = Y ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul (by linarith : 0 ≤ Y)]; norm_num
      _ ≤ Y ^ upperC1 ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hc'
      _ ≤ (p.2.2 : ℝ) := hlo

/-- P0069 page 53. The reciprocal product weights of the deleted triples
are bounded by the cube of the harmonic sum. -/
private theorem upper_deleted_reciprocal_sum (ε Y : ℝ) (N : ℕ) :
    ∑ p ∈ upperDeletedTriples ε Y N, (1 : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ≤
      (1 + Real.log (N : ℝ)) ^ 3 := by
  unfold upperDeletedTriples
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)).trans ?_
  simp only [Finset.sum_sigma]
  push_cast
  exact LowerShortC165.four_triple_reciprocal N

/-- P0069 page 53. After reindexing the deleted terms by their prime products,
replacing the rough cofactor by the Buchstab sum incurs an error of order Y
with every logarithmic power saved. The outer prime variables remain discrete. -/
theorem upper_deleted_prefix_cofactor_density {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |(∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊, (upperK ε Y m - upperKept ε Y m)) -
        ∑ p ∈ upperDeletedTriples ε Y ⌊Y⌋₊,
          ∑ n ∈ Finset.Ioc ⌊Y / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)⌋₊
              ⌊t / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)⌋₊,
            ω (Real.log (n : ℝ) / Real.log (p.2.2 : ℝ)) / Real.log (p.2.2 : ℝ)| ≤
        C * Y * Real.log Y ^ (-A) := by
  obtain ⟨K, hK, hcofactor⟩ := upslack_deleted_cofactor_windows
    (ι := Σ _ : ℕ, Σ _ : ℕ, ℕ) hω hz hε hε8 (A := A + 3) (by linarith)
  let C := max (max 2 (Real.exp 1)) (max K (8 * K))
  have hC₂ : 2 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCexp : Real.exp 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCK : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC8K : 8 * K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le (by norm_num) hC₂, fun Y hCY t htY ht₂Y => ?_⟩
  have hY : 2 ≤ Y := hC₂.trans hCY
  have hY0 : 0 ≤ Y := by linarith
  let N := ⌊Y⌋₊
  let S := upperDeletedTriples ε Y N
  let d := fun (p : Σ _ : ℕ, Σ _ : ℕ, ℕ) => p.1 * p.2.1 * p.2.2
  let Z := fun (p : Σ _ : ℕ, Σ _ : ℕ, ℕ) => p.2.2
  have hdata : ∀ p ∈ S, 2 ≤ d p ∧ (d p : ℝ) ≤ Y ∧ Y ^ upperC1 ε ≤ (Z p : ℝ) := by
    intro p hp
    have hprod := (upper_deleted_family_bounds hε hε8 hY hp).2.1
    change p ∈ upperDeletedTriples ε Y N at hp
    obtain ⟨_, hp₁, hp₂, hp₃, hlo, _⟩ := Finset.mem_filter.mp hp
    have hp₂₃ : 1 ≤ p.2.1 * p.2.2 := Nat.mul_pos hp₂.pos hp₃.pos
    refine ⟨hp₁.two_le.trans ?_, (Nat.cast_le.mpr hprod).trans (Nat.floor_le hY0), hlo⟩
    change p.1 ≤ p.1 * p.2.1 * p.2.2
    rw [Nat.mul_assoc]
    simpa using Nat.mul_le_mul_left p.1 hp₂₃
  have hreindex :
      ∑ m ∈ Finset.Ioc N ⌊t⌋₊, (upperK ε Y m - upperKept ε Y m) =
        ∑ p ∈ S, ∑ n ∈ Finset.Ioc ⌊Y / (d p : ℝ)⌋₊ ⌊t / (d p : ℝ)⌋₊,
          upperRough n (Z p : ℝ) := by
    calc
      _ = ∑ m ∈ Finset.Ioc N ⌊t⌋₊, ∑ p ∈ S,
            if d p ∣ m then Task308.roughIndicator (m / d p) (Z p) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : m ≠ 0 := by
          have := (Finset.mem_Ioc.mp hm).1
          omega
        refine upper_deleted_eq_rough_family ε Y hm0 (N := N) ?_
        intro i hi
        have hc₄ : upperC4 ε ≤ 1 := by unfold upperC4; linarith
        apply Nat.le_floor
        calc
          _ ≤ Y ^ upperC4 ε := hi.le
          _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hc₄
          _ = Y := Real.rpow_one _
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Nat.floor_div_natCast, Nat.floor_div_natCast]
        have hd : 0 < d p := lt_of_lt_of_le (by norm_num) (hdata p hp).1
        rw [LowerShortC165.four_density_dvd_reindex hd N ⌊t⌋₊
          (fun m => Task308.roughIndicator (m / d p) (Z p))]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 :=
          ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1).ne'
        rw [Nat.mul_div_cancel_left n hd, upperRough_eq_ceil_indicator hn0]
        simp
  have hlog : 1 ≤ Real.log Y :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (hCexp.trans hCY)
  have hN : (1 : ℝ) ≤ N := by
    exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 1 ≤ N)
  have hlogN : Real.log (N : ℝ) ≤ Real.log Y :=
    Real.log_le_log (zero_lt_one.trans_le hN) (Nat.floor_le hY0)
  have hmass : (∑ p ∈ S, (d p : ℝ)⁻¹) ≤ (2 * Real.log Y) ^ 3 := by
    refine (show _ ≤ (1 + Real.log (N : ℝ)) ^ 3 from
      by simpa only [one_div] using upper_deleted_reciprocal_sum ε Y N).trans ?_
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hN]) (by linarith) 3
  have h := hcofactor Y (hCK.trans hCY) S d Z hdata t htY ht₂Y
  simp only [Finset.sum_sub_distrib] at h
  rw [← hreindex] at h
  refine h.trans ?_
  calc
    _ ≤ K * Y * Real.log Y ^ (-(A + 3)) * (2 * Real.log Y) ^ 3 :=
      mul_le_mul_of_nonneg_left hmass
        (mul_nonneg (mul_nonneg hK.le hY0) (Real.rpow_nonneg (by linarith) _))
    _ = (8 * K) * Y * Real.log Y ^ (-A) := by
      rw [show (2 * Real.log Y) ^ 3 = 8 * (Real.log Y) ^ (3 : ℝ) by
        rw [show Real.log Y ^ (3 : ℝ) = (Real.log Y) ^ (3 : ℕ) from Real.rpow_natCast _ 3]; ring]
      rw [show K * Y * Real.log Y ^ (-(A + 3)) * (8 * Real.log Y ^ (3 : ℝ)) =
        (8 * K) * Y * (Real.log Y ^ (-(A + 3)) * Real.log Y ^ (3 : ℝ)) by ring,
        ← Real.rpow_add (zero_lt_one.trans_le hlog)]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC8K hY0)
      (Real.rpow_nonneg (by linarith) _)

/-- P0069 pages 51 and 53. The comparison with the Buchstab density for the
deleted upper triples holds at each finite prefix before replacing the three
prime sums by the integral over the deleted region. -/
theorem upper_deleted_prefix_prime_model {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊,
          ((upperK ε Y m - upperKept ε Y m) -
            ∑ p ∈ upperDeletedTriples ε Y ⌊Y⌋₊,
              ω (Real.log ((m : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) /
                Real.log (p.2.2 : ℝ)) / Real.log (p.2.2 : ℝ) /
                ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ))| ≤
        C * Y * Real.log Y ^ (-A) := by
  obtain ⟨K, hK, hfirst⟩ := upper_deleted_prefix_cofactor_density hω hz hε hε8 hA
  obtain ⟨J, hJ⟩ := LowerShortC165.log_rpow_lt_rpow (A + 3)
  let C := max (max 2 (Real.exp 1)) (max J (K + 112))
  have hC₂ : 2 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCexp : Real.exp 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCJ : J ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : K + 112 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le (by norm_num) hC₂, fun Y hCY t htY ht₂Y => ?_⟩
  have hY : 2 ≤ Y := hC₂.trans hCY
  have hY0 : 0 ≤ Y := by linarith
  let L := Real.log Y
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith)).mpr (hCexp.trans hCY)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let N := ⌊Y⌋₊
  let U := ⌊t⌋₊
  let S := upperDeletedTriples ε Y N
  let d := fun (p : Σ _ : ℕ, Σ _ : ℕ, ℕ) => p.1 * p.2.1 * p.2.2
  let Z := fun (p : Σ _ : ℕ, Σ _ : ℕ, ℕ) => p.2.2
  let a := fun p => ∑ n ∈ Finset.Ioc (N / d p) (U / d p),
    ω (Real.log (n : ℝ) / Real.log (Z p : ℝ)) / Real.log (Z p : ℝ)
  let b := fun p m => ω (Real.log ((m : ℝ) / (d p : ℝ)) / Real.log (Z p : ℝ)) /
    Real.log (Z p : ℝ) / (d p : ℝ)
  have hN : (1 : ℝ) ≤ N := by
    exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 1 ≤ N)
  have hlogN : Real.log (N : ℝ) ≤ L :=
    Real.log_le_log (zero_lt_one.trans_le hN) (Nat.floor_le hY0)
  have hmass : (∑ p ∈ S, (d p : ℝ)⁻¹) ≤ (2 * L) ^ 3 := by
    refine (show _ ≤ (1 + Real.log (N : ℝ)) ^ 3 from
      by simpa only [one_div] using upper_deleted_reciprocal_sum ε Y N).trans ?_
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hN]) (by linarith) 3
  have hmodel : |∑ p ∈ S, (a p - ∑ m ∈ Finset.Ioc N U, b p m)| ≤
      112 * Y * L ^ (-A) := by
    have hU : (U : ℝ) ≤ 2 * Y := (Nat.floor_le (hY0.trans htY)).trans ht₂Y
    have hterm : ∀ p ∈ S, |a p - ∑ m ∈ Finset.Ioc N U, b p m| ≤
        14 * Y * L ^ (-(A + 3)) * (d p : ℝ)⁻¹ := by
      intro p hp
      have hd := (upper_deleted_family_bounds hε hε8 hY hp).1
      change p ∈ upperDeletedTriples ε Y N at hp
      obtain ⟨_, _, _, hp₃, hlo, _⟩ := Finset.mem_filter.mp hp
      have hd0 : 0 < (d p : ℝ) := Nat.cast_pos.mpr hd
      have hb : (0 : ℝ) < Z p := Nat.cast_pos.mpr hp₃.pos
      have hpow : L ^ (A + 3) ≤ (Z p : ℝ) :=
        (hJ Y (hCJ.trans hCY)).le.trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
            (show (11 / 200 : ℝ) ≤ upperC1 ε by unfold upperC1; linarith)).trans hlo)
      have hinv : (Z p : ℝ)⁻¹ ≤ L ^ (-(A + 3)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hpow
      calc
        _ ≤ 7 * (U : ℝ) / ((d p : ℝ) * (Z p : ℝ)) :=
          LowerShortC165.four_cofactor_block hω hz hd hp₃.two_le N U
        _ = (7 * (U : ℝ) * (Z p : ℝ)⁻¹) * (d p : ℝ)⁻¹ := by
          field_simp [hd0.ne', hb.ne']
        _ ≤ _ := by
          have hU' : 7 * (U : ℝ) ≤ 14 * Y := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hU' hinv (inv_nonneg.mpr hb.le) (by linarith))
            (inv_nonneg.mpr hd0.le)
    calc
      _ ≤ ∑ p ∈ S, |a p - ∑ m ∈ Finset.Ioc N U, b p m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S, 14 * Y * L ^ (-(A + 3)) * (d p : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ ≤ 14 * Y * L ^ (-(A + 3)) * (2 * L) ^ 3 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by
        rw [show (2 * L) ^ 3 = 8 * L ^ (3 : ℝ) by
          rw [show L ^ (3 : ℝ) = L ^ (3 : ℕ) from Real.rpow_natCast _ 3]; ring]
        rw [show 14 * Y * L ^ (-(A + 3)) * (8 * L ^ (3 : ℝ)) =
          112 * Y * (L ^ (-(A + 3)) * L ^ (3 : ℝ)) by ring,
          ← Real.rpow_add hL0]
        ring_nf
  have h := hfirst Y ((show K ≤ K + 112 by linarith).trans (hCK.trans hCY)) t htY ht₂Y
  simp only [Nat.floor_div_natCast] at h
  change |(∑ m ∈ Finset.Ioc N U, (upperK ε Y m - upperKept ε Y m)) -
    ∑ p ∈ S, a p| ≤ _ at h
  change |∑ m ∈ Finset.Ioc N U, ((upperK ε Y m - upperKept ε Y m) -
    ∑ p ∈ S, b p m)| ≤ _
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.Ioc N U) (t := S)]
  rw [Finset.sum_sub_distrib] at hmodel
  calc
    _ ≤ _ := abs_sub_le _ (∑ p ∈ S, a p) _
    _ ≤ K * Y * L ^ (-A) + 112 * Y * L ^ (-A) := add_le_add h hmodel
    _ = (K + 112) * Y * L ^ (-A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hY0)
      (Real.rpow_nonneg hL0.le _)

/-- P0069 page 53, the deleted exponent region. Along any nondecreasing
sequence with affine coordinates, its four order tests and twelve possible
prime groupings give at most 124 changes of the indicator. Strict boundaries
are used here to match the deleted prime triples. -/
theorem upper_deleted_region_jumps_affine (ε : ℝ) {e : ℕ → ℝ} (he : Monotone e)
    (a b c : ℕ → ℝ) (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ)
    (ha : ∀ n, a n = a₀ + a₁ * e n) (hb : ∀ n, b n = b₀ + b₁ * e n)
    (hc : ∀ n, c n = c₀ + c₁ * e n) (L U : ℕ) :
    ∑ i ∈ Finset.Ico L U,
      |(if upperC1 ε ≤ c (i + 1) ∧ c (i + 1) < b (i + 1) ∧ b (i + 1) < a (i + 1) ∧
           a (i + 1) < upperC4 ε ∧ ¬upperPrimeCovered ε (a (i + 1)) (b (i + 1)) (c (i + 1))
         then (1 : ℝ) else 0) -
        (if upperC1 ε ≤ c i ∧ c i < b i ∧ b i < a i ∧
           a i < upperC4 ε ∧ ¬upperPrimeCovered ε (a i) (b i) (c i)
         then (1 : ℝ) else 0)| ≤ 124 := by
  classical
  let T := Finset.Ico L U
  let P₁ := fun n => upperC1 ε ≤ c n
  let P₂ := fun n => c n < b n
  let P₃ := fun n => b n < a n
  let P₄ := fun n => a n < upperC4 ε
  let P₅ := fun n => ¬upperPrimeCovered ε (a n) (b n) (c n)
  have h₁ := LowerShortC165.four_atom_jump he (fun _ => upperC1 ε) c c₁
    (c₀ - upperC1 ε) (fun n => by rw [hc]; ring) L U
  have h₂ := (LowerShortC165.indicator_variation_not_eq (fun n => b n ≤ c n) T).le.trans
    (LowerShortC165.four_atom_jump he b c (c₁ - b₁) (c₀ - b₀)
      (fun n => by rw [hc, hb]; ring) L U)
  have h₃ := (LowerShortC165.indicator_variation_not_eq (fun n => a n ≤ b n) T).le.trans
    (LowerShortC165.four_atom_jump he a b (b₁ - a₁) (b₀ - a₀)
      (fun n => by rw [hb, ha]; ring) L U)
  have h₄ := (LowerShortC165.indicator_variation_not_eq (fun n => upperC4 ε ≤ a n) T).le.trans
    (LowerShortC165.four_atom_jump he (fun _ => upperC4 ε) a a₁
      (a₀ - upperC4 ε) (fun n => by rw [ha]; ring) L U)
  have h₅ := (LowerShortC165.indicator_variation_not_eq
    (fun n => upperPrimeCovered ε (a n) (b n) (c n)) T).le.trans
    (LowerShortC165.four_prime_jumps ε he a b c a₀ a₁ b₀ b₁ c₀ c₁ ha hb hc L U)
  simp only [not_le] at h₂ h₃ h₄
  refine (LowerShortC165.indicator_variation_and_le P₁
    (fun n => P₂ n ∧ P₃ n ∧ P₄ n ∧ P₅ n) T).trans ?_
  have h₂₃₄₅ := LowerShortC165.indicator_variation_and_le P₂
    (fun n => P₃ n ∧ P₄ n ∧ P₅ n) T
  have h₃₄₅ := LowerShortC165.indicator_variation_and_le P₃
    (fun n => P₄ n ∧ P₅ n) T
  have h₄₅ := LowerShortC165.indicator_variation_and_le P₄ P₅ T
  dsimp only [P₁, P₂, P₃, P₄, P₅, T] at *
  linarith

/-- P0069 page 53, prime number theorem in the first variable of the deleted
region. With the second and third variables fixed, its indicator has a
uniform variation bound. The last prime fixes the roughness level. -/
theorem upper_deleted_prime_first_fibre {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L N : ℕ, C ≤ (L : ℝ) → L ≤ N →
      ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (ε Y m : ℝ) (p₂ p₃ : ℕ), 1 < Y → 0 < m → 1 ≤ p₂ → 2 ≤ p₃ →
      (∀ n : ℕ, n ≤ L → Real.log (n : ℝ) / Real.log Y < upperC1 ε) →
      let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
      let P := fun n : ℕ => upperC1 ε ≤ e p₃ ∧ e p₃ < e p₂ ∧ e p₂ < e n ∧
        e n < upperC4 ε ∧ ¬upperPrimeCovered ε (e n) (e p₂) (e p₃)
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then
          ω (Real.log (m / ((p₂ : ℝ) * p₃ * n)) / Real.log (p₃ : ℝ)) /
            Real.log (p₃ : ℝ) / ((p₂ : ℝ) * p₃ * n)
         else 0)| ≤
        C * ((126 + Real.log (N : ℝ) / Real.log (p₃ : ℝ)) /
            (Real.log (p₃ : ℝ) * ((p₂ : ℝ) * p₃))) *
          (2 + Real.log (N : ℝ)) * Real.log (L : ℝ) ^ (-A) := by
  classical
  obtain ⟨C, hC, hFibre⟩ := LowerShortC165.four_fibre_fixed_level A hA
  refine ⟨C, hC, fun L N hCL hLN ω hω hz ε Y m p₂ p₃ hY hm hp₂ hp₃ hcut => ?_⟩
  dsimp only
  let e := fun n : ℕ => Real.log (n : ℝ) / Real.log Y
  let P := fun n : ℕ => upperC1 ε ≤ e p₃ ∧ e p₃ < e p₂ ∧ e p₂ < e n ∧
    e n < upperC4 ε ∧ ¬upperPrimeCovered ε (e n) (e p₂) (e p₃)
  have he : Monotone e := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ (Real.log_pos hY).le
    obtain rfl | hi := Nat.eq_zero_or_pos i
    · simp only [Nat.cast_zero, Real.log_zero]
      by_cases hj : j = 0
      · simp [hj]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)
    · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hvar :
      ∑ i ∈ Finset.Ico (L + 1) N,
        |(if P (i + 1) then (1 : ℝ) else 0) - (if P i then (1 : ℝ) else 0)| ≤ 124 := by
    simpa only [P, zero_add, one_mul, mul_zero, add_zero] using
      upper_deleted_region_jumps_affine ε (e := e) he e (fun _ => e p₂) (fun _ => e p₃)
        0 1 (e p₂) 0 (e p₃) 0 (by simp) (by simp) (by simp) (L + 1) N
  have hp₃' : (1 : ℝ) < p₃ := by exact_mod_cast (show 1 < p₃ by omega)
  have hd : (0 : ℝ) < (p₂ : ℝ) * p₃ :=
    mul_pos (Nat.cast_pos.mpr hp₂) (by linarith)
  have hP : ∀ n : ℕ, n ≤ L → ¬ P n := by
    intro n hn h
    exact (not_lt_of_ge (h.1.trans (h.2.1.le.trans h.2.2.1.le))) (hcut n hn)
  have hbound := hFibre L N hCL hLN ω hω hz P 124
    (Real.log (m / ((p₂ : ℝ) * p₃))) (Real.log (p₃ : ℝ)) ((p₂ : ℝ) * p₃)
      (Real.log_pos hp₃') hd hP hvar
  norm_num only [show (2 : ℝ) + 124 = 126 by norm_num] at hbound
  change |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then
          ω (Real.log (m / ((p₂ : ℝ) * p₃ * n)) / Real.log (p₃ : ℝ)) /
            Real.log (p₃ : ℝ) / ((p₂ : ℝ) * p₃ * n)
         else 0)| ≤ _
  have heq :
      (∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω (Real.log (m / ((p₂ : ℝ) * p₃ * n)) / Real.log (p₃ : ℝ)) /
            Real.log (p₃ : ℝ) / ((p₂ : ℝ) * p₃ * n) else 0)) =
      ∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω ((Real.log (m / ((p₂ : ℝ) * p₃)) - Real.log (n : ℝ)) /
            Real.log (p₃ : ℝ)) / Real.log (p₃ : ℝ) / ((p₂ : ℝ) * p₃ * n) else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlog : Real.log (m / ((p₂ : ℝ) * p₃ * n)) =
        Real.log (m / ((p₂ : ℝ) * p₃)) - Real.log (n : ℝ) := by
      rw [← div_div, Real.log_div (div_pos hm hd).ne' hn0.ne']
    rw [hlog]
  rw [heq]
  exact hbound

/-- LEAF. Class MEDIUM. P0069 pages 3 and 53, displays 1.8 and the b1 identity.
The raw upper weight saves every log power in prefix sums twisted by
a nonprincipal character of logarithmically bounded modulus. -/
theorem upper_raw_nonprincipal_prefix {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨K, hK, hfamily⟩ :=
    Rough514.rough_family_character_sum (c := 1 / 20) (by norm_num) (A + 3) (by linarith)
  let C := max 4 (max (K ^ 2) (max (Real.exp ((2 : ℝ) ^ (A + 1))) (32 * K * (2 : ℝ) ^ A)))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx q hq hqlog χ hχ t ht
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hKx : K ^ 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hexp : Real.exp ((2 : ℝ) ^ (A + 1)) ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hC : 32 * K * (2 : ℝ) ^ A ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set Y := x ^ (11 / 20 + ε)
  set L := Real.log (2 * Y)
  have hY : 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx1 (by linarith)
  have hYpos : 0 < Y := by linarith
  have hKY : K ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx1 hKx
  have hlogx : (2 : ℝ) ^ (A + 1) ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hexp
  have hlogx1 : 1 ≤ Real.log x :=
    (Real.one_le_rpow (by norm_num) (by linarith)).trans hlogx
  obtain ⟨hLlo, hLhi⟩ := Decomp514a.log_scale_bounds hε hε8 (by linarith) hlogx1
  obtain ⟨hqpow, _, hL1⟩ := Decomp514a.log_power_transfer hA hlogx hLlo hLhi
  have hqL : (q : ℝ) ≤ L ^ (A + 3) := hqlog.trans
    (hqpow.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
  have hL0 : 0 < L := by linarith
  have hlogx0 : 0 < Real.log x := by linarith
  have hLA : L ^ (-A) ≤ (2 : ℝ) ^ A * Real.log x ^ (-A) := by
    calc L ^ (-A) ≤ (Real.log x / 2) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hLlo (by linarith)
      _ = Real.log x ^ (-A) / (2 : ℝ) ^ (-A) := Real.div_rpow hlogx0.le (by norm_num) _
      _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
  have hbudget : (2 * L) ^ 3 * L ^ (-(A + 3)) ≤ 8 * ((2 : ℝ) ^ A * Real.log x ^ (-A)) := by
    calc (2 * L) ^ 3 * L ^ (-(A + 3)) = 8 * L ^ (-A) := by
          rw [mul_pow, ← Real.rpow_natCast L 3, mul_assoc, ← Real.rpow_add hL0]
          norm_num [show (3 : ℝ) + -(A + 3) = -A by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLA (by norm_num)
  by_cases ht0 : 0 ≤ t
  · rw [Decomp514a.rightInterval_filter_eq ε x t ht0]
    set J := ⌊Y⌋₊
    set U := min ⌊2 * Y⌋₊ ⌊t⌋₊
    have hU : (U : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hJ1 : 1 ≤ J := Nat.le_floor (by norm_num; linarith)
    have hJY : (J : ℝ) ≤ Y := Nat.floor_le hYpos.le
    have hJ0 : 0 < (J : ℝ) := by exact_mod_cast hJ1
    have hJlog : Real.log (J : ℝ) ≤ L :=
      Real.log_le_log hJ0 (by linarith)
    have hHarm : (1 + Real.log (J : ℝ)) ^ 3 ≤ (2 * L) ^ 3 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hJ1 : (1 : ℝ) ≤ J)])
        (by linarith) 3
    have hbasecut : (2 * Y) ^ (1 / 20 : ℝ) ≤ (⌈Y ^ upperC4 ε⌉₊ : ℝ) := by
      have hcut : (1 / 10 : ℝ) ≤ upperC4 ε := by unfold upperC4; linarith
      calc (2 * Y) ^ (1 / 20 : ℝ) ≤ (Y ^ (2 : ℝ)) ^ (1 / 20 : ℝ) := by
            rw [Real.rpow_two]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = Y ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_mul hYpos.le]
          norm_num
        _ ≤ Y ^ upperC4 ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hcut
        _ ≤ _ := Nat.le_ceil _
    let M := (2 * L) ^ 3
    have hM1 : 1 ≤ M := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * L)
    have hbase := hfamily (2 * Y) (by linarith) q hq hqL χ hχ
      ({()} : Finset Unit) (fun _ => 1) (fun _ => ⌈Y ^ upperC4 ε⌉₊) J U M
      (fun _ _ => ⟨le_rfl, hJ1, hbasecut⟩) hU (by simpa using hM1)
    simp only [Finset.sum_singleton, one_dvd, ↓reduceIte, Nat.div_one] at hbase
    have hdel := hfamily (2 * Y) (by linarith) q hq hqL χ hχ
      (upperDeletedTriples ε Y J) (fun p => p.1 * p.2.1 * p.2.2) (fun p => p.2.2) J U M
      (fun _ hp => upper_deleted_family_bounds hε hε8 hY hp) hU
      ((upper_deleted_reciprocal_sum ε Y J).trans hHarm)
    have hsplit : ∑ m ∈ Finset.Ioc J U,
        (upperRawWeight ε Y m : ℂ) * χ (m : ZMod q) =
      (∑ m ∈ Finset.Ioc J U, (Task308.roughIndicator m ⌈Y ^ upperC4 ε⌉₊ : ℂ) * χ (m : ZMod q)) +
      (∑ m ∈ Finset.Ioc J U, ((∑ p ∈ upperDeletedTriples ε Y J,
        if p.1 * p.2.1 * p.2.2 ∣ m then
          Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0 : ℝ) : ℂ) *
          χ (m : ZMod q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
      rw [show upperRawWeight ε Y m = upperRough m (Y ^ upperC4 ε) +
          (upperK ε Y m - upperKept ε Y m) by
        rw [upper_rough_four_term ε (by linarith)]
        unfold upperRawWeight
        ring]
      rw [upperRough_eq_ceil_indicator hm0]
      rw [upper_deleted_eq_rough_family ε Y hm0 (N := J)]
      · push_cast
        ring
      · intro p hp
        apply Nat.le_floor
        have hc₄ : upperC4 ε ≤ 1 := by unfold upperC4; linarith
        have hc : Y ^ upperC4 ε ≤ Y := by
          conv_rhs => rw [← Real.rpow_one Y]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc₄
        exact hp.le.trans hc
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add hbase hdel).trans ?_)
    have hscale : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx0.le _
    calc K * M * (U : ℝ) * L ^ (-(A + 3)) + K * M * (U : ℝ) * L ^ (-(A + 3))
        = (2 * K * U) * (M * L ^ (-(A + 3))) := by ring
      _ ≤ (2 * K * (2 * Y)) * (8 * ((2 : ℝ) ^ A * Real.log x ^ (-A))) := by
        exact mul_le_mul (by gcongr) hbudget (by positivity) (by positivity)
      _ = (32 * K * (2 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ C * Y * Real.log x ^ (-A) := by gcongr
  · have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      linarith [(Finset.mem_filter.mp hm).2, Nat.cast_nonneg (α := ℝ) m]
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

/-- P0069 pages 3 and 51, partial summation inside J. If the normalizer
has increments bounded by H over Y, its total variation costs at most 2H. -/
private theorem upper_slack_weighted_prefix {ε x B H R : ℝ}
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (hB : 0 ≤ B) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (f : ℕ → ℝ) (a : ℕ → ℂ)
    (hf : ∀ m ∈ rightInterval ε x, |f m| ≤ B)
    (hΔ : ∀ i ∈ rightInterval ε x, i + 1 ∈ rightInterval ε x →
      |f (i + 1) - f i| ≤ H / x ^ (11 / 20 + ε))
    (ha : ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), a m‖ ≤ R)
    (t : ℝ) (ht : t ≤ 2 * x ^ (11 / 20 + ε)) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (f m : ℂ) * a m‖ ≤
      (B + 2 * H) * R := by
  set Y := x ^ (11 / 20 + ε)
  have hnonneg : 0 ≤ (B + 2 * H) * R := by positivity
  by_cases ht0 : 0 ≤ t
  · have hfilter := Decomp514a.rightInterval_filter_eq ε x t ht0
    set L := ⌊Y⌋₊
    set U := min ⌊2 * Y⌋₊ ⌊t⌋₊
    change _ = Finset.Ioc L U at hfilter
    rw [hfilter]
    by_cases hLU : L < U
    · have hUtop : U ≤ ⌊2 * Y⌋₊ := min_le_left _ _
      have hU : (U : ℝ) ≤ 2 * Y :=
        (Nat.cast_le.mpr hUtop).trans (Nat.floor_le (by positivity))
      have hJ {m : ℕ} (hm₁ : L < m) (hm₂ : m ≤ U) : m ∈ rightInterval ε x :=
        Finset.mem_Ioc.mpr ⟨hm₁, hm₂.trans hUtop⟩
      have hprefix : ∀ i ∈ Finset.Ico (L + 1) U,
          ‖∑ m ∈ (Finset.Ioc L U).filter (fun m => m ≤ i), a m‖ ≤ R := by
        intro i hi
        have hiU := (Finset.mem_Ico.mp hi).2.le
        have hiTop : (i : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hiU).trans hU
        have heq : (Finset.Ioc L U).filter (fun m => m ≤ i) =
            (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ (i : ℝ)) := by
          ext m
          simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.cast_le]
          exact ⟨fun h => ⟨⟨h.1.1, h.1.2.trans hUtop⟩, h.2⟩,
            fun h => ⟨⟨h.1.1, h.2.trans hiU⟩, h.2⟩⟩
        rw [heq]
        exact ha i hiTop
      have hfull := ha t ht
      rw [hfilter] at hfull
      have hAbel := Decomp514Abel.weighted_sum_norm_le (Finset.Ioc L U)
        (L := L + 1) (U := U)
        (fun m hm => ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2⟩)
        (fun m => (f m : ℂ)) a hfull hprefix
      have hvar : ∑ i ∈ Finset.Ico (L + 1) U, ‖(f (i + 1) : ℂ) - f i‖ ≤ 2 * H := by
        calc ∑ i ∈ Finset.Ico (L + 1) U, ‖(f (i + 1) : ℂ) - f i‖
            ≤ ∑ _i ∈ Finset.Ico (L + 1) U, H / Y := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
              rw [← Complex.ofReal_sub, Complex.norm_real]
              exact hΔ i (hJ hi₁ hi₂.le) (hJ (by omega) (by omega))
          _ = ((U - (L + 1) : ℕ) : ℝ) * (H / Y) := by simp [Nat.card_Ico]
          _ ≤ (2 * Y) * (H / Y) := by
            exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hU)
              (by positivity)
          _ = 2 * H := by field_simp
      have hEnd : ‖(f U : ℂ)‖ ≤ B := by rw [Complex.norm_real]; exact hf U (hJ hLU le_rfl)
      exact hAbel.trans (mul_le_mul_of_nonneg_right (add_le_add hEnd hvar) hR)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_gt hLU), Finset.sum_empty, norm_zero]
      exact hnonneg
  · have he : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      linarith [(Finset.mem_filter.mp hm).2, Nat.cast_nonneg (α := ℝ) m]
    rwa [he, Finset.sum_empty, norm_zero]

/-- P0069 pages 3 and 53, lab normalization. A positive profile bounded below
gives a uniformly bounded reciprocal. -/
private theorem upper_slack_factor_bound {v c d : ℝ} (hc : 0 < c) (hd : c ≤ d) :
    |v / d| ≤ |v| / c := by
  rw [abs_div, abs_of_pos (hc.trans_le hd)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hd

/-- P0069 pages 3 and 53, lab normalization. A scaling profile with a lower
bound c and increments at most K over Y has reciprocal increments at most
the absolute target density times K over c squared Y. -/
private theorem upper_slack_factor_diff {v c d e S : ℝ} (hc : 0 < c)
    (hd : c ≤ d) (he : c ≤ e) (hS : 0 ≤ S) (hde : |d - e| ≤ S) :
    |v / d - v / e| ≤ (|v| / c ^ 2) * S := by
  have hd0 := hc.trans_le hd
  have he0 := hc.trans_le he
  have hprod : c ^ 2 ≤ d * e := by
    rw [pow_two]
    exact mul_le_mul hd he hc.le hd0.le
  rw [div_sub_div _ _ hd0.ne' he0.ne', abs_div,
    abs_of_pos (mul_pos hd0 he0), show v * e - d * v = v * (e - d) by ring,
    abs_mul, abs_sub_comm e d]
  calc |v| * |d - e| / (d * e) ≤ |v| * S / (d * e) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hde (abs_nonneg _)) (by positivity)
    _ ≤ |v| * S / c ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = _ := by ring

/-- P0069 pages 3 and 53. Partial summation against the reciprocal of a
positive regular profile preserves a uniform prefix bound. -/
private theorem upper_slack_profile_weighted_prefix {ε x c K R : ℝ}
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (hc : 0 < c) (v : ℝ) {D : ℕ → ℝ}
    (hD : ∀ m, c ≤ D m)
    (hLip : ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D m - D n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (a : ℕ → ℂ) (hR : 0 ≤ R)
    (ha : ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), a m‖ ≤ R)
    (t : ℝ) (ht : t ≤ 2 * x ^ (11 / 20 + ε)) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (↑(v / D m) : ℂ) * a m‖ ≤
      (|v| / c + 2 * (|v| / c ^ 2 * |K|)) * R := by
  set Y := x ^ (11 / 20 + ε)
  have hY0 : 0 < Y := by linarith
  let H := |v| / c ^ 2 * |K|
  refine upper_slack_weighted_prefix hY (by positivity) (show 0 ≤ H by dsimp [H]; positivity)
    hR (fun m => v / D m) a (fun m _ => upper_slack_factor_bound hc (hD m)) ?_ ha t ht
  intro i hi hi'
  have hd := hLip (i + 1) hi' i hi
  have hinc : |((i + 1 : ℕ) : ℝ) - i| = 1 := by push_cast; ring_nf; norm_num
  rw [hinc, mul_one] at hd
  have hle : |D (i + 1) - D i| ≤ |K| / Y :=
    hd.trans (div_le_div_of_nonneg_right (le_abs_self K) hY0.le)
  calc _ ≤ (|v| / c ^ 2) * (|K| / Y) :=
        upper_slack_factor_diff hc (hD (i + 1)) (hD i) (by positivity) hle
    _ = _ := by dsimp [H]; ring

/-- LEAF. Class EASY. P0069 pages 3 and 53, display 1.8.
The reciprocal profile preserves the nonprincipal prefix bound without
requiring the principal density asymptotic. -/
theorem upper_slack_nonprincipal_prefix_of_profile
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₀, hC₀, hraw⟩ := upper_raw_nonprincipal_prefix hε hε8 A hA
  let M := |v| / c + 2 * (|v| / c ^ 2 * |K|)
  let C := max (max 4 C₀) (M * C₀)
  refine ⟨C, fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx0 : C₀ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  set Y := x ^ (11 / 20 + ε)
  have hY : 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε (by linarith) (by linarith)
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let a := fun m : ℕ => (upperRawWeight ε Y m : ℂ) * χ (m : ZMod q)
  have hterm : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) =
        (↑(v / D x m) : ℂ) * a m := by
    intro m hm
    unfold upperNormCoeff
    rw [ite_eq_left ⟨hY, (Finset.mem_filter.mp hm).1⟩]
    push_cast
    exact mul_assoc _ _ _
  rw [Finset.sum_congr rfl hterm]
  have hR : 0 ≤ C₀ * Y * Real.log x ^ (-A) := by positivity
  calc _ ≤ M * (C₀ * Y * Real.log x ^ (-A)) :=
        upper_slack_profile_weighted_prefix hY hc v (hDc x) (hDLip x) a hR
          (hraw x hx0 q hq hqA χ hχ) t ht
    _ = (M * C₀) * Y * Real.log x ^ (-A) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- P0069 page 53. On the support of b1, every prime factor is at least
the lower sieve level. The deleted tuples have three large prime factors
and a cofactor rough at the last prime. -/
private theorem upper_raw_coprime {ε Y : ℝ} (hε : 0 < ε) (hY : 2 ≤ Y) {m q : ℕ}
    (hm : m ≠ 0) (hq : 1 ≤ q) (hqY : (q : ℝ) < Y ^ upperC1 ε)
    (hraw : upperRawWeight ε Y m ≠ 0) : m.Coprime q := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpq
  have hpY : (p : ℝ) < Y ^ upperC1 ε :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hpq)).trans_lt hqY
  have hc : Y ^ upperC1 ε ≤ Y ^ upperC4 ε := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold upperC1 upperC4
    norm_num
  have hb : upperRough m (Y ^ upperC4 ε) = 0 := by
    unfold upperRough
    rw [ite_eq_right]
    exact fun h => (not_le.mpr (hpY.trans_le hc)) (h p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩))
  have hcut : ∀ n : ℕ, (n : ℝ) < Y ^ upperC4 ε → n ≤ ⌊Y⌋₊ := by
    intro n hn
    apply Nat.le_floor
    have h : Y ^ upperC4 ε ≤ Y := by
      conv_rhs => rw [← Real.rpow_one Y]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith)
    exact hn.le.trans h
  have hdel : upperK ε Y m - upperKept ε Y m = 0 := by
    rw [upper_deleted_eq_rough_family ε Y hm hcut]
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs with hd <;> try rfl
    obtain ⟨_, hp₁, hp₂, hp₃, hlow, h₃₂, h₂₁, _, _⟩ := Finset.mem_filter.mp hi
    have h₃₂' : (i.2.2 : ℝ) ≤ i.2.1 := by exact_mod_cast h₃₂.le
    have h₂₁' : (i.2.1 : ℝ) ≤ i.1 := by exact_mod_cast h₂₁.le
    have hp₃Y := hpY.trans_le hlow
    have hnd₁ : ¬p ∣ i.1 := by
      intro hdvd
      have he := (Nat.prime_dvd_prime_iff_eq hp hp₁).mp hdvd
      exact (ne_of_lt (hp₃Y.trans_le (h₃₂'.trans h₂₁'))) (by exact_mod_cast he)
    have hnd₂ : ¬p ∣ i.2.1 := by
      intro hdvd
      have he := (Nat.prime_dvd_prime_iff_eq hp hp₂).mp hdvd
      exact (ne_of_lt (hp₃Y.trans_le h₃₂')) (by exact_mod_cast he)
    have hnd₃ : ¬p ∣ i.2.2 := by
      intro hdvd
      have he := (Nat.prime_dvd_prime_iff_eq hp hp₃).mp hdvd
      exact (ne_of_lt hp₃Y) (by exact_mod_cast he)
    have hnd : ¬p ∣ i.1 * i.2.1 * i.2.2 := by simp [hp.dvd_mul, hnd₁, hnd₂, hnd₃]
    set d := i.1 * i.2.1 * i.2.2
    have hdp : 0 < d := Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos
    have hn : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hdp).ne'
    have hdp' : p ∣ m / d := by
      have hh : p ∣ d * (m / d) := by rwa [Nat.mul_div_cancel' hd]
      exact (hp.dvd_mul.mp hh).resolve_left hnd
    have hp' : p ∈ (m / d).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdp', hn⟩
    have he : upperRough (m / d) (i.2.2 : ℝ) = 0 := by
      unfold upperRough
      rw [ite_eq_right]
      exact fun h => (not_le.mpr hp₃Y) (h p hp')
    simpa only [upperRough_eq_ceil_indicator hn, Nat.ceil_natCast] using he
  apply hraw
  have he : upperRawWeight ε Y m = upperRough m (Y ^ upperC4 ε) + (upperK ε Y m - upperKept ε Y m) := by
    rw [upper_rough_four_term ε (by linarith)]
    unfold upperRawWeight
    ring
  rw [he, hb, hdel, add_zero]

/-- P0069 pages 52 and 53. The principal character leaves the normalized upper
coefficient unchanged at every allowed modulus. Every prime factor on the
support exceeds the upper bound for the modulus. -/
theorem upper_normalized_principal_eq {ε x : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (lam : ℝ → ℕ → ℝ) (m : ℕ) :
    (upperNormCoeff ε lam x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) =
      (upperNormCoeff ε lam x m : ℂ) := by
  let Y := x ^ (11 / 20 + ε)
  by_cases hm : 2 ≤ Y ∧ m ∈ rightInterval ε x
  · by_cases hb : upperRawWeight ε Y m = 0
    · change 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x at hm
      simp [upperNormCoeff, hm, Y, hb]
    have hq' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    have hY1 : 1 < Y := by linarith [hm.1]
    have hQ := S64LowExcCharNP.sieveQ_le_sixteenth (ε := ε) (x := x) hY1.le
    have hc : (1 / 16 : ℝ) < upperC1 ε := by unfold upperC1; linarith
    have hqY := (hq'.trans hQ).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hY1 hc)
    have hm0 : m ≠ 0 :=
      (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm.2).1).ne'
    have hu : IsUnit (m : ZMod q) :=
      (ZMod.isUnit_iff_coprime m q).mpr (upper_raw_coprime hε hm.1 hm0 hq hqY hb)
    rw [MulChar.one_apply hu, mul_one]
  · change ¬ (2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x) at hm
    simp [upperNormCoeff, hm]

/-- P0069 page 3 with page 53. For large x each fixed log power of x lies
below the lower sieve level on J. -/
private theorem upper_rough_level_eventually {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ^ A < (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hc : 0 < upperC1 ε := by unfold upperC1; linarith
  have hb : 0 < (11 / 20 + ε) * upperC1 ε := mul_pos (by linarith) hc
  have h := (isLittleO_log_rpow_rpow_atTop A hb).bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have h1 := hX x ((le_max_left _ _).trans hx)
  rw [← Real.rpow_mul (by linarith : 0 ≤ x)]
  have hpos : 0 < x ^ ((11 / 20 + ε) * upperC1 ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at h1
  exact (le_abs_self _).trans_lt (h1.trans_lt (by linarith))

/-- LEAF. Class MEDIUM. P0069 pages 3 and 51 to 53, display 1.8.
A positive regular density profile with the centered raw principal prefix
estimate gives short distribution after division by the profile.
The nonprincipal prefix uses the proved rough family estimate. -/
theorem upper_slack_short_distribution_of_profile {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortDistribution ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  intro A hA
  obtain ⟨X, hX⟩ := upper_rough_level_eventually hε hε8 A
  obtain ⟨C₁, hC₁⟩ := hmain A hA
  obtain ⟨C₂, _, hC₂⟩ := upper_raw_nonprincipal_prefix hε hε8 A hA
  let B := |v| / c
  let H := |v| / c ^ 2 * |K|
  let R₀ := max 1 (max C₁ C₂)
  let C := max (max 4 X) (max R₀ ((B + 2 * H) * R₀))
  refine ⟨C, ?_⟩
  intro x hx q hq hqA χ t ht
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hXx : X ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hR₀x : R₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hC₁R : C₁ ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂R : C₂ ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hCR : (B + 2 * H) * R₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  set Y := x ^ (11 / 20 + ε)
  have hY : 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hqY := hqA.trans_lt (hX x hXx)
  have hYlog : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let f := fun m => v / D x m
  let a := fun m : ℕ =>
    (upperRawWeight ε Y m : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * (D x m : ℂ) / Real.log Y
  have hba : ∀ t' : ℝ, t' ≤ 2 * Y →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), a m‖ ≤
        R₀ * Y * Real.log x ^ (-A) := by
    intro t' ht'
    by_cases hχ : χ = 1
    · subst χ
      have he : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'),
          a m = ((upperRawWeight ε Y m - D x m / Real.log Y : ℝ) : ℂ) := by
        intro m hm
        have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
        dsimp [a]
        simp only [Thm2.delta, ↓reduceIte, one_mul, Complex.ofReal_sub, Complex.ofReal_div]
        by_cases hr : upperRawWeight ε Y m = 0
        · simp [hr]
        · have h1 := upper_raw_coprime hε hY hm0 hq hqY hr
          rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).mpr h1), mul_one]
      rw [Finset.sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real]
      exact (hC₁ x (hC₁R.trans hR₀x) t' ht').trans (by gcongr)
    · have hd : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
      simp only [a, hd, zero_mul, zero_div, sub_zero]
      exact (hC₂ x (hC₂R.trans hR₀x) q hq hqA χ hχ t' ht').trans (by gcongr)
  have hmul : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
        Thm2.delta χ * (v : ℂ) / Real.log Y = (f m : ℂ) * a m := by
    intro m hm
    have hD0 : D x m ≠ 0 := (hc.trans_le (hD x m)).ne'
    have hDc : (D x m : ℂ) ≠ 0 := by exact_mod_cast hD0
    have hLc : (Real.log Y : ℂ) ≠ 0 := by exact_mod_cast hYlog
    unfold upperNormCoeff
    rw [ite_eq_left ⟨hY, (Finset.mem_filter.mp hm).1⟩]
    change ((v / D x m * upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * (v : ℂ) / Real.log Y = (f m : ℂ) * a m
    dsimp [f, a]
    push_cast
    field_simp [hDc, hLc]
  rw [Finset.sum_congr rfl hmul]
  have hR : 0 ≤ R₀ * Y * Real.log x ^ (-A) := by dsimp [R₀]; positivity
  calc _ ≤ (B + 2 * H) * (R₀ * Y * Real.log x ^ (-A)) :=
        upper_slack_profile_weighted_prefix hY hc v (hD x) (hLip x) a hR hba t ht
    _ = ((B + 2 * H) * R₀) * Y * Real.log x ^ (-A) := by ring
    _ ≤ _ := by gcongr

/-- LEAF. Class EASY. P0069 page 53, with the lab density slack.
If the profile eventually lies below the target density, the normalizer
is eventually at least one at each integer of J. -/
theorem upper_slack_factor_exists {ε v c : ℝ} {D : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hle : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, D x m ≤ v) :
    (∀ x m, |v / D x m| ≤ |v| / c) ∧
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ v / D x m := by
  obtain ⟨X, hX⟩ := hle
  refine ⟨fun x m => upper_slack_factor_bound hc (hD x m), X, fun x hx m hm => ?_⟩
  exact (le_div_iff₀ (hc.trans_le (hD x m))).mpr (by simpa using hX x hx m hm)

end LeanLab.BHP1997.DecompC165d

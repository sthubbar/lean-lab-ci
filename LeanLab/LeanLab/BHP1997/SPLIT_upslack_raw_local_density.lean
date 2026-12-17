/-
P0069 Baker Harman Pintz 1997, Section 5, page 53, with 5.17 on page 51.
Burst burst-20261124, session S4, unit S4-22: a split of the LEAF `upslack_raw_local_density` of
Prep1121UpslackRoute along the page 53 four-term identity. By `upper_rough_four_term`,
psi(m, Y^c4) = g_m - h_m + j_m - k_m, so the raw weight b1 = g - h + j - kept part of k equals
psi(m, Y^c4) plus the deleted part k_m - kept part of k_m, the terms over the set E of page 53.
The page 53 constant v1 = w(1/c4)/c4 + the integral over E is exactly the sum of the two local
densities, so the density leaf splits into two cited prime number theorem leaves:
1. upslack_rough_c4_density, HARD: the Buchstab density of psi(m, Y^c4) on J.
2. upslack_deleted_density, HARD: the density of the deleted part of k_m on J, bounded by the
   lab's conservative deleted integral upperDeletedIntegral.
upslack_raw_local_density_of_leaves has the exact statement of upslack_raw_local_density and is
PROVED from the two LEAFs. The hypotheses Theorem 4 and Lemma 9 of the target are not used.
New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.RoughDensity517e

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

/-- LEAF: P0069 page 53, the display for v1 "from the prime number theorem", its second summand,
the integral over the deleted set E, with 5.17 on page 51: the deleted part k_m minus the kept
part of k_m, the terms p1 p2 p3 n4 = m with psi(n4, p3) whose exponents fail the Lemma 33 test,
has on J a nonnegative local density profile `D x m` over `log Y` that varies by at most `K / Y`
per unit step on J, is at most the conservative deleted integral upperDeletedIntegral plus any
`eta > 0` uniformly on J for large x, and the prefix sums of the deleted part minus `D / log Y`
over J are `O(Y L^-A)` for every `A`. The prime number theorem with error term for the three
primes and Buchstab's theorem for psi(n4, p3). HARD. -/
theorem upslack_deleted_density {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ), (∀ x m, 0 ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  sorry

/-- P0069 page 53: the exact statement of the LEAF `upslack_raw_local_density` of
Prep1121UpslackRoute, from the two LEAFs of this file and the PROVED four-term identity
`upper_rough_four_term`. PROVED from those LEAFs; Theorem 4 and Lemma 9 are carried and not
used. -/
theorem upslack_raw_local_density_of_leaves
    (_h4 : Thm4.Theorem4Paper) (_h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (c K : ℝ), 0 < c ∧ (∀ x m, c ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨D₁, c, K₁, hc, hD₁c, hL₁, hconv₁, hpre₁⟩ := upslack_rough_c4_density hω hz hε hε8
  obtain ⟨D₂, K₂, hD₂, hL₂, hconv₂, hpre₂⟩ := upslack_deleted_density hω hz hε hε8
  refine ⟨fun x m => D₁ x m + D₂ x m, c, K₁ + K₂, hc, fun x m => ?_, ?_, ?_, ?_⟩
  · linarith [hD₁c x m, hD₂ x m]
  · intro x m hm m' hm'
    have h1 := hL₁ x m hm m' hm'
    have h2 := hL₂ x m hm m' hm'
    calc |D₁ x m + D₂ x m - (D₁ x m' + D₂ x m')|
        = |(D₁ x m - D₁ x m') + (D₂ x m - D₂ x m')| := by ring_nf
      _ ≤ |D₁ x m - D₁ x m'| + |D₂ x m - D₂ x m'| := abs_add_le _ _
      _ ≤ K₁ * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) + K₂ * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) :=
          add_le_add h1 h2
      _ = (K₁ + K₂) * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by ring
  · intro η hη
    obtain ⟨X₁, hX₁⟩ := hconv₁ (η / 2) (by linarith)
    obtain ⟨X₂, hX₂⟩ := hconv₂ (η / 2) (by linarith)
    refine ⟨max X₁ X₂, fun x hx m hm => ?_⟩
    have a1 := hX₁ x (le_trans (le_max_left _ _) hx) m hm
    have a2 := hX₂ x (le_trans (le_max_right _ _) hx) m hm
    show D₁ x m + D₂ x m ≤ _
    linarith
  · intro A hA
    obtain ⟨C₁, hC₁⟩ := hpre₁ A hA
    obtain ⟨C₂, hC₂⟩ := hpre₂ A hA
    refine ⟨|C₁| + |C₂| + 1, fun x hx t ht => ?_⟩
    have hx1 : (1 : ℝ) ≤ x := by
      have := abs_nonneg C₁; have := abs_nonneg C₂; linarith
    have hxC₁ : C₁ ≤ x := by have := le_abs_self C₁; have := abs_nonneg C₂; linarith
    have hxC₂ : C₂ ≤ x := by have := le_abs_self C₂; have := abs_nonneg C₁; linarith
    have hY : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
    have b1 := hC₁ x hxC₁ t ht
    have b2 := hC₂ x hxC₂ t ht
    have hsplit : ∀ m : ℕ,
        upperRawWeight ε (x ^ (11 / 20 + ε)) m -
            (D₁ x m + D₂ x m) / Real.log (x ^ (11 / 20 + ε)) =
          (upperRough m ((x ^ (11 / 20 + ε)) ^ upperC4 ε) -
              D₁ x m / Real.log (x ^ (11 / 20 + ε))) +
            ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
              D₂ x m / Real.log (x ^ (11 / 20 + ε))) := by
      intro m
      rw [upper_rough_four_term ε hY m]
      unfold upperRawWeight
      ring
    simp only [hsplit, Finset.sum_add_distrib]
    have hZ : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
      positivity
    have e1 : C₁ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        |C₁| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hZ
    have e2 : C₂ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        |C₂| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hZ
    refine le_trans (abs_add_le _ _) ?_
    calc _ ≤ C₁ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
          C₂ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add b1 b2
      _ ≤ (|C₁| + |C₂| + 1) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          nlinarith

end LeanLab.BHP1997.DecompC165d

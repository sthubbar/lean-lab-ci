/-
A concrete test of the large frequency Abel estimate for one complex exponent.
P0029 page 15 display 4.6 supplies the Abel expression.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp84
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Sqrt

namespace LeanLab.BhowmikGrimmelt2026

/-- For each index the table gives the number of full turns and the residual
phase bound in thousandths. The first two indices have zero imaginary part. -/
private def phaseRows902 : Array (ℕ × ℕ) := #[
  (0, 0), (0, 0), (176052, 1327), (279036, 1345), (352105, 2062),
  (408781, 526), (455089, 1101), (494242, 1168), (528158, 838), (558074, 1120),
  (584835, 282), (609043, 1515), (631144, 2288), (651474, 435), (670297, 924),
  (687821, 300), (704214, 2552), (719612, 349), (734130, 875), (747863, 600),
  (760892, 3108), (773284, 943), (785100, 1271), (796391, 369), (807201, 612),
  (817570, 523), (827532, 190), (837118, 894), (846356, 2466), (855269, 618),
  (863880, 56), (872209, 1580), (880273, 350), (888089, 1290), (895672, 105),
  (903035, 124), (910191, 2516), (917150, 796), (923924, 356), (930522, 209),
  (936953, 212), (943225, 682), (949346, 698), (955323, 556), (961163, 2120),
  (966871, 75), (972454, 615), (977917, 1681), (983265, 2779), (988502, 766),
  (993634, 768), (998664, 123), (1003596, 3088), (1008435, 96), (1013183, 649),
  (1017844, 470), (1022421, 435), (1026917, 374), (1031335, 863), (1035677, 968),
  (1039946, 2953), (1044145, 1406), (1048276, 1826), (1052340, 717), (1056341, 3042),
  (1060279, 616), (1064157, 1045), (1067977, 725), (1071740, 3002), (1075449, 597),
  (1079104, 126), (1082707, 1357), (1086260, 387), (1089764, 586), (1093220, 552),
  (1096630, 750), (1099995, 3036), (1103315, 1113), (1106593, 41), (1109829, 385),
  (1113024, 2691), (1116180, 668), (1119297, 437), (1122376, 1612), (1125419, 2693),
  (1128425, 702), (1131396, 312), (1134333, 845), (1137236, 782), (1140107, 2630),
  (1142945, 175), (1145752, 32), (1148528, 2288), (1151275, 1808), (1153992, 1926),
  (1156680, 451), (1159340, 124), (1161973, 2839), (1164578, 521), (1167157, 1064),
  (1169710, 2134), (1172238, 691), (1174741, 127), (1177219, 2750), (1179674, 304),
  (1182105, 108), (1184513, 154), (1186898, 2281), (1189262, 2742), (1191603, 72),
  (1193923, 226), (1196222, 570), (1198501, 2956), (1200759, 1756), (1202997, 130),
  (1205216, 1416), (1207415, 2039), (1209596, 23), (1211758, 724), (1213902, 60),
  (1216028, 438), (1218136, 1459), (1220227, 1162), (1222301, 456), (1224358, 1077),
  (1226399, 1569), (1228423, 472), (1230431, 2516), (1232424, 145), (1234401, 331),
  (1236363, 861), (1238310, 2230), (1240242, 2347), (1242159, 198), (1244062, 480),
  (1245951, 157), (1247826, 391), (1249687, 1064), (1251535, 842)]

private def phaseArgument902 (n : ℕ) : ℚ :=
  ((n : ℚ) - 2 ^ n.log2) / ((n : ℚ) + 2 ^ n.log2)

private def phaseError902 (n : ℕ) : ℚ :=
  (phaseRows902[n]!).2 / (1000 : ℚ)

private def phaseTurns902 (n : ℕ) : ℚ :=
  2 * ((phaseRows902[n]!).1 : ℚ) - n + 1 / 2

private def phaseLogInterval902 (n : ℕ) : ℚ × ℚ :=
  let z := phaseArgument902 n
  let s := ∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  (2 * s + n.log2 * 0.6931471803,
   2 * (s + z ^ 23 / (1 - z ^ 2)) + n.log2 * 0.6931471808)

private def phaseLower902 (n : ℕ) : ℚ :=
  if n < 2 then 0 else
    let c := 2 * (max 0 (1 - phaseError902 n ^ 2 / 8)) ^ 2 - 1
    let u := Nat.sqrt (10000 * n)
    c * ((if 0 ≤ c then u else u + 1 : ℕ) : ℚ) / 100

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem phaseTableCheck902 :
    ∀ i : Fin 139, 2 ≤ i.val →
      0 ≤ phaseArgument902 i.val ∧ phaseArgument902 i.val < 1 ∧
      (i.val : ℚ) = 2 ^ i.val.log2 *
        ((1 + phaseArgument902 i.val) / (1 - phaseArgument902 i.val)) ∧
      0 ≤ phaseTurns902 i.val ∧ phaseError902 i.val ≤ 311 / 100 ∧
      -phaseError902 i.val ≤ (6383429 / 4 : ℚ) * (phaseLogInterval902 i.val).1 -
        phaseTurns902 i.val * 3.14159265358979323847 ∧
      (6383429 / 4 : ℚ) * (phaseLogInterval902 i.val).2 -
        phaseTurns902 i.val * 3.14159265358979323846 ≤ phaseError902 i.val := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem phaseLowerSum902 : (410 : ℚ) < ∑ n ∈ Finset.range 139, phaseLower902 n := by
  decide +kernel

private theorem phaseLogCheck902 {n : ℕ} (hn : 2 ≤ n) (hN : n < 139) :
    ((phaseLogInterval902 n).1 : ℝ) ≤ Real.log n ∧
      Real.log n ≤ ((phaseLogInterval902 n).2 : ℝ) := by
  obtain ⟨hz₀, hz₁, he, _⟩ := phaseTableCheck902 ⟨n, hN⟩ hn
  let z : ℝ := (phaseArgument902 n : ℝ)
  have h₀ : 0 ≤ z := by simpa [z] using hz₀
  have h₁ : z < 1 := by
    have h : ((phaseArgument902 n : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr hz₁
    simpa [z] using h
  have he₁ : (n : ℝ) = 2 ^ n.log2 * ((1 + z) / (1 - z)) := by
    have hc := congrArg (fun q : ℚ => (q : ℝ)) he
    simpa [z] using hc
  have hlog : Real.log n =
      n.log2 * Real.log 2 + Real.log ((1 + z) / (1 - z)) := by
    rw [he₁, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  constructor
  · push_cast [phaseLogInterval902]
    change 2 * (∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
      n.log2 * 0.6931471803 ≤ Real.log n
    rw [hlog]
    linarith only [Real.sum_range_le_log_div h₀ h₁ 11,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n.log2)]
  · push_cast [phaseLogInterval902]
    change Real.log n ≤ 2 * ((∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
      z ^ 23 / (1 - z ^ 2)) + n.log2 * 0.6931471808
    rw [hlog]
    linarith only [Real.log_div_le_sum_range_add h₀ h₁ 11,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n.log2)]

private noncomputable def exponent902 : ℂ := ⟨1 / 2, 6383429 / 4⟩

private noncomputable def phaseTerm902 (n : ℕ) : ℂ :=
  (n : ℂ) ^ exponent902 * ee ((n : ℝ) * (1 / 2))

private theorem phaseProjection902 {n : ℕ} (hn : 0 < n) :
    (phaseTerm902 n).im = Real.sqrt n *
      Real.cos ((6383429 / 4) * Real.log n + ((n : ℝ) - 1 / 2) * Real.pi) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold phaseTerm902 ee
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_add, Complex.exp_im, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hnR.le]
  simp only [exponent902, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, zero_sub, mul_one, add_zero, zero_add]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR]
  rw [show (6383429 / 4) * Real.log ↑n + ((↑n : ℝ) - 1 / 2) * Real.pi =
    (Real.log ↑n * (6383429 / 4) + 2 * Real.pi * (↑n * (1 / 2))) - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]
  norm_num

private theorem phaseCosLower902 {x b : ℝ} (hxb : |x| ≤ b) (hb : b ≤ 311 / 100) :
    2 * (max 0 (1 - b ^ 2 / 8)) ^ 2 - 1 ≤ Real.cos x := by
  have hπ : (311 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hx₂ : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hxb, hb, hπ]
  have hc₀ : 0 ≤ Real.cos (x / 2) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx₂
    exact Real.cos_nonneg_of_mem_Icc ⟨hl, hu⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hxb 2
  rw [sq_abs] at hsq
  have hquad : 1 - b ^ 2 / 8 ≤ Real.cos (x / 2) := by
    linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := x / 2)]
  have hh := pow_le_pow_left₀ (le_max_left 0 (1 - b ^ 2 / 8)) (max_le hc₀ hquad) 2
  rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  linarith only [hh]

private theorem phaseProjectionLower902 (n : ℕ) (hN : n < 139) :
    (phaseLower902 n : ℝ) ≤ (phaseTerm902 n).im := by
  by_cases hn : 2 ≤ n
  · obtain ⟨_, _, _, ht, hb, hlo, hhi⟩ := phaseTableCheck902 ⟨n, hN⟩ hn
    let a : ℝ := (phaseError902 n : ℝ)
    let k : ℕ := (phaseRows902[n]!).1
    let d : ℝ := (6383429 / 4) * Real.log n - (phaseTurns902 n : ℝ) * Real.pi
    have ht' : (0 : ℝ) ≤ (phaseTurns902 n : ℝ) := by exact_mod_cast ht
    have hw₁ : -a ≤ (6383429 / 4 : ℝ) * ((phaseLogInterval902 n).1 : ℝ) -
        (phaseTurns902 n : ℝ) * 3.14159265358979323847 := by
      have h := Rat.cast_le (K := ℝ) |>.mpr hlo
      push_cast at h
      exact h
    have hw₂ : (6383429 / 4 : ℝ) * ((phaseLogInterval902 n).2 : ℝ) -
        (phaseTurns902 n : ℝ) * 3.14159265358979323846 ≤ a := by
      have h := Rat.cast_le (K := ℝ) |>.mpr hhi
      push_cast at h
      exact h
    obtain ⟨hl, hu⟩ := phaseLogCheck902 hn hN
    have hsmall : |d| ≤ a := by
      apply abs_le.mpr
      dsimp [d]
      constructor
      · linarith only [hw₁, mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 6383429 / 4),
          mul_le_mul_of_nonneg_left Real.pi_lt_d20.le ht']
      · linarith only [hw₂, mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 6383429 / 4),
          mul_le_mul_of_nonneg_left Real.pi_gt_d20.le ht']
    have hb' : a ≤ (311 / 100 : ℝ) := by
      have h := Rat.cast_le (K := ℝ) |>.mpr hb
      push_cast at h
      exact h
    let c : ℚ := 2 * (max 0 (1 - phaseError902 n ^ 2 / 8)) ^ 2 - 1
    have hcos : (c : ℝ) ≤ Real.cos d := by
      push_cast [c]
      exact phaseCosLower902 hsmall hb'
    have heq :
        (6383429 / 4 : ℝ) * Real.log n + ((n : ℝ) - 1 / 2) * Real.pi =
          d + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [d, k, phaseTurns902]
      push_cast
      ring
    rw [phaseProjection902 (by omega : 0 < n), heq, Real.cos_add_int_mul_two_pi]
    let u := Nat.sqrt (10000 * n)
    have hul : (u : ℝ) ^ 2 ≤ 10000 * n := by
      exact_mod_cast Nat.sqrt_le' (10000 * n)
    have huu : (10000 : ℝ) * n ≤ ((u : ℝ) + 1) ^ 2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' (10000 * n)).le
    have hs₁ : (u : ℝ) / 100 ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hul]
    have hs₂ : Real.sqrt n ≤ ((u : ℝ) + 1) / 100 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith only [huu]
    unfold phaseLower902
    rw [ite_eq_right (by omega : ¬ n < 2)]
    change ((c * ((if 0 ≤ c then u else u + 1 : ℕ) : ℚ) / 100 : ℚ) : ℝ) ≤ _
    by_cases hc : 0 ≤ c
    · rw [ite_eq_left hc]
      push_cast
      calc (c : ℝ) * u / 100 = c * (u / 100) := by ring
        _ ≤ c * Real.sqrt n := mul_le_mul_of_nonneg_left hs₁ (by exact_mod_cast hc)
        _ ≤ _ := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcos (Real.sqrt_nonneg n)
    · rw [ite_eq_right hc]
      push_cast
      calc (c : ℝ) * (u + 1) / 100 = c * ((u + 1) / 100) := by ring
        _ ≤ c * Real.sqrt n := mul_le_mul_of_nonpos_left hs₂ (by exact_mod_cast le_of_not_ge hc)
        _ ≤ _ := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcos (Real.sqrt_nonneg n)
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl
    · have he : exponent902 ≠ 0 := by norm_num [exponent902, Complex.ext_iff]
      simp [phaseLower902, phaseTerm902, Complex.zero_cpow he]
    · have hhalf : ee (1 / 2) = -1 := by
        unfold ee
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
          Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
      have hphase : phaseTerm902 1 = -1 := by
        unfold phaseTerm902
        simpa only [Nat.cast_one, Complex.one_cpow, one_mul] using hhalf
      rw [hphase]
      norm_num [phaseLower902]

/-- The unrestricted large frequency bound used in the Abel split fails at
length 139, frequency one half, and exponent with real part one half and
imaginary part 6383429 over four. -/
theorem not_zero_mode_large_frequency902 :
    ¬ (∀ {Θ : ℝ}, 1 / 2 ≤ Θ → ∀ {X : ℕ}, 1 ≤ X →
      ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ Θ → ∀ {β : ℝ}, 1 ≤ |β| * (X : ℝ) →
        ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
          ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
            (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
          8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ))) := by
  intro h
  let S : ℂ := ∑ n ∈ Finset.range 139, phaseTerm902 n
  have hlower : (410 : ℝ) < S.im := by
    have hcast : (410 : ℝ) < ∑ n ∈ Finset.range 139, (phaseLower902 n : ℝ) := by
      exact_mod_cast phaseLowerSum902
    unfold S
    rw [Complex.im_sum]
    exact hcast.trans_le (Finset.sum_le_sum (fun n hn =>
      phaseProjectionLower902 n (Finset.mem_range.mp hn)))
  have habs : ‖phaseTerm902 139‖ ≤ 12 := by
    have hee : ‖ee (((139 : ℕ) : ℝ) * (1 / 2))‖ = 1 := by
      unfold ee
      rw [Complex.norm_exp]
      simp
    unfold phaseTerm902
    rw [norm_mul, hee, mul_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    change (139 : ℝ) ^ (1 / 2 : ℝ) ≤ 12
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnum : (808 : ℝ) < ‖phaseTerm902 139 + 2 * S‖ := by
    have him := (neg_le_abs (phaseTerm902 139).im).trans
      (Complex.abs_im_le_norm (phaseTerm902 139))
    have hup := (le_abs_self (phaseTerm902 139 + 2 * S).im).trans
      (Complex.abs_im_le_norm (phaseTerm902 139 + 2 * S))
    simp only [Complex.add_im, Complex.mul_im] at hup
    norm_num at hup
    linarith only [hlower, habs, him, hup]
  have hshift (n : ℕ) :
      ee (((n + 1 : ℕ) : ℝ) * (1 / 2)) = -ee ((n : ℝ) * (1 / 2)) := by
    unfold ee
    rw [show (2 : ℂ) * Real.pi * Complex.I * (↑((↑(n + 1 : ℕ) : ℝ) * (1 / 2))) =
      2 * Real.pi * Complex.I * (↑((n : ℝ) * (1 / 2))) + Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hterm (n : ℕ) :
      (n : ℂ) ^ exponent902 / exponent902 *
          (ee (((n + 1 : ℕ) : ℝ) * (1 / 2)) - ee ((n : ℝ) * (1 / 2))) =
        (-2 : ℂ) * phaseTerm902 n / exponent902 := by
    rw [hshift]
    unfold phaseTerm902
    ring
  have herr := h (Θ := 1 / 2) le_rfl (X := 139) (by norm_num)
    (ρ := exponent902) (by norm_num [exponent902]) (by norm_num [exponent902])
    (β := 1 / 2) (by norm_num)
  have heq :
      (139 : ℂ) ^ exponent902 / exponent902 * ee ((139 : ℝ) * (1 / 2)) -
          ∑ n ∈ Finset.range 139, (n : ℂ) ^ exponent902 / exponent902 *
            (ee (((n + 1 : ℕ) : ℝ) * (1 / 2)) - ee ((n : ℝ) * (1 / 2))) =
        (phaseTerm902 139 + 2 * S) / exponent902 := by
    simp_rw [hterm, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [S, phaseTerm902]
    ring
  have herr' :
      ‖(phaseTerm902 139 + 2 * S) / exponent902‖ ≤
        8 * (139 : ℝ) ^ (1 / 2 : ℝ) / ‖exponent902‖ * Real.sqrt (139 / 2) := by
    rw [← heq]
    simpa only [Nat.cast_ofNat, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * 139 = 139 / 2 by ring] using herr
  have hpos : 0 < ‖exponent902‖ :=
    norm_pos_iff.mpr (by norm_num [exponent902, Complex.ext_iff])
  rw [norm_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos, ← Real.sqrt_eq_rpow] at herr'
  have h139 : Real.sqrt 139 ≤ 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hhalf : Real.sqrt (139 / 2) ≤ 42 / 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hupper := mul_le_mul (mul_le_mul_of_nonneg_left h139 (by norm_num : (0 : ℝ) ≤ 8))
    hhalf (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 8 * 12)
  linarith only [hnum, herr', hupper]

/-- A counterexample to the final scalar inequality in the lab Abel split
associated with P0029 page 15 display 4.6. At X equal to eight and frequency
one half, the coarse upper bound is eight plus sixty-four times pi. The
claimed square-root budget is one hundred twenty-eight. -/
theorem not_leaf_final_inequality_F6238_902 :
    ¬ (∀ {Θ : ℝ}, 1 / 2 ≤ Θ → ∀ {X : ℕ}, 1 ≤ X →
      ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ Θ → ∀ {β : ℝ}, 1 ≤ |β| * (X : ℝ) →
        (X : ℝ) ^ ρ.re / ‖ρ‖ + (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) ≤
          8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ))) := by
  intro h
  have hsqrt : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  have hbad := h (Θ := 1) (by norm_num) (X := 8) (by norm_num)
    (ρ := 1) (by norm_num) (by norm_num) (β := 1 / 2) (by norm_num)
  norm_num [Real.rpow_one, hsqrt] at hbad
  linarith [Real.pi_gt_three]

#print axioms phaseTableCheck902
#print axioms phaseLowerSum902
#print axioms phaseLogCheck902
#print axioms phaseProjection902
#print axioms phaseCosLower902
#print axioms phaseProjectionLower902

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.not_zero_mode_large_frequency902
#print axioms LeanLab.BhowmikGrimmelt2026.not_leaf_final_inequality_F6238_902

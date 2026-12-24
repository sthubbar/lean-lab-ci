import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real
open LeanLab.Verifications.Top50.Bits
open LeanLab.BS2022GRH.SchoenfeldBitCount883
open LeanLab.LiuWang2002.P2M655.DusartCert

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_0_z3v8 :
    (0.693147169609862 : ℝ) ≤
      ∑ p ∈ (Ico 2 3).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 2 3).filter Nat.Prime, log (p : ℝ)) ≤
      (0.693147192840436 : ℝ) := by
  let S : Finset ℕ := (Ico 2 3).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 2 1).testBit i then
        (fun p : ℕ => let d := 3 - p; d * (10341544253040 + d * (1723590708840 + d * (383020157520 + d * (95755039380 + d * (25534677168 + d * (7092965880 + d * (2026561680 + d * (591080490 + d * (175134960 + d * (52540488 + d * (15921360 + d * (4864860 + d * (1496880 + d * (463320 + d * (144144 + d * 45045)))))))))))))))) (2 + i)
      else 0) = 12579406055055 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 2 1 (by decide) (by decide)
      (fun p : ℕ => let d := 3 - p; d * (10341544253040 + d * (1723590708840 + d * (383020157520 + d * (95755039380 + d * (25534677168 + d * (7092965880 + d * (2026561680 + d * (591080490 + d * (175134960 + d * (52540488 + d * (15921360 + d * (4864860 + d * (1496880 + d * (463320 + d * (144144 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 3 - p; d * (10341544253040 + d * (1723590708840 + d * (383020157520 + d * (95755039380 + d * (25534677168 + d * (7092965880 + d * (2026561680 + d * (591080490 + d * (175134960 + d * (52540488 + d * (15921360 + d * (4864860 + d * (1496880 + d * (463320 + d * (144144 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 3 ^ (16 - (j + 1)) * (3 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 3 - p
    rw [← horner16_eq_z3v8 3 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 3 - p; d * (10341544253040 + d * (1723590708840 + d * (383020157520 + d * (95755039380 + d * (25534677168 + d * (7092965880 + d * (2026561680 + d * (591080490 + d * (175134960 + d * (52540488 + d * (15921360 + d * (4864860 + d * (1496880 + d * (463320 + d * (144144 + d * 45045)))))))))))))))) p) = 12579406055055 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 3 ^ (16 - (j + 1)) * (3 - p) ^ (j + 1)) = 12579406055055 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 2 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 2 1 = 1 := by decide +kernel
  have hC : ((Ico 2 3).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 3 1 (Nat.log2 3) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 3 1 (Nat.log2 3) = 1098612288668109663 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 3 1 (Nat.log2 3) = 1098612288668109707 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (1098612288668109663 : ℝ) / (1000000000000000000 : ℝ) ≤ log (3 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (3 : ℝ) ≤ (1098612288668109707 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 2 1 3 1 12579406055055
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.693147169609862 : ℝ) ≤
      (1 : ℝ) * ((1098612288668109663 : ℝ) / (1000000000000000000 : ℝ))
        - (12579406055055 : ℝ) / (720720 * (3 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (3 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (3 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((1098612288668109707 : ℝ) / (1000000000000000000 : ℝ))
        - (12579406055055 : ℝ) / (720720 * (3 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (3 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (3 : ℝ)))) ≤
      (0.693147192840436 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_1_z3v8 :
    (1.098612288594983 : ℝ) ≤
      ∑ p ∈ (Ico 3 4).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 3 4).filter Nat.Prime, log (p : ℝ)) ≤
      (1.098612288750204 : ℝ) := by
  let S : Finset ℕ := (Ico 3 4).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 3 1).testBit i then
        (fun p : ℕ => let d := 4 - p; d * (773867207393280 + d * (96733400924160 + d * (16122233487360 + d * (3022918778880 + d * (604583755776 + d * (125954949120 + d * (26990346240 + d * (5904138240 + d * (1312030720 + d * (295206912 + d * (67092480 + d * (15375360 + d * (3548160 + d * (823680 + d * (192192 + d * 45045)))))))))))))))) (3 + i)
      else 0) = 890510888087605 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 3 1 (by decide) (by decide)
      (fun p : ℕ => let d := 4 - p; d * (773867207393280 + d * (96733400924160 + d * (16122233487360 + d * (3022918778880 + d * (604583755776 + d * (125954949120 + d * (26990346240 + d * (5904138240 + d * (1312030720 + d * (295206912 + d * (67092480 + d * (15375360 + d * (3548160 + d * (823680 + d * (192192 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 4 - p; d * (773867207393280 + d * (96733400924160 + d * (16122233487360 + d * (3022918778880 + d * (604583755776 + d * (125954949120 + d * (26990346240 + d * (5904138240 + d * (1312030720 + d * (295206912 + d * (67092480 + d * (15375360 + d * (3548160 + d * (823680 + d * (192192 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 4 ^ (16 - (j + 1)) * (4 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 4 - p
    rw [← horner16_eq_z3v8 4 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 4 - p; d * (773867207393280 + d * (96733400924160 + d * (16122233487360 + d * (3022918778880 + d * (604583755776 + d * (125954949120 + d * (26990346240 + d * (5904138240 + d * (1312030720 + d * (295206912 + d * (67092480 + d * (15375360 + d * (3548160 + d * (823680 + d * (192192 + d * 45045)))))))))))))))) p) = 890510888087605 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 4 ^ (16 - (j + 1)) * (4 - p) ^ (j + 1)) = 890510888087605 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 3 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 3 1 = 1 := by decide +kernel
  have hC : ((Ico 3 4).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 4 1 (Nat.log2 4) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 4 1 (Nat.log2 4) = 1386294361119890574 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 4 1 (Nat.log2 4) = 1386294361119890632 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (1386294361119890574 : ℝ) / (1000000000000000000 : ℝ) ≤ log (4 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (4 : ℝ) ≤ (1386294361119890632 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 3 1 4 1 890510888087605
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (1.098612288594983 : ℝ) ≤
      (1 : ℝ) * ((1386294361119890574 : ℝ) / (1000000000000000000 : ℝ))
        - (890510888087605 : ℝ) / (720720 * (4 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (4 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (4 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((1386294361119890632 : ℝ) / (1000000000000000000 : ℝ))
        - (890510888087605 : ℝ) / (720720 * (4 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (4 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (4 : ℝ)))) ≤
      (1.098612288750204 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_2_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 4 5).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 4 5).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 4 5).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 4 1).testBit i then
        (fun p : ℕ => let d := 5 - p; d * (21994628906250000 + d * (2199462890625000 + d * (293261718750000 + d * (43989257812500 + d * (7038281250000 + d * (1173046875000 + d * (201093750000 + d * (35191406250 + d * (6256250000 + d * (1126125000 + d * (204750000 + d * (37537500 + d * (6930000 + d * (1287000 + d * (240240 + d * 45045)))))))))))))))) (4 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 4 1 (by decide) (by decide)
      (fun p : ℕ => let d := 5 - p; d * (21994628906250000 + d * (2199462890625000 + d * (293261718750000 + d * (43989257812500 + d * (7038281250000 + d * (1173046875000 + d * (201093750000 + d * (35191406250 + d * (6256250000 + d * (1126125000 + d * (204750000 + d * (37537500 + d * (6930000 + d * (1287000 + d * (240240 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 5 - p; d * (21994628906250000 + d * (2199462890625000 + d * (293261718750000 + d * (43989257812500 + d * (7038281250000 + d * (1173046875000 + d * (201093750000 + d * (35191406250 + d * (6256250000 + d * (1126125000 + d * (204750000 + d * (37537500 + d * (6930000 + d * (1287000 + d * (240240 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 5 ^ (16 - (j + 1)) * (5 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 5 - p
    rw [← horner16_eq_z3v8 5 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 5 - p; d * (21994628906250000 + d * (2199462890625000 + d * (293261718750000 + d * (43989257812500 + d * (7038281250000 + d * (1173046875000 + d * (201093750000 + d * (35191406250 + d * (6256250000 + d * (1126125000 + d * (204750000 + d * (37537500 + d * (6930000 + d * (1287000 + d * (240240 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 5 ^ (16 - (j + 1)) * (5 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 4 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 4 1 = 0 := by decide +kernel
  have hC : ((Ico 4 5).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 5 1 (Nat.log2 5) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 5 1 (Nat.log2 5) = 1609437912434100326 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 5 1 (Nat.log2 5) = 1609437912434100401 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (1609437912434100326 : ℝ) / (1000000000000000000 : ℝ) ≤ log (5 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (5 : ℝ) ≤ (1609437912434100401 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 4 1 5 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((1609437912434100326 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (5 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (5 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (5 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((1609437912434100401 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (5 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (5 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (5 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_3_z3v8 :
    (1.609437912434033 : ℝ) ≤
      ∑ p ∈ (Ico 5 6).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 5 6).filter Nat.Prime, log (p : ℝ)) ≤
      (1.609437912434176 : ℝ) := by
  let S : Finset ℕ := (Ico 5 6).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 5 1).testBit i then
        (fun p : ℕ => let d := 6 - p; d * (338871722083614720 + d * (28239310173634560 + d * (3137701130403840 + d * (392212641300480 + d * (52295018840064 + d * (7263197061120 + d * (1037599580160 + d * (151316605440 + d * (22417274880 + d * (3362591232 + d * (509483520 + d * (77837760 + d * (11975040 + d * (1853280 + d * (288288 + d * 45045)))))))))))))))) (5 + i)
      else 0) = 370701719542389429 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 5 1 (by decide) (by decide)
      (fun p : ℕ => let d := 6 - p; d * (338871722083614720 + d * (28239310173634560 + d * (3137701130403840 + d * (392212641300480 + d * (52295018840064 + d * (7263197061120 + d * (1037599580160 + d * (151316605440 + d * (22417274880 + d * (3362591232 + d * (509483520 + d * (77837760 + d * (11975040 + d * (1853280 + d * (288288 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 6 - p; d * (338871722083614720 + d * (28239310173634560 + d * (3137701130403840 + d * (392212641300480 + d * (52295018840064 + d * (7263197061120 + d * (1037599580160 + d * (151316605440 + d * (22417274880 + d * (3362591232 + d * (509483520 + d * (77837760 + d * (11975040 + d * (1853280 + d * (288288 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 6 ^ (16 - (j + 1)) * (6 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 6 - p
    rw [← horner16_eq_z3v8 6 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 6 - p; d * (338871722083614720 + d * (28239310173634560 + d * (3137701130403840 + d * (392212641300480 + d * (52295018840064 + d * (7263197061120 + d * (1037599580160 + d * (151316605440 + d * (22417274880 + d * (3362591232 + d * (509483520 + d * (77837760 + d * (11975040 + d * (1853280 + d * (288288 + d * 45045)))))))))))))))) p) = 370701719542389429 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 6 ^ (16 - (j + 1)) * (6 - p) ^ (j + 1)) = 370701719542389429 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 5 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 5 1 = 1 := by decide +kernel
  have hC : ((Ico 5 6).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 6 1 (Nat.log2 6) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 6 1 (Nat.log2 6) = 1791759469228054950 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 6 1 (Nat.log2 6) = 1791759469228055023 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (1791759469228054950 : ℝ) / (1000000000000000000 : ℝ) ≤ log (6 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (6 : ℝ) ≤ (1791759469228055023 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 5 1 6 1 370701719542389429
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (1.609437912434033 : ℝ) ≤
      (1 : ℝ) * ((1791759469228054950 : ℝ) / (1000000000000000000 : ℝ))
        - (370701719542389429 : ℝ) / (720720 * (6 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (6 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (6 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((1791759469228055023 : ℝ) / (1000000000000000000 : ℝ))
        - (370701719542389429 : ℝ) / (720720 * (6 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (6 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (6 : ℝ)))) ≤
      (1.609437912434176 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_4_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 6 7).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 6 7).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 6 7).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 6 1).testBit i then
        (fun p : ℕ => let d := 7 - p; d * (3421662531446118960 + d * (244404466531865640 + d * (23276615860177680 + d * (2493923127876180 + d * (285019786042992 + d * (33930926909880 + d * (4154807376720 + d * (519350922090 + d * (65949323440 + d * (8479198728 + d * (1101194640 + d * (144204060 + d * (19015920 + d * (2522520 + d * (336336 + d * 45045)))))))))))))))) (6 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 6 1 (by decide) (by decide)
      (fun p : ℕ => let d := 7 - p; d * (3421662531446118960 + d * (244404466531865640 + d * (23276615860177680 + d * (2493923127876180 + d * (285019786042992 + d * (33930926909880 + d * (4154807376720 + d * (519350922090 + d * (65949323440 + d * (8479198728 + d * (1101194640 + d * (144204060 + d * (19015920 + d * (2522520 + d * (336336 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 7 - p; d * (3421662531446118960 + d * (244404466531865640 + d * (23276615860177680 + d * (2493923127876180 + d * (285019786042992 + d * (33930926909880 + d * (4154807376720 + d * (519350922090 + d * (65949323440 + d * (8479198728 + d * (1101194640 + d * (144204060 + d * (19015920 + d * (2522520 + d * (336336 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 7 ^ (16 - (j + 1)) * (7 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 7 - p
    rw [← horner16_eq_z3v8 7 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 7 - p; d * (3421662531446118960 + d * (244404466531865640 + d * (23276615860177680 + d * (2493923127876180 + d * (285019786042992 + d * (33930926909880 + d * (4154807376720 + d * (519350922090 + d * (65949323440 + d * (8479198728 + d * (1101194640 + d * (144204060 + d * (19015920 + d * (2522520 + d * (336336 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 7 ^ (16 - (j + 1)) * (7 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 6 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 6 1 = 0 := by decide +kernel
  have hC : ((Ico 6 7).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 7 1 (Nat.log2 7) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 7 1 (Nat.log2 7) = 1945910149055313252 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 7 1 (Nat.log2 7) = 1945910149055313327 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (1945910149055313252 : ℝ) / (1000000000000000000 : ℝ) ≤ log (7 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (7 : ℝ) ≤ (1945910149055313327 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 6 1 7 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((1945910149055313252 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (7 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (7 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (7 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((1945910149055313327 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (7 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (7 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (7 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_5_z3v8 :
    (1.945910149055312 : ℝ) ≤
      ∑ p ∈ (Ico 7 8).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 7 8).filter Nat.Prime, log (p : ℝ)) ≤
      (1.945910149055314 : ℝ) := by
  let S : Finset ℕ := (Ico 7 8).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 7 1).testBit i then
        (fun p : ℕ => let d := 8 - p; d * (25358080651862999040 + d * (1584880040741437440 + d * (132073336728453120 + d * (12381875318292480 + d * (1238187531829248 + d * (128977867898880 + d * (13819057274880 + d * (1511459389440 + d * (167939932160 + d * (18893242368 + d * (2146959360 + d * (246005760 + d * (28385280 + d * (3294720 + d * (384384 + d * 45045)))))))))))))))) (7 + i)
      else 0) = 27088798589825823605 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 7 1 (by decide) (by decide)
      (fun p : ℕ => let d := 8 - p; d * (25358080651862999040 + d * (1584880040741437440 + d * (132073336728453120 + d * (12381875318292480 + d * (1238187531829248 + d * (128977867898880 + d * (13819057274880 + d * (1511459389440 + d * (167939932160 + d * (18893242368 + d * (2146959360 + d * (246005760 + d * (28385280 + d * (3294720 + d * (384384 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 8 - p; d * (25358080651862999040 + d * (1584880040741437440 + d * (132073336728453120 + d * (12381875318292480 + d * (1238187531829248 + d * (128977867898880 + d * (13819057274880 + d * (1511459389440 + d * (167939932160 + d * (18893242368 + d * (2146959360 + d * (246005760 + d * (28385280 + d * (3294720 + d * (384384 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 8 ^ (16 - (j + 1)) * (8 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 8 - p
    rw [← horner16_eq_z3v8 8 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 8 - p; d * (25358080651862999040 + d * (1584880040741437440 + d * (132073336728453120 + d * (12381875318292480 + d * (1238187531829248 + d * (128977867898880 + d * (13819057274880 + d * (1511459389440 + d * (167939932160 + d * (18893242368 + d * (2146959360 + d * (246005760 + d * (28385280 + d * (3294720 + d * (384384 + d * 45045)))))))))))))))) p) = 27088798589825823605 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 8 ^ (16 - (j + 1)) * (8 - p) ^ (j + 1)) = 27088798589825823605 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 7 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 7 1 = 1 := by decide +kernel
  have hC : ((Ico 7 8).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 8 1 (Nat.log2 8) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 8 1 (Nat.log2 8) = 2079441541679835861 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 8 1 (Nat.log2 8) = 2079441541679835948 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2079441541679835861 : ℝ) / (1000000000000000000 : ℝ) ≤ log (8 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (8 : ℝ) ≤ (2079441541679835948 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 7 1 8 1 27088798589825823605
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (1.945910149055312 : ℝ) ≤
      (1 : ℝ) * ((2079441541679835861 : ℝ) / (1000000000000000000 : ℝ))
        - (27088798589825823605 : ℝ) / (720720 * (8 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (8 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (8 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((2079441541679835948 : ℝ) / (1000000000000000000 : ℝ))
        - (27088798589825823605 : ℝ) / (720720 * (8 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (8 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (8 : ℝ)))) ≤
      (1.945910149055314 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_6_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 8 9).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 8 9).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 8 9).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 8 1).testBit i then
        (fun p : ℕ => let d := 9 - p; d * (148389856723255427280 + d * (8243880929069745960 + d * (610657846597758960 + d * (50888153883146580 + d * (4523391456279696 + d * (418832542248120 + d * (39888813547440 + d * (3878079094890 + d * (383020157520 + d * (38302015752 + d * (3868890480 + d * (394053660 + d * (40415760 + d * (4169880 + d * (432432 + d * 45045)))))))))))))))) (8 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 8 1 (by decide) (by decide)
      (fun p : ℕ => let d := 9 - p; d * (148389856723255427280 + d * (8243880929069745960 + d * (610657846597758960 + d * (50888153883146580 + d * (4523391456279696 + d * (418832542248120 + d * (39888813547440 + d * (3878079094890 + d * (383020157520 + d * (38302015752 + d * (3868890480 + d * (394053660 + d * (40415760 + d * (4169880 + d * (432432 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 9 - p; d * (148389856723255427280 + d * (8243880929069745960 + d * (610657846597758960 + d * (50888153883146580 + d * (4523391456279696 + d * (418832542248120 + d * (39888813547440 + d * (3878079094890 + d * (383020157520 + d * (38302015752 + d * (3868890480 + d * (394053660 + d * (40415760 + d * (4169880 + d * (432432 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 9 ^ (16 - (j + 1)) * (9 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 9 - p
    rw [← horner16_eq_z3v8 9 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 9 - p; d * (148389856723255427280 + d * (8243880929069745960 + d * (610657846597758960 + d * (50888153883146580 + d * (4523391456279696 + d * (418832542248120 + d * (39888813547440 + d * (3878079094890 + d * (383020157520 + d * (38302015752 + d * (3868890480 + d * (394053660 + d * (40415760 + d * (4169880 + d * (432432 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 9 ^ (16 - (j + 1)) * (9 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 8 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 8 1 = 0 := by decide +kernel
  have hC : ((Ico 8 9).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 9 1 (Nat.log2 9) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 9 1 (Nat.log2 9) = 2197224577336219312 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 9 1 (Nat.log2 9) = 2197224577336219416 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2197224577336219312 : ℝ) / (1000000000000000000 : ℝ) ≤ log (9 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (9 : ℝ) ≤ (2197224577336219416 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 8 1 9 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2197224577336219312 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (9 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (9 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (9 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2197224577336219416 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (9 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (9 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (9 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_7_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 9 10).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 9 10).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 9 10).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 9 1).testBit i then
        (fun p : ℕ => let d := 10 - p; d * (720720000000000000000 + d * (36036000000000000000 + d * (2402400000000000000 + d * (180180000000000000 + d * (14414400000000000 + d * (1201200000000000 + d * (102960000000000 + d * (9009000000000 + d * (800800000000 + d * (72072000000 + d * (6552000000 + d * (600600000 + d * (55440000 + d * (5148000 + d * (480480 + d * 45045)))))))))))))))) (9 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 9 1 (by decide) (by decide)
      (fun p : ℕ => let d := 10 - p; d * (720720000000000000000 + d * (36036000000000000000 + d * (2402400000000000000 + d * (180180000000000000 + d * (14414400000000000 + d * (1201200000000000 + d * (102960000000000 + d * (9009000000000 + d * (800800000000 + d * (72072000000 + d * (6552000000 + d * (600600000 + d * (55440000 + d * (5148000 + d * (480480 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 10 - p; d * (720720000000000000000 + d * (36036000000000000000 + d * (2402400000000000000 + d * (180180000000000000 + d * (14414400000000000 + d * (1201200000000000 + d * (102960000000000 + d * (9009000000000 + d * (800800000000 + d * (72072000000 + d * (6552000000 + d * (600600000 + d * (55440000 + d * (5148000 + d * (480480 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 10 ^ (16 - (j + 1)) * (10 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 10 - p
    rw [← horner16_eq_z3v8 10 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 10 - p; d * (720720000000000000000 + d * (36036000000000000000 + d * (2402400000000000000 + d * (180180000000000000 + d * (14414400000000000 + d * (1201200000000000 + d * (102960000000000 + d * (9009000000000 + d * (800800000000 + d * (72072000000 + d * (6552000000 + d * (600600000 + d * (55440000 + d * (5148000 + d * (480480 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 10 ^ (16 - (j + 1)) * (10 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 9 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 9 1 = 0 := by decide +kernel
  have hC : ((Ico 9 10).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 10 1 (Nat.log2 10) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 10 1 (Nat.log2 10) = 2302585092994045613 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 10 1 (Nat.log2 10) = 2302585092994045717 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2302585092994045613 : ℝ) / (1000000000000000000 : ℝ) ≤ log (10 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (10 : ℝ) ≤ (2302585092994045717 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 9 1 10 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2302585092994045613 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (10 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (10 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (10 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2302585092994045717 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (10 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (10 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (10 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_8_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 10 11).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 10 11).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 10 11).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 10 1).testBit i then
        (fun p : ℕ => let d := 11 - p; d * (3010626300661247988720 + d * (136846650030056726760 + d * (8293736365457983440 + d * (565482024917589780 + d * (41125965448551984 + d * (3115603443072120 + d * (242774294265360 + d * (19311591589290 + d * (1560532653680 + d * (127679944392 + d * (10552061520 + d * (879338460 + d * (73790640 + d * (6229080 + d * (528528 + d * 45045)))))))))))))))) (10 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 10 1 (by decide) (by decide)
      (fun p : ℕ => let d := 11 - p; d * (3010626300661247988720 + d * (136846650030056726760 + d * (8293736365457983440 + d * (565482024917589780 + d * (41125965448551984 + d * (3115603443072120 + d * (242774294265360 + d * (19311591589290 + d * (1560532653680 + d * (127679944392 + d * (10552061520 + d * (879338460 + d * (73790640 + d * (6229080 + d * (528528 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 11 - p; d * (3010626300661247988720 + d * (136846650030056726760 + d * (8293736365457983440 + d * (565482024917589780 + d * (41125965448551984 + d * (3115603443072120 + d * (242774294265360 + d * (19311591589290 + d * (1560532653680 + d * (127679944392 + d * (10552061520 + d * (879338460 + d * (73790640 + d * (6229080 + d * (528528 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 11 ^ (16 - (j + 1)) * (11 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 11 - p
    rw [← horner16_eq_z3v8 11 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 11 - p; d * (3010626300661247988720 + d * (136846650030056726760 + d * (8293736365457983440 + d * (565482024917589780 + d * (41125965448551984 + d * (3115603443072120 + d * (242774294265360 + d * (19311591589290 + d * (1560532653680 + d * (127679944392 + d * (10552061520 + d * (879338460 + d * (73790640 + d * (6229080 + d * (528528 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 11 ^ (16 - (j + 1)) * (11 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 10 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 10 1 = 0 := by decide +kernel
  have hC : ((Ico 10 11).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 11 1 (Nat.log2 11) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 11 1 (Nat.log2 11) = 2397895272798370473 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 11 1 (Nat.log2 11) = 2397895272798370577 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2397895272798370473 : ℝ) / (1000000000000000000 : ℝ) ≤ log (11 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (11 : ℝ) ≤ (2397895272798370577 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 10 1 11 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2397895272798370473 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (11 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (11 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (11 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2397895272798370577 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (11 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (11 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (11 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_9_z3v8 :
    (2.397895272798370 : ℝ) ≤
      ∑ p ∈ (Ico 11 12).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 11 12).filter Nat.Prime, log (p : ℝ)) ≤
      (2.397895272798371 : ℝ) := by
  let S : Finset ℕ := (Ico 11 12).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 11 1).testBit i then
        (fun p : ℕ => let d := 12 - p; d * (11104148589235887144960 + d * (462672857884828631040 + d * (25704047660268257280 + d * (1606502978766766080 + d * (107100198584451072 + d * (7437513790586880 + d * (531250985041920 + d * (38737050992640 + d * (2869411184640 + d * (215205838848 + d * (16303472640 + d * (1245404160 + d * (95800320 + d * (7413120 + d * (576576 + d * 45045)))))))))))))))) (11 + i)
      else 0) = 11594247108562431607221 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 11 1 (by decide) (by decide)
      (fun p : ℕ => let d := 12 - p; d * (11104148589235887144960 + d * (462672857884828631040 + d * (25704047660268257280 + d * (1606502978766766080 + d * (107100198584451072 + d * (7437513790586880 + d * (531250985041920 + d * (38737050992640 + d * (2869411184640 + d * (215205838848 + d * (16303472640 + d * (1245404160 + d * (95800320 + d * (7413120 + d * (576576 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 12 - p; d * (11104148589235887144960 + d * (462672857884828631040 + d * (25704047660268257280 + d * (1606502978766766080 + d * (107100198584451072 + d * (7437513790586880 + d * (531250985041920 + d * (38737050992640 + d * (2869411184640 + d * (215205838848 + d * (16303472640 + d * (1245404160 + d * (95800320 + d * (7413120 + d * (576576 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 12 ^ (16 - (j + 1)) * (12 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 12 - p
    rw [← horner16_eq_z3v8 12 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 12 - p; d * (11104148589235887144960 + d * (462672857884828631040 + d * (25704047660268257280 + d * (1606502978766766080 + d * (107100198584451072 + d * (7437513790586880 + d * (531250985041920 + d * (38737050992640 + d * (2869411184640 + d * (215205838848 + d * (16303472640 + d * (1245404160 + d * (95800320 + d * (7413120 + d * (576576 + d * 45045)))))))))))))))) p) = 11594247108562431607221 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 12 ^ (16 - (j + 1)) * (12 - p) ^ (j + 1)) = 11594247108562431607221 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 11 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 11 1 = 1 := by decide +kernel
  have hC : ((Ico 11 12).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 12 1 (Nat.log2 12) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 12 1 (Nat.log2 12) = 2484906649788000237 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 12 1 (Nat.log2 12) = 2484906649788000339 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2484906649788000237 : ℝ) / (1000000000000000000 : ℝ) ≤ log (12 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (12 : ℝ) ≤ (2484906649788000339 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 11 1 12 1 11594247108562431607221
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (2.397895272798370 : ℝ) ≤
      (1 : ℝ) * ((2484906649788000237 : ℝ) / (1000000000000000000 : ℝ))
        - (11594247108562431607221 : ℝ) / (720720 * (12 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (12 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (12 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((2484906649788000339 : ℝ) / (1000000000000000000 : ℝ))
        - (11594247108562431607221 : ℝ) / (720720 * (12 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (12 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (12 : ℝ)))) ≤
      (2.397895272798371 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_10_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 12 13).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 12 13).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 12 13).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 12 1).testBit i then
        (fun p : ℕ => let d := 13 - p; d * (36890696813115490385040 + d * (1418872954350595784040 + d * (72762715607722860720 + d * (4197848977368626580 + d * (258329167838069328 + d * (16559562040901880 + d * (1091839255444080 + d * (73489180654890 + d * (5024901241360 + d * (347877778248 + d * (24327117360 + d * (1715373660 + d * (121801680 + d * (8700120 + d * (624624 + d * 45045)))))))))))))))) (12 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 12 1 (by decide) (by decide)
      (fun p : ℕ => let d := 13 - p; d * (36890696813115490385040 + d * (1418872954350595784040 + d * (72762715607722860720 + d * (4197848977368626580 + d * (258329167838069328 + d * (16559562040901880 + d * (1091839255444080 + d * (73489180654890 + d * (5024901241360 + d * (347877778248 + d * (24327117360 + d * (1715373660 + d * (121801680 + d * (8700120 + d * (624624 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 13 - p; d * (36890696813115490385040 + d * (1418872954350595784040 + d * (72762715607722860720 + d * (4197848977368626580 + d * (258329167838069328 + d * (16559562040901880 + d * (1091839255444080 + d * (73489180654890 + d * (5024901241360 + d * (347877778248 + d * (24327117360 + d * (1715373660 + d * (121801680 + d * (8700120 + d * (624624 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 13 ^ (16 - (j + 1)) * (13 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 13 - p
    rw [← horner16_eq_z3v8 13 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 13 - p; d * (36890696813115490385040 + d * (1418872954350595784040 + d * (72762715607722860720 + d * (4197848977368626580 + d * (258329167838069328 + d * (16559562040901880 + d * (1091839255444080 + d * (73489180654890 + d * (5024901241360 + d * (347877778248 + d * (24327117360 + d * (1715373660 + d * (121801680 + d * (8700120 + d * (624624 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 13 ^ (16 - (j + 1)) * (13 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 12 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 12 1 = 0 := by decide +kernel
  have hC : ((Ico 12 13).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 13 1 (Nat.log2 13) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 13 1 (Nat.log2 13) = 2564949357461536662 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 13 1 (Nat.log2 13) = 2564949357461536766 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2564949357461536662 : ℝ) / (1000000000000000000 : ℝ) ≤ log (13 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (13 : ℝ) ≤ (2564949357461536766 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 12 1 13 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2564949357461536662 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (13 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (13 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (13 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2564949357461536766 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (13 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (13 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (13 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_11_z3v8 :
    (2.564949357461536 : ℝ) ≤
      ∑ p ∈ (Ico 13 14).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 13 14).filter Nat.Prime, log (p : ℝ)) ≤
      (2.564949357461537 : ℝ) := by
  let S : Finset ℕ := (Ico 13 14).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 13 1).testBit i then
        (fun p : ℕ => let d := 14 - p; d * (112121037830426426081280 + d * (4004322779658086645760 + d * (190682037126575554560 + d * (10215109131780833280 + d * (583720521816047616 + d * (34745269155717120 + d * (2127261376880640 + d * (132953836055040 + d * (8441513400320 + d * (542668718592 + d * (35238228480 + d * (2307264960 + d * (152127360 + d * (10090080 + d * (672672 + d * 45045)))))))))))))))) (13 + i)
      else 0) = 116326878491370944362805 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 13 1 (by decide) (by decide)
      (fun p : ℕ => let d := 14 - p; d * (112121037830426426081280 + d * (4004322779658086645760 + d * (190682037126575554560 + d * (10215109131780833280 + d * (583720521816047616 + d * (34745269155717120 + d * (2127261376880640 + d * (132953836055040 + d * (8441513400320 + d * (542668718592 + d * (35238228480 + d * (2307264960 + d * (152127360 + d * (10090080 + d * (672672 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 14 - p; d * (112121037830426426081280 + d * (4004322779658086645760 + d * (190682037126575554560 + d * (10215109131780833280 + d * (583720521816047616 + d * (34745269155717120 + d * (2127261376880640 + d * (132953836055040 + d * (8441513400320 + d * (542668718592 + d * (35238228480 + d * (2307264960 + d * (152127360 + d * (10090080 + d * (672672 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 14 ^ (16 - (j + 1)) * (14 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 14 - p
    rw [← horner16_eq_z3v8 14 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 14 - p; d * (112121037830426426081280 + d * (4004322779658086645760 + d * (190682037126575554560 + d * (10215109131780833280 + d * (583720521816047616 + d * (34745269155717120 + d * (2127261376880640 + d * (132953836055040 + d * (8441513400320 + d * (542668718592 + d * (35238228480 + d * (2307264960 + d * (152127360 + d * (10090080 + d * (672672 + d * 45045)))))))))))))))) p) = 116326878491370944362805 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 14 ^ (16 - (j + 1)) * (14 - p) ^ (j + 1)) = 116326878491370944362805 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 13 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 13 1 = 1 := by decide +kernel
  have hC : ((Ico 13 14).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 14 1 (Nat.log2 14) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 14 1 (Nat.log2 14) = 2639057329615258539 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 14 1 (Nat.log2 14) = 2639057329615258643 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2639057329615258539 : ℝ) / (1000000000000000000 : ℝ) ≤ log (14 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (14 : ℝ) ≤ (2639057329615258643 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 13 1 14 1 116326878491370944362805
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (2.564949357461536 : ℝ) ≤
      (1 : ℝ) * ((2639057329615258539 : ℝ) / (1000000000000000000 : ℝ))
        - (116326878491370944362805 : ℝ) / (720720 * (14 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (14 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (14 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((2639057329615258643 : ℝ) / (1000000000000000000 : ℝ))
        - (116326878491370944362805 : ℝ) / (720720 * (14 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (14 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (14 : ℝ)))) ≤
      (2.564949357461537 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_12_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 14 15).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 14 15).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 14 15).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 14 1).testBit i then
        (fun p : ℕ => let d := 15 - p; d * (315598884675292968750000 + d * (10519962822509765625000 + d * (467553903222656250000 + d * (23377695161132812500 + d * (1246810408593750000 + d * (69267244921875000 + d * (3958128281250000 + d * (230890816406250 + d * (13682418750000 + d * (820945125000 + d * (49754250000 + d * (3040537500 + d * (187110000 + d * (11583000 + d * (720720 + d * 45045)))))))))))))))) (14 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 14 1 (by decide) (by decide)
      (fun p : ℕ => let d := 15 - p; d * (315598884675292968750000 + d * (10519962822509765625000 + d * (467553903222656250000 + d * (23377695161132812500 + d * (1246810408593750000 + d * (69267244921875000 + d * (3958128281250000 + d * (230890816406250 + d * (13682418750000 + d * (820945125000 + d * (49754250000 + d * (3040537500 + d * (187110000 + d * (11583000 + d * (720720 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 15 - p; d * (315598884675292968750000 + d * (10519962822509765625000 + d * (467553903222656250000 + d * (23377695161132812500 + d * (1246810408593750000 + d * (69267244921875000 + d * (3958128281250000 + d * (230890816406250 + d * (13682418750000 + d * (820945125000 + d * (49754250000 + d * (3040537500 + d * (187110000 + d * (11583000 + d * (720720 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 15 ^ (16 - (j + 1)) * (15 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 15 - p
    rw [← horner16_eq_z3v8 15 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 15 - p; d * (315598884675292968750000 + d * (10519962822509765625000 + d * (467553903222656250000 + d * (23377695161132812500 + d * (1246810408593750000 + d * (69267244921875000 + d * (3958128281250000 + d * (230890816406250 + d * (13682418750000 + d * (820945125000 + d * (49754250000 + d * (3040537500 + d * (187110000 + d * (11583000 + d * (720720 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 15 ^ (16 - (j + 1)) * (15 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 14 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 14 1 = 0 := by decide +kernel
  have hC : ((Ico 14 15).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 15 1 (Nat.log2 15) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 15 1 (Nat.log2 15) = 2708050201102209991 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 15 1 (Nat.log2 15) = 2708050201102210095 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2708050201102209991 : ℝ) / (1000000000000000000 : ℝ) ≤ log (15 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (15 : ℝ) ≤ (2708050201102210095 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 14 1 15 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2708050201102209991 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (15 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (15 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (15 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2708050201102210095 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (15 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (15 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (15 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_13_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 15 16).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 15 16).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 15 16).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 15 1).testBit i then
        (fun p : ℕ => let d := 16 - p; d * (830933586800246752542720 + d * (25966674587507711016960 + d * (1081944774479487959040 + d * (50716161303725998080 + d * (2535808065186299904 + d * (132073336728453120 + d * (7075357324738560 + d * (386933603696640 + d * (21496311316480 + d * (1209167511552 + d * (68702699520 + d * (3936092160 + d * (227082240 + d * (13178880 + d * (768768 + d * 45045)))))))))))))))) (15 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 15 1 (by decide) (by decide)
      (fun p : ℕ => let d := 16 - p; d * (830933586800246752542720 + d * (25966674587507711016960 + d * (1081944774479487959040 + d * (50716161303725998080 + d * (2535808065186299904 + d * (132073336728453120 + d * (7075357324738560 + d * (386933603696640 + d * (21496311316480 + d * (1209167511552 + d * (68702699520 + d * (3936092160 + d * (227082240 + d * (13178880 + d * (768768 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 16 - p; d * (830933586800246752542720 + d * (25966674587507711016960 + d * (1081944774479487959040 + d * (50716161303725998080 + d * (2535808065186299904 + d * (132073336728453120 + d * (7075357324738560 + d * (386933603696640 + d * (21496311316480 + d * (1209167511552 + d * (68702699520 + d * (3936092160 + d * (227082240 + d * (13178880 + d * (768768 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 16 ^ (16 - (j + 1)) * (16 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 16 - p
    rw [← horner16_eq_z3v8 16 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 16 - p; d * (830933586800246752542720 + d * (25966674587507711016960 + d * (1081944774479487959040 + d * (50716161303725998080 + d * (2535808065186299904 + d * (132073336728453120 + d * (7075357324738560 + d * (386933603696640 + d * (21496311316480 + d * (1209167511552 + d * (68702699520 + d * (3936092160 + d * (227082240 + d * (13178880 + d * (768768 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 16 ^ (16 - (j + 1)) * (16 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 15 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 15 1 = 0 := by decide +kernel
  have hC : ((Ico 15 16).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 16 1 (Nat.log2 16) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 16 1 (Nat.log2 16) = 2772588722239781148 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 16 1 (Nat.log2 16) = 2772588722239781264 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2772588722239781148 : ℝ) / (1000000000000000000 : ℝ) ≤ log (16 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (16 : ℝ) ≤ (2772588722239781264 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 15 1 16 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2772588722239781148 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (16 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (16 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (16 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2772588722239781264 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (16 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (16 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (16 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_14_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 16 17).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 16 17).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 16 17).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 16 1).testBit i then
        (fun p : ℕ => let d := 17 - p; d * (2063005541684154438330960 + d * (60676633578945718774440 + d * (2379475826625322304880 + d * (104976874704058336980 + d * (4940088221367451152 + d * (242161187321933880 + d * (12209807764131120 + d * (628445987859690 + d * (32859920933840 + d * (1739642872968 + d * (93029030640 + d * (5016271260 + d * (272376720 + d * (14877720 + d * (816816 + d * 45045)))))))))))))))) (16 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 16 1 (by decide) (by decide)
      (fun p : ℕ => let d := 17 - p; d * (2063005541684154438330960 + d * (60676633578945718774440 + d * (2379475826625322304880 + d * (104976874704058336980 + d * (4940088221367451152 + d * (242161187321933880 + d * (12209807764131120 + d * (628445987859690 + d * (32859920933840 + d * (1739642872968 + d * (93029030640 + d * (5016271260 + d * (272376720 + d * (14877720 + d * (816816 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 17 - p; d * (2063005541684154438330960 + d * (60676633578945718774440 + d * (2379475826625322304880 + d * (104976874704058336980 + d * (4940088221367451152 + d * (242161187321933880 + d * (12209807764131120 + d * (628445987859690 + d * (32859920933840 + d * (1739642872968 + d * (93029030640 + d * (5016271260 + d * (272376720 + d * (14877720 + d * (816816 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 17 ^ (16 - (j + 1)) * (17 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 17 - p
    rw [← horner16_eq_z3v8 17 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 17 - p; d * (2063005541684154438330960 + d * (60676633578945718774440 + d * (2379475826625322304880 + d * (104976874704058336980 + d * (4940088221367451152 + d * (242161187321933880 + d * (12209807764131120 + d * (628445987859690 + d * (32859920933840 + d * (1739642872968 + d * (93029030640 + d * (5016271260 + d * (272376720 + d * (14877720 + d * (816816 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 17 ^ (16 - (j + 1)) * (17 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 16 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 16 1 = 0 := by decide +kernel
  have hC : ((Ico 16 17).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 17 1 (Nat.log2 17) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 17 1 (Nat.log2 17) = 2833213344056215988 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 17 1 (Nat.log2 17) = 2833213344056216121 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2833213344056215988 : ℝ) / (1000000000000000000 : ℝ) ≤ log (17 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (17 : ℝ) ≤ (2833213344056216121 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 16 1 17 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((2833213344056215988 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (17 : ℝ) ^ 16)
        - (0 : ℝ) * ((((1 : ℕ) : ℝ) / (17 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (17 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((2833213344056216121 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (17 : ℝ) ^ 16)
        + (0 : ℝ) * ((((1 : ℕ) : ℝ) / (17 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (17 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_15_z3v8 :
    (2.833213344056215 : ℝ) ≤
      ∑ p ∈ (Ico 17 18).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 17 18).filter Nat.Prime, log (p : ℝ)) ≤
      (2.833213344056217 : ℝ) := by
  let S : Finset ℕ := (Ico 17 18).filter Nat.Prime
  have hH : (∑ i ∈ range 1,
      if (wpm 17 1).testBit i then
        (fun p : ℕ => let d := 18 - p; d * (4862438825107633841111040 + d * (135067745141878717808640 + d * (5002509079328841400320 + d * (208437878305368391680 + d * (9263905702460817408 + d * (428884523262074880 + d * (20423072536289280 + d * (992788248291840 + d * (49026580162560 + d * (2451329008128 + d * (123804495360 + d * (6304858560 + d * (323326080 + d * (16679520 + d * (864864 + d * 45045)))))))))))))))) (17 + i)
      else 0) = 5002727231464841635625205 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 17 1 (by decide) (by decide)
      (fun p : ℕ => let d := 18 - p; d * (4862438825107633841111040 + d * (135067745141878717808640 + d * (5002509079328841400320 + d * (208437878305368391680 + d * (9263905702460817408 + d * (428884523262074880 + d * (20423072536289280 + d * (992788248291840 + d * (49026580162560 + d * (2451329008128 + d * (123804495360 + d * (6304858560 + d * (323326080 + d * (16679520 + d * (864864 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 18 - p; d * (4862438825107633841111040 + d * (135067745141878717808640 + d * (5002509079328841400320 + d * (208437878305368391680 + d * (9263905702460817408 + d * (428884523262074880 + d * (20423072536289280 + d * (992788248291840 + d * (49026580162560 + d * (2451329008128 + d * (123804495360 + d * (6304858560 + d * (323326080 + d * (16679520 + d * (864864 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 18 ^ (16 - (j + 1)) * (18 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 18 - p
    rw [← horner16_eq_z3v8 18 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 18 - p; d * (4862438825107633841111040 + d * (135067745141878717808640 + d * (5002509079328841400320 + d * (208437878305368391680 + d * (9263905702460817408 + d * (428884523262074880 + d * (20423072536289280 + d * (992788248291840 + d * (49026580162560 + d * (2451329008128 + d * (123804495360 + d * (6304858560 + d * (323326080 + d * (16679520 + d * (864864 + d * 45045)))))))))))))))) p) = 5002727231464841635625205 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 18 ^ (16 - (j + 1)) * (18 - p) ^ (j + 1)) = 5002727231464841635625205 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 17 1 (by decide) (by decide) (by decide)
  have hcount : windowCount 17 1 = 1 := by decide +kernel
  have hC : ((Ico 17 18).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 18 1 (Nat.log2 18) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 18 1 (Nat.log2 18) = 2890371757896164599 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 18 1 (Nat.log2 18) = 2890371757896164732 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2890371757896164599 : ℝ) / (1000000000000000000 : ℝ) ≤ log (18 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (18 : ℝ) ≤ (2890371757896164732 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 17 1 18 1 5002727231464841635625205
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (2.833213344056215 : ℝ) ≤
      (1 : ℝ) * ((2890371757896164599 : ℝ) / (1000000000000000000 : ℝ))
        - (5002727231464841635625205 : ℝ) / (720720 * (18 : ℝ) ^ 16)
        - (1 : ℝ) * ((((1 : ℕ) : ℝ) / (18 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (18 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((2890371757896164732 : ℝ) / (1000000000000000000 : ℝ))
        - (5002727231464841635625205 : ℝ) / (720720 * (18 : ℝ) ^ 16)
        + (1 : ℝ) * ((((1 : ℕ) : ℝ) / (18 : ℝ)) ^ 17 /
            (1 - (((1 : ℕ) : ℝ) / (18 : ℝ)))) ≤
      (2.833213344056217 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_16_z3v8 :
    (2.944438979166440 : ℝ) ≤
      ∑ p ∈ (Ico 18 20).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 18 20).filter Nat.Prime, log (p : ℝ)) ≤
      (2.944438979166441 : ℝ) := by
  let S : Finset ℕ := (Ico 18 20).filter Nat.Prime
  have hH : (∑ i ∈ range 2,
      if (wpm 18 2).testBit i then
        (fun p : ℕ => let d := 20 - p; d * (23616552960000000000000000 + d * (590413824000000000000000 + d * (19680460800000000000000 + d * (738017280000000000000 + d * (29520691200000000000 + d * (1230028800000000000 + d * (52715520000000000 + d * (2306304000000000 + d * (102502400000000 + d * (4612608000000 + d * (209664000000 + d * (9609600000 + d * (443520000 + d * (20592000 + d * (960960 + d * 45045)))))))))))))))) (18 + i)
      else 0) = 24227416067929158746718005 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 18 2 (by decide) (by decide)
      (fun p : ℕ => let d := 20 - p; d * (23616552960000000000000000 + d * (590413824000000000000000 + d * (19680460800000000000000 + d * (738017280000000000000 + d * (29520691200000000000 + d * (1230028800000000000 + d * (52715520000000000 + d * (2306304000000000 + d * (102502400000000 + d * (4612608000000 + d * (209664000000 + d * (9609600000 + d * (443520000 + d * (20592000 + d * (960960 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 20 - p; d * (23616552960000000000000000 + d * (590413824000000000000000 + d * (19680460800000000000000 + d * (738017280000000000000 + d * (29520691200000000000 + d * (1230028800000000000 + d * (52715520000000000 + d * (2306304000000000 + d * (102502400000000 + d * (4612608000000 + d * (209664000000 + d * (9609600000 + d * (443520000 + d * (20592000 + d * (960960 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 20 ^ (16 - (j + 1)) * (20 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 20 - p
    rw [← horner16_eq_z3v8 20 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 20 - p; d * (23616552960000000000000000 + d * (590413824000000000000000 + d * (19680460800000000000000 + d * (738017280000000000000 + d * (29520691200000000000 + d * (1230028800000000000 + d * (52715520000000000 + d * (2306304000000000 + d * (102502400000000 + d * (4612608000000 + d * (209664000000 + d * (9609600000 + d * (443520000 + d * (20592000 + d * (960960 + d * 45045)))))))))))))))) p) = 24227416067929158746718005 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 20 ^ (16 - (j + 1)) * (20 - p) ^ (j + 1)) = 24227416067929158746718005 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 18 2 (by decide) (by decide) (by decide)
  have hcount : windowCount 18 2 = 1 := by decide +kernel
  have hC : ((Ico 18 20).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 20 1 (Nat.log2 20) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 20 1 (Nat.log2 20) = 2995732273553990900 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 20 1 (Nat.log2 20) = 2995732273553991033 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (2995732273553990900 : ℝ) / (1000000000000000000 : ℝ) ≤ log (20 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (20 : ℝ) ≤ (2995732273553991033 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 18 2 20 1 24227416067929158746718005
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (2.944438979166440 : ℝ) ≤
      (1 : ℝ) * ((2995732273553990900 : ℝ) / (1000000000000000000 : ℝ))
        - (24227416067929158746718005 : ℝ) / (720720 * (20 : ℝ) ^ 16)
        - (1 : ℝ) * ((((2 : ℕ) : ℝ) / (20 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (20 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((2995732273553991033 : ℝ) / (1000000000000000000 : ℝ))
        - (24227416067929158746718005 : ℝ) / (720720 * (20 : ℝ) ^ 16)
        + (1 : ℝ) * ((((2 : ℕ) : ℝ) / (20 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (20 : ℝ)))) ≤
      (2.944438979166441 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_17_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 20 22).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 20 22).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 20 22).filter Nat.Prime
  have hH : (∑ i ∈ range 2,
      if (wpm 20 2).testBit i then
        (fun p : ℕ => let d := 22 - p; d * (98652202620067774094376960 + d * (2242095514092449411235840 + d * (67942288305831800340480 + d * (2316214374062447738880 + d * (84225977238634463232 + d * (3190377925705850880 + d * (124300438663864320 + d * (4943767446858240 + d * (199748179671040 + d * (8171516441088 + d * (337665968640 + d * (14069415360 + d * (590325120 + d * (24916320 + d * (1057056 + d * 45045)))))))))))))))) (20 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 20 2 (by decide) (by decide)
      (fun p : ℕ => let d := 22 - p; d * (98652202620067774094376960 + d * (2242095514092449411235840 + d * (67942288305831800340480 + d * (2316214374062447738880 + d * (84225977238634463232 + d * (3190377925705850880 + d * (124300438663864320 + d * (4943767446858240 + d * (199748179671040 + d * (8171516441088 + d * (337665968640 + d * (14069415360 + d * (590325120 + d * (24916320 + d * (1057056 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 22 - p; d * (98652202620067774094376960 + d * (2242095514092449411235840 + d * (67942288305831800340480 + d * (2316214374062447738880 + d * (84225977238634463232 + d * (3190377925705850880 + d * (124300438663864320 + d * (4943767446858240 + d * (199748179671040 + d * (8171516441088 + d * (337665968640 + d * (14069415360 + d * (590325120 + d * (24916320 + d * (1057056 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 22 ^ (16 - (j + 1)) * (22 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 22 - p
    rw [← horner16_eq_z3v8 22 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 22 - p; d * (98652202620067774094376960 + d * (2242095514092449411235840 + d * (67942288305831800340480 + d * (2316214374062447738880 + d * (84225977238634463232 + d * (3190377925705850880 + d * (124300438663864320 + d * (4943767446858240 + d * (199748179671040 + d * (8171516441088 + d * (337665968640 + d * (14069415360 + d * (590325120 + d * (24916320 + d * (1057056 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 22 ^ (16 - (j + 1)) * (22 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 20 2 (by decide) (by decide) (by decide)
  have hcount : windowCount 20 2 = 0 := by decide +kernel
  have hC : ((Ico 20 22).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 22 1 (Nat.log2 22) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 22 1 (Nat.log2 22) = 3091042453358315760 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 22 1 (Nat.log2 22) = 3091042453358315893 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3091042453358315760 : ℝ) / (1000000000000000000 : ℝ) ≤ log (22 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (22 : ℝ) ≤ (3091042453358315893 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 20 2 22 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((3091042453358315760 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (22 : ℝ) ^ 16)
        - (0 : ℝ) * ((((2 : ℕ) : ℝ) / (22 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (22 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((3091042453358315893 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (22 : ℝ) ^ 16)
        + (0 : ℝ) * ((((2 : ℕ) : ℝ) / (22 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (22 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_18_z3v8 :
    (3.135494215929149 : ℝ) ≤
      ∑ p ∈ (Ico 22 24).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 22 24).filter Nat.Prime, log (p : ℝ)) ≤
      (3.135494215929150 : ℝ) := by
  let S : Finset ℕ := (Ico 22 24).filter Nat.Prime
  have hH : (∑ i ∈ range 2,
      if (wpm 22 2).testBit i then
        (fun p : ℕ => let d := 24 - p; d * (363860740972081549966049280 + d * (7580432103585032290959360 + d * (210567558432917563637760 + d * (6580236201028673863680 + d * (219341206700955795456 + d * (7616014121560965120 + d * (272000504341463040 + d * (9916685054115840 + d * (367284631633920 + d * (13773173686272 + d * (521711124480 + d * (19926466560 + d * (766402560 + d * (29652480 + d * (1153152 + d * 45045)))))))))))))))) (22 + i)
      else 0) = 371658548109820140647014005 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 22 2 (by decide) (by decide)
      (fun p : ℕ => let d := 24 - p; d * (363860740972081549966049280 + d * (7580432103585032290959360 + d * (210567558432917563637760 + d * (6580236201028673863680 + d * (219341206700955795456 + d * (7616014121560965120 + d * (272000504341463040 + d * (9916685054115840 + d * (367284631633920 + d * (13773173686272 + d * (521711124480 + d * (19926466560 + d * (766402560 + d * (29652480 + d * (1153152 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 24 - p; d * (363860740972081549966049280 + d * (7580432103585032290959360 + d * (210567558432917563637760 + d * (6580236201028673863680 + d * (219341206700955795456 + d * (7616014121560965120 + d * (272000504341463040 + d * (9916685054115840 + d * (367284631633920 + d * (13773173686272 + d * (521711124480 + d * (19926466560 + d * (766402560 + d * (29652480 + d * (1153152 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 24 ^ (16 - (j + 1)) * (24 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 24 - p
    rw [← horner16_eq_z3v8 24 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 24 - p; d * (363860740972081549966049280 + d * (7580432103585032290959360 + d * (210567558432917563637760 + d * (6580236201028673863680 + d * (219341206700955795456 + d * (7616014121560965120 + d * (272000504341463040 + d * (9916685054115840 + d * (367284631633920 + d * (13773173686272 + d * (521711124480 + d * (19926466560 + d * (766402560 + d * (29652480 + d * (1153152 + d * 45045)))))))))))))))) p) = 371658548109820140647014005 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 24 ^ (16 - (j + 1)) * (24 - p) ^ (j + 1)) = 371658548109820140647014005 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 22 2 (by decide) (by decide) (by decide)
  have hcount : windowCount 22 2 = 1 := by decide +kernel
  have hC : ((Ico 22 24).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 24 1 (Nat.log2 24) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 24 1 (Nat.log2 24) = 3178053830347945524 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 24 1 (Nat.log2 24) = 3178053830347945655 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3178053830347945524 : ℝ) / (1000000000000000000 : ℝ) ≤ log (24 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (24 : ℝ) ≤ (3178053830347945655 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 22 2 24 1 371658548109820140647014005
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (3.135494215929149 : ℝ) ≤
      (1 : ℝ) * ((3178053830347945524 : ℝ) / (1000000000000000000 : ℝ))
        - (371658548109820140647014005 : ℝ) / (720720 * (24 : ℝ) ^ 16)
        - (1 : ℝ) * ((((2 : ℕ) : ℝ) / (24 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (24 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((3178053830347945655 : ℝ) / (1000000000000000000 : ℝ))
        - (371658548109820140647014005 : ℝ) / (720720 * (24 : ℝ) ^ 16)
        + (1 : ℝ) * ((((2 : ℕ) : ℝ) / (24 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (24 : ℝ)))) ≤
      (3.135494215929150 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_19_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 24 26).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 24 26).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 24 26).filter Nat.Prime
  have hH : (∑ i ∈ range 2,
      if (wpm 24 2).testBit i then
        (fun p : ℕ => let d := 26 - p; d * (1208834353172168388936990720 + d * (23246814484080161325711360 + d * (596072166258465675018240 + d * (17194389411301894471680 + d * (529058135732365983744 + d * (16956991529883525120 + d * (559021698787368960 + d * (18813230247651840 + d * (643187358894080 + d * (22264177807872 + d * (778467755520 + d * (27445978560 + d * (974413440 + d * (34800480 + d * (1249248 + d * 45045)))))))))))))))) (24 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 24 2 (by decide) (by decide)
      (fun p : ℕ => let d := 26 - p; d * (1208834353172168388936990720 + d * (23246814484080161325711360 + d * (596072166258465675018240 + d * (17194389411301894471680 + d * (529058135732365983744 + d * (16956991529883525120 + d * (559021698787368960 + d * (18813230247651840 + d * (643187358894080 + d * (22264177807872 + d * (778467755520 + d * (27445978560 + d * (974413440 + d * (34800480 + d * (1249248 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 26 - p; d * (1208834353172168388936990720 + d * (23246814484080161325711360 + d * (596072166258465675018240 + d * (17194389411301894471680 + d * (529058135732365983744 + d * (16956991529883525120 + d * (559021698787368960 + d * (18813230247651840 + d * (643187358894080 + d * (22264177807872 + d * (778467755520 + d * (27445978560 + d * (974413440 + d * (34800480 + d * (1249248 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 26 ^ (16 - (j + 1)) * (26 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 26 - p
    rw [← horner16_eq_z3v8 26 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 26 - p; d * (1208834353172168388936990720 + d * (23246814484080161325711360 + d * (596072166258465675018240 + d * (17194389411301894471680 + d * (529058135732365983744 + d * (16956991529883525120 + d * (559021698787368960 + d * (18813230247651840 + d * (643187358894080 + d * (22264177807872 + d * (778467755520 + d * (27445978560 + d * (974413440 + d * (34800480 + d * (1249248 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 26 ^ (16 - (j + 1)) * (26 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 24 2 (by decide) (by decide) (by decide)
  have hcount : windowCount 24 2 = 0 := by decide +kernel
  have hC : ((Ico 24 26).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 26 1 (Nat.log2 26) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 26 1 (Nat.log2 26) = 3258096538021481949 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 26 1 (Nat.log2 26) = 3258096538021482082 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3258096538021481949 : ℝ) / (1000000000000000000 : ℝ) ≤ log (26 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (26 : ℝ) ≤ (3258096538021482082 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 24 2 26 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((3258096538021481949 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (26 : ℝ) ^ 16)
        - (0 : ℝ) * ((((2 : ℕ) : ℝ) / (26 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (26 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((3258096538021482082 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (26 : ℝ) ^ 16)
        + (0 : ℝ) * ((((2 : ℕ) : ℝ) / (26 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (26 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_20_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 26 28).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 26 28).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 26 28).filter Nat.Prime
  have hH : (∑ i ∈ range 2,
      if (wpm 26 2).testBit i then
        (fun p : ℕ => let d := 28 - p; d * (3673982167627413129831383040 + d * (65606824421918091604131840 + d * (1562067248140906942955520 + d * (41841087003774293114880 + d * (1195459628679265517568 + d * (35579155615454330880 + d * (1089157824962887680 + d * (34036182030090240 + d * (1080513715240960 + d * (34730797989888 + d * (1127623311360 + d * (36916239360 + d * (1217018880 + d * (40360320 + d * (1345344 + d * 45045)))))))))))))))) (26 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 26 2 (by decide) (by decide)
      (fun p : ℕ => let d := 28 - p; d * (3673982167627413129831383040 + d * (65606824421918091604131840 + d * (1562067248140906942955520 + d * (41841087003774293114880 + d * (1195459628679265517568 + d * (35579155615454330880 + d * (1089157824962887680 + d * (34036182030090240 + d * (1080513715240960 + d * (34730797989888 + d * (1127623311360 + d * (36916239360 + d * (1217018880 + d * (40360320 + d * (1345344 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 28 - p; d * (3673982167627413129831383040 + d * (65606824421918091604131840 + d * (1562067248140906942955520 + d * (41841087003774293114880 + d * (1195459628679265517568 + d * (35579155615454330880 + d * (1089157824962887680 + d * (34036182030090240 + d * (1080513715240960 + d * (34730797989888 + d * (1127623311360 + d * (36916239360 + d * (1217018880 + d * (40360320 + d * (1345344 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 28 ^ (16 - (j + 1)) * (28 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 28 - p
    rw [← horner16_eq_z3v8 28 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 28 - p; d * (3673982167627413129831383040 + d * (65606824421918091604131840 + d * (1562067248140906942955520 + d * (41841087003774293114880 + d * (1195459628679265517568 + d * (35579155615454330880 + d * (1089157824962887680 + d * (34036182030090240 + d * (1080513715240960 + d * (34730797989888 + d * (1127623311360 + d * (36916239360 + d * (1217018880 + d * (40360320 + d * (1345344 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 28 ^ (16 - (j + 1)) * (28 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 26 2 (by decide) (by decide) (by decide)
  have hcount : windowCount 26 2 = 0 := by decide +kernel
  have hC : ((Ico 26 28).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 28 1 (Nat.log2 28) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 28 1 (Nat.log2 28) = 3332204510175203826 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 28 1 (Nat.log2 28) = 3332204510175203959 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3332204510175203826 : ℝ) / (1000000000000000000 : ℝ) ≤ log (28 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (28 : ℝ) ≤ (3332204510175203959 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 26 2 28 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((3332204510175203826 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (28 : ℝ) ^ 16)
        - (0 : ℝ) * ((((2 : ℕ) : ℝ) / (28 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (28 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((3332204510175203959 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (28 : ℝ) ^ 16)
        + (0 : ℝ) * ((((2 : ℕ) : ℝ) / (28 : ℝ)) ^ 17 /
            (1 - (((2 : ℕ) : ℝ) / (28 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_21_z3v8 :
    (3.367295829986473 : ℝ) ≤
      ∑ p ∈ (Ico 28 31).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 28 31).filter Nat.Prime, log (p : ℝ)) ≤
      (3.367295829986475 : ℝ) := by
  let S : Finset ℕ := (Ico 28 31).filter Nat.Prime
  have hH : (∑ i ∈ range 3,
      if (wpm 28 3).testBit i then
        (fun p : ℕ => let d := 31 - p; d * (16911883622762302043434284720 + d * (272772316496166161990875560 + d * (5866071322498197032061840 + d * (141921080383020895936980 + d * (3662479493755377959664 + d * (98453749832133816120 + d * (2722223497662686160 + d * (76836953563059690 + d * (2203210138008880 + d * (63964165297032 + d * (1875781973520 + d * (55466671260 + d * (1651613040 + d * (49472280 + d * (1489488 + d * 45045)))))))))))))))) (28 + i)
      else 0) = 34964179689071665968269036480 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 28 3 (by decide) (by decide)
      (fun p : ℕ => let d := 31 - p; d * (16911883622762302043434284720 + d * (272772316496166161990875560 + d * (5866071322498197032061840 + d * (141921080383020895936980 + d * (3662479493755377959664 + d * (98453749832133816120 + d * (2722223497662686160 + d * (76836953563059690 + d * (2203210138008880 + d * (63964165297032 + d * (1875781973520 + d * (55466671260 + d * (1651613040 + d * (49472280 + d * (1489488 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 31 - p; d * (16911883622762302043434284720 + d * (272772316496166161990875560 + d * (5866071322498197032061840 + d * (141921080383020895936980 + d * (3662479493755377959664 + d * (98453749832133816120 + d * (2722223497662686160 + d * (76836953563059690 + d * (2203210138008880 + d * (63964165297032 + d * (1875781973520 + d * (55466671260 + d * (1651613040 + d * (49472280 + d * (1489488 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 31 ^ (16 - (j + 1)) * (31 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 31 - p
    rw [← horner16_eq_z3v8 31 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 31 - p; d * (16911883622762302043434284720 + d * (272772316496166161990875560 + d * (5866071322498197032061840 + d * (141921080383020895936980 + d * (3662479493755377959664 + d * (98453749832133816120 + d * (2722223497662686160 + d * (76836953563059690 + d * (2203210138008880 + d * (63964165297032 + d * (1875781973520 + d * (55466671260 + d * (1651613040 + d * (49472280 + d * (1489488 + d * 45045)))))))))))))))) p) = 34964179689071665968269036480 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 31 ^ (16 - (j + 1)) * (31 - p) ^ (j + 1)) = 34964179689071665968269036480 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 28 3 (by decide) (by decide) (by decide)
  have hcount : windowCount 28 3 = 1 := by decide +kernel
  have hC : ((Ico 28 31).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 31 1 (Nat.log2 31) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 31 1 (Nat.log2 31) = 3433987204485146144 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 31 1 (Nat.log2 31) = 3433987204485146279 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3433987204485146144 : ℝ) / (1000000000000000000 : ℝ) ≤ log (31 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (31 : ℝ) ≤ (3433987204485146279 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 28 3 31 1 34964179689071665968269036480
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (3.367295829986473 : ℝ) ≤
      (1 : ℝ) * ((3433987204485146144 : ℝ) / (1000000000000000000 : ℝ))
        - (34964179689071665968269036480 : ℝ) / (720720 * (31 : ℝ) ^ 16)
        - (1 : ℝ) * ((((3 : ℕ) : ℝ) / (31 : ℝ)) ^ 17 /
            (1 - (((3 : ℕ) : ℝ) / (31 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((3433987204485146279 : ℝ) / (1000000000000000000 : ℝ))
        - (34964179689071665968269036480 : ℝ) / (720720 * (31 : ℝ) ^ 16)
        + (1 : ℝ) * ((((3 : ℕ) : ℝ) / (31 : ℝ)) ^ 17 /
            (1 - (((3 : ℕ) : ℝ) / (31 : ℝ)))) ≤
      (3.367295829986475 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_22_z3v8 :
    (3.433987204485146 : ℝ) ≤
      ∑ p ∈ (Ico 31 34).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 31 34).filter Nat.Prime, log (p : ℝ)) ≤
      (3.433987204485147 : ℝ) := by
  let S : Finset ℕ := (Ico 31 34).filter Nat.Prime
  have hH : (∑ i ∈ range 3,
      if (wpm 31 3).testBit i then
        (fun p : ℕ => let d := 34 - p; d * (67600565589906372635228897280 + d * (994125964557446656400424960 + d * (19492665971714640321576960 + d * (429985278787822948270080 + d * (10117300677360539959296 + d * (247973055817660293120 + d * (6251421575235133440 + d * (160882172892080640 + d * (4206069879531520 + d * (111337143869952 + d * (2976928980480 + d * (80260340160 + d * (2179013760 + d * (59510880 + d * (1633632 + d * 45045)))))))))))))))) (31 + i)
      else 0) = 212312615333319670021582716405 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 31 3 (by decide) (by decide)
      (fun p : ℕ => let d := 34 - p; d * (67600565589906372635228897280 + d * (994125964557446656400424960 + d * (19492665971714640321576960 + d * (429985278787822948270080 + d * (10117300677360539959296 + d * (247973055817660293120 + d * (6251421575235133440 + d * (160882172892080640 + d * (4206069879531520 + d * (111337143869952 + d * (2976928980480 + d * (80260340160 + d * (2179013760 + d * (59510880 + d * (1633632 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 34 - p; d * (67600565589906372635228897280 + d * (994125964557446656400424960 + d * (19492665971714640321576960 + d * (429985278787822948270080 + d * (10117300677360539959296 + d * (247973055817660293120 + d * (6251421575235133440 + d * (160882172892080640 + d * (4206069879531520 + d * (111337143869952 + d * (2976928980480 + d * (80260340160 + d * (2179013760 + d * (59510880 + d * (1633632 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 34 ^ (16 - (j + 1)) * (34 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 34 - p
    rw [← horner16_eq_z3v8 34 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 34 - p; d * (67600565589906372635228897280 + d * (994125964557446656400424960 + d * (19492665971714640321576960 + d * (429985278787822948270080 + d * (10117300677360539959296 + d * (247973055817660293120 + d * (6251421575235133440 + d * (160882172892080640 + d * (4206069879531520 + d * (111337143869952 + d * (2976928980480 + d * (80260340160 + d * (2179013760 + d * (59510880 + d * (1633632 + d * 45045)))))))))))))))) p) = 212312615333319670021582716405 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 34 ^ (16 - (j + 1)) * (34 - p) ^ (j + 1)) = 212312615333319670021582716405 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 31 3 (by decide) (by decide) (by decide)
  have hcount : windowCount 31 3 = 1 := by decide +kernel
  have hC : ((Ico 31 34).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 34 1 (Nat.log2 34) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 34 1 (Nat.log2 34) = 3526360524616161275 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 34 1 (Nat.log2 34) = 3526360524616161437 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3526360524616161275 : ℝ) / (1000000000000000000 : ℝ) ≤ log (34 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (34 : ℝ) ≤ (3526360524616161437 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 31 3 34 1 212312615333319670021582716405
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (3.433987204485146 : ℝ) ≤
      (1 : ℝ) * ((3526360524616161275 : ℝ) / (1000000000000000000 : ℝ))
        - (212312615333319670021582716405 : ℝ) / (720720 * (34 : ℝ) ^ 16)
        - (1 : ℝ) * ((((3 : ℕ) : ℝ) / (34 : ℝ)) ^ 17 /
            (1 - (((3 : ℕ) : ℝ) / (34 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((3526360524616161437 : ℝ) / (1000000000000000000 : ℝ))
        - (212312615333319670021582716405 : ℝ) / (720720 * (34 : ℝ) ^ 16)
        + (1 : ℝ) * ((((3 : ℕ) : ℝ) / (34 : ℝ)) ^ 17 /
            (1 - (((3 : ℕ) : ℝ) / (34 : ℝ)))) ≤
      (3.433987204485147 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_23_z3v8 :
    (0.000000000000000 : ℝ) ≤
      ∑ p ∈ (Ico 34 37).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 34 37).filter Nat.Prime, log (p : ℝ)) ≤
      (0.000000000000000 : ℝ) := by
  let S : Finset ℕ := (Ico 34 37).filter Nat.Prime
  have hH : (∑ i ∈ range 3,
      if (wpm 34 3).testBit i then
        (fun p : ℕ => let d := 37 - p; d * (240321394238232328124818674960 + d * (3247586408624761190875928040 + d * (58515070425671372808575280 + d * (1186116292412257556930580 + d * (25645757673778541771472 + d * (577607154814832021880 + d * (13380860729301127920 + d * (316439274003742890 + d * (7602144720810640 + d * (184917033749448 + d * (4543416062640 + d * (112562109660 + d * (2808202320 + d * (70476120 + d * (1777776 + d * 45045)))))))))))))))) (34 + i)
      else 0) = 0 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 34 3 (by decide) (by decide)
      (fun p : ℕ => let d := 37 - p; d * (240321394238232328124818674960 + d * (3247586408624761190875928040 + d * (58515070425671372808575280 + d * (1186116292412257556930580 + d * (25645757673778541771472 + d * (577607154814832021880 + d * (13380860729301127920 + d * (316439274003742890 + d * (7602144720810640 + d * (184917033749448 + d * (4543416062640 + d * (112562109660 + d * (2808202320 + d * (70476120 + d * (1777776 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 37 - p; d * (240321394238232328124818674960 + d * (3247586408624761190875928040 + d * (58515070425671372808575280 + d * (1186116292412257556930580 + d * (25645757673778541771472 + d * (577607154814832021880 + d * (13380860729301127920 + d * (316439274003742890 + d * (7602144720810640 + d * (184917033749448 + d * (4543416062640 + d * (112562109660 + d * (2808202320 + d * (70476120 + d * (1777776 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 37 ^ (16 - (j + 1)) * (37 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 37 - p
    rw [← horner16_eq_z3v8 37 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 37 - p; d * (240321394238232328124818674960 + d * (3247586408624761190875928040 + d * (58515070425671372808575280 + d * (1186116292412257556930580 + d * (25645757673778541771472 + d * (577607154814832021880 + d * (13380860729301127920 + d * (316439274003742890 + d * (7602144720810640 + d * (184917033749448 + d * (4543416062640 + d * (112562109660 + d * (2808202320 + d * (70476120 + d * (1777776 + d * 45045)))))))))))))))) p) = 0 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 37 ^ (16 - (j + 1)) * (37 - p) ^ (j + 1)) = 0 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 34 3 (by decide) (by decide) (by decide)
  have hcount : windowCount 34 3 = 0 := by decide +kernel
  have hC : ((Ico 34 37).filter Nat.Prime).card = 0 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 37 1 (Nat.log2 37) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 37 1 (Nat.log2 37) = 3610917912644224327 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 37 1 (Nat.log2 37) = 3610917912644224489 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3610917912644224327 : ℝ) / (1000000000000000000 : ℝ) ≤ log (37 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (37 : ℝ) ≤ (3610917912644224489 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 34 3 37 0 0
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (0.000000000000000 : ℝ) ≤
      (0 : ℝ) * ((3610917912644224327 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (37 : ℝ) ^ 16)
        - (0 : ℝ) * ((((3 : ℕ) : ℝ) / (37 : ℝ)) ^ 17 /
            (1 - (((3 : ℕ) : ℝ) / (37 : ℝ)))) := by
    norm_num
  have hmainhi : (0 : ℝ) * ((3610917912644224489 : ℝ) / (1000000000000000000 : ℝ))
        - (0 : ℝ) / (720720 * (37 : ℝ) ^ 16)
        + (0 : ℝ) * ((((3 : ℕ) : ℝ) / (37 : ℝ)) ^ 17 /
            (1 - (((3 : ℕ) : ℝ) / (37 : ℝ)))) ≤
      (0.000000000000000 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_24_z3v8 :
    (3.610917912644224 : ℝ) ≤
      ∑ p ∈ (Ico 37 41).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 37 41).filter Nat.Prime, log (p : ℝ)) ≤
      (3.610917912644225 : ℝ) := by
  let S : Finset ℕ := (Ico 37 41).filter Nat.Prime
  have hH : (∑ i ∈ range 4,
      if (wpm 37 4).testBit i then
        (fun p : ℕ => let d := 41 - p; d * (1120790457580701203135632512720 + d * (13668176311959770769946737960 + d * (222246769300158874308077040 + d * (4065489682319979408074580 + d * (79326627947706915279504 + d * (1612329836335506408120 + d * (33707243965202224560 + d * (719361913891510890 + d * (15595922252390480 + d * (342349512857352 + d * (7590898289520 + d * (169715205660 + d * (3820980240 + d * (86537880 + d * (1969968 + d * 45045)))))))))))))))) (37 + i)
      else 0) = 4717205648363985593958777798080 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 37 4 (by decide) (by decide)
      (fun p : ℕ => let d := 41 - p; d * (1120790457580701203135632512720 + d * (13668176311959770769946737960 + d * (222246769300158874308077040 + d * (4065489682319979408074580 + d * (79326627947706915279504 + d * (1612329836335506408120 + d * (33707243965202224560 + d * (719361913891510890 + d * (15595922252390480 + d * (342349512857352 + d * (7590898289520 + d * (169715205660 + d * (3820980240 + d * (86537880 + d * (1969968 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 41 - p; d * (1120790457580701203135632512720 + d * (13668176311959770769946737960 + d * (222246769300158874308077040 + d * (4065489682319979408074580 + d * (79326627947706915279504 + d * (1612329836335506408120 + d * (33707243965202224560 + d * (719361913891510890 + d * (15595922252390480 + d * (342349512857352 + d * (7590898289520 + d * (169715205660 + d * (3820980240 + d * (86537880 + d * (1969968 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 41 ^ (16 - (j + 1)) * (41 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 41 - p
    rw [← horner16_eq_z3v8 41 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 41 - p; d * (1120790457580701203135632512720 + d * (13668176311959770769946737960 + d * (222246769300158874308077040 + d * (4065489682319979408074580 + d * (79326627947706915279504 + d * (1612329836335506408120 + d * (33707243965202224560 + d * (719361913891510890 + d * (15595922252390480 + d * (342349512857352 + d * (7590898289520 + d * (169715205660 + d * (3820980240 + d * (86537880 + d * (1969968 + d * 45045)))))))))))))))) p) = 4717205648363985593958777798080 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 41 ^ (16 - (j + 1)) * (41 - p) ^ (j + 1)) = 4717205648363985593958777798080 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 37 4 (by decide) (by decide) (by decide)
  have hcount : windowCount 37 4 = 1 := by decide +kernel
  have hC : ((Ico 37 41).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 41 1 (Nat.log2 41) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 41 1 (Nat.log2 41) = 3713572066704307687 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 41 1 (Nat.log2 41) = 3713572066704307849 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3713572066704307687 : ℝ) / (1000000000000000000 : ℝ) ≤ log (41 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (41 : ℝ) ≤ (3713572066704307849 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 37 4 41 1 4717205648363985593958777798080
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (3.610917912644224 : ℝ) ≤
      (1 : ℝ) * ((3713572066704307687 : ℝ) / (1000000000000000000 : ℝ))
        - (4717205648363985593958777798080 : ℝ) / (720720 * (41 : ℝ) ^ 16)
        - (1 : ℝ) * ((((4 : ℕ) : ℝ) / (41 : ℝ)) ^ 17 /
            (1 - (((4 : ℕ) : ℝ) / (41 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((3713572066704307849 : ℝ) / (1000000000000000000 : ℝ))
        - (4717205648363985593958777798080 : ℝ) / (720720 * (41 : ℝ) ^ 16)
        + (1 : ℝ) * ((((4 : ℕ) : ℝ) / (41 : ℝ)) ^ 17 /
            (1 - (((4 : ℕ) : ℝ) / (41 : ℝ)))) ≤
      (3.610917912644225 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_25_z3v8 :
    (7.474772182397869 : ℝ) ≤
      ∑ p ∈ (Ico 41 45).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 41 45).filter Nat.Prime, log (p : ℝ)) ≤
      (7.474772182397871 : ℝ) := by
  let S : Finset ℕ := (Ico 41 45).filter Nat.Prime
  have hH : (∑ i ∈ range 4,
      if (wpm 41 4).testBit i then
        (fun p : ℕ => let d := 45 - p; d * (4528499045509504006347656250000 + d * (50316656061216711181640625000 + d * (745431941647654980468750000 + d * (12423865694127583007812500 + d * (220868723451157031250000 + d * (4090161545391796875000 + d * (77907838959843750000 + d * (1514874646441406250 + d * (29923449806250000 + d * (598468996125000 + d * (12090282750000 + d * (246283537500 + d * (5051970000 + d * (104247000 + d * (2162160 + d * 45045)))))))))))))))) (41 + i)
      else 0) = 28234629432616619325723194756160 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 41 4 (by decide) (by decide)
      (fun p : ℕ => let d := 45 - p; d * (4528499045509504006347656250000 + d * (50316656061216711181640625000 + d * (745431941647654980468750000 + d * (12423865694127583007812500 + d * (220868723451157031250000 + d * (4090161545391796875000 + d * (77907838959843750000 + d * (1514874646441406250 + d * (29923449806250000 + d * (598468996125000 + d * (12090282750000 + d * (246283537500 + d * (5051970000 + d * (104247000 + d * (2162160 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 45 - p; d * (4528499045509504006347656250000 + d * (50316656061216711181640625000 + d * (745431941647654980468750000 + d * (12423865694127583007812500 + d * (220868723451157031250000 + d * (4090161545391796875000 + d * (77907838959843750000 + d * (1514874646441406250 + d * (29923449806250000 + d * (598468996125000 + d * (12090282750000 + d * (246283537500 + d * (5051970000 + d * (104247000 + d * (2162160 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 45 ^ (16 - (j + 1)) * (45 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 45 - p
    rw [← horner16_eq_z3v8 45 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 45 - p; d * (4528499045509504006347656250000 + d * (50316656061216711181640625000 + d * (745431941647654980468750000 + d * (12423865694127583007812500 + d * (220868723451157031250000 + d * (4090161545391796875000 + d * (77907838959843750000 + d * (1514874646441406250 + d * (29923449806250000 + d * (598468996125000 + d * (12090282750000 + d * (246283537500 + d * (5051970000 + d * (104247000 + d * (2162160 + d * 45045)))))))))))))))) p) = 28234629432616619325723194756160 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 45 ^ (16 - (j + 1)) * (45 - p) ^ (j + 1)) = 28234629432616619325723194756160 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 41 4 (by decide) (by decide) (by decide)
  have hcount : windowCount 41 4 = 2 := by decide +kernel
  have hC : ((Ico 41 45).filter Nat.Prime).card = 2 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 45 1 (Nat.log2 45) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 45 1 (Nat.log2 45) = 3806662489770319639 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 45 1 (Nat.log2 45) = 3806662489770319801 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3806662489770319639 : ℝ) / (1000000000000000000 : ℝ) ≤ log (45 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (45 : ℝ) ≤ (3806662489770319801 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 41 4 45 2 28234629432616619325723194756160
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (7.474772182397869 : ℝ) ≤
      (2 : ℝ) * ((3806662489770319639 : ℝ) / (1000000000000000000 : ℝ))
        - (28234629432616619325723194756160 : ℝ) / (720720 * (45 : ℝ) ^ 16)
        - (2 : ℝ) * ((((4 : ℕ) : ℝ) / (45 : ℝ)) ^ 17 /
            (1 - (((4 : ℕ) : ℝ) / (45 : ℝ)))) := by
    norm_num
  have hmainhi : (2 : ℝ) * ((3806662489770319801 : ℝ) / (1000000000000000000 : ℝ))
        - (28234629432616619325723194756160 : ℝ) / (720720 * (45 : ℝ) ^ 16)
        + (2 : ℝ) * ((((4 : ℕ) : ℝ) / (45 : ℝ)) ^ 17 /
            (1 - (((4 : ℕ) : ℝ) / (45 : ℝ)))) ≤
      (7.474772182397871 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_26_z3v8 :
    (3.850147601710058 : ℝ) ≤
      ∑ p ∈ (Ico 45 50).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 45 50).filter Nat.Prime, log (p : ℝ)) ≤
      (3.850147601710059 : ℝ) := by
  let S : Finset ℕ := (Ico 45 50).filter Nat.Prime
  have hH : (∑ i ∈ range 5,
      if (wpm 45 5).testBit i then
        (fun p : ℕ => let d := 50 - p; d * (21994628906250000000000000000000 + d * (219946289062500000000000000000 + d * (2932617187500000000000000000 + d * (43989257812500000000000000 + d * (703828125000000000000000 + d * (11730468750000000000000 + d * (201093750000000000000 + d * (3519140625000000000 + d * (62562500000000000 + d * (1126125000000000 + d * (20475000000000 + d * (375375000000 + d * (6930000000 + d * (128700000 + d * (2402400 + d * 45045)))))))))))))))) (45 + i)
      else 0) = 68046327160186771658377729024245 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 45 5 (by decide) (by decide)
      (fun p : ℕ => let d := 50 - p; d * (21994628906250000000000000000000 + d * (219946289062500000000000000000 + d * (2932617187500000000000000000 + d * (43989257812500000000000000 + d * (703828125000000000000000 + d * (11730468750000000000000 + d * (201093750000000000000 + d * (3519140625000000000 + d * (62562500000000000 + d * (1126125000000000 + d * (20475000000000 + d * (375375000000 + d * (6930000000 + d * (128700000 + d * (2402400 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 50 - p; d * (21994628906250000000000000000000 + d * (219946289062500000000000000000 + d * (2932617187500000000000000000 + d * (43989257812500000000000000 + d * (703828125000000000000000 + d * (11730468750000000000000 + d * (201093750000000000000 + d * (3519140625000000000 + d * (62562500000000000 + d * (1126125000000000 + d * (20475000000000 + d * (375375000000 + d * (6930000000 + d * (128700000 + d * (2402400 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 50 ^ (16 - (j + 1)) * (50 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 50 - p
    rw [← horner16_eq_z3v8 50 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 50 - p; d * (21994628906250000000000000000000 + d * (219946289062500000000000000000 + d * (2932617187500000000000000000 + d * (43989257812500000000000000 + d * (703828125000000000000000 + d * (11730468750000000000000 + d * (201093750000000000000 + d * (3519140625000000000 + d * (62562500000000000 + d * (1126125000000000 + d * (20475000000000 + d * (375375000000 + d * (6930000000 + d * (128700000 + d * (2402400 + d * 45045)))))))))))))))) p) = 68046327160186771658377729024245 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 50 ^ (16 - (j + 1)) * (50 - p) ^ (j + 1)) = 68046327160186771658377729024245 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 45 5 (by decide) (by decide) (by decide)
  have hcount : windowCount 45 5 = 1 := by decide +kernel
  have hC : ((Ico 45 50).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 50 1 (Nat.log2 50) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 50 1 (Nat.log2 50) = 3912023005428145940 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 50 1 (Nat.log2 50) = 3912023005428146102 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (3912023005428145940 : ℝ) / (1000000000000000000 : ℝ) ≤ log (50 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (50 : ℝ) ≤ (3912023005428146102 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 45 5 50 1 68046327160186771658377729024245
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (3.850147601710058 : ℝ) ≤
      (1 : ℝ) * ((3912023005428145940 : ℝ) / (1000000000000000000 : ℝ))
        - (68046327160186771658377729024245 : ℝ) / (720720 * (50 : ℝ) ^ 16)
        - (1 : ℝ) * ((((5 : ℕ) : ℝ) / (50 : ℝ)) ^ 17 /
            (1 - (((5 : ℕ) : ℝ) / (50 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((3912023005428146102 : ℝ) / (1000000000000000000 : ℝ))
        - (68046327160186771658377729024245 : ℝ) / (720720 * (50 : ℝ) ^ 16)
        + (1 : ℝ) * ((((5 : ℕ) : ℝ) / (50 : ℝ)) ^ 17 /
            (1 - (((5 : ℕ) : ℝ) / (50 : ℝ)))) ≤
      (3.850147601710059 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_27_z3v8 :
    (3.970291913552121 : ℝ) ≤
      ∑ p ∈ (Ico 50 55).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 50 55).filter Nat.Prime, log (p : ℝ)) ≤
      (3.970291913552122 : ℝ) := by
  let S : Finset ℕ := (Ico 50 55).filter Nat.Prime
  have hH : (∑ i ∈ range 5,
      if (wpm 50 5).testBit i then
        (fun p : ℕ => let d := 55 - p; d * (91877023335609374655761718750000 + d * (835245666687357951416015625000 + d * (10124189899240702441406250000 + d * (138057134989645942382812500 + d * (2008103781667577343750000 + d * (30425814873751171875000 + d * (474168543487031250000 + d * (7543590464566406250 + d * (121916613568750000 + d * (1994999131125000 + d * (32975192250000 + d * (549586537500 + d * (9223830000 + d * (155727000 + d * (2642640 + d * 45045)))))))))))))))) (50 + i)
      else 0) = 187178298040584373127376125224640 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 50 5 (by decide) (by decide)
      (fun p : ℕ => let d := 55 - p; d * (91877023335609374655761718750000 + d * (835245666687357951416015625000 + d * (10124189899240702441406250000 + d * (138057134989645942382812500 + d * (2008103781667577343750000 + d * (30425814873751171875000 + d * (474168543487031250000 + d * (7543590464566406250 + d * (121916613568750000 + d * (1994999131125000 + d * (32975192250000 + d * (549586537500 + d * (9223830000 + d * (155727000 + d * (2642640 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 55 - p; d * (91877023335609374655761718750000 + d * (835245666687357951416015625000 + d * (10124189899240702441406250000 + d * (138057134989645942382812500 + d * (2008103781667577343750000 + d * (30425814873751171875000 + d * (474168543487031250000 + d * (7543590464566406250 + d * (121916613568750000 + d * (1994999131125000 + d * (32975192250000 + d * (549586537500 + d * (9223830000 + d * (155727000 + d * (2642640 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 55 ^ (16 - (j + 1)) * (55 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 55 - p
    rw [← horner16_eq_z3v8 55 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 55 - p; d * (91877023335609374655761718750000 + d * (835245666687357951416015625000 + d * (10124189899240702441406250000 + d * (138057134989645942382812500 + d * (2008103781667577343750000 + d * (30425814873751171875000 + d * (474168543487031250000 + d * (7543590464566406250 + d * (121916613568750000 + d * (1994999131125000 + d * (32975192250000 + d * (549586537500 + d * (9223830000 + d * (155727000 + d * (2642640 + d * 45045)))))))))))))))) p) = 187178298040584373127376125224640 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 55 ^ (16 - (j + 1)) * (55 - p) ^ (j + 1)) = 187178298040584373127376125224640 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 50 5 (by decide) (by decide) (by decide)
  have hcount : windowCount 50 5 = 1 := by decide +kernel
  have hC : ((Ico 50 55).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 55 1 (Nat.log2 55) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 55 1 (Nat.log2 55) = 4007333185232470799 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 55 1 (Nat.log2 55) = 4007333185232470961 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4007333185232470799 : ℝ) / (1000000000000000000 : ℝ) ≤ log (55 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (55 : ℝ) ≤ (4007333185232470961 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 50 5 55 1 187178298040584373127376125224640
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (3.970291913552121 : ℝ) ≤
      (1 : ℝ) * ((4007333185232470799 : ℝ) / (1000000000000000000 : ℝ))
        - (187178298040584373127376125224640 : ℝ) / (720720 * (55 : ℝ) ^ 16)
        - (1 : ℝ) * ((((5 : ℕ) : ℝ) / (55 : ℝ)) ^ 17 /
            (1 - (((5 : ℕ) : ℝ) / (55 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((4007333185232470961 : ℝ) / (1000000000000000000 : ℝ))
        - (187178298040584373127376125224640 : ℝ) / (720720 * (55 : ℝ) ^ 16)
        + (1 : ℝ) * ((((5 : ℕ) : ℝ) / (55 : ℝ)) ^ 17 /
            (1 - (((5 : ℕ) : ℝ) / (55 : ℝ)))) ≤
      (3.970291913552122 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_28_z3v8 :
    (4.077537443905719 : ℝ) ≤
      ∑ p ∈ (Ico 55 61).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 55 61).filter Nat.Prime, log (p : ℝ)) ≤
      (4.077537443905720 : ℝ) := by
  let S : Finset ℕ := (Ico 55 61).filter Nat.Prime
  have hH : (∑ i ∈ range 6,
      if (wpm 55 6).testBit i then
        (fun p : ℕ => let d := 61 - p; d * (434224275350094319828075747128720 + d * (3559215371722084588754719238760 + d * (38898528652700378019177259440 + d * (478260598188939074006277780 + d * (6272270140182807527951184 + d * (85686750548945458032120 + d * (1204029281718203157360 + d * (17270911827925045290 + d * (251670846308561680 + d * (3713176420945992 + d * (55337949641520 + d * (831581210460 + d * (12583826640 + d * (191557080 + d * (2930928 + d * 45045)))))))))))))))) (55 + i)
      else 0) = 883004458941136001141303621866880 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 55 6 (by decide) (by decide)
      (fun p : ℕ => let d := 61 - p; d * (434224275350094319828075747128720 + d * (3559215371722084588754719238760 + d * (38898528652700378019177259440 + d * (478260598188939074006277780 + d * (6272270140182807527951184 + d * (85686750548945458032120 + d * (1204029281718203157360 + d * (17270911827925045290 + d * (251670846308561680 + d * (3713176420945992 + d * (55337949641520 + d * (831581210460 + d * (12583826640 + d * (191557080 + d * (2930928 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 61 - p; d * (434224275350094319828075747128720 + d * (3559215371722084588754719238760 + d * (38898528652700378019177259440 + d * (478260598188939074006277780 + d * (6272270140182807527951184 + d * (85686750548945458032120 + d * (1204029281718203157360 + d * (17270911827925045290 + d * (251670846308561680 + d * (3713176420945992 + d * (55337949641520 + d * (831581210460 + d * (12583826640 + d * (191557080 + d * (2930928 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 61 ^ (16 - (j + 1)) * (61 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 61 - p
    rw [← horner16_eq_z3v8 61 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 61 - p; d * (434224275350094319828075747128720 + d * (3559215371722084588754719238760 + d * (38898528652700378019177259440 + d * (478260598188939074006277780 + d * (6272270140182807527951184 + d * (85686750548945458032120 + d * (1204029281718203157360 + d * (17270911827925045290 + d * (251670846308561680 + d * (3713176420945992 + d * (55337949641520 + d * (831581210460 + d * (12583826640 + d * (191557080 + d * (2930928 + d * 45045)))))))))))))))) p) = 883004458941136001141303621866880 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 61 ^ (16 - (j + 1)) * (61 - p) ^ (j + 1)) = 883004458941136001141303621866880 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 55 6 (by decide) (by decide) (by decide)
  have hcount : windowCount 55 6 = 1 := by decide +kernel
  have hC : ((Ico 55 61).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 61 1 (Nat.log2 61) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 61 1 (Nat.log2 61) = 4110873864173311128 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 61 1 (Nat.log2 61) = 4110873864173311291 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4110873864173311128 : ℝ) / (1000000000000000000 : ℝ) ≤ log (61 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (61 : ℝ) ≤ (4110873864173311291 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 55 6 61 1 883004458941136001141303621866880
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (4.077537443905719 : ℝ) ≤
      (1 : ℝ) * ((4110873864173311128 : ℝ) / (1000000000000000000 : ℝ))
        - (883004458941136001141303621866880 : ℝ) / (720720 * (61 : ℝ) ^ 16)
        - (1 : ℝ) * ((((6 : ℕ) : ℝ) / (61 : ℝ)) ^ 17 /
            (1 - (((6 : ℕ) : ℝ) / (61 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((4110873864173311291 : ℝ) / (1000000000000000000 : ℝ))
        - (883004458941136001141303621866880 : ℝ) / (720720 * (61 : ℝ) ^ 16)
        + (1 : ℝ) * ((((6 : ℕ) : ℝ) / (61 : ℝ)) ^ 17 /
            (1 - (((6 : ℕ) : ℝ) / (61 : ℝ)))) ≤
      (4.077537443905720 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_29_z3v8 :
    (4.110873864173311 : ℝ) ≤
      ∑ p ∈ (Ico 61 67).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 61 67).filter Nat.Prime, log (p : ℝ)) ≤
      (4.110873864173312 : ℝ) := by
  let S : Finset ℕ := (Ico 61 67).filter Nat.Prime
  have hH : (∑ i ∈ range 6,
      if (wpm 61 6).testBit i then
        (fun p : ℕ => let d := 67 - p; d * (1773734504400004395875738142990960 + d * (13236824659701525342356254798440 + d * (131709698106482839227425420880 + d * (1474362292236748200307000980 + d * (17604325877453709854411952 + d * (218959277082757585253880 + d * (2801184781442527743120 + d * (36582637071077787690 + d * (485341785354265840 + d * (6519516519684168 + d * (88460197010640 + d * (1210276327260 + d * (16674300720 + d * (231093720 + d * (3219216 + d * 45045)))))))))))))))) (61 + i)
      else 0) = 11149440740390622921877460987099136 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 61 6 (by decide) (by decide)
      (fun p : ℕ => let d := 67 - p; d * (1773734504400004395875738142990960 + d * (13236824659701525342356254798440 + d * (131709698106482839227425420880 + d * (1474362292236748200307000980 + d * (17604325877453709854411952 + d * (218959277082757585253880 + d * (2801184781442527743120 + d * (36582637071077787690 + d * (485341785354265840 + d * (6519516519684168 + d * (88460197010640 + d * (1210276327260 + d * (16674300720 + d * (231093720 + d * (3219216 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 67 - p; d * (1773734504400004395875738142990960 + d * (13236824659701525342356254798440 + d * (131709698106482839227425420880 + d * (1474362292236748200307000980 + d * (17604325877453709854411952 + d * (218959277082757585253880 + d * (2801184781442527743120 + d * (36582637071077787690 + d * (485341785354265840 + d * (6519516519684168 + d * (88460197010640 + d * (1210276327260 + d * (16674300720 + d * (231093720 + d * (3219216 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 67 ^ (16 - (j + 1)) * (67 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 67 - p
    rw [← horner16_eq_z3v8 67 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 67 - p; d * (1773734504400004395875738142990960 + d * (13236824659701525342356254798440 + d * (131709698106482839227425420880 + d * (1474362292236748200307000980 + d * (17604325877453709854411952 + d * (218959277082757585253880 + d * (2801184781442527743120 + d * (36582637071077787690 + d * (485341785354265840 + d * (6519516519684168 + d * (88460197010640 + d * (1210276327260 + d * (16674300720 + d * (231093720 + d * (3219216 + d * 45045)))))))))))))))) p) = 11149440740390622921877460987099136 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 67 ^ (16 - (j + 1)) * (67 - p) ^ (j + 1)) = 11149440740390622921877460987099136 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 61 6 (by decide) (by decide) (by decide)
  have hcount : windowCount 61 6 = 1 := by decide +kernel
  have hC : ((Ico 61 67).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 67 1 (Nat.log2 67) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 67 1 (Nat.log2 67) = 4204692619390965921 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 67 1 (Nat.log2 67) = 4204692619390966112 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4204692619390965921 : ℝ) / (1000000000000000000 : ℝ) ≤ log (67 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (67 : ℝ) ≤ (4204692619390966112 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 61 6 67 1 11149440740390622921877460987099136
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (4.110873864173311 : ℝ) ≤
      (1 : ℝ) * ((4204692619390965921 : ℝ) / (1000000000000000000 : ℝ))
        - (11149440740390622921877460987099136 : ℝ) / (720720 * (67 : ℝ) ^ 16)
        - (1 : ℝ) * ((((6 : ℕ) : ℝ) / (67 : ℝ)) ^ 17 /
            (1 - (((6 : ℕ) : ℝ) / (67 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((4204692619390966112 : ℝ) / (1000000000000000000 : ℝ))
        - (11149440740390622921877460987099136 : ℝ) / (720720 * (67 : ℝ) ^ 16)
        + (1 : ℝ) * ((((6 : ℕ) : ℝ) / (67 : ℝ)) ^ 17 /
            (1 - (((6 : ℕ) : ℝ) / (67 : ℝ)))) ≤
      (4.110873864173312 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_30_z3v8 :
    (12.757831937580672 : ℝ) ≤
      ∑ p ∈ (Ico 67 74).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 67 74).filter Nat.Prime, log (p : ℝ)) ≤
      (12.757831937580673 : ℝ) := by
  let S : Finset ℕ := (Ico 67 74).filter Nat.Prime
  have hH : (∑ i ∈ range 7,
      if (wpm 67 7).testBit i then
        (fun p : ℕ => let d := 74 - p; d * (7874851446398396927994058341089280 + d * (53208455718908087351311205007360 + d * (479355456927099886047848693760 + d * (4858332333720606953187655680 + d * (52522511715898453547974656 + d * (591469726530387990405120 + d * (6851000693402177495040 + d * (81008454144958179840 + d * (973074524263761920 + d * (11834690159964672 + d * (145389314004480 + d * (1800993754560 + d * (22465618560 + d * (281904480 + d * (3555552 + d * 45045)))))))))))))))) (67 + i)
      else 0) = 89953540658002148979031382747304991 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 67 7 (by decide) (by decide)
      (fun p : ℕ => let d := 74 - p; d * (7874851446398396927994058341089280 + d * (53208455718908087351311205007360 + d * (479355456927099886047848693760 + d * (4858332333720606953187655680 + d * (52522511715898453547974656 + d * (591469726530387990405120 + d * (6851000693402177495040 + d * (81008454144958179840 + d * (973074524263761920 + d * (11834690159964672 + d * (145389314004480 + d * (1800993754560 + d * (22465618560 + d * (281904480 + d * (3555552 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 74 - p; d * (7874851446398396927994058341089280 + d * (53208455718908087351311205007360 + d * (479355456927099886047848693760 + d * (4858332333720606953187655680 + d * (52522511715898453547974656 + d * (591469726530387990405120 + d * (6851000693402177495040 + d * (81008454144958179840 + d * (973074524263761920 + d * (11834690159964672 + d * (145389314004480 + d * (1800993754560 + d * (22465618560 + d * (281904480 + d * (3555552 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 74 ^ (16 - (j + 1)) * (74 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 74 - p
    rw [← horner16_eq_z3v8 74 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 74 - p; d * (7874851446398396927994058341089280 + d * (53208455718908087351311205007360 + d * (479355456927099886047848693760 + d * (4858332333720606953187655680 + d * (52522511715898453547974656 + d * (591469726530387990405120 + d * (6851000693402177495040 + d * (81008454144958179840 + d * (973074524263761920 + d * (11834690159964672 + d * (145389314004480 + d * (1800993754560 + d * (22465618560 + d * (281904480 + d * (3555552 + d * 45045)))))))))))))))) p) = 89953540658002148979031382747304991 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 74 ^ (16 - (j + 1)) * (74 - p) ^ (j + 1)) = 89953540658002148979031382747304991 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 67 7 (by decide) (by decide) (by decide)
  have hcount : windowCount 67 7 = 3 := by decide +kernel
  have hC : ((Ico 67 74).filter Nat.Prime).card = 3 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 74 1 (Nat.log2 74) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 74 1 (Nat.log2 74) = 4304065093204169614 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 74 1 (Nat.log2 74) = 4304065093204169805 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4304065093204169614 : ℝ) / (1000000000000000000 : ℝ) ≤ log (74 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (74 : ℝ) ≤ (4304065093204169805 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 67 7 74 3 89953540658002148979031382747304991
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (12.757831937580672 : ℝ) ≤
      (3 : ℝ) * ((4304065093204169614 : ℝ) / (1000000000000000000 : ℝ))
        - (89953540658002148979031382747304991 : ℝ) / (720720 * (74 : ℝ) ^ 16)
        - (3 : ℝ) * ((((7 : ℕ) : ℝ) / (74 : ℝ)) ^ 17 /
            (1 - (((7 : ℕ) : ℝ) / (74 : ℝ)))) := by
    norm_num
  have hmainhi : (3 : ℝ) * ((4304065093204169805 : ℝ) / (1000000000000000000 : ℝ))
        - (89953540658002148979031382747304991 : ℝ) / (720720 * (74 : ℝ) ^ 16)
        + (3 : ℝ) * ((((7 : ℕ) : ℝ) / (74 : ℝ)) ^ 17 /
            (1 - (((7 : ℕ) : ℝ) / (74 : ℝ)))) ≤
      (12.757831937580673 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_31_z3v8 :
    (4.369447852467021 : ℝ) ≤
      ∑ p ∈ (Ico 74 82).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 74 82).filter Nat.Prime, log (p : ℝ)) ≤
      (4.369447852467022 : ℝ) := by
  let S : Finset ℕ := (Ico 74 82).filter Nat.Prime
  have hH : (∑ i ∈ range 8,
      if (wpm 74 8).testBit i then
        (fun p : ℕ => let d := 82 - p; d * (36726061714004417024348406176808960 + d * (223939400695148884294807354736640 + d * (1820645534106901498331767111680 + d * (16652245738782635655473479680 + d * (162460934036903762492424192 + d * (1651025752407558561914880 + d * (17258108910183538974720 + d * (184156649956226787840 + d * (1996278048305981440 + d * (21910368822870528 + d * (242908745264640 + d * (2715443290560 + d * (30567841920 + d * (346151520 + d * (3939936 + d * 45045)))))))))))))))) (74 + i)
      else 0) = 112244186730192430255596158500534005 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 74 8 (by decide) (by decide)
      (fun p : ℕ => let d := 82 - p; d * (36726061714004417024348406176808960 + d * (223939400695148884294807354736640 + d * (1820645534106901498331767111680 + d * (16652245738782635655473479680 + d * (162460934036903762492424192 + d * (1651025752407558561914880 + d * (17258108910183538974720 + d * (184156649956226787840 + d * (1996278048305981440 + d * (21910368822870528 + d * (242908745264640 + d * (2715443290560 + d * (30567841920 + d * (346151520 + d * (3939936 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 82 - p; d * (36726061714004417024348406176808960 + d * (223939400695148884294807354736640 + d * (1820645534106901498331767111680 + d * (16652245738782635655473479680 + d * (162460934036903762492424192 + d * (1651025752407558561914880 + d * (17258108910183538974720 + d * (184156649956226787840 + d * (1996278048305981440 + d * (21910368822870528 + d * (242908745264640 + d * (2715443290560 + d * (30567841920 + d * (346151520 + d * (3939936 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 82 ^ (16 - (j + 1)) * (82 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 82 - p
    rw [← horner16_eq_z3v8 82 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 82 - p; d * (36726061714004417024348406176808960 + d * (223939400695148884294807354736640 + d * (1820645534106901498331767111680 + d * (16652245738782635655473479680 + d * (162460934036903762492424192 + d * (1651025752407558561914880 + d * (17258108910183538974720 + d * (184156649956226787840 + d * (1996278048305981440 + d * (21910368822870528 + d * (242908745264640 + d * (2715443290560 + d * (30567841920 + d * (346151520 + d * (3939936 + d * 45045)))))))))))))))) p) = 112244186730192430255596158500534005 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 82 ^ (16 - (j + 1)) * (82 - p) ^ (j + 1)) = 112244186730192430255596158500534005 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 74 8 (by decide) (by decide) (by decide)
  have hcount : windowCount 74 8 = 1 := by decide +kernel
  have hC : ((Ico 74 82).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 82 1 (Nat.log2 82) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 82 1 (Nat.log2 82) = 4406719247264252974 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 82 1 (Nat.log2 82) = 4406719247264253165 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4406719247264252974 : ℝ) / (1000000000000000000 : ℝ) ≤ log (82 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (82 : ℝ) ≤ (4406719247264253165 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 74 8 82 1 112244186730192430255596158500534005
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (4.369447852467021 : ℝ) ≤
      (1 : ℝ) * ((4406719247264252974 : ℝ) / (1000000000000000000 : ℝ))
        - (112244186730192430255596158500534005 : ℝ) / (720720 * (82 : ℝ) ^ 16)
        - (1 : ℝ) * ((((8 : ℕ) : ℝ) / (82 : ℝ)) ^ 17 /
            (1 - (((8 : ℕ) : ℝ) / (82 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((4406719247264253165 : ℝ) / (1000000000000000000 : ℝ))
        - (112244186730192430255596158500534005 : ℝ) / (720720 * (82 : ℝ) ^ 16)
        + (1 : ℝ) * ((((8 : ℕ) : ℝ) / (82 : ℝ)) ^ 17 /
            (1 - (((8 : ℕ) : ℝ) / (82 : ℝ)))) ≤
      (4.369447852467022 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_32_z3v8 :
    (8.907476977528737 : ℝ) ≤
      ∑ p ∈ (Ico 82 91).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 82 91).filter Nat.Prime, log (p : ℝ)) ≤
      (8.907476977528738 : ℝ) := by
  let S : Finset ℕ := (Ico 82 91).filter Nat.Prime
  have hH : (∑ i ∈ range 9,
      if (wpm 82 9).testBit i then
        (fun p : ℕ => let d := 91 - p; d * (175140852264923995618443400858452720 + d * (962312375081999975925513191529960 + d * (7049907509758241581871891513040 + d * (58103633322183309740702402580 + d * (510801172063149975742438704 + d * (4677666410834706737568120 + d * (44059652221363014796560 + d * (423650502128490526890 + d * (4138222243013338480 + d * (40927472733098952 + d * (408865861469520 + d * (4118612157660 + d * (41777976240 + d * (426305880 + d * (4372368 + d * 45045)))))))))))))))) (82 + i)
      else 0) = 1820768719116511486642817031019715776 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 82 9 (by decide) (by decide)
      (fun p : ℕ => let d := 91 - p; d * (175140852264923995618443400858452720 + d * (962312375081999975925513191529960 + d * (7049907509758241581871891513040 + d * (58103633322183309740702402580 + d * (510801172063149975742438704 + d * (4677666410834706737568120 + d * (44059652221363014796560 + d * (423650502128490526890 + d * (4138222243013338480 + d * (40927472733098952 + d * (408865861469520 + d * (4118612157660 + d * (41777976240 + d * (426305880 + d * (4372368 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 91 - p; d * (175140852264923995618443400858452720 + d * (962312375081999975925513191529960 + d * (7049907509758241581871891513040 + d * (58103633322183309740702402580 + d * (510801172063149975742438704 + d * (4677666410834706737568120 + d * (44059652221363014796560 + d * (423650502128490526890 + d * (4138222243013338480 + d * (40927472733098952 + d * (408865861469520 + d * (4118612157660 + d * (41777976240 + d * (426305880 + d * (4372368 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 91 ^ (16 - (j + 1)) * (91 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 91 - p
    rw [← horner16_eq_z3v8 91 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 91 - p; d * (175140852264923995618443400858452720 + d * (962312375081999975925513191529960 + d * (7049907509758241581871891513040 + d * (58103633322183309740702402580 + d * (510801172063149975742438704 + d * (4677666410834706737568120 + d * (44059652221363014796560 + d * (423650502128490526890 + d * (4138222243013338480 + d * (40927472733098952 + d * (408865861469520 + d * (4118612157660 + d * (41777976240 + d * (426305880 + d * (4372368 + d * 45045)))))))))))))))) p) = 1820768719116511486642817031019715776 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 91 ^ (16 - (j + 1)) * (91 - p) ^ (j + 1)) = 1820768719116511486642817031019715776 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 82 9 (by decide) (by decide) (by decide)
  have hcount : windowCount 82 9 = 2 := by decide +kernel
  have hC : ((Ico 82 91).filter Nat.Prime).card = 2 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 91 1 (Nat.log2 91) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 91 1 (Nat.log2 91) = 4510859506516849900 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 91 1 (Nat.log2 91) = 4510859506516850091 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4510859506516849900 : ℝ) / (1000000000000000000 : ℝ) ≤ log (91 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (91 : ℝ) ≤ (4510859506516850091 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 82 9 91 2 1820768719116511486642817031019715776
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (8.907476977528737 : ℝ) ≤
      (2 : ℝ) * ((4510859506516849900 : ℝ) / (1000000000000000000 : ℝ))
        - (1820768719116511486642817031019715776 : ℝ) / (720720 * (91 : ℝ) ^ 16)
        - (2 : ℝ) * ((((9 : ℕ) : ℝ) / (91 : ℝ)) ^ 17 /
            (1 - (((9 : ℕ) : ℝ) / (91 : ℝ)))) := by
    norm_num
  have hmainhi : (2 : ℝ) * ((4510859506516850091 : ℝ) / (1000000000000000000 : ℝ))
        - (1820768719116511486642817031019715776 : ℝ) / (720720 * (91 : ℝ) ^ 16)
        + (2 : ℝ) * ((((9 : ℕ) : ℝ) / (91 : ℝ)) ^ 17 /
            (1 - (((9 : ℕ) : ℝ) / (91 : ℝ)))) ≤
      (8.907476977528738 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_33_z3v8 :
    (4.574710978503382 : ℝ) ≤
      ∑ p ∈ (Ico 91 101).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 91 101).filter Nat.Prime, log (p : ℝ)) ≤
      (4.574710978503383 : ℝ) := by
  let S : Finset ℕ := (Ico 91 101).filter Nat.Prime
  have hH : (∑ i ∈ range 10,
      if (wpm 91 10).testBit i then
        (fun p : ℕ => let d := 101 - p; d * (836733545514265344265528565437800720 + d * (4142245274823095763690735472464360 + d * (27341552969129344974856339752240 + d * (203031333929178304268735196180 + d * (1608168981617253895197902544 + d * (13268720970439388574240120 + d * (112605835675581798366960 + d * (975545606100337362090 + d * (8585659899672936080 + d * (76505880294115272 + d * (688621784825520 + d * (6249867684060 + d * (57119887440 + d * (525147480 + d * (4852848 + d * 45045)))))))))))))))) (91 + i)
      else 0) = 3415013644890660595126082773726642880 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 91 10 (by decide) (by decide)
      (fun p : ℕ => let d := 101 - p; d * (836733545514265344265528565437800720 + d * (4142245274823095763690735472464360 + d * (27341552969129344974856339752240 + d * (203031333929178304268735196180 + d * (1608168981617253895197902544 + d * (13268720970439388574240120 + d * (112605835675581798366960 + d * (975545606100337362090 + d * (8585659899672936080 + d * (76505880294115272 + d * (688621784825520 + d * (6249867684060 + d * (57119887440 + d * (525147480 + d * (4852848 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 101 - p; d * (836733545514265344265528565437800720 + d * (4142245274823095763690735472464360 + d * (27341552969129344974856339752240 + d * (203031333929178304268735196180 + d * (1608168981617253895197902544 + d * (13268720970439388574240120 + d * (112605835675581798366960 + d * (975545606100337362090 + d * (8585659899672936080 + d * (76505880294115272 + d * (688621784825520 + d * (6249867684060 + d * (57119887440 + d * (525147480 + d * (4852848 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 101 ^ (16 - (j + 1)) * (101 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 101 - p
    rw [← horner16_eq_z3v8 101 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 101 - p; d * (836733545514265344265528565437800720 + d * (4142245274823095763690735472464360 + d * (27341552969129344974856339752240 + d * (203031333929178304268735196180 + d * (1608168981617253895197902544 + d * (13268720970439388574240120 + d * (112605835675581798366960 + d * (975545606100337362090 + d * (8585659899672936080 + d * (76505880294115272 + d * (688621784825520 + d * (6249867684060 + d * (57119887440 + d * (525147480 + d * (4852848 + d * 45045)))))))))))))))) p) = 3415013644890660595126082773726642880 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 101 ^ (16 - (j + 1)) * (101 - p) ^ (j + 1)) = 3415013644890660595126082773726642880 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 91 10 (by decide) (by decide) (by decide)
  have hcount : windowCount 91 10 = 1 := by decide +kernel
  have hC : ((Ico 91 101).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 101 1 (Nat.log2 101) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 101 1 (Nat.log2 101) = 4615120516841259309 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 101 1 (Nat.log2 101) = 4615120516841259500 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4615120516841259309 : ℝ) / (1000000000000000000 : ℝ) ≤ log (101 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (101 : ℝ) ≤ (4615120516841259500 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 91 10 101 1 3415013644890660595126082773726642880
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (4.574710978503382 : ℝ) ≤
      (1 : ℝ) * ((4615120516841259309 : ℝ) / (1000000000000000000 : ℝ))
        - (3415013644890660595126082773726642880 : ℝ) / (720720 * (101 : ℝ) ^ 16)
        - (1 : ℝ) * ((((10 : ℕ) : ℝ) / (101 : ℝ)) ^ 17 /
            (1 - (((10 : ℕ) : ℝ) / (101 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((4615120516841259500 : ℝ) / (1000000000000000000 : ℝ))
        - (3415013644890660595126082773726642880 : ℝ) / (720720 * (101 : ℝ) ^ 16)
        + (1 : ℝ) * ((((10 : ℕ) : ℝ) / (101 : ℝ)) ^ 17 /
            (1 - (((10 : ℕ) : ℝ) / (101 : ℝ)))) ≤
      (4.574710978503383 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_34_z3v8 :
    (18.614026221761944 : ℝ) ≤
      ∑ p ∈ (Ico 101 112).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 101 112).filter Nat.Prime, log (p : ℝ)) ≤
      (18.614026221761946 : ℝ) := by
  let S : Finset ℕ := (Ico 101 112).filter Nat.Prime
  have hH : (∑ i ∈ range 11,
      if (wpm 101 11).testBit i then
        (fun p : ℕ => let d := 112 - p; d * (3944908314011732326426698037812264960 + d * (17611197830409519314404901954519040 + d * (104828558514342376871457749729280 + d * (701976954337114130835654574080 + d * (5014121102407958077397532672 + d * (37307448678630640456826880 + d * (285516188867071227985920 + d * (2230595225523993968640 + d * (17703136710507888640 + d * (142257348566581248 + d * (1154686270832640 + d * (9450557276160 + d * (77889208320 + d * (645765120 + d * (5381376 + d * 45045)))))))))))))))) (101 + i)
      else 0) = 114862149768450867299311707342586593556 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 101 11 (by decide) (by decide)
      (fun p : ℕ => let d := 112 - p; d * (3944908314011732326426698037812264960 + d * (17611197830409519314404901954519040 + d * (104828558514342376871457749729280 + d * (701976954337114130835654574080 + d * (5014121102407958077397532672 + d * (37307448678630640456826880 + d * (285516188867071227985920 + d * (2230595225523993968640 + d * (17703136710507888640 + d * (142257348566581248 + d * (1154686270832640 + d * (9450557276160 + d * (77889208320 + d * (645765120 + d * (5381376 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 112 - p; d * (3944908314011732326426698037812264960 + d * (17611197830409519314404901954519040 + d * (104828558514342376871457749729280 + d * (701976954337114130835654574080 + d * (5014121102407958077397532672 + d * (37307448678630640456826880 + d * (285516188867071227985920 + d * (2230595225523993968640 + d * (17703136710507888640 + d * (142257348566581248 + d * (1154686270832640 + d * (9450557276160 + d * (77889208320 + d * (645765120 + d * (5381376 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 112 ^ (16 - (j + 1)) * (112 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 112 - p
    rw [← horner16_eq_z3v8 112 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 112 - p; d * (3944908314011732326426698037812264960 + d * (17611197830409519314404901954519040 + d * (104828558514342376871457749729280 + d * (701976954337114130835654574080 + d * (5014121102407958077397532672 + d * (37307448678630640456826880 + d * (285516188867071227985920 + d * (2230595225523993968640 + d * (17703136710507888640 + d * (142257348566581248 + d * (1154686270832640 + d * (9450557276160 + d * (77889208320 + d * (645765120 + d * (5381376 + d * 45045)))))))))))))))) p) = 114862149768450867299311707342586593556 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 112 ^ (16 - (j + 1)) * (112 - p) ^ (j + 1)) = 114862149768450867299311707342586593556 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 101 11 (by decide) (by decide) (by decide)
  have hcount : windowCount 101 11 = 4 := by decide +kernel
  have hC : ((Ico 101 112).filter Nat.Prime).card = 4 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 112 1 (Nat.log2 112) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 112 1 (Nat.log2 112) = 4718498871295094400 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 112 1 (Nat.log2 112) = 4718498871295094591 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4718498871295094400 : ℝ) / (1000000000000000000 : ℝ) ≤ log (112 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (112 : ℝ) ≤ (4718498871295094591 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 101 11 112 4 114862149768450867299311707342586593556
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (18.614026221761944 : ℝ) ≤
      (4 : ℝ) * ((4718498871295094400 : ℝ) / (1000000000000000000 : ℝ))
        - (114862149768450867299311707342586593556 : ℝ) / (720720 * (112 : ℝ) ^ 16)
        - (4 : ℝ) * ((((11 : ℕ) : ℝ) / (112 : ℝ)) ^ 17 /
            (1 - (((11 : ℕ) : ℝ) / (112 : ℝ)))) := by
    norm_num
  have hmainhi : (4 : ℝ) * ((4718498871295094591 : ℝ) / (1000000000000000000 : ℝ))
        - (114862149768450867299311707342586593556 : ℝ) / (720720 * (112 : ℝ) ^ 16)
        + (4 : ℝ) * ((((11 : ℕ) : ℝ) / (112 : ℝ)) ^ 17 /
            (1 - (((11 : ℕ) : ℝ) / (112 : ℝ)))) ≤
      (18.614026221761946 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_35_z3v8 :
    (4.727387818712340 : ℝ) ≤
      ∑ p ∈ (Ico 112 124).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 112 124).filter Nat.Prime, log (p : ℝ)) ≤
      (4.727387818712341 : ℝ) := by
  let S : Finset ℕ := (Ico 112 124).filter Nat.Prime
  have hH : (∑ i ∈ range 12,
      if (wpm 112 12).testBit i then
        (fun p : ℕ => let d := 124 - p; d * (18158996768380522114556056099388129280 + d * (73221761162824685945790548787855360 + d * (393665382595831644869841660149760 + d * (2381040620539304303648235847680 + d * (15361552390576156797730553856 + d * (103236239183979548371845120 + d * (713614556571287200727040 + d * (5035586588708679843840 + d * (36097394901137489920 + d * (261997221056643072 + d * (1920800740884480 + d * (14199467842560 + d * (105703234560 + d * (791556480 + d * (5957952 + d * 45045)))))))))))))))) (112 + i)
      else 0) = 209170298953776545871472256242855734005 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 112 12 (by decide) (by decide)
      (fun p : ℕ => let d := 124 - p; d * (18158996768380522114556056099388129280 + d * (73221761162824685945790548787855360 + d * (393665382595831644869841660149760 + d * (2381040620539304303648235847680 + d * (15361552390576156797730553856 + d * (103236239183979548371845120 + d * (713614556571287200727040 + d * (5035586588708679843840 + d * (36097394901137489920 + d * (261997221056643072 + d * (1920800740884480 + d * (14199467842560 + d * (105703234560 + d * (791556480 + d * (5957952 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 124 - p; d * (18158996768380522114556056099388129280 + d * (73221761162824685945790548787855360 + d * (393665382595831644869841660149760 + d * (2381040620539304303648235847680 + d * (15361552390576156797730553856 + d * (103236239183979548371845120 + d * (713614556571287200727040 + d * (5035586588708679843840 + d * (36097394901137489920 + d * (261997221056643072 + d * (1920800740884480 + d * (14199467842560 + d * (105703234560 + d * (791556480 + d * (5957952 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 124 ^ (16 - (j + 1)) * (124 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 124 - p
    rw [← horner16_eq_z3v8 124 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 124 - p; d * (18158996768380522114556056099388129280 + d * (73221761162824685945790548787855360 + d * (393665382595831644869841660149760 + d * (2381040620539304303648235847680 + d * (15361552390576156797730553856 + d * (103236239183979548371845120 + d * (713614556571287200727040 + d * (5035586588708679843840 + d * (36097394901137489920 + d * (261997221056643072 + d * (1920800740884480 + d * (14199467842560 + d * (105703234560 + d * (791556480 + d * (5957952 + d * 45045)))))))))))))))) p) = 209170298953776545871472256242855734005 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 124 ^ (16 - (j + 1)) * (124 - p) ^ (j + 1)) = 209170298953776545871472256242855734005 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 112 12 (by decide) (by decide) (by decide)
  have hcount : windowCount 112 12 = 1 := by decide +kernel
  have hC : ((Ico 112 124).filter Nat.Prime).card = 1 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 124 1 (Nat.log2 124) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 124 1 (Nat.log2 124) = 4820281565605036718 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 124 1 (Nat.log2 124) = 4820281565605036911 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4820281565605036718 : ℝ) / (1000000000000000000 : ℝ) ≤ log (124 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (124 : ℝ) ≤ (4820281565605036911 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 112 12 124 1 209170298953776545871472256242855734005
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (4.727387818712340 : ℝ) ≤
      (1 : ℝ) * ((4820281565605036718 : ℝ) / (1000000000000000000 : ℝ))
        - (209170298953776545871472256242855734005 : ℝ) / (720720 * (124 : ℝ) ^ 16)
        - (1 : ℝ) * ((((12 : ℕ) : ℝ) / (124 : ℝ)) ^ 17 /
            (1 - (((12 : ℕ) : ℝ) / (124 : ℝ)))) := by
    norm_num
  have hmainhi : (1 : ℝ) * ((4820281565605036911 : ℝ) / (1000000000000000000 : ℝ))
        - (209170298953776545871472256242855734005 : ℝ) / (720720 * (124 : ℝ) ^ 16)
        + (1 : ℝ) * ((((12 : ℕ) : ℝ) / (124 : ℝ)) ^ 17 /
            (1 - (((12 : ℕ) : ℝ) / (124 : ℝ)))) ≤
      (4.727387818712341 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_36_z3v8 :
    (9.719384409659742 : ℝ) ≤
      ∑ p ∈ (Ico 124 137).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 124 137).filter Nat.Prime, log (p : ℝ)) ≤
      (9.719384409659743 : ℝ) := by
  let S : Finset ℕ := (Ico 124 137).filter Nat.Prime
  have hH : (∑ i ∈ range 13,
      if (wpm 124 13).testBit i then
        (fun p : ℕ => let d := 137 - p; d * (81016799221237941544952429460334794960 + d * (295681748982620224616614706059616040 + d * (1438840627652653161151409761847280 + d * (7876864749923283728931075338580 + d * (45996290510500926884269053072 + d * (279782788993314640415261880 + d * (1750465833117714121471920 + d * (11179982510788320118890 + d * (72538410451181314640 + d * (476529703693891848 + d * (3162108186422640 + d * (21157658181660 + d * (142555810320 + d * (966228120 + d * (6582576 + d * 45045)))))))))))))))) (124 + i)
      else 0) = 1338325382011281728835781970139946133696 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 124 13 (by decide) (by decide)
      (fun p : ℕ => let d := 137 - p; d * (81016799221237941544952429460334794960 + d * (295681748982620224616614706059616040 + d * (1438840627652653161151409761847280 + d * (7876864749923283728931075338580 + d * (45996290510500926884269053072 + d * (279782788993314640415261880 + d * (1750465833117714121471920 + d * (11179982510788320118890 + d * (72538410451181314640 + d * (476529703693891848 + d * (3162108186422640 + d * (21157658181660 + d * (142555810320 + d * (966228120 + d * (6582576 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 137 - p; d * (81016799221237941544952429460334794960 + d * (295681748982620224616614706059616040 + d * (1438840627652653161151409761847280 + d * (7876864749923283728931075338580 + d * (45996290510500926884269053072 + d * (279782788993314640415261880 + d * (1750465833117714121471920 + d * (11179982510788320118890 + d * (72538410451181314640 + d * (476529703693891848 + d * (3162108186422640 + d * (21157658181660 + d * (142555810320 + d * (966228120 + d * (6582576 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 137 ^ (16 - (j + 1)) * (137 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 137 - p
    rw [← horner16_eq_z3v8 137 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 137 - p; d * (81016799221237941544952429460334794960 + d * (295681748982620224616614706059616040 + d * (1438840627652653161151409761847280 + d * (7876864749923283728931075338580 + d * (45996290510500926884269053072 + d * (279782788993314640415261880 + d * (1750465833117714121471920 + d * (11179982510788320118890 + d * (72538410451181314640 + d * (476529703693891848 + d * (3162108186422640 + d * (21157658181660 + d * (142555810320 + d * (966228120 + d * (6582576 + d * 45045)))))))))))))))) p) = 1338325382011281728835781970139946133696 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 137 ^ (16 - (j + 1)) * (137 - p) ^ (j + 1)) = 1338325382011281728835781970139946133696 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 124 13 (by decide) (by decide) (by decide)
  have hcount : windowCount 124 13 = 2 := by decide +kernel
  have hC : ((Ico 124 137).filter Nat.Prime).card = 2 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 137 1 (Nat.log2 137) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 137 1 (Nat.log2 137) = 4919980925828124755 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 137 1 (Nat.log2 137) = 4919980925828124975 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (4919980925828124755 : ℝ) / (1000000000000000000 : ℝ) ≤ log (137 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (137 : ℝ) ≤ (4919980925828124975 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 124 13 137 2 1338325382011281728835781970139946133696
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (9.719384409659742 : ℝ) ≤
      (2 : ℝ) * ((4919980925828124755 : ℝ) / (1000000000000000000 : ℝ))
        - (1338325382011281728835781970139946133696 : ℝ) / (720720 * (137 : ℝ) ^ 16)
        - (2 : ℝ) * ((((13 : ℕ) : ℝ) / (137 : ℝ)) ^ 17 /
            (1 - (((13 : ℕ) : ℝ) / (137 : ℝ)))) := by
    norm_num
  have hmainhi : (2 : ℝ) * ((4919980925828124975 : ℝ) / (1000000000000000000 : ℝ))
        - (1338325382011281728835781970139946133696 : ℝ) / (720720 * (137 : ℝ) ^ 16)
        + (2 : ℝ) * ((((13 : ℕ) : ℝ) / (137 : ℝ)) ^ 17 /
            (1 - (((13 : ℕ) : ℝ) / (137 : ℝ)))) ≤
      (9.719384409659743 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_37_z3v8 :
    (19.875681001719199 : ℝ) ≤
      ∑ p ∈ (Ico 137 152).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 137 152).filter Nat.Prime, log (p : ℝ)) ≤
      (19.875681001719201 : ℝ) := by
  let S : Finset ℕ := (Ico 137 152).filter Nat.Prime
  have hH : (∑ i ∈ range 15,
      if (wpm 137 15).testBit i then
        (fun p : ℕ => let d := 152 - p; d * (384964243609742519751299614901230632960 + d * (1266329748716258288655590838490890240 + d * (5554077845246746880068380870574080 + d * (27404989367993816842442668769280 + d * (144236786147335878118119309312 + d * (790771853877937928279162880 + d * (4459239777507168768491520 + d * (25669965824465609687040 + d * (150116759207401226240 + d * (888849232149086208 + d * (5316083924336640 + d * (32059716648960 + d * (194694635520 + d * (1189393920 + d * (7303296 + d * 45045)))))))))))))))) (137 + i)
      else 0) = 12863905269115162353781445830137663880276 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 137 15 (by decide) (by decide)
      (fun p : ℕ => let d := 152 - p; d * (384964243609742519751299614901230632960 + d * (1266329748716258288655590838490890240 + d * (5554077845246746880068380870574080 + d * (27404989367993816842442668769280 + d * (144236786147335878118119309312 + d * (790771853877937928279162880 + d * (4459239777507168768491520 + d * (25669965824465609687040 + d * (150116759207401226240 + d * (888849232149086208 + d * (5316083924336640 + d * (32059716648960 + d * (194694635520 + d * (1189393920 + d * (7303296 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 152 - p; d * (384964243609742519751299614901230632960 + d * (1266329748716258288655590838490890240 + d * (5554077845246746880068380870574080 + d * (27404989367993816842442668769280 + d * (144236786147335878118119309312 + d * (790771853877937928279162880 + d * (4459239777507168768491520 + d * (25669965824465609687040 + d * (150116759207401226240 + d * (888849232149086208 + d * (5316083924336640 + d * (32059716648960 + d * (194694635520 + d * (1189393920 + d * (7303296 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 152 ^ (16 - (j + 1)) * (152 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 152 - p
    rw [← horner16_eq_z3v8 152 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 152 - p; d * (384964243609742519751299614901230632960 + d * (1266329748716258288655590838490890240 + d * (5554077845246746880068380870574080 + d * (27404989367993816842442668769280 + d * (144236786147335878118119309312 + d * (790771853877937928279162880 + d * (4459239777507168768491520 + d * (25669965824465609687040 + d * (150116759207401226240 + d * (888849232149086208 + d * (5316083924336640 + d * (32059716648960 + d * (194694635520 + d * (1189393920 + d * (7303296 + d * 45045)))))))))))))))) p) = 12863905269115162353781445830137663880276 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 152 ^ (16 - (j + 1)) * (152 - p) ^ (j + 1)) = 12863905269115162353781445830137663880276 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 137 15 (by decide) (by decide) (by decide)
  have hcount : windowCount 137 15 = 4 := by decide +kernel
  have hC : ((Ico 137 152).filter Nat.Prime).card = 4 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 152 1 (Nat.log2 152) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 152 1 (Nat.log2 152) = 5023880520846276227 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 152 1 (Nat.log2 152) = 5023880520846276447 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (5023880520846276227 : ℝ) / (1000000000000000000 : ℝ) ≤ log (152 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (152 : ℝ) ≤ (5023880520846276447 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 137 15 152 4 12863905269115162353781445830137663880276
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (19.875681001719199 : ℝ) ≤
      (4 : ℝ) * ((5023880520846276227 : ℝ) / (1000000000000000000 : ℝ))
        - (12863905269115162353781445830137663880276 : ℝ) / (720720 * (152 : ℝ) ^ 16)
        - (4 : ℝ) * ((((15 : ℕ) : ℝ) / (152 : ℝ)) ^ 17 /
            (1 - (((15 : ℕ) : ℝ) / (152 : ℝ)))) := by
    norm_num
  have hmainhi : (4 : ℝ) * ((5023880520846276447 : ℝ) / (1000000000000000000 : ℝ))
        - (12863905269115162353781445830137663880276 : ℝ) / (720720 * (152 : ℝ) ^ 16)
        + (4 : ℝ) * ((((15 : ℕ) : ℝ) / (152 : ℝ)) ^ 17 /
            (1 - (((15 : ℕ) : ℝ) / (152 : ℝ)))) ≤
      (19.875681001719201 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_38_z3v8 :
    (15.267989818571824 : ℝ) ≤
      ∑ p ∈ (Ico 152 168).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 152 168).filter Nat.Prime, log (p : ℝ)) ≤
      (15.267989818571826 : ℝ) := by
  let S : Finset ℕ := (Ico 152 168).filter Nat.Prime
  have hH : (∑ i ∈ range 16,
      if (wpm 152 16).testBit i then
        (fun p : ℕ => let d := 168 - p; d * (1727451248818394288964548720143147991040 + d * (5141223954816649669537347381378416640 + d * (20401682360383530434672013418168320 + d * (91078939108855046583357202759680 + d * (433709233851690698015986679808 + d * (2151335485375449890952314880 + d * (10976201455997193321185280 + d * (57167715916652048547840 + d * (302474687389693378560 + d * (1620400111016214528 + d * (8768398869135360 + d * (47843446210560 + d * (262876078080 + d * (1452971520 + d * (8072064 + d * 45045)))))))))))))))) (152 + i)
      else 0) = 30153622182340799580692340543920901984735 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 152 16 (by decide) (by decide)
      (fun p : ℕ => let d := 168 - p; d * (1727451248818394288964548720143147991040 + d * (5141223954816649669537347381378416640 + d * (20401682360383530434672013418168320 + d * (91078939108855046583357202759680 + d * (433709233851690698015986679808 + d * (2151335485375449890952314880 + d * (10976201455997193321185280 + d * (57167715916652048547840 + d * (302474687389693378560 + d * (1620400111016214528 + d * (8768398869135360 + d * (47843446210560 + d * (262876078080 + d * (1452971520 + d * (8072064 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 168 - p; d * (1727451248818394288964548720143147991040 + d * (5141223954816649669537347381378416640 + d * (20401682360383530434672013418168320 + d * (91078939108855046583357202759680 + d * (433709233851690698015986679808 + d * (2151335485375449890952314880 + d * (10976201455997193321185280 + d * (57167715916652048547840 + d * (302474687389693378560 + d * (1620400111016214528 + d * (8768398869135360 + d * (47843446210560 + d * (262876078080 + d * (1452971520 + d * (8072064 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 168 ^ (16 - (j + 1)) * (168 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 168 - p
    rw [← horner16_eq_z3v8 168 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 168 - p; d * (1727451248818394288964548720143147991040 + d * (5141223954816649669537347381378416640 + d * (20401682360383530434672013418168320 + d * (91078939108855046583357202759680 + d * (433709233851690698015986679808 + d * (2151335485375449890952314880 + d * (10976201455997193321185280 + d * (57167715916652048547840 + d * (302474687389693378560 + d * (1620400111016214528 + d * (8768398869135360 + d * (47843446210560 + d * (262876078080 + d * (1452971520 + d * (8072064 + d * 45045)))))))))))))))) p) = 30153622182340799580692340543920901984735 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 168 ^ (16 - (j + 1)) * (168 - p) ^ (j + 1)) = 30153622182340799580692340543920901984735 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 152 16 (by decide) (by decide) (by decide)
  have hcount : windowCount 152 16 = 3 := by decide +kernel
  have hC : ((Ico 152 168).filter Nat.Prime).card = 3 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 168 1 (Nat.log2 168) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 168 1 (Nat.log2 168) = 5123963979403258763 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 168 1 (Nat.log2 168) = 5123963979403258983 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (5123963979403258763 : ℝ) / (1000000000000000000 : ℝ) ≤ log (168 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (168 : ℝ) ≤ (5123963979403258983 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 152 16 168 3 30153622182340799580692340543920901984735
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (15.267989818571824 : ℝ) ≤
      (3 : ℝ) * ((5123963979403258763 : ℝ) / (1000000000000000000 : ℝ))
        - (30153622182340799580692340543920901984735 : ℝ) / (720720 * (168 : ℝ) ^ 16)
        - (3 : ℝ) * ((((16 : ℕ) : ℝ) / (168 : ℝ)) ^ 17 /
            (1 - (((16 : ℕ) : ℝ) / (168 : ℝ)))) := by
    norm_num
  have hmainhi : (3 : ℝ) * ((5123963979403258983 : ℝ) / (1000000000000000000 : ℝ))
        - (30153622182340799580692340543920901984735 : ℝ) / (720720 * (168 : ℝ) ^ 16)
        + (3 : ℝ) * ((((16 : ℕ) : ℝ) / (168 : ℝ)) ^ 17 /
            (1 - (((16 : ℕ) : ℝ) / (168 : ℝ)))) ≤
      (15.267989818571826 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_39_z3v8 :
    (15.539174431604359 : ℝ) ≤
      ∑ p ∈ (Ico 168 186).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 168 186).filter Nat.Prime, log (p : ℝ)) ≤
      (15.539174431604360 : ℝ) := by
  let S : Finset ℕ := (Ico 168 186).filter Nat.Prime
  have hH : (∑ i ∈ range 18,
      if (wpm 168 18).testBit i then
        (fun p : ℕ => let d := 186 - p; d * (7951713740319599988806402443142792478720 + d * (21375574570751612873135490438555893760 + d * (76614962619181408147439033829949440 + d * (308931300883796000594512233185280 + d * (1328736777994821507933385949184 + d * (5953121765209773781063557120 + d * (27433740853501261663887360 + d * (129056576595772064279040 + d * (616757833193653831680 + d * (2984312096098324992 + d * (14586080626091520 + d * (71884805952960 + d * (356748416640 + d * (1781002080 + d * (8936928 + d * 45045)))))))))))))))) (168 + i)
      else 0) = 204201596439327052680465023930027096061471 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 168 18 (by decide) (by decide)
      (fun p : ℕ => let d := 186 - p; d * (7951713740319599988806402443142792478720 + d * (21375574570751612873135490438555893760 + d * (76614962619181408147439033829949440 + d * (308931300883796000594512233185280 + d * (1328736777994821507933385949184 + d * (5953121765209773781063557120 + d * (27433740853501261663887360 + d * (129056576595772064279040 + d * (616757833193653831680 + d * (2984312096098324992 + d * (14586080626091520 + d * (71884805952960 + d * (356748416640 + d * (1781002080 + d * (8936928 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 186 - p; d * (7951713740319599988806402443142792478720 + d * (21375574570751612873135490438555893760 + d * (76614962619181408147439033829949440 + d * (308931300883796000594512233185280 + d * (1328736777994821507933385949184 + d * (5953121765209773781063557120 + d * (27433740853501261663887360 + d * (129056576595772064279040 + d * (616757833193653831680 + d * (2984312096098324992 + d * (14586080626091520 + d * (71884805952960 + d * (356748416640 + d * (1781002080 + d * (8936928 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 186 ^ (16 - (j + 1)) * (186 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 186 - p
    rw [← horner16_eq_z3v8 186 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 186 - p; d * (7951713740319599988806402443142792478720 + d * (21375574570751612873135490438555893760 + d * (76614962619181408147439033829949440 + d * (308931300883796000594512233185280 + d * (1328736777994821507933385949184 + d * (5953121765209773781063557120 + d * (27433740853501261663887360 + d * (129056576595772064279040 + d * (616757833193653831680 + d * (2984312096098324992 + d * (14586080626091520 + d * (71884805952960 + d * (356748416640 + d * (1781002080 + d * (8936928 + d * 45045)))))))))))))))) p) = 204201596439327052680465023930027096061471 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 186 ^ (16 - (j + 1)) * (186 - p) ^ (j + 1)) = 204201596439327052680465023930027096061471 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 168 18 (by decide) (by decide) (by decide)
  have hcount : windowCount 168 18 = 3 := by decide +kernel
  have hC : ((Ico 168 186).filter Nat.Prime).card = 3 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 186 1 (Nat.log2 186) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 186 1 (Nat.log2 186) = 5225746673713201084 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 186 1 (Nat.log2 186) = 5225746673713201304 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (5225746673713201084 : ℝ) / (1000000000000000000 : ℝ) ≤ log (186 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (186 : ℝ) ≤ (5225746673713201304 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 168 18 186 3 204201596439327052680465023930027096061471
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (15.539174431604359 : ℝ) ≤
      (3 : ℝ) * ((5225746673713201084 : ℝ) / (1000000000000000000 : ℝ))
        - (204201596439327052680465023930027096061471 : ℝ) / (720720 * (186 : ℝ) ^ 16)
        - (3 : ℝ) * ((((18 : ℕ) : ℝ) / (186 : ℝ)) ^ 17 /
            (1 - (((18 : ℕ) : ℝ) / (186 : ℝ)))) := by
    norm_num
  have hmainhi : (3 : ℝ) * ((5225746673713201304 : ℝ) / (1000000000000000000 : ℝ))
        - (204201596439327052680465023930027096061471 : ℝ) / (720720 * (186 : ℝ) ^ 16)
        + (3 : ℝ) * ((((18 : ℕ) : ℝ) / (186 : ℝ)) ^ 17 /
            (1 - (((18 : ℕ) : ℝ) / (186 : ℝ)))) ≤
      (15.539174431604360 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_40_z3v8 :
    (21.091472170413995 : ℝ) ≤
      ∑ p ∈ (Ico 186 206).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 186 206).filter Nat.Prime, log (p : ℝ)) ≤
      (21.091472170413997 : ℝ) := by
  let S : Finset ℕ := (Ico 186 206).filter Nat.Prime
  have hH : (∑ i ∈ range 20,
      if (wpm 186 20).testBit i then
        (fun p : ℕ => let d := 206 - p; d * (36793820004106339892399041460921074974720 + d * (89305388359481407505822916167284162560 + d * (289014201810619441766417204424867840 + d * (1052236171640604763712683996692480 + d * (4086354064623707820243432996864 + d * (16530558513849950729140101120 + d * (68781796867614219400028160 + d * (292155690578458456189440 + d * (1260650229033261946880 + d * (5507695175388037632 + d * (24305803951403520 + d * (108156894605760 + d * (484646279040 + d * (2184605280 + d * (9897888 + d * 45045)))))))))))))))) (186 + i)
      else 0) = 1667742293170788566543277385766894776280596 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 186 20 (by decide) (by decide)
      (fun p : ℕ => let d := 206 - p; d * (36793820004106339892399041460921074974720 + d * (89305388359481407505822916167284162560 + d * (289014201810619441766417204424867840 + d * (1052236171640604763712683996692480 + d * (4086354064623707820243432996864 + d * (16530558513849950729140101120 + d * (68781796867614219400028160 + d * (292155690578458456189440 + d * (1260650229033261946880 + d * (5507695175388037632 + d * (24305803951403520 + d * (108156894605760 + d * (484646279040 + d * (2184605280 + d * (9897888 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 206 - p; d * (36793820004106339892399041460921074974720 + d * (89305388359481407505822916167284162560 + d * (289014201810619441766417204424867840 + d * (1052236171640604763712683996692480 + d * (4086354064623707820243432996864 + d * (16530558513849950729140101120 + d * (68781796867614219400028160 + d * (292155690578458456189440 + d * (1260650229033261946880 + d * (5507695175388037632 + d * (24305803951403520 + d * (108156894605760 + d * (484646279040 + d * (2184605280 + d * (9897888 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 206 ^ (16 - (j + 1)) * (206 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 206 - p
    rw [← horner16_eq_z3v8 206 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 206 - p; d * (36793820004106339892399041460921074974720 + d * (89305388359481407505822916167284162560 + d * (289014201810619441766417204424867840 + d * (1052236171640604763712683996692480 + d * (4086354064623707820243432996864 + d * (16530558513849950729140101120 + d * (68781796867614219400028160 + d * (292155690578458456189440 + d * (1260650229033261946880 + d * (5507695175388037632 + d * (24305803951403520 + d * (108156894605760 + d * (484646279040 + d * (2184605280 + d * (9897888 + d * 45045)))))))))))))))) p) = 1667742293170788566543277385766894776280596 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 206 ^ (16 - (j + 1)) * (206 - p) ^ (j + 1)) = 1667742293170788566543277385766894776280596 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 186 20 (by decide) (by decide) (by decide)
  have hcount : windowCount 186 20 = 4 := by decide +kernel
  have hC : ((Ico 186 206).filter Nat.Prime).card = 4 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 206 1 (Nat.log2 206) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 206 1 (Nat.log2 206) = 5327876168789580914 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 206 1 (Nat.log2 206) = 5327876168789581134 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (5327876168789580914 : ℝ) / (1000000000000000000 : ℝ) ≤ log (206 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (206 : ℝ) ≤ (5327876168789581134 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 186 20 206 4 1667742293170788566543277385766894776280596
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (21.091472170413995 : ℝ) ≤
      (4 : ℝ) * ((5327876168789580914 : ℝ) / (1000000000000000000 : ℝ))
        - (1667742293170788566543277385766894776280596 : ℝ) / (720720 * (206 : ℝ) ^ 16)
        - (4 : ℝ) * ((((20 : ℕ) : ℝ) / (206 : ℝ)) ^ 17 /
            (1 - (((20 : ℕ) : ℝ) / (206 : ℝ)))) := by
    norm_num
  have hmainhi : (4 : ℝ) * ((5327876168789581134 : ℝ) / (1000000000000000000 : ℝ))
        - (1667742293170788566543277385766894776280596 : ℝ) / (720720 * (206 : ℝ) ^ 16)
        + (4 : ℝ) * ((((20 : ℕ) : ℝ) / (206 : ℝ)) ^ 17 /
            (1 - (((20 : ℕ) : ℝ) / (206 : ℝ)))) ≤
      (21.091472170413997 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem win_41_z3v8 :
    (16.183979922417587 : ℝ) ≤
      ∑ p ∈ (Ico 206 228).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 206 228).filter Nat.Prime, log (p : ℝ)) ≤
      (16.183979922417589 : ℝ) := by
  let S : Finset ℕ := (Ico 206 228).filter Nat.Prime
  have hH : (∑ i ∈ range 22,
      if (wpm 206 22).testBit i then
        (fun p : ℕ => let d := 228 - p; d * (168573490291795035090852700908006974423040 + d * (369678706780252269936080484447383715840 + d * (1080931891170328274666902001308139520 + d * (3555697010428711429825335530618880 + d * (12476129861153373437983633440768 + d * (45599889843396832741168250880 + d * (171428157306003130605895680 + d * (657893147555933067018240 + d * (2564885565520206888960 + d * (10124548284948185088 + d * (40369012300431360 + d * (162302315535360 + d * (657094394880 + d * (2676136320 + d * (10954944 + d * 45045)))))))))))))))) (206 + i)
      else 0) = 3999404016359359817008373968514265934032735 := by
    decide +kernel
  have hbit := bitmap_poly_sum_eq_z3v8 206 22 (by decide) (by decide)
      (fun p : ℕ => let d := 228 - p; d * (168573490291795035090852700908006974423040 + d * (369678706780252269936080484447383715840 + d * (1080931891170328274666902001308139520 + d * (3555697010428711429825335530618880 + d * (12476129861153373437983633440768 + d * (45599889843396832741168250880 + d * (171428157306003130605895680 + d * (657893147555933067018240 + d * (2564885565520206888960 + d * (10124548284948185088 + d * (40369012300431360 + d * (162302315535360 + d * (657094394880 + d * (2676136320 + d * (10954944 + d * 45045))))))))))))))))
  have hpoly : (∑ p ∈ S, (fun p : ℕ => let d := 228 - p; d * (168573490291795035090852700908006974423040 + d * (369678706780252269936080484447383715840 + d * (1080931891170328274666902001308139520 + d * (3555697010428711429825335530618880 + d * (12476129861153373437983633440768 + d * (45599889843396832741168250880 + d * (171428157306003130605895680 + d * (657893147555933067018240 + d * (2564885565520206888960 + d * (10124548284948185088 + d * (40369012300431360 + d * (162302315535360 + d * (657094394880 + d * (2676136320 + d * (10954944 + d * 45045)))))))))))))))) p) =
      ∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 228 ^ (16 - (j + 1)) * (228 - p) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    set D : ℕ := 228 - p
    rw [← horner16_eq_z3v8 228 D]
    norm_num
  have hK1 : (∑ p ∈ S, (fun p : ℕ => let d := 228 - p; d * (168573490291795035090852700908006974423040 + d * (369678706780252269936080484447383715840 + d * (1080931891170328274666902001308139520 + d * (3555697010428711429825335530618880 + d * (12476129861153373437983633440768 + d * (45599889843396832741168250880 + d * (171428157306003130605895680 + d * (657893147555933067018240 + d * (2564885565520206888960 + d * (10124548284948185088 + d * (40369012300431360 + d * (162302315535360 + d * (657094394880 + d * (2676136320 + d * (10954944 + d * 45045)))))))))))))))) p) = 3999404016359359817008373968514265934032735 := by
    rw [← hbit]
    exact hH
  have hK : (∑ p ∈ S, ∑ j ∈ range 16,
        (720720 / (j + 1) : ℕ) * 228 ^ (16 - (j + 1)) * (228 - p) ^ (j + 1)) = 3999404016359359817008373968514265934032735 :=
    hpoly.symm.trans hK1
  have hcard0 := windowCount_correct 206 22 (by decide) (by decide) (by decide)
  have hcount : windowCount 206 22 = 3 := by decide +kernel
  have hC : ((Ico 206 228).filter Nat.Prime).card = 3 := hcard0.symm.trans hcount
  have hlog := log_bounds (10 ^ 18) 228 1 (Nat.log2 228) (by decide +kernel)
  have hLQeq : logLo (10 ^ 18) 228 1 (Nat.log2 228) = 5429345628954440607 := by decide +kernel
  have hHQeq : logHi (10 ^ 18) 228 1 (Nat.log2 228) = 5429345628954440827 := by decide +kernel
  have hLq := hlog.1
  have hHq := hlog.2
  rw [hLQeq] at hLq
  rw [hHQeq] at hHq
  norm_num [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, div_one] at hLq hHq
  have hL : (5429345628954440607 : ℝ) / (1000000000000000000 : ℝ) ≤ log (228 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hLq
  have hHlog : log (228 : ℝ) ≤ (5429345628954440827 : ℝ) / (1000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000 : ℝ))]
    simpa [mul_comm] using hHq
  have hb := window_log_bound16_z3v8 206 22 228 3 3999404016359359817008373968514265934032735
     (by decide) (by decide) (by decide) hC hK
  have hmainlo : (16.183979922417587 : ℝ) ≤
      (3 : ℝ) * ((5429345628954440607 : ℝ) / (1000000000000000000 : ℝ))
        - (3999404016359359817008373968514265934032735 : ℝ) / (720720 * (228 : ℝ) ^ 16)
        - (3 : ℝ) * ((((22 : ℕ) : ℝ) / (228 : ℝ)) ^ 17 /
            (1 - (((22 : ℕ) : ℝ) / (228 : ℝ)))) := by
    norm_num
  have hmainhi : (3 : ℝ) * ((5429345628954440827 : ℝ) / (1000000000000000000 : ℝ))
        - (3999404016359359817008373968514265934032735 : ℝ) / (720720 * (228 : ℝ) ^ 16)
        + (3 : ℝ) * ((((22 : ℕ) : ℝ) / (228 : ℝ)) ^ 17 /
            (1 - (((22 : ℕ) : ℝ) / (228 : ℝ)))) ≤
      (16.183979922417589 : ℝ) := by
    norm_num
  constructor
  · have := (abs_le.mp hb).1
    linarith [this, hL, hmainlo]
  · have := (abs_le.mp hb).2
    linarith [this, hHlog, hmainhi]

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
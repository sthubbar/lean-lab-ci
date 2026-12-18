/-
P0093 page 162, Lemma 4, equation 7.6, with the printed explicit exponent. The lab's
route uses only the qualitative form lemma4_measure_split111 of Decomp111: for every
kappa there is a small eta with the measure of the large value set at most
C N^(kappa - 1). Print states more: the set E_eta of points alpha with
|T(alpha)| > (1 - eta) T(0) has measure at most C_2 N^(eps(eta) - 1), where
eps(eta) = (2 / ln 2) (3 eta ln(1 / eta) + 8 ln^2 2 / ln(1 / eta)), and eps(eta) tends
to 0 with eta. The statement audit of 2026-11-29 found that this explicit form is not
stated anywhere in the lab. This file states it on the unit interval, proves the range
of eta where the printed exponent is at least one, proves the printed limit and the
passage of page 165 from display 7.18 to 7.6, and leaves the digit count 7.7 to 7.18
as one LEAF. Print slip found: 7.18 has the square root of eta, 7.19 and 7.6 do not;
lemma4_exponent_gap1129 shows 7.6 still follows. The LEAF is not on the route of the main
statement, which is already sorry free. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Repair493Data
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.LeftRightNhds

namespace LeanLab.Linnik1951

open MeasureTheory Filter Topology

/-- P0093 page 162 equation 7.6, the range of eta where the printed exponent eps(eta)
is at least one. There the bound is at least one for N at least one, and the set lies
in the unit interval, so the constant one works. -/
theorem lemma4_explicit_large_exponent1129 (η : ℝ)
    (hε : 1 ≤ 2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (2 / Real.log 2 *
          (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  refine ⟨1, one_pos, 0, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1) :=
    Real.one_le_rpow hN1 (by linarith)
  calc volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖}
      ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono (fun α hα => hα.1)
    _ = ENNReal.ofReal 1 := by simp [Real.volume_Icc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- LEAF: P0093 pages 162 to 164, proof of Lemma 4, displays 7.7 to 7.18, with the
passage to measure of page 165. For eta below 2^(-10), the range fixed after 7.11, the
set of alpha in the unit interval with |T(alpha)| > (1 - eta) T(0) has measure at most
C ln^2 N times N^(a(eta) - 1), where a(eta) = (1 / ln 2) (3 sqrt(eta) ln(1 / eta) +
8 ln^2 2 / ln(1 / eta)) is the exponent of display 7.18 after M at most ln N / ln 2.
The square root of eta is as printed in 7.15, 7.16 and 7.18; display 7.19 and the
statement 7.6 print eta without the root. Class HARD: the binary digit count. -/
theorem lemma4_count_measure1129 (η : ℝ) (hη : 0 < η) (hη1 : η < 1 / 1024) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (C * Real.log N ^ 2 * (N : ℝ) ^ (1 / Real.log 2 *
          (3 * Real.sqrt η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  sorry

/-- P0093 page 165, the passage from 7.19 to 7.6. If the printed exponent eps(eta) is
below one then the logarithm of 1 / eta exceeds 16 ln 2, so eta is below 2^(-16). -/
theorem lemma4_log_large1129 (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hε : 2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) < 1) :
    16 * Real.log 2 < Real.log (1 / η) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη hη1)
  have h0 : 0 ≤ 3 * η * Real.log (1 / η) := by positivity
  have h1 : 2 / Real.log 2 * (8 * Real.log 2 ^ 2 / Real.log (1 / η)) ≤
      2 / Real.log 2 * (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 2 / Real.log 2 * (8 * Real.log 2 ^ 2 / Real.log (1 / η)) =
      16 * Real.log 2 / Real.log (1 / η) := by
    field_simp
    ring
  rw [h2] at h1
  exact (div_lt_one hL).mp (lt_of_le_of_lt h1 hε)

/-- P0093 page 165, the passage from 7.19 to 7.6, the comparison of exponents. In the
range where eps(eta) is below one, the exponent a(eta) of display 7.18, with the square
root of eta, is strictly below the printed eps(eta), with eta itself. So the statement
7.6 follows from 7.18 although 7.19 drops the square root. -/
theorem lemma4_exponent_gap1129 (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hε : 2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) < 1) :
    1 / Real.log 2 *
        (3 * Real.sqrt η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) <
      2 / Real.log 2 *
        (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : (1 / 4 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη hη1)
  have hbig := lemma4_log_large1129 η hη hη1 hε
  set L := Real.log (1 / η) with hLdef
  set l := Real.log 2 with hldef
  -- eta is exp (-L) and its square root is exp (-L / 2)
  have hηexp : η = Real.exp (-L) := by
    rw [hLdef, one_div, Real.log_inv, neg_neg, Real.exp_log hη]
  have hsqrt : Real.sqrt η = Real.exp (-L / 2) := by
    rw [Real.exp_half, ← hηexp]
  -- write L = 16 l + t with t positive
  set t := L - 16 * l with ht
  have htpos : 0 < t := by rw [ht]; linarith
  have hLle : L ≤ 16 * l * Real.exp (t / (16 * l)) := by
    have h := Real.add_one_le_exp (t / (16 * l))
    have h16 : 0 < 16 * l := by positivity
    calc L = 16 * l * (t / (16 * l) + 1) := by rw [ht]; field_simp; ring
      _ ≤ 16 * l * Real.exp (t / (16 * l)) := mul_le_mul_of_nonneg_left h h16.le
  have hLsq : L ^ 2 ≤ 256 * l ^ 2 * Real.exp (t / (8 * l)) := by
    have h := mul_self_le_mul_self hL.le hLle
    have he : Real.exp (t / (16 * l)) * Real.exp (t / (16 * l)) = Real.exp (t / (8 * l)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc L ^ 2 = L * L := by ring
      _ ≤ 16 * l * Real.exp (t / (16 * l)) * (16 * l * Real.exp (t / (16 * l))) := h
      _ = 256 * l ^ 2 * (Real.exp (t / (16 * l)) * Real.exp (t / (16 * l))) := by ring
      _ = _ := by rw [he]
  have h256 : Real.exp (-(8 * l)) = 1 / 256 := by
    have h8 : Real.exp (((8 : ℕ) : ℝ) * l) = Real.exp l ^ 8 := Real.exp_nat_mul l 8
    rw [hldef, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h8
    rw [Real.exp_neg, one_div]
    congr 1
    rw [hldef]
    norm_num at h8 ⊢
    linarith
  have hsplit : Real.exp (-L / 2) = Real.exp (-(8 * l)) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; rw [ht]; ring
  have hexple : Real.exp (t / (8 * l)) * Real.exp (-(t / 2)) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have h8 : t / (8 * l) ≤ t / 2 := by
      apply div_le_div_of_nonneg_left htpos.le (by norm_num) (by linarith)
    linarith
  have hkey : Real.sqrt η * L ^ 2 ≤ l ^ 2 := by
    rw [hsqrt, hsplit, h256]
    have hpos : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
    calc 1 / 256 * Real.exp (-(t / 2)) * L ^ 2
        ≤ 1 / 256 * Real.exp (-(t / 2)) * (256 * l ^ 2 * Real.exp (t / (8 * l))) :=
          mul_le_mul_of_nonneg_left hLsq (by positivity)
      _ = l ^ 2 * (Real.exp (t / (8 * l)) * Real.exp (-(t / 2))) := by ring
      _ ≤ l ^ 2 * 1 := mul_le_mul_of_nonneg_left hexple (by positivity)
      _ = l ^ 2 := mul_one _
  -- the first term with the root is below one copy of the second term
  have hterm : 3 * Real.sqrt η * L < 8 * l ^ 2 / L := by
    rw [lt_div_iff₀ hL]
    have hl2 : 0 < l ^ 2 := by positivity
    calc 3 * Real.sqrt η * L * L = 3 * (Real.sqrt η * L ^ 2) := by ring
      _ ≤ 3 * l ^ 2 := by linarith
      _ < 8 * l ^ 2 := by linarith
  have h0 : 0 ≤ 3 * η * L := by positivity
  have hinv : 0 < 1 / l := by positivity
  calc 1 / l * (3 * Real.sqrt η * L + 8 * l ^ 2 / L)
      < 1 / l * (8 * l ^ 2 / L + 8 * l ^ 2 / L) :=
        mul_lt_mul_of_pos_left (by linarith) hinv
    _ = 2 / l * (8 * l ^ 2 / L) := by ring
    _ ≤ 2 / l * (3 * η * L + 8 * l ^ 2 / L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- P0093 page 165, the passage from 7.19 to 7.6: a factor ln^2 N is absorbed by any
positive power of N, for large N. -/
theorem lemma4_log_absorb1129 (a e : ℝ) (hae : a < e) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      Real.log N ^ 2 * (N : ℝ) ^ (a - 1) ≤ (N : ℝ) ^ (e - 1) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (sub_pos.mpr hae)).bound
    (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ho
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max X 1)
  refine ⟨N0, fun N hN => ?_⟩
  have hNr : max X 1 < (N : ℝ) := lt_trans hN0 (by exact_mod_cast hN)
  have hXN : X ≤ (N : ℝ) := (le_max_left _ _).trans hNr.le
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hNr
  have hNp : (0 : ℝ) < N := by linarith
  have h := hX N hXN
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1.le) _)] at h
  have h2 : Real.log N ^ 2 ≤ (N : ℝ) ^ (e - a) := by
    have : Real.log N ^ (2 : ℝ) = Real.log N ^ 2 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [← this]; exact h
  calc Real.log N ^ 2 * (N : ℝ) ^ (a - 1)
      ≤ (N : ℝ) ^ (e - a) * (N : ℝ) ^ (a - 1) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNp.le _)
    _ = (N : ℝ) ^ (e - 1) := by rw [← Real.rpow_add hNp]; congr 1; ring

/-- P0093 page 162 Lemma 4, equation 7.6, in the range of eta where the printed exponent
eps(eta) is below one. Assembled from the count 7.18 and the passage of page 165.
CONDITIONAL on the LEAF lemma4_count_measure1129. -/
theorem lemma4_explicit_small_exponent1129 (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hε : 2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (2 / Real.log 2 *
          (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  have hbig := lemma4_log_large1129 η hη hη1 hε
  have hsmall : η < 1 / 1024 := by
    have h16 : Real.log ((2 : ℝ) ^ 16) = 16 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    rw [← h16] at hbig
    have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hbig
    have hmul : (2 : ℝ) ^ 16 * η < 1 := (lt_div_iff₀ hη).mp hlt
    norm_num at hmul
    linarith
  obtain ⟨C, hC, N0, h⟩ := lemma4_count_measure1129 η hη hsmall
  obtain ⟨N1, habs⟩ := lemma4_log_absorb1129 _ _ (lemma4_exponent_gap1129 η hη hη1 hε)
  refine ⟨C, hC, max N0 N1, fun N hN => ?_⟩
  refine (h N (lt_of_le_of_lt (le_max_left _ _) hN)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hab := habs N (lt_of_le_of_lt (le_max_right _ _) hN)
  calc C * Real.log N ^ 2 * (N : ℝ) ^ (1 / Real.log 2 *
        (3 * Real.sqrt η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)
      = C * (Real.log N ^ 2 * (N : ℝ) ^ (1 / Real.log 2 *
        (3 * Real.sqrt η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hab hC.le

/-- P0093 page 162 Lemma 4, equation 7.6, as printed, for every eta strictly between
zero and one. Assembly of the two ranges of the printed exponent. CONDITIONAL on the
LEAF lemma4_count_measure1129. -/
theorem lemma4_explicit_measure1129 (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (2 / Real.log 2 *
          (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  rcases le_or_gt 1 (2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η))) with h | h
  · exact lemma4_explicit_large_exponent1129 η h
  · exact lemma4_explicit_small_exponent1129 η hη hη1 h

/-- P0093 pages 162 and 163, the display after equation 7.9. If fewer than
(1 - sqrt(eta)) M of the M cosines exceed 1 - 3 sqrt(eta), then the weighted cosine sum,
with weights between zero and one, is below M (1 - 3 eta). This is the contradiction
with 7.8 that gives the count M_1 at least (1 - sqrt(eta)) M of 7.9. -/
theorem lemma4_alignment_count1129 (M : ℕ) (w c : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hη9 : η ≤ 1 / 9)
    (hw : ∀ m ∈ Finset.range M, 0 ≤ w m ∧ w m ≤ 1) (hc : ∀ m ∈ Finset.range M, c m ≤ 1)
    (hG : (((Finset.range M).filter fun m => 1 - 3 * Real.sqrt η < c m).card : ℝ) <
      (1 - Real.sqrt η) * M) :
    ∑ m ∈ Finset.range M, w m * c m < M * (1 - 3 * η) := by
  classical
  set s := Real.sqrt η with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hη
  have hss : s * s = η := Real.mul_self_sqrt hη.le
  have hs3 : 0 ≤ 1 - 3 * s := by
    have : s ≤ 1 / 3 := by
      rw [hs, show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
        exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt hη9
    linarith
  set S := (Finset.range M).filter fun m => 1 - 3 * s < c m with hS
  set B := (Finset.range M).filter fun m => ¬ (1 - 3 * s < c m) with hB
  have hcard : (S.card : ℝ) + B.card = M := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range M)
      (fun m => 1 - 3 * s < c m)
    rw [Finset.card_range] at h
    exact_mod_cast h
  have hsplit : ∑ m ∈ Finset.range M, w m * c m =
      ∑ m ∈ S, w m * c m + ∑ m ∈ B, w m * c m :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgood : ∑ m ∈ S, w m * c m ≤ S.card := by
    calc ∑ m ∈ S, w m * c m ≤ ∑ _m ∈ S, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          have hmr := (Finset.mem_filter.mp hm).1
          have h1 := hw m hmr
          have h2 := hc m hmr
          nlinarith
      _ = S.card := by simp
  have hbad : ∑ m ∈ B, w m * c m ≤ B.card * (1 - 3 * s) := by
    calc ∑ m ∈ B, w m * c m ≤ ∑ _m ∈ B, (1 - 3 * s) := by
          apply Finset.sum_le_sum
          intro m hm
          have hmr := (Finset.mem_filter.mp hm).1
          have hcm : c m ≤ 1 - 3 * s := not_lt.mp (Finset.mem_filter.mp hm).2
          have h1 := hw m hmr
          calc w m * c m ≤ w m * (1 - 3 * s) := mul_le_mul_of_nonneg_left hcm h1.1
            _ ≤ 1 * (1 - 3 * s) := mul_le_mul_of_nonneg_right h1.2 hs3
            _ = 1 - 3 * s := one_mul _
      _ = B.card * (1 - 3 * s) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBbig : s * M < B.card := by nlinarith
  rw [hsplit]
  nlinarith

/-- P0093 page 164, display 7.17, with r(eta) = 3/2 + (1/4) log_2(1 / eta) of page 163.
For eta at most 2^(-10) the run factor 2^(M / (r - 2)) is at most
exp(8 ln^2 2 M / ln(1 / eta)). -/
theorem lemma4_run_exponent1129 (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1024) (M : ℝ)
    (hM : 0 ≤ M) :
    (2 : ℝ) ^ (M / (3 / 2 + 1 / 4 * (Real.log (1 / η) / Real.log 2) - 2)) ≤
      Real.exp (8 * Real.log 2 ^ 2 * M / Real.log (1 / η)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : (2 : ℝ) ^ 4 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    nlinarith
  have hL4 : 4 * Real.log 2 ≤ Real.log (1 / η) := by
    have h := Real.log_le_log (by positivity) h16
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  set L := Real.log (1 / η) with hLdef
  set l := Real.log 2 with hldef
  have hL : 0 < L := by linarith
  have hd0 : 0 < L / (8 * l) := by positivity
  have hd : L / (8 * l) ≤ 3 / 2 + 1 / 4 * (L / l) - 2 := by
    have h1 : 1 / 4 * (L / l) = 2 * (L / (8 * l)) := by field_simp; ring
    have h2 : (1 / 2 : ℝ) ≤ L / (8 * l) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [h1]
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hdiv : M / (3 / 2 + 1 / 4 * (L / l) - 2) ≤ M / (L / (8 * l)) :=
    div_le_div_of_nonneg_left hM hd0 hd
  calc l * (M / (3 / 2 + 1 / 4 * (L / l) - 2)) ≤ l * (M / (L / (8 * l))) :=
        mul_le_mul_of_nonneg_left hdiv hl.le
    _ = 8 * l ^ 2 * M / L := by field_simp

/-- P0093 page 164, the collection of displays 7.15, 7.16 and 7.17 into 7.18. Per unit
of M, the Stirling exponent (1/2) sqrt(eta) ln(1 / eta) - (1 - sqrt(eta)) ln(1 - sqrt(eta))
of 7.15, the exponent ln 2 sqrt(eta) of 7.16 and the run exponent of 7.17 add up to at
most 3 sqrt(eta) ln(1 / eta) + 8 ln^2 2 / ln(1 / eta), the exponent of 7.18. -/
theorem lemma4_collect_exponents1129 (η : ℝ) (hη : 0 < η) (hη1 : η < 1 / 1024) :
    1 / 2 * Real.sqrt η * Real.log (1 / η) -
        (1 - Real.sqrt η) * Real.log (1 - Real.sqrt η) +
        Real.log 2 * Real.sqrt η + 8 * Real.log 2 ^ 2 / Real.log (1 / η) ≤
      3 * Real.sqrt η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η) := by
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set s := Real.sqrt η with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hη
  have hs1 : s < 1 := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hη.le (by linarith)
  have hLge : 1 ≤ Real.log (1 / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he := Real.exp_one_lt_d9
    have h1024 : (1024 : ℝ) < 1 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    linarith
  have hlog : -s ≤ (1 - s) * Real.log (1 - s) := by
    have h1s : 0 < 1 - s := by linarith
    have h := Real.one_sub_inv_le_log_of_pos h1s
    have h2 := mul_le_mul_of_nonneg_left h h1s.le
    have h3 : (1 - s) * (1 - (1 - s)⁻¹) = -s := by field_simp; ring
    linarith
  nlinarith [mul_pos hspos (lt_of_lt_of_le one_pos hLge)]

/-- P0093 page 163, display 7.10. A cosine above 1 - 3 sqrt(eta) at an angle of
absolute value at most pi forces the angle to be at most (pi / 2) sqrt(6) eta^(1/4),
written here with the square root of the square root of eta. This is the step from
7.9 to 7.10, by the inequality sin x at least (2 / pi) x on the first quadrant. -/
theorem lemma4_cosine_radius1129 (η θ : ℝ) (hη : 0 < η) (hθ : |θ| ≤ Real.pi)
    (hc : 1 - 3 * Real.sqrt η < Real.cos θ) :
    |θ| ≤ Real.pi / 2 * Real.sqrt 6 * Real.sqrt (Real.sqrt η) := by
  have hπ := Real.pi_pos
  set s := Real.sqrt η with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hx0 : 0 ≤ |θ| / 2 := by positivity
  have hx1 : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hsin := Real.mul_le_sin hx0 hx1
  have hsin0 : 0 ≤ 2 / Real.pi * (|θ| / 2) := by positivity
  have hcos : Real.cos θ = 1 - 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ, show |θ| = 2 * (|θ| / 2) by ring, Real.cos_two_mul,
      show (2 * (|θ| / 2)) / 2 = |θ| / 2 by ring]
    have := Real.sin_sq_add_cos_sq (|θ| / 2)
    linarith
  have hsq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ hsin0 hsin 2
  have hθsq : θ ^ 2 ≤ 3 / 2 * Real.pi ^ 2 * s := by
    have h1 : (2 / Real.pi * (|θ| / 2)) ^ 2 = θ ^ 2 / Real.pi ^ 2 := by
      rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp
    rw [h1] at hsq
    have h2 : 2 * (θ ^ 2 / Real.pi ^ 2) < 3 * s := by linarith
    have hπ2 : 0 < Real.pi ^ 2 := by positivity
    have h3 : θ ^ 2 / Real.pi ^ 2 < 3 / 2 * s := by linarith
    rw [div_lt_iff₀ hπ2] at h3
    linarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hs0]
  calc θ ^ 2 ≤ 3 / 2 * Real.pi ^ 2 * s := hθsq
    _ = (Real.pi / 2) ^ 2 * 6 * s := by ring

/-- P0093 page 162, the remark printed with equation 7.6: the exponent eps(eta) tends
to zero together with eta. -/
theorem lemma4_epsilon_tendsto_zero1129 :
    Tendsto (fun η : ℝ => 2 / Real.log 2 *
      (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ => η * Real.log η) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hc
  have h2 : Tendsto (fun η : ℝ => (Real.log η)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have h3 : Tendsto (fun η : ℝ => 2 / Real.log 2 *
      (3 * (-(η * Real.log η)) + 8 * Real.log 2 ^ 2 * (-(Real.log η)⁻¹)))
      (𝓝[>] 0) (𝓝 (2 / Real.log 2 * (3 * (-0) + 8 * Real.log 2 ^ 2 * (-0)))) :=
    ((h1.neg.const_mul 3).add (h2.neg.const_mul (8 * Real.log 2 ^ 2))).const_mul _
  have h4 : (2 / Real.log 2 * (3 * (-0) + 8 * Real.log 2 ^ 2 * (-0)) : ℝ) = 0 := by simp
  rw [h4] at h3
  refine h3.congr (fun η => ?_)
  rw [one_div, Real.log_inv]
  ring

/-- P0093 page 165 at the start of Section 8. The printed entropy exponent
and twice its value at twice eta can both be made less than one hundredth. -/
theorem lemma4_choose_eta871 :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 1024 ∧
      2 / Real.log 2 *
        (3 * η * Real.log (1 / η) + 8 * Real.log 2 ^ 2 / Real.log (1 / η)) < 1 / 100 ∧
      2 * (2 / Real.log 2 *
        (3 * (2 * η) * Real.log (1 / (2 * η)) +
          8 * Real.log 2 ^ 2 / Real.log (1 / (2 * η)))) < 1 / 100 := by
  let ε : ℝ → ℝ := fun x => 2 / Real.log 2 *
    (3 * x * Real.log (1 / x) + 8 * Real.log 2 ^ 2 / Real.log (1 / x))
  change ∃ η : ℝ, 0 < η ∧ η < 1 / 1024 ∧ ε η < 1 / 100 ∧ 2 * ε (2 * η) < 1 / 100
  have hsmall : {x | ε x < 1 / 200} ∈ 𝓝[>] (0 : ℝ) :=
    lemma4_epsilon_tendsto_zero1129.eventually_lt_const (by norm_num)
  obtain ⟨δ, hδ, hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let η : ℝ := min (δ / 4) (1 / 2048)
  have hδpos : 0 < δ := hδ
  have hη : 0 < η := lt_min (div_pos hδpos (by norm_num)) (by norm_num)
  have hηδ : η ≤ δ / 4 := min_le_left _ _
  have hη1 : η ≤ 1 / 2048 := min_le_right _ _
  have hfirst : ε η < 1 / 200 := hgood ⟨hη, by linarith⟩
  have hsecond : ε (2 * η) < 1 / 200 := hgood ⟨by positivity, by linarith⟩
  exact ⟨η, hη, by linarith, by linarith, by linarith⟩

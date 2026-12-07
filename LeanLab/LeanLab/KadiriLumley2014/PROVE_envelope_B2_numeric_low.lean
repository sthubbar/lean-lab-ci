/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 6 display 2.41 and page 9 display 2.58,
at the sixteen rows of log index at most 57 of Table 2 on page 13. ROUTE BURST S3
burst-20261207, unit S3-01-p2. Twin proof of the MEDIUM leaf envelope_B2_numeric_low_S3 of
SPLIT_envelope_sigma2_low.lean: with F replaced by the data envelopeFLowS3, the bound
B2 X^(-1/2) = 2 F / ((e^(u/2) - 1) delta^m) S2(T1) X^(-1/2) at the row endpoint X is at most
the Sigma2 budget envelopeB2BudgetS1k. The proof bounds e^(u/2) - 1 from below by u/2, S2 of
display 2.41 from above by dropping its negative H term, bounding countQ T1 by 1/T1 and the
Rosser error by 0.137 c + 3.634 with c a certified upper bound for log (T1 / 2 pi), and
X^(-1/2) from above as in SPLIT_envelope_low_pieces.lean. The helpers copied from that file
are private there, so they are repeated here with the suffix P2. AI wrote this Lean code.
Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_sigma2_low

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64 Task259

/-- `exp (-1/2)` is at most the rational `0.60653065975`. -/
private lemma exp_neg_half_le_P2 : Real.exp (-(1 / 2) : ℝ) ≤ 60653065975 / 10 ^ 11 := by
  have hsq : (16487212706 / 10 ^ 10 : ℝ) ^ 2 ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  have hs : (16487212706 / 10 ^ 10 : ℝ) ≤ Real.exp (1 / 2) := by
    rw [Real.exp_half]
    exact (Real.le_sqrt (by norm_num) (Real.exp_pos 1).le).2 hsq
  have hs0 : (0 : ℝ) < 16487212706 / 10 ^ 10 := by norm_num
  have hinv : Real.exp (-(1 / 2) : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  rw [hinv]
  exact (inv_anti₀ hs0 hs).trans (by norm_num)

/-- `exp (u/2)` is at most `1 + u/2 + u^2` in the small range. -/
private lemma exp_half_le_P2 {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) :
    Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := by
  set x := u / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 3) (by norm_num)
  have h1 := (abs_le.mp hb).2
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  norm_num [Nat.factorial] at h1
  rw [abs_of_nonneg hx0] at h1
  have hx3 : x ^ 3 * (2 / 9) ≤ x ^ 2 / 2 := by nlinarith [hx0, hx1]
  have hu2 : u = 2 * x := by rw [hx]; ring
  have hx2 : x ^ 2 ≤ u ^ 2 := by rw [hu2]; nlinarith [hx0]
  linarith [h1, hx3, hx2]

/-- `π` to twenty places, from below. -/
private lemma pi_gt_P2 : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20

/-- `X ^ (-1/2)` for the endpoint threshold `X = e^L / (e^u (1+delta))` with `L = n`. -/
private theorem endpointX_rpow_le_P2 {X L : ℝ} {n : ℕ} {δ u : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000)
    (hLn : L = (n : ℝ)) (hX : X = Real.exp L / (Real.exp u * (1 + δ))) :
    X ^ (-(1 / 2) : ℝ) ≤
      (60653065975 / 10 ^ 11 : ℝ) ^ n * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by
  have hEu : (0 : ℝ) < Real.exp L := Real.exp_pos L
  have hA0 : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hEq : X ^ (-(1 / 2) : ℝ) =
      Real.exp (-(L / 2)) * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
    rw [hX, Real.div_rpow hEu.le hA0.le, Real.rpow_neg hEu.le, Real.rpow_neg hA0.le]
    have hE1 : (Real.exp L) ^ (1 / 2 : ℝ) = Real.exp (L / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hE2 : (Real.exp u) ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hA2 : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) =
        Real.exp (u / 2) * Real.sqrt (1 + δ) := by
      rw [Real.mul_rpow (Real.exp_pos u).le (by linarith), hE2, Real.sqrt_eq_rpow]
    rw [hE1, hA2]
    field_simp
    rw [← Real.exp_add]
    norm_num
  have hq : Real.exp (-(L / 2)) ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n := by
    have h1 : Real.exp (-(L / 2)) = Real.exp (-(1 / 2) : ℝ) ^ n := by
      rw [show -(L / 2) = (n : ℝ) * -(1 / 2) by rw [hLn]; ring, Real.exp_nat_mul]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le_P2 n
  have hu' : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := exp_half_le_P2 hu hu1
  have hs' : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 + δ / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [hδ]
  rw [hEq]
  have h3 : (0:ℝ) ≤ Real.exp (u / 2) := (Real.exp_pos _).le
  have h4 : (0:ℝ) ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have h5 : (0:ℝ) ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n := by positivity
  have h6 : (0:ℝ) ≤ Real.exp (-(L / 2)) := (Real.exp_pos _).le
  calc Real.exp (-(L / 2)) * Real.exp (u / 2) * Real.sqrt (1 + δ)
      ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
        gcongr
    _ ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * (1 + u / 2 + u ^ 2) * Real.sqrt (1 + δ) := by
        gcongr
    _ ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * (1 + u / 2 + u ^ 2) * (1 + δ / 2) := by
        gcongr
    _ = (60653065975 / 10 ^ 11 : ℝ) ^ n * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by ring

/-- `X ^ (-1/2)` for the even base `X = 4 10^18 / (e^u (1+delta))`. -/
private theorem endpointX_evenBase_rpow_le_P2 {X u δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000)
    (hX : X = (4 * 10 ^ 18 : ℝ) / (Real.exp u * (1 + δ))) :
    X ^ (-(1 / 2) : ℝ) ≤
      (1 / 2000000000 : ℝ) * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by
  have hC : (0 : ℝ) < 4 * 10 ^ 18 := by norm_num
  have hA0 : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hEq : X ^ (-(1 / 2) : ℝ) =
      (1 / 2000000000 : ℝ) * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
    rw [hX, Real.div_rpow hC.le hA0.le, Real.rpow_neg hC.le, Real.rpow_neg hA0.le]
    have hC1 : (4 * 10 ^ 18 : ℝ) ^ (1 / 2 : ℝ) = 2000000000 := by
      rw [← Real.sqrt_eq_rpow, show (4 * 10 ^ 18 : ℝ) = (2000000000) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hE2 : (Real.exp u) ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hA2 : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) =
        Real.exp (u / 2) * Real.sqrt (1 + δ) := by
      rw [Real.mul_rpow (Real.exp_pos u).le (by linarith), hE2, Real.sqrt_eq_rpow]
    rw [hC1, hA2]
    field_simp
  have hu' : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := exp_half_le_P2 hu hu1
  have hs' : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 + δ / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [hδ]
  rw [hEq]
  have h3 : (0:ℝ) ≤ Real.exp (u / 2) := (Real.exp_pos _).le
  have h4 : (0:ℝ) ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have h5 : (0:ℝ) ≤ (1 / 2000000000 : ℝ) := by norm_num
  calc (1 / 2000000000 : ℝ) * Real.exp (u / 2) * Real.sqrt (1 + δ)
      ≤ (1 / 2000000000 : ℝ) * (1 + u / 2 + u ^ 2) * Real.sqrt (1 + δ) := by gcongr
    _ ≤ (1 / 2000000000 : ℝ) * (1 + u / 2 + u ^ 2) * (1 + δ / 2) := by gcongr
    _ = (1 / 2000000000 : ℝ) * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by ring


/-- A rational certificate `exp c ≥ base^k (partial sum - tail)` gives `log (T/2pi) ≤ c`. -/
private theorem log_ratio_le_P2 {T : ℝ} (hT : 0 < T) {k : ℕ} {f c : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hc : c = (k : ℝ) + f)
    (hcert : T / (2 * 3.14159265358979323846) ≤ (2.7182818283 : ℝ) ^ k *
      ((∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
        f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))))) :
    Real.log (T / (2 * π)) ≤ c := by
  have hpi := pi_gt_P2
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have h2pil : (0 : ℝ) < 2 * 3.14159265358979323846 := by norm_num
  have hstep : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left hT.le h2pil (by linarith)
  have hb := Real.exp_bound (x := f) (by rw [abs_of_nonneg hf0]; exact hf1) (n := 14)
    (by norm_num)
  have hlow := (abs_le.mp hb).1
  rw [abs_of_nonneg hf0] at hlow
  have herr1 : f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))) ≤ 1 := by
    have h1 : f ^ 14 ≤ 1 := pow_le_one₀ hf0 hf1
    have h2 : (↑(Nat.succ 14) / (↑(Nat.factorial 14) * ↑(14:ℕ)) : ℝ) ≤ 1 := by
      norm_num [Nat.factorial]
    nlinarith [h1, h2, pow_nonneg hf0 14]
  have hsum1 : (1 : ℝ) ≤ ∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ) := by
    have h := Finset.single_le_sum (f := fun m => f ^ m / (m.factorial : ℝ))
      (s := Finset.range 14) (fun m _ => by positivity) (a := 0) (Finset.mem_range.mpr (by norm_num))
    simpa using h
  have hPf : (0 : ℝ) ≤ (∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
      f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))) := by
    linarith
  have hek : (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have hmul : (2.7182818283 : ℝ) ^ k *
      ((∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
        f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ)))) ≤
      Real.exp (k : ℝ) * Real.exp f := by
    apply mul_le_mul hek ?_ hPf (Real.exp_pos _).le
    linarith [hlow]
  have hexp : Real.exp (k : ℝ) * Real.exp f = Real.exp c := by
    rw [hc, Real.exp_add]
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc T / (2 * π) ≤ T / (2 * 3.14159265358979323846) := hstep
    _ ≤ _ := hcert
    _ ≤ Real.exp (k : ℝ) * Real.exp f := hmul
    _ = Real.exp c := hexp


/-- `rowEndpointX` at a printed row with nonzero log index. -/
private lemma rowEndpointX_eq_exp_P2 {L m dU T sig aU gap : ℕ} (hL : L ≠ 0) :
    rowEndpointX ⟨L, m, dU, T, sig, aU, gap⟩ =
      Real.exp (L : ℝ) /
        (Real.exp ((dU / 10 ^ 12 / m : ℚ) : ℝ) * (1 + ((dU / 10 ^ 12 : ℚ) : ℝ))) := by
  unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
  simp only [if_neg (by simpa using hL)]

/-- `rowEndpointX` at the special threshold row. -/
private lemma rowEndpointX_eq_evenBase_P2 {m dU T sig aU gap : ℕ} :
    rowEndpointX ⟨0, m, dU, T, sig, aU, gap⟩ =
      (4 * 10 ^ 18 : ℝ) /
        (Real.exp ((dU / 10 ^ 12 / m : ℚ) : ℝ) * (1 + ((dU / 10 ^ 12 : ℚ) : ℝ))) := by
  unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
  norm_num [evenBase]


/-- Page 6 display 2.41 and page 9 display 2.58 for one row: S2 of display 2.41 is at most its
first term without the subtracted H term, with countQ T1 at most 1/T1 and the Rosser error
at most 0.137 c + 3.634 for an upper bound c of log (T1 / 2 pi), and e^(u/2) - 1 is at least
u/2, so a rational inequality at the row data bounds B2 X^(-1/2). -/
private theorem b2_row_le_P2 {m : ℕ} {δ u X T F c Xm Bud : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ)
    (hu : 0 < u) (hT : 30 ≤ T) (hF : 0 ≤ F)
    (hc : Real.log (T / (2 * π)) ≤ c) (hc22 : c ≤ 22) (hX : 0 ≤ X)
    (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (hfin : 2 * F / ((u / 2) * δ ^ m) *
        ((1 / (2 * 3.14159265358979323846) + 1 / T) * ((1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m)) +
          2 * (0.137 * c + 3634 / 1000) / T ^ (m + 1)) * Xm ≤ Bud) :
    2 * F / ((Real.exp (u / 2) - 1) * δ ^ m) * zeroS2 m T * X ^ (-(1 / 2) : ℝ) ≤ Bud := by
  have hpi := pi_gt_P2
  have hpi2 : π < 3.141593 := Real.pi_lt_d6
  have hT0 : 0 < T := by linarith
  have h2pi : 0 < 2 * π := by positivity
  have he1 := Real.exp_one_lt_d9
  have hL2 : 1 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h2pi]
    nlinarith [Real.exp_pos 1, Real.pi_pos]
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith
  have hc1 : 1 ≤ c := hL2.trans hc
  have hlogT : Real.log T ≤ c + 2 := by
    have hsplit : Real.log T = Real.log (T / (2 * π)) + Real.log (2 * π) := by
      rw [Real.log_div hT0.ne' h2pi.ne', sub_add_cancel]
    have h2 : Real.log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      have h6 : 2 * π ≤ 6.2832 := by linarith
      rw [he]
      norm_num at h3 ⊢
      linarith
    linarith
  have hlogT0 : 0 < Real.log T := by linarith
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    have h1 : Real.log (Real.log T) ≤ Real.log 24 := Real.log_le_log hlogT0 (by linarith)
    have h2 : Real.log 24 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      rw [he]
      norm_num at h3 ⊢
      linarith
    linarith
  have hcR : Task259.countRemainder T ≤ 0.137 * c + 3634 / 1000 := by
    unfold Task259.countRemainder
    have h1 : 0.137 * Real.log T ≤ 0.137 * (c + 2) :=
      mul_le_mul_of_nonneg_left hlogT (by norm_num)
    have h2 : 0.443 * Real.log (Real.log T) ≤ 0.443 * 4 :=
      mul_le_mul_of_nonneg_left hloglog (by norm_num)
    linarith
  have hden : 0 < T * Real.log T * Real.log (T / (2 * π)) :=
    mul_pos (mul_pos hT0 hlogT0) (by linarith)
  have hcQ0 : 0 ≤ countQ T := by
    unfold countQ
    exact div_nonneg (by linarith) hden.le
  have hcQ : countQ T ≤ 1 / T := by
    unfold countQ
    rw [div_le_div_iff₀ hden hT0]
    have hLL : Real.log T ≤ Real.log T * Real.log (T / (2 * π)) :=
      le_mul_of_one_le_right hlogT0.le hL2
    have hnum : 0.137 * Real.log T + 0.443 ≤ Real.log T * Real.log (T / (2 * π)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hnum hT0.le]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hPd : 0 < (m : ℝ) ^ 2 * T ^ m := by positivity
  have hP0 : 0 ≤ (1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) :=
    div_nonneg (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (by linarith : (0:ℝ) ≤ Real.log (T / (2 * π))); linarith) hPd.le
  have hP : (1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) ≤
      (1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m) :=
    div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m); linarith) hPd.le
  have hHl : 0 ≤ Real.log (30610000000 / (2 * π)) :=
    Real.log_nonneg (by rw [le_div_iff₀ h2pi]; linarith)
  have hQ0 : 0 ≤ (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) /
      ((m : ℝ) ^ 2 * 30610000000 ^ m) :=
    div_nonneg (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hHl; linarith) (by positivity)
  have hpi' : 1 / (2 * π) ≤ 1 / (2 * 3.14159265358979323846) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hK0 : 0 ≤ 1 / (2 * π) + countQ T := by positivity
  have hZ : zeroS2 m T ≤ (1 / (2 * 3.14159265358979323846) + 1 / T) *
        ((1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m)) +
      2 * (0.137 * c + 3634 / 1000) / T ^ (m + 1) := by
    unfold zeroS2
    have h1 := mul_le_mul_of_nonneg_left
      (sub_le_self ((1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m)) hQ0) hK0
    have h2 := mul_le_mul (add_le_add hpi' hcQ) hP hP0 (by positivity)
    have h3 : 2 * Task259.countRemainder T / T ^ (m + 1) ≤
        2 * (0.137 * c + 3634 / 1000) / T ^ (m + 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have heu : u / 2 ≤ Real.exp (u / 2) - 1 := by linarith [Real.add_one_le_exp (u / 2)]
  have hδm : 0 < δ ^ m := pow_pos hδ m
  have hA : 2 * F / ((Real.exp (u / 2) - 1) * δ ^ m) ≤ 2 * F / ((u / 2) * δ ^ m) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right heu hδm.le)
  have hA0 : 0 ≤ 2 * F / ((Real.exp (u / 2) - 1) * δ ^ m) :=
    div_nonneg (by positivity) (mul_nonneg (by linarith) hδm.le)
  have hA'0 : 0 ≤ 2 * F / ((u / 2) * δ ^ m) := by positivity
  have hY0 : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX _
  have hXm0 : 0 ≤ Xm := hY0.trans hXm
  have hZup0 : 0 ≤ (1 / (2 * 3.14159265358979323846) + 1 / T) *
        ((1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m)) +
      2 * (0.137 * c + 3634 / 1000) / T ^ (m + 1) := by
    have h1 : 0 ≤ (1 + (m : ℝ) * c) :=
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m) (by linarith))
    have h2 : 0 ≤ (0.137 * c + 3634 / 1000 : ℝ) := by linarith
    exact add_nonneg (mul_nonneg (by positivity) (div_nonneg h1 (by positivity)))
      (div_nonneg (by linarith) (by positivity))
  refine le_trans ?_ hfin
  by_cases hZ0 : 0 ≤ zeroS2 m T
  · exact mul_le_mul (mul_le_mul hA hZ hZ0 hA'0) hXm hY0 (mul_nonneg hA'0 hZup0)
  · have h1 : 2 * F / ((Real.exp (u / 2) - 1) * δ ^ m) * zeroS2 m T ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA0 (le_of_lt (not_le.mp hZ0))
    have h2 : 2 * F / ((Real.exp (u / 2) - 1) * δ ^ m) * zeroS2 m T * X ^ (-(1 / 2) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 hY0
    have h3 := mul_nonneg (mul_nonneg hA'0 hZup0) hXm0
    linarith

/-- Twin of the LEAF envelope_B2_numeric_low_S3 of SPLIT_envelope_sigma2_low.lean, page 6
display 2.41 and page 9 display 2.58 at the row data of the sixteen rows of log index at most 57
of Table 2 on page 13: B2 X^(-1/2) with F = envelopeFLowS3 is at most envelopeB2BudgetS1k.
Proved row by row with exact rational arithmetic; the smallest relative margin left by the
bounds used here is about 4.1e-7, on row 45. -/
theorem envelope_B2_numeric_low_P2 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- log index 0
    have hδ : (0 : ℝ) < ((35800/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((35800/10^12/5 : ℚ) : ℝ) := by norm_num
    have hu1 : ((35800/10^12/5 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_evenBase_P2 (m := 5) (dU := 35800) (T := 272519712) (sig := 92) (aU := 2129) (gap := 36082898)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_evenBase_rpow_le_P2 hδ hu hu1 hXe
    have hc : Real.log ((((272519712 : ℕ) : ℝ)) / (2 * π)) ≤ (17 + 5853444707/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((272519712 : ℕ) : ℝ))) (by norm_num) (k := 17)
        (f := (5853444707/10^10 : ℝ)) (c := (17 + 5853444707/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 5) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 43
    have hδ : (0 : ℝ) < ((33490/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((33490/10^12/5 : ℚ) : ℝ) := by norm_num
    have hu1 : ((33490/10^12/5 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 43) (by norm_num) (m := 5) (dU := 33490) (T := 291316980) (sig := 92) (aU := 2147) (gap := 38753947)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 43) (L := (43 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((291316980 : ℕ) : ℝ)) / (2 * π)) ≤ (17 + 6520454743/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((291316980 : ℕ) : ℝ))) (by norm_num) (k := 17)
        (f := (6520454743/10^10 : ℝ)) (c := (17 + 6520454743/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 5) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 44
    have hδ : (0 : ℝ) < ((23300/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((23300/10^12/6 : ℚ) : ℝ) := by norm_num
    have hu1 : ((23300/10^12/6 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 44) (by norm_num) (m := 6) (dU := 23300) (T := 488509984) (sig := 92) (aU := 2324) (gap := 61162616)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 44) (L := (44 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((488509984 : ℕ) : ℝ)) / (2 * π)) ≤ (18 + 1689934310/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((488509984 : ℕ) : ℝ))) (by norm_num) (k := 18)
        (f := (1689934310/10^10 : ℝ)) (c := (18 + 1689934310/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 6) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 45
    have hδ : (0 : ℝ) < ((16280/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((16280/10^12/7 : ℚ) : ℝ) := by norm_num
    have hu1 : ((16280/10^12/7 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 45) (by norm_num) (m := 7) (dU := 16280) (T := 797398875) (sig := 92) (aU := 2494) (gap := 95381241)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 45) (L := (45 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((797398875 : ℕ) : ℝ)) / (2 * π)) ≤ (18 + 6589885457/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((797398875 : ℕ) : ℝ))) (by norm_num) (k := 18)
        (f := (6589885457/10^10 : ℝ)) (c := (18 + 6589885457/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 7) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 46
    have hδ : (0 : ℝ) < ((11340/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((11340/10^12/8 : ℚ) : ℝ) := by norm_num
    have hu1 : ((11340/10^12/8 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 46) (by norm_num) (m := 8) (dU := 11340) (T := 1284120197) (sig := 92) (aU := 2651) (gap := 148306019)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 46) (L := (46 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((1284120197 : ℕ) : ℝ)) / (2 * π)) ≤ (19 + 1354626128/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((1284120197 : ℕ) : ℝ))) (by norm_num) (k := 19)
        (f := (1354626128/10^10 : ℝ)) (c := (19 + 1354626128/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 8) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 47
    have hδ : (0 : ℝ) < ((8080/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((8080/10^12/9 : ℚ) : ℝ) := by norm_num
    have hu1 : ((8080/10^12/9 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 47) (by norm_num) (m := 9) (dU := 8080) (T := 1996029891) (sig := 92) (aU := 2836) (gap := 227619375)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 47) (L := (47 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((1996029891 : ℕ) : ℝ)) / (2 * π)) ≤ (19 + 5765489538/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((1996029891 : ℕ) : ℝ))) (by norm_num) (k := 19)
        (f := (5765489538/10^10 : ℝ)) (c := (19 + 5765489538/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 9) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 48
    have hδ : (0 : ℝ) < ((6000/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((6000/10^12/11 : ℚ) : ℝ) := by norm_num
    have hu1 : ((6000/10^12/11 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 48) (by norm_num) (m := 11) (dU := 6000) (T := 3204848430) (sig := 93) (aU := 3050) (gap := 346582570)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 48) (L := (48 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((3204848430 : ℕ) : ℝ)) / (2 * π)) ≤ (20 + 500535981/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((3204848430 : ℕ) : ℝ))) (by norm_num) (k := 20)
        (f := (500535981/10^10 : ℝ)) (c := (20 + 500535981/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 11) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 49
    have hδ : (0 : ℝ) < ((4682/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4682/10^12/15 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4682/10^12/15 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 49) (by norm_num) (m := 15) (dU := 4682) (T := 5415123831) (sig := 93) (aU := 3275) (gap := 518958776)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 49) (L := (49 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((5415123831 : ℕ) : ℝ)) / (2 * π)) ≤ (20 + 5745845489/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((5415123831 : ℕ) : ℝ))) (by norm_num) (k := 20)
        (f := (5745845489/10^10 : ℝ)) (c := (20 + 5745845489/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 15) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 50
    have hδ : (0 : ℝ) < ((3889/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3889/10^12/20 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3889/10^12/20 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 50) (by norm_num) (m := 20) (dU := 3889) (T := 8466793105) (sig := 93) (aU := 3543) (gap := 753575355)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 50) (L := (50 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((8466793105 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 215406195/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((8466793105 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (215406195/10^10 : ℝ)) (c := (21 + 215406195/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 20) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 51
    have hδ : (0 : ℝ) < ((3625/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3625/10^12/28 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3625/10^12/28 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 51) (by norm_num) (m := 28) (dU := 3625) (T := 12399463961) (sig := 93) (aU := 3849) (gap := 1037917449)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 51) (L := (51 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((12399463961 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 4030420433/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((12399463961 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (4030420433/10^10 : ℝ)) (c := (21 + 4030420433/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 28) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 52
    have hδ : (0 : ℝ) < ((3803/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3803/10^12/39 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3803/10^12/39 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 52) (by norm_num) (m := 39) (dU := 3803) (T := 16139006408) (sig := 93) (aU := 4127) (gap := 1313524036)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 52) (L := (52 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((16139006408 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 6666279007/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((16139006408 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (6666279007/10^10 : ℝ)) (c := (21 + 6666279007/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 39) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 53
    have hδ : (0 : ℝ) < ((4088/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4088/10^12/48 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4088/10^12/48 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 53) (by norm_num) (m := 48) (dU := 4088) (T := 18290358817) (sig := 93) (aU := 4301) (gap := 1524171138)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 53) (L := (53 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((18290358817 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 7917628810/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((18290358817 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (7917628810/10^10 : ℝ)) (c := (21 + 7917628810/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 48) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 54
    have hδ : (0 : ℝ) < ((4311/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4311/10^12/54 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4311/10^12/54 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 54) (by norm_num) (m := 54) (dU := 4311) (T := 19412056863) (sig := 93) (aU := 4398) (gap := 1670398039)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 54) (L := (54 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((19412056863 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 8512831614/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((19412056863 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (8512831614/10^10 : ℝ)) (c := (21 + 8512831614/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 54) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 55
    have hδ : (0 : ℝ) < ((4386/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4386/10^12/56 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4386/10^12/56 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 55) (by norm_num) (m := 56) (dU := 4386) (T := 19757119193) (sig := 93) (aU := 4445) (gap := 1770251249)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 55) (L := (55 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((19757119193 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 8689026925/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((19757119193 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (8689026925/10^10 : ℝ)) (c := (21 + 8689026925/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 56) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 56
    have hδ : (0 : ℝ) < ((4508/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4508/10^12/59 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4508/10^12/59 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 56) (by norm_num) (m := 59) (dU := 4508) (T := 20210075547) (sig := 93) (aU := 4481) (gap := 1838818070)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 56) (L := (56 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((20210075547 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 8915700701/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((20210075547 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (8915700701/10^10 : ℝ)) (c := (21 + 8915700701/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 59) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · -- log index 57
    have hδ : (0 : ℝ) < ((4506/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4506/10^12/59 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4506/10^12/59 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hXe := rowEndpointX_eq_exp_P2 (L := 57) (by norm_num) (m := 59) (dU := 4506) (T := 20219045843) (sig := 93) (aU := 4496) (gap := 1886389443)
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      rw [hXe]
      positivity
    have hXm := endpointX_rpow_le_P2 (n := 57) (L := (57 : ℝ)) hδ hu hu1 (by norm_num) hXe
    have hc : Real.log ((((20219045843 : ℕ) : ℝ)) / (2 * π)) ≤ (21 + 8920138243/10^10 : ℝ) :=
      log_ratio_le_P2 (T := (((20219045843 : ℕ) : ℝ))) (by norm_num) (k := 21)
        (f := (8920138243/10^10 : ℝ)) (c := (21 + 8920138243/10^10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    exact b2_row_le_P2 (m := 59) (by norm_num) hδ hu (by norm_num)
      (by norm_num [envelopeFLowS3]) hc (by norm_num) hX0 hXm
      (by norm_num [envelopeFLowS3, envelopeB2BudgetS1k, PrintedRow.uQ, PrintedRow.deltaQ])
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow

/-- The exact statement of the LEAF envelope_B2_numeric_low_S3 of SPLIT_envelope_sigma2_low.lean,
derived from the proved twin envelope_B2_numeric_low_P2. -/
theorem envelope_B2_numeric_low_S3_proved {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex :=
  envelope_B2_numeric_low_P2 hr hlow

end LeanLab.KadiriLumley2014.Task92

/-
P0013 page 72, case b of the Type II bound, split once into two cited leaves:
the display obtained from 5.36, and the maximum of its ratio to x^{5/6} (log x)^{3/2}.
The constants κ2, κ6, κ7, κ9 enter through the paper's stated upper bounds
κ2 ≤ 1.93768 on page 57, κ6 = 0.60428 on page 58, κ7 ≤ 0.1281 on page 59 and κ9 ≤ 3.9086 on page 56;
every term of the display is monotone in them.
A float check of the display gives the ratio 0.2495513 at x = 2.16e20, decreasing in x.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Decomp119LeavesII

namespace LeanLab.HelfgottArcs.Decomp119LeavesIIS124CaseB
open LeanLab.HelfgottArcs.Decomp119
open Real Filter
open scoped Topology

/-- P0013 page 68 display 5.55: the function ̥(q) = e^γ log log q + 2.50637/log log q,
with q/φ(q) < ̥(q) by Rosser and Schoenfeld 1962 Theorem 15. -/
noncomputable def frakF (t : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log t) +
    2.50637 / Real.log (Real.log t)

/-- P0013 page 72, the display for case b obtained from 5.36 with θ = e^2, q ≤ y,
8y < |δ|q ≤ U, written with y = x^{1/3}/6, Q = x/U and the bounds for κ2, κ6, κ7, κ9. -/
noncomputable def caseBDisplay (x : ℝ) : ℝ :=
  let y := x ^ ((1 : ℝ) / 3) / 6
  let Q := x / U x
  let κ2 : ℝ := 1.93768
  let κ6 : ℝ := 0.60428
  let κ7 : ℝ := 0.1281
  let κ9 : ℝ := 3.9086
  2 * x * Real.sqrt (frakF y) / Real.sqrt (8 * y) *
      Real.sqrt ((Real.log (x / (U x * Real.exp 2 * (8 * y))) +
          Real.log (3 * y) * Real.log (Real.log (x / (3 * U x * y)) /
            Real.log (8 * Real.exp 2 / 3))) *
        (κ6 * Real.log (x / (U x * Real.exp 2 * (2 * y))) + 2 * κ7)) +
    2 * κ2 / 3 * (x / Real.sqrt (16 * y) *
        (Real.log (8 * Real.exp 2 * y) ^ ((3 : ℝ) / 2) - Real.log y ^ ((3 : ℝ) / 2)) +
      x / 4 / Real.sqrt (Q - y) *
        (Real.log (Real.exp 2 * U x) ^ ((3 : ℝ) / 2) - Real.log y ^ ((3 : ℝ) / 2))) +
    (κ2 / Real.sqrt (2 * (1 - y / Q)) *
        (Real.sqrt (Real.log (V x)) + Real.sqrt (1 / Real.log (V x))) + κ9) *
      (x / Real.sqrt (V x)) +
    κ2 * Real.sqrt (2 * frakF y) *
      Real.sqrt (Real.log (Real.exp 2 * U x) / Real.log (8 * Real.exp 2 / 3)) *
      (x / Real.sqrt (U x))

private lemma log_one_add_bounds_z7m4 (v : ℝ) (hv : |v| < 1) (n : ℕ) : -(∑ i ∈ Finset.range n, (-v) ^ (i + 1) / (i + 1 : ℝ)) - |v| ^ (n + 1) / (1 - |v|) ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ -(∑ i ∈ Finset.range n, (-v) ^ (i + 1) / (i + 1 : ℝ)) + |v| ^ (n + 1) / (1 - |v|) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -v) (by simpa using hv) n; have hb := abs_le.mp h; simp only [abs_neg, sub_neg_eq_add] at hb
  constructor <;> linarith [hb.1, hb.2]
private lemma log_one_add_two_z7m4 (v : ℝ) (hv : |v| < 1) :
    |Real.log (1 + v) - (v - v ^ 2 / 2)| ≤ |v| ^ 3 / (1 - |v|) := by
  have h := log_one_add_bounds_z7m4 v hv 2
  have hsum : ∑ i ∈ Finset.range 2, (-v) ^ (i + 1) / (i + 1 : ℝ) = -v + v ^ 2 / 2 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum] at h; rw [abs_le]
  constructor <;> linarith [h.1, h.2]
private lemma sum_range_diff_z7m4 (f : ℕ → ℝ) : ∀ d : ℕ, ∑ j ∈ Finset.range d, (f j - f (j + 1)) = f 0 - f d
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, sum_range_diff_z7m4 f d]; ring
private lemma shifted_telescope_z7m4 (f : ℕ → ℝ) (N m : ℕ) (hm : N ≤ m) : ∑ j ∈ Finset.range (m - N), (f (N + j) - f (N + j + 1)) = f N - f m := by
  have h := sum_range_diff_z7m4 (fun j => f (N + j)) (m - N); have hNm : N + (m - N) = m := (by omega); simpa [hNm, ← Nat.add_assoc] using h
private lemma seq_step_z7m4 (k : ℕ) (hk : 1 ≤ k) : Real.eulerMascheroniSeq (k + 1) - Real.eulerMascheroniSeq k = ((k + 1 : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((k + 1 : ℕ) : ℝ)) := by
  unfold Real.eulerMascheroniSeq
  have hH : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_succ k); simpa [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] using hq
  have hlog : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ) = Real.log (1 + 1 / ((k + 1 : ℕ) : ℝ)) := by
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := (by positivity); have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := (by positivity); rw [← Real.log_div hk2.ne' hk1.ne']; congr 1; field_simp [hk1.ne']
  rw [hH]; push_cast at hlog ⊢; linarith [hlog]
private lemma seq_sub_seq_eq_sum_a_z7m4 (N m : ℕ) (hN : 1 ≤ N) (hm : N ≤ m) : (Real.eulerMascheroniSeq m - Real.eulerMascheroniSeq N) = ∑ j ∈ Finset.range (m - N), (((N + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((N + 1 + j : ℕ) : ℝ))) := by
  have hmain : ∀ d : ℕ, Real.eulerMascheroniSeq (N + d) - Real.eulerMascheroniSeq N = ∑ j ∈ Finset.range d, (((N + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((N + 1 + j : ℕ) : ℝ))) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep := seq_step_z7m4 (N + d) (by omega); have hidx : N + d + 1 = N + 1 + d := (by omega); have hgoal : N + (d + 1) = N + d + 1 := (by omega); rw [hgoal]
        calc Real.eulerMascheroniSeq (N + d + 1) - Real.eulerMascheroniSeq N = (Real.eulerMascheroniSeq (N + d + 1) - Real.eulerMascheroniSeq (N + d)) + (Real.eulerMascheroniSeq (N + d) - Real.eulerMascheroniSeq N) := by ring
          _ = (((N + d + 1 : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((N + d + 1 : ℕ) : ℝ))) + ∑ j ∈ Finset.range d, (((N + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((N + 1 + j : ℕ) : ℝ))) := by
              rw [hstep, ih]
          _ = ∑ j ∈ Finset.range (d + 1), (((N + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((N + 1 + j : ℕ) : ℝ))) := by
              rw [Finset.sum_range_succ]; rw [add_comm (∑ j ∈ Finset.range d, (((N + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((N + 1 + j : ℕ) : ℝ))))]; congr 1; rw [hidx]
  have h := hmain (m - N); have hNm : N + (m - N) = m := (by omega); simpa [hNm, ← Nat.add_assoc] using h
private lemma a_bounds_z7m4 (k : ℕ) (hk : 4 ≤ k) : 1 / (2 * (k : ℝ) ^ 2) - 1 / (3 * (k : ℝ) ^ 3) - 2 / (k : ℝ) ^ 4 ≤ (k : ℝ)⁻¹ - Real.log (1 + 1 / (k : ℝ)) ∧ (k : ℝ)⁻¹ - Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); have hkpos : (0 : ℝ) < (k : ℝ) := (by positivity); have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := (by linarith); set v : ℝ := (1 : ℝ) / (k : ℝ) with hvdef
  have hv : |v| < 1 := by
    rw [hvdef, abs_of_pos (by positivity), div_lt_one hkpos]; exact_mod_cast (by omega : 1 < k)
  have h := log_one_add_bounds_z7m4 v hv 3
  have hsum : ∑ i ∈ Finset.range 3, (-v) ^ (i + 1) / (i + 1 : ℝ) = -v + v ^ 2 / 2 - v ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum] at h; have hv_abs : |v| = v := abs_of_pos (by rw [hvdef]; positivity)
  have hdiv : |v| ^ (3 + 1) / (1 - |v|) = 1 / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) := by
    rw [hv_abs, hvdef, div_pow, one_pow, div_div]; have h1 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := (by field_simp [hkpos.ne']); rw [h1]; field_simp [hkpos.ne', hk1pos.ne']
  rw [hdiv] at h; have hlog_ge : v - v ^ 2 / 2 + v ^ 3 / 3 - 1 / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) ≤ Real.log (1 + v) := (by linarith [h.1]); have hlog_hi : Real.log (1 + v) ≤ v - v ^ 2 / 2 + v ^ 3 / 3 + 1 / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) := (by linarith [h.2]); have hv1 : v = (k : ℝ)⁻¹ := by rw [hvdef, one_div]
  have hv2 : v ^ 2 = 1 / (k : ℝ) ^ 2 := by
    rw [hv1, one_div, inv_pow]
  have hv3 : v ^ 3 = 1 / (k : ℝ) ^ 3 := by
    rw [hv1, one_div, inv_pow]
  have hv4 : v ^ 4 = 1 / (k : ℝ) ^ 4 := by
    rw [hv1, one_div, inv_pow]
  have herr2 : 1 / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) ≤ 2 / (k : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; field_simp [hkpos.ne']; nlinarith [hkR]
  have herr3 : 1 / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) ≤ 1 / (3 * (k : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; field_simp [hkpos.ne']; nlinarith [hkR]
  constructor
  · have hvone : (k : ℝ)⁻¹ = v := by rw [hv1]
    rw [hvone]
    have c2 : (1 : ℝ) / (k : ℝ) ^ 2 / 2 = 1 / (2 * (k : ℝ) ^ 2) := by
      field_simp [hkpos.ne']
    have c3 : (1 : ℝ) / (k : ℝ) ^ 3 / 3 = 1 / (3 * (k : ℝ) ^ 3) := by
      field_simp [hkpos.ne']
    rw [hv2, hv3] at hlog_hi; rw [c2, c3] at hlog_hi; linarith [hlog_hi, herr2]
  · have hvone : (k : ℝ)⁻¹ = v := by rw [hv1]
    rw [hvone]
    have c2 : (1 : ℝ) / (k : ℝ) ^ 2 / 2 = 1 / (2 * (k : ℝ) ^ 2) := by
      field_simp [hkpos.ne']
    have c3 : (1 : ℝ) / (k : ℝ) ^ 3 / 3 = 1 / (3 * (k : ℝ) ^ 3) := by
      field_simp [hkpos.ne']
    rw [hv2, hv3] at hlog_ge; rw [c2, c3] at hlog_ge; linarith [hlog_ge, herr3]
private lemma hm_to_real_inv_z7m4 (N m : ℕ) (hm : N ≤ m) : ((N + (m - N) : ℕ) : ℝ) = (m : ℝ) := by
  norm_cast; omega
private lemma telesc_inv2_upper_z7m4 (N m : ℕ) (hN : 2 ≤ N) (hm : N ≤ m) : ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / (N : ℝ) := by
  have hpoint : ∀ j : ℕ, ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ) := by
    intro j; have hkpos : (0 : ℝ) < ((N + j : ℕ) : ℝ) := (by positivity); have hk1 : ((N + j + 1 : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := (by push_cast; ring); have hkN : ((N + 1 + j : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [hkN, hk1]; field_simp [hkpos.ne', (by positivity : ((N + j : ℕ) : ℝ) + 1 ≠ 0)]; nlinarith [hkpos]
  have hsum : ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 ≤ ∑ j ∈ Finset.range (m - N), (1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ)) := Finset.sum_le_sum (s := Finset.range (m - N)) (fun j _ => hpoint j); have htel := sum_range_diff_z7m4 (fun j : ℕ => 1 / ((N + j : ℕ) : ℝ)) (m - N)
  have hterm : ∀ j : ℕ, (1 / ((N + j : ℕ) : ℝ) - 1 / ((N + (j + 1) : ℕ) : ℝ)) = 1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ) := by
    intro j; rw [← Nat.add_assoc]
  simp_rw [hterm] at htel; rw [htel, hm_to_real_inv_z7m4 N m hm] at hsum; simp only [Nat.add_zero] at hsum
  have hle : 1 / (N : ℝ) - 1 / (m : ℝ) ≤ 1 / (N : ℝ) := by
    have : 0 ≤ 1 / (m : ℝ) := (by positivity); linarith
  linarith
private lemma telesc_inv2_lower_z7m4 (N m : ℕ) (hN : 2 ≤ N) (hm : N ≤ m) : 1 / ((N + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := by
  have hpoint : ∀ j : ℕ, 1 / (((N + 1 + j : ℕ) : ℝ)) - 1 / (((N + 1 + j + 1 : ℕ) : ℝ)) ≤ ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := by
    intro j; have hkpos : (0 : ℝ) < ((N + 1 + j : ℕ) : ℝ) := (by positivity); have hk1 : ((N + 1 + j + 1 : ℕ) : ℝ) = ((N + 1 + j : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [hk1]; field_simp [hkpos.ne', (by positivity : ((N + 1 + j : ℕ) : ℝ) + 1 ≠ 0)]; nlinarith [hkpos]
  have hsum : ∑ j ∈ Finset.range (m - N), (1 / ((N + 1 + j : ℕ) : ℝ) - 1 / ((N + 1 + j + 1 : ℕ) : ℝ)) ≤ ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := Finset.sum_le_sum (s := Finset.range (m - N)) (fun j _ => hpoint j); have htel := sum_range_diff_z7m4 (fun j : ℕ => 1 / ((N + 1 + j : ℕ) : ℝ)) (m - N)
  have hterm : ∀ j : ℕ, (1 / ((N + 1 + j : ℕ) : ℝ) - 1 / ((N + 1 + (j + 1) : ℕ) : ℝ)) = 1 / ((N + 1 + j : ℕ) : ℝ) - 1 / ((N + 1 + j + 1 : ℕ) : ℝ) := by
    intro j; have hx : N + 1 + (j + 1) = N + 1 + j + 1 := (by omega); rw [hx]
  simp_rw [hterm] at htel; have hend : N + 1 + (m - N) = m + 1 := (by omega); rw [htel, show N + 1 + 0 = N + 1 by omega, hend] at hsum; simpa [Nat.cast_add, Nat.cast_one] using hsum
private lemma telesc_inv3_upper_z7m4 (N m : ℕ) (hN : 2 ≤ N) (hm : N ≤ m) : ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 ≤ 1 / (2 * (N : ℝ) ^ 2) := by
  have hpoint : ∀ j : ℕ, ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 ≤ (1 / 2) * (1 / ((N + j : ℕ) : ℝ) ^ 2 - 1 / ((N + j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j; have hkpos : (0 : ℝ) < ((N + j : ℕ) : ℝ) := (by positivity); have hk1 : ((N + j + 1 : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := (by push_cast; ring); have hkN : ((N + 1 + j : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [hkN, hk1]; field_simp [hkpos.ne', (by positivity : ((N + j : ℕ) : ℝ) + 1 ≠ 0)]; nlinarith [hkpos]
  have hsum : ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 ≤ ∑ j ∈ Finset.range (m - N), (1 / 2) * (1 / ((N + j : ℕ) : ℝ) ^ 2 - 1 / ((N + j + 1 : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum (s := Finset.range (m - N)) (fun j _ => hpoint j); rw [← Finset.mul_sum] at hsum; have hsum' := hsum; have htel := sum_range_diff_z7m4 (fun j : ℕ => 1 / ((N + j : ℕ) : ℝ) ^ 2) (m - N)
  have hterm : ∀ j : ℕ, (1 / ((N + j : ℕ) : ℝ) ^ 2 - 1 / ((N + (j + 1) : ℕ) : ℝ) ^ 2) = 1 / ((N + j : ℕ) : ℝ) ^ 2 - 1 / ((N + j + 1 : ℕ) : ℝ) ^ 2 := by
    intro j; rw [← Nat.add_assoc]
  simp_rw [hterm] at htel; rw [htel, hm_to_real_inv_z7m4 N m hm] at hsum'; simp only [Nat.add_zero] at hsum'
  have : (1 / 2) * (1 / (N : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
    have hle : 1 / (N : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
      have : 0 ≤ 1 / (m : ℝ) ^ 2 := (by positivity); linarith
    have h := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (1 / 2) * (1 / (N : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2) ≤ (1 / 2) * (1 / (N : ℝ) ^ 2) := h
      _ = 1 / (2 * (N : ℝ) ^ 2) := by ring
  linarith
private lemma telesc_inv3_lower_z7m4 (N m : ℕ) (hN : 2 ≤ N) (hm : N ≤ m) : 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 := by
  have hpoint : ∀ j : ℕ, (1 / 2) * (1 / ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1 / ((N + 1 + j + 1 : ℕ) : ℝ) ^ 2) ≤ ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 := by
    intro j; have hkpos : (0 : ℝ) < ((N + 1 + j : ℕ) : ℝ) := (by positivity); have hk1 : ((N + 1 + j + 1 : ℕ) : ℝ) = ((N + 1 + j : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [hk1]; field_simp [hkpos.ne', (by positivity : ((N + 1 + j : ℕ) : ℝ) + 1 ≠ 0)]; nlinarith [hkpos]
  have hsum : ∑ j ∈ Finset.range (m - N), ((1 / 2) * (1 / ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1 / ((N + 1 + j + 1 : ℕ) : ℝ) ^ 2)) ≤ ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 := Finset.sum_le_sum (s := Finset.range (m - N)) (fun j _ => hpoint j); rw [← Finset.mul_sum] at hsum; have htel := sum_range_diff_z7m4 (fun j : ℕ => 1 / ((N + 1 + j : ℕ) : ℝ) ^ 2) (m - N)
  have hterm : ∀ j : ℕ, (1 / ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1 / ((N + 1 + (j + 1) : ℕ) : ℝ) ^ 2) = 1 / ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1 / ((N + 1 + j + 1 : ℕ) : ℝ) ^ 2 := by
    intro j; have hx : N + 1 + (j + 1) = N + 1 + j + 1 := (by omega); rw [hx]
  simp_rw [hterm] at htel; have hend : N + 1 + (m - N) = m + 1 := (by omega); rw [htel, show N + 1 + 0 = N + 1 by omega, hend] at hsum; have hstart : 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) = (1 / 2) * (1 / (((N + 1 : ℕ) : ℝ)) ^ 2 - 1 / (((m + 1 : ℕ) : ℝ)) ^ 2) := (by ring); linarith
private lemma telesc_inv4_upper_z7m4 (N m : ℕ) (hN : 2 ≤ N) (hm : N ≤ m) : ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 ≤ 1 / (3 * (N : ℝ) ^ 3) := by
  have hpoint : ∀ j : ℕ, ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 ≤ (1 / 3) * (1 / ((N + j : ℕ) : ℝ) ^ 3 - 1 / ((N + j + 1 : ℕ) : ℝ) ^ 3) := by
    intro j; have hkpos : (0 : ℝ) < ((N + j : ℕ) : ℝ) := (by positivity); have hk1 : ((N + j + 1 : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := (by push_cast; ring); have hkN : ((N + 1 + j : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [hkN, hk1]; field_simp [hkpos.ne', (by positivity : ((N + j : ℕ) : ℝ) + 1 ≠ 0)]; nlinarith [hkpos]
  have hsum : ∑ j ∈ Finset.range (m - N), ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 ≤ ∑ j ∈ Finset.range (m - N), (1 / 3) * (1 / ((N + j : ℕ) : ℝ) ^ 3 - 1 / ((N + j + 1 : ℕ) : ℝ) ^ 3) := Finset.sum_le_sum (s := Finset.range (m - N)) (fun j _ => hpoint j); rw [← Finset.mul_sum] at hsum; have htel := sum_range_diff_z7m4 (fun j : ℕ => 1 / ((N + j : ℕ) : ℝ) ^ 3) (m - N)
  have hterm : ∀ j : ℕ, (1 / ((N + j : ℕ) : ℝ) ^ 3 - 1 / ((N + (j + 1) : ℕ) : ℝ) ^ 3) = 1 / ((N + j : ℕ) : ℝ) ^ 3 - 1 / ((N + j + 1 : ℕ) : ℝ) ^ 3 := by
    intro j; rw [← Nat.add_assoc]
  simp_rw [hterm] at htel; rw [htel, hm_to_real_inv_z7m4 N m hm] at hsum; simp only [Nat.add_zero] at hsum
  have : (1 / 3) * (1 / (N : ℝ) ^ 3 - 1 / (m : ℝ) ^ 3) ≤ 1 / (3 * (N : ℝ) ^ 3) := by
    have hle : 1 / (N : ℝ) ^ 3 - 1 / (m : ℝ) ^ 3 ≤ 1 / (N : ℝ) ^ 3 := by
      have : 0 ≤ 1 / (m : ℝ) ^ 3 := (by positivity); linarith
    have h := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    calc (1 / 3) * (1 / (N : ℝ) ^ 3 - 1 / (m : ℝ) ^ 3) ≤ (1 / 3) * (1 / (N : ℝ) ^ 3) := h
      _ = 1 / (3 * (N : ℝ) ^ 3) := by ring
  linarith
private theorem gamma_bounds_z7m4 : (577209 / 1000000 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < (577227 / 1000000 : ℝ) := by
  have h200 : (1 : ℝ) < 200 := by norm_num
  have hHlo : (5.8780309481 : ℝ) ≤ (harmonic 200 : ℝ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hHhi : (harmonic 200 : ℝ) ≤ (5.8780309482 : ℝ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hL2lo : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le; have hL2hi : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le; have hL5lo : (1.6094379123 : ℝ) ≤ Real.log 5 := Real.log_five_gt_d9.le; have hL5hi : Real.log 5 ≤ (1.6094379126 : ℝ) := Real.log_five_lt_d9.le
  have hlog200 : Real.log (200 : ℝ) = 3 * Real.log 2 + 2 * Real.log 5 := by
    have h200eq : (200 : ℝ) = 2 ^ (3 : ℕ) * 5 ^ (2 : ℕ) := (by norm_num); rw [h200eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
  have hlog200lo : (5.298317365 : ℝ) ≤ Real.log (200 : ℝ) := by
    rw [hlog200]; nlinarith
  have hlog200hi : Real.log (200 : ℝ) ≤ (5.298317369 : ℝ) := by
    rw [hlog200]; nlinarith
  have hv200 : |(1 : ℝ) / (200 : ℝ)| < 1 := (by norm_num); have hlog1p3 := log_one_add_bounds_z7m4 (1 / (200 : ℝ)) hv200 3
  have hsum3 : ∑ i ∈ Finset.range 3, (-(1 / (200 : ℝ))) ^ (i + 1) / (i + 1 : ℝ) = -(1 / (200 : ℝ)) + (1 / (200 : ℝ)) ^ 2 / 2 - (1 / (200 : ℝ)) ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum3] at hlog1p3
  have herr3 : |(1 : ℝ) / (200 : ℝ)| ^ (3 + 1) / (1 - |(1 : ℝ) / (200 : ℝ)|) ≤ 0.000000001 := by
    norm_num
  have hlog1plo : (0.0049875408 : ℝ) ≤ Real.log (1 + 1 / (200 : ℝ)) := by
    nlinarith [hlog1p3.1, herr3]
  have hlog1phi : Real.log (1 + 1 / (200 : ℝ)) ≤ (0.0049875425 : ℝ) := by
    nlinarith [hlog1p3.2, herr3]
  have hseqN_eq : Real.eulerMascheroniSeq 200 = (harmonic 200 : ℝ) - Real.log (200 : ℝ) - Real.log (1 + 1 / (200 : ℝ)) := by
    unfold Real.eulerMascheroniSeq
    have hlog : Real.log ((200 : ℕ) + 1 : ℝ) = Real.log (200 : ℝ) + Real.log (1 + 1 / (200 : ℝ)) := by
      have harg : ((200 : ℕ) + 1 : ℝ) = (200 : ℝ) * (1 + 1 / (200 : ℝ)) := by
        push_cast; field_simp
      rw [harg, Real.log_mul (by norm_num) (by positivity)]
    rw [hlog]; ring
  have hseqNlo : (5.8780309481 : ℝ) - 5.298317369 - 0.0049875425 ≤ Real.eulerMascheroniSeq 200 := by
    rw [hseqN_eq]; linarith
  have hseqNhi : Real.eulerMascheroniSeq 200 ≤ (5.8780309482 : ℝ) - 5.298317365 - 0.0049875408 := by
    rw [hseqN_eq]; linarith
  let sum_a : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m - 200), (((200 + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((200 + 1 + j : ℕ) : ℝ)))
  have hsum_a_hi : ∀ m : ℕ, 200 ≤ m → sum_a m ≤ 1 / (2 * (200 : ℝ)) := by
    intro m hm
    have hterm : ∀ j ∈ Finset.range (m - 200), (((200 + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((200 + 1 + j : ℕ) : ℝ))) ≤ 1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) := by
      intro j hj; exact (a_bounds_z7m4 (200 + 1 + j) (by omega)).2
    have hsum1 := Finset.sum_le_sum (s := Finset.range (m - 200)) hterm
    have hmul : ∑ j ∈ Finset.range (m - 200), 1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) = (1 / 2) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj; rw [one_div, mul_inv, inv_pow]; ring
    have htele := telesc_inv2_upper_z7m4 200 m (by norm_num) hm
    have hfin : (1 / 2) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 ≤ (1 / 2) * (1 / (200 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left htele (by norm_num)
    change sum_a m ≤ 1 / (2 * (200 : ℝ))
    calc sum_a m ≤ ∑ j ∈ Finset.range (m - 200), 1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) := hsum1
      _ = (1 / 2) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := hmul
      _ ≤ (1 / 2) * (1 / (200 : ℝ)) := hfin
      _ = 1 / (2 * (200 : ℝ)) := by ring
  have hsum_a_lo : ∀ m : ℕ, 200 ≤ m → (1 / ((200 + 1 : ℕ) : ℝ)) / 2 - 1 / (6 * (200 : ℝ) ^ 2) - 2 / (3 * (200 : ℝ) ^ 3) - 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤ sum_a m := by
    intro m hm
    have hterm : ∀ j ∈ Finset.range (m - 200), 1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) - 1 / (3 * ((200 + 1 + j : ℕ) : ℝ) ^ 3) - 2 / ((200 + 1 + j : ℕ) : ℝ) ^ 4 ≤ (((200 + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((200 + 1 + j : ℕ) : ℝ))) := by
      intro j hj; exact (a_bounds_z7m4 (200 + 1 + j) (by omega)).1
    have hsum1 : ∑ j ∈ Finset.range (m - 200), (1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) - 1 / (3 * ((200 + 1 + j : ℕ) : ℝ) ^ 3) - 2 / ((200 + 1 + j : ℕ) : ℝ) ^ 4) ≤ sum_a m := Finset.sum_le_sum (s := Finset.range (m - 200)) hterm
    have hsum_eq : ∑ j ∈ Finset.range (m - 200), (1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) - 1 / (3 * ((200 + 1 + j : ℕ) : ℝ) ^ 3) - 2 / ((200 + 1 + j : ℕ) : ℝ) ^ 4) = (1 / 2) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 - (1 / 3) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 - 2 * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj; have hv : ∃ v : ℝ, v = (((200 + 1 + j : ℕ) : ℝ))⁻¹ := ⟨_, rfl⟩
      have h1 : (1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2)) = (1 / 2) * ((((200 + 1 + j : ℕ) : ℝ))⁻¹ ^ 2) := by
        rw [one_div, mul_inv, inv_pow]; ring
      have h2 : (1 / (3 * ((200 + 1 + j : ℕ) : ℝ) ^ 3)) = (1 / 3) * ((((200 + 1 + j : ℕ) : ℝ))⁻¹ ^ 3) := by
        rw [one_div, mul_inv, inv_pow]; ring
      have h3 : (2 / ((200 + 1 + j : ℕ) : ℝ) ^ 4) = 2 * ((((200 + 1 + j : ℕ) : ℝ))⁻¹ ^ 4) := by
        rw [div_eq_mul_inv, inv_pow]
      rw [h1, h2, h3]
    have hS2 := telesc_inv2_lower_z7m4 200 m (by norm_num) hm; have hS3 := telesc_inv3_upper_z7m4 200 m (by norm_num) hm; have hS4 := telesc_inv4_upper_z7m4 200 m (by norm_num) hm; have hS3nn : 0 ≤ ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 := Finset.sum_nonneg (fun j hj => by positivity); have hS4nn : 0 ≤ ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 := Finset.sum_nonneg (fun j hj => by positivity); have h2mul : (1 / 2) * (1 / ((200 + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hS2 (by norm_num); have h3mul : (1 / 3) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 ≤ (1 / 3) * (1 / (2 * (200 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hS3 (by norm_num); have h4mul : 2 * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 ≤ 2 * (1 / (3 * (200 : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hS4 (by norm_num)
    have hkey : (1 / ((200 + 1 : ℕ) : ℝ)) / 2 - 1 / (6 * (200 : ℝ) ^ 2) - 2 / (3 * (200 : ℝ) ^ 3) - 1 / (2 * ((m + 1 : ℕ) : ℝ)) = (1 / 2) * (1 / ((200 + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) - (1 / 3) * (1 / (2 * (200 : ℝ) ^ 2)) - 2 * (1 / (3 * (200 : ℝ) ^ 3)) := by
      ring
    rw [hkey]
    calc (1 / 2) * (1 / ((200 + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) - (1 / 3) * (1 / (2 * (200 : ℝ) ^ 2)) - 2 * (1 / (3 * (200 : ℝ) ^ 3)) ≤ (1 / 2) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 - (1 / 3) * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 3 - 2 * ∑ j ∈ Finset.range (m - 200), ((200 + 1 + j : ℕ) : ℝ)⁻¹ ^ 4 := by
            linarith [h2mul, h3mul, h4mul]
      _ = ∑ j ∈ Finset.range (m - 200), (1 / (2 * ((200 + 1 + j : ℕ) : ℝ) ^ 2) - 1 / (3 * ((200 + 1 + j : ℕ) : ℝ) ^ 3) - 2 / ((200 + 1 + j : ℕ) : ℝ) ^ 4) := hsum_eq.symm
      _ ≤ sum_a m := hsum1
  set Ulim : ℝ := (1 / (2 * (200 : ℝ))) + ((5.8780309482 : ℝ) - 5.298317365 - 0.0049875408) with hUdef
  have hUlim_gt : Ulim < (577227 / 1000000 : ℝ) := by
    rw [hUdef]; norm_num
  have hupper_event : ∀ᶠ m : ℕ in atTop, Real.eulerMascheroniSeq m ≤ Ulim := by
    rw [eventually_atTop]
    refine ⟨200, fun m hm => ?_⟩
    have heq := seq_sub_seq_eq_sum_a_z7m4 200 m (by norm_num) hm; have hsumhi := hsum_a_hi m hm; have hsumdef : sum_a m = ∑ j ∈ Finset.range (m - 200), (((200 + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((200 + 1 + j : ℕ) : ℝ))) := rfl
    have : Real.eulerMascheroniSeq m = Real.eulerMascheroniSeq 200 + sum_a m := by
      rw [hsumdef, ← heq]; ring
    rw [this, hUdef]; linarith
  have hgammaU : Real.eulerMascheroniConstant ≤ Ulim := le_of_tendsto Real.tendsto_eulerMascheroniSeq hupper_event; set Llim : ℝ := ((5.8780309481 : ℝ) - 5.298317369 - 0.0049875425) + 1 / ((200 + 1 : ℕ) : ℝ) / 2 - 1 / (6 * (200 : ℝ) ^ 2) - 2 / (3 * (200 : ℝ) ^ 3) with hLdef
  have hLlim_lt : (577209 / 1000000 : ℝ) < Llim := by
    rw [hLdef]; norm_num
  let Lfun : ℕ → ℝ := fun m => Llim - 1 / (2 * ((m + 1 : ℕ) : ℝ))
  have hLfun_tend : Tendsto Lfun atTop (𝓝 Llim) := by
    have hbase : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat; have hmul := hbase.const_mul (1 / 2 : ℝ)
    have hmul' : Tendsto (fun m : ℕ => (1 / 2) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hmul
    have hterm_tend : Tendsto (fun m : ℕ => 1 / (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      refine hmul'.congr' ?_
      filter_upwards with m
      push_cast; field_simp
    have hzero : Tendsto (fun m : ℕ => Llim - 1 / (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 Llim) := by
      simpa using (tendsto_const_nhds (x := Llim)).sub hterm_tend
    simpa [Lfun] using hzero
  have hlower_event : ∀ᶠ m : ℕ in atTop, Lfun m ≤ Real.eulerMascheroniSeq m := by
    rw [eventually_atTop]
    refine ⟨200, fun m hm => ?_⟩
    have heq := seq_sub_seq_eq_sum_a_z7m4 200 m (by norm_num) hm; have hsumlo := hsum_a_lo m hm; have hseqN := hseqNlo; have hsumdef : sum_a m = ∑ j ∈ Finset.range (m - 200), (((200 + 1 + j : ℕ) : ℝ)⁻¹ - Real.log (1 + 1 / ((200 + 1 + j : ℕ) : ℝ))) := rfl
    have : Real.eulerMascheroniSeq m = Real.eulerMascheroniSeq 200 + sum_a m := by
      rw [hsumdef, ← heq]; ring
    rw [this]; dsimp only [Lfun]; rw [hLdef]; have hcast : ((200 + 1 : ℕ) : ℝ) = 201 := (by norm_num); rw [hcast]; linarith
  have hgammaL : Llim ≤ Real.eulerMascheroniConstant := le_of_tendsto_of_tendsto hLfun_tend Real.tendsto_eulerMascheroniSeq hlower_event
  constructor
  · exact lt_of_lt_of_le hLlim_lt hgammaL
  · exact lt_of_le_of_lt hgammaU hUlim_gt
private theorem exp_gamma_bounds_z7m4 : (178106 / 100000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant ∧ Real.exp Real.eulerMascheroniConstant ≤ (178110 / 100000 : ℝ) := by
  constructor
  ·
    have hg : (577209 / 1000000 : ℝ) ≤ Real.eulerMascheroniConstant := (gamma_bounds_z7m4).1.le; have hg0 : (0 : ℝ) ≤ (577209 / 1000000 : ℝ) := (by norm_num); have hsum := Real.sum_le_exp_of_nonneg hg0 8; have hmono : Real.exp (577209 / 1000000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := Real.exp_le_exp.mpr hg
    have hnum : (178106 / 100000 : ℝ) ≤ ∑ i ∈ Finset.range 8, (577209 / 1000000 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have hg : Real.eulerMascheroniConstant ≤ (577227 / 1000000 : ℝ) := (gamma_bounds_z7m4).2.le
    have hg1 : (577227 / 1000000 : ℝ) ≤ 1 := (by norm_num); have hg0 : (0 : ℝ) ≤ (577227 / 1000000 : ℝ) := (by norm_num); have hmono : Real.exp Real.eulerMascheroniConstant ≤ Real.exp (577227 / 1000000 : ℝ) := Real.exp_le_exp.mpr hg; have hb := Real.exp_bound' (x := (577227 / 1000000 : ℝ)) hg0 hg1 (n := 8) (by norm_num)
    have hnum : (∑ m ∈ Finset.range 8, (577227 / 1000000 : ℝ) ^ m / (m.factorial : ℝ)) + (577227 / 1000000 : ℝ) ^ 8 * (8 + 1) / (((Nat.factorial 8 : ℕ) : ℝ) * 8) ≤ (178110 / 100000 : ℝ) := by
      simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
    linarith
private lemma log_sqrt6_eq_z7m4 : Real.log (Real.sqrt 6) = (Real.log 2 + Real.log 3) / 2 := by
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
private lemma log2000_eq_z7m4 : Real.log (2000 : ℝ) = 4 * Real.log 2 + 3 * Real.log 5 := by
  rw [show (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
private lemma log500_eq_z7m4 : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
  rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
private lemma log250_eq_z7m4 : Real.log (250 : ℝ) = Real.log 2 + 3 * Real.log 5 := by
  rw [show (250 : ℝ) = 2 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
private lemma log8_eq_z7m4 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
private lemma log4_eq_z7m4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
private lemma cA_eq_z7m4 : Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3) = 2 + (9 / 2) * Real.log 2 + 3 * Real.log 5 - (1 / 2) * Real.log 3 := by
  have hp1 : (0 : ℝ) < 2000 * Real.sqrt 6 := (by positivity); rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hp1.ne' (Real.exp_pos 2).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, log2000_eq_z7m4, log_sqrt6_eq_z7m4]; ring
private lemma cB_eq_z7m4 : Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3) = 2 + (5 / 2) * Real.log 2 + 3 * Real.log 5 - (1 / 2) * Real.log 3 := by
  have hp1 : (0 : ℝ) < 500 * Real.sqrt 6 := (by positivity); rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hp1.ne' (Real.exp_pos 2).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, log500_eq_z7m4, log_sqrt6_eq_z7m4]; ring
private lemma cR_eq_z7m4 : Real.log (250 * Real.sqrt 6) = (3 / 2) * Real.log 2 + (1 / 2) * Real.log 3 + 3 * Real.log 5 := by
  rw [Real.log_mul (by norm_num) (by positivity), log250_eq_z7m4, log_sqrt6_eq_z7m4]; ring
private lemma c7_eq_z7m4 : Real.log (8 * Real.exp 2 / 3) = 2 + 3 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (Real.exp_pos 2).ne', log8_eq_z7m4, Real.log_exp]; ring
private lemma c8_eq_z7m4 : Real.log (4 * Real.exp 2 / 3) = 2 + 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (Real.exp_pos 2).ne', log4_eq_z7m4, Real.log_exp]; ring
private lemma c9_eq_z7m4 : Real.log (500 * Real.sqrt 6 * Real.exp 2) = 2 + (5 / 2) * Real.log 2 + (1 / 2) * Real.log 3 + 3 * Real.log 5 := by
  have hp1 : (0 : ℝ) < 500 * Real.sqrt 6 := (by positivity); rw [Real.log_mul hp1.ne' (Real.exp_pos 2).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, log500_eq_z7m4, log_sqrt6_eq_z7m4]; ring
private lemma log6_eq_z7m4 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
private lemma log_13_824_eq_z7m4 : Real.log (13.824 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 - 3 * Real.log 5 := by
  have h : (13.824 : ℝ) = ((12 : ℝ) / 5) ^ (3 : ℕ) := (by norm_num); rw [h, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  rw [h12]; ring
private lemma log_3_125_eq_z7m4 : Real.log (3.125 : ℝ) = 2 * Real.log 5 - 3 * Real.log 2 := by
  have h : (3.125 : ℝ) = (25 : ℝ) / 8 := (by norm_num); rw [h, Real.log_div (by norm_num) (by norm_num)]
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [h25, log8_eq_z7m4]
private lemma log_6000000_eq_z7m4 : Real.log (6000000 : ℝ) = 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
  have h : (6000000 : ℝ) = 2 ^ (7 : ℕ) * 3 * 5 ^ (6 : ℕ) := (by norm_num); rw [h, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
private lemma sq_eq_of_nonneg_z7m4 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
  · exact h'
  · nlinarith
private lemma sqrt_le_rat_z7m4 {x q : ℝ} (hq : 0 ≤ q) (h : x ≤ q ^ 2) : Real.sqrt x ≤ q := (Real.sqrt_le_iff).mpr ⟨hq, h⟩
private lemma rat_le_sqrt_z7m4 {x q : ℝ} (hq : 0 ≤ q) (h : q ^ 2 ≤ x) : q ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq hq]; exact Real.sqrt_le_sqrt h
private lemma exp_neg_half_eq_z7m4 {l : ℝ} (hl : Real.exp l = 6000000) : Real.exp (-l / 2) = 1 / (1000 * Real.sqrt 6) := by
  have hpos : 0 < Real.exp (l / 2) := Real.exp_pos _
  have hsq : (Real.exp (l / 2)) ^ 2 = (1000 * Real.sqrt 6) ^ 2 := by
    rw [sq, ← Real.exp_add]; have hsum : l / 2 + l / 2 = l := (by ring); rw [hsum, hl, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have heq : Real.exp (l / 2) = 1000 * Real.sqrt 6 := sq_eq_of_nonneg_z7m4 (by positivity) (by positivity) hsq; rw [show -l / 2 = -(l / 2) by ring, Real.exp_neg, heq, one_div]
private lemma mul_bounds_nonneg_z7m4 {a b alo ahi blo bhi : ℝ} (ha0 : 0 ≤ alo) (ha : alo ≤ a) (hax : a ≤ ahi) (hb0 : 0 ≤ blo) (hb : blo ≤ b) (hbx : b ≤ bhi) : alo * blo ≤ a * b ∧ a * b ≤ ahi * bhi := by
  constructor
  · calc alo * blo ≤ a * blo := mul_le_mul_of_nonneg_right ha hb0
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (le_trans ha0 ha)
  · calc a * b ≤ ahi * b := mul_le_mul_of_nonneg_right hax (le_trans hb0 hb)
      _ ≤ ahi * bhi := mul_le_mul_of_nonneg_left hbx (le_trans ha0 (le_trans ha hax))
private lemma div_bounds_pos_z7m4 {a b alo ahi blo bhi : ℝ} (ha0 : 0 ≤ alo) (ha : alo ≤ a) (hax : a ≤ ahi) (hb0 : 0 < blo) (hb : blo ≤ b) (hbx : b ≤ bhi) : alo / bhi ≤ a / b ∧ a / b ≤ ahi / blo := by
  have hbpos : 0 < b := lt_of_lt_of_le hb0 hb; have hbhipos : 0 < bhi := lt_of_lt_of_le hbpos hbx
  constructor
  · rw [div_le_div_iff₀ hbhipos hbpos]
    calc alo * b ≤ a * b := mul_le_mul_of_nonneg_right ha (le_of_lt hbpos)
      _ ≤ a * bhi := mul_le_mul_of_nonneg_left hbx (le_trans ha0 ha)
  · rw [div_le_div_iff₀ hbpos hb0]
    calc a * blo ≤ ahi * blo := mul_le_mul_of_nonneg_right hax (le_of_lt hb0)
      _ ≤ ahi * b := mul_le_mul_of_nonneg_left hb (le_trans ha0 (le_trans ha hax))
private lemma div_le_div_of_bounds_z7m4 {a b A B : ℝ} (ha0 : 0 ≤ a) (hA0 : 0 ≤ A) (hb0 : 0 < b) (hB0 : 0 < B) (ha : a ≤ A) (hB : B ≤ b) : a / b ≤ A / B := by
  rw [div_le_div_iff₀ hb0 hB0]
  calc a * B ≤ A * B := mul_le_mul_of_nonneg_right ha (le_of_lt hB0)
    _ ≤ A * b := mul_le_mul_of_nonneg_left hB hA0
private lemma rpow_three_halves_eq_mul_sqrt_z7m4 {x : ℝ} (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
set_option maxHeartbeats 1000000 in
private lemma F_bound_interval_z7m4 (l : ℝ) (hl_eq : l = 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) : Real.sqrt 3 * Real.sqrt ((Real.exp Real.eulerMascheroniConstant) * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / (3 * l) ^ ((3 : ℝ) / 2) + (2 * 1.93768 / 3) * (Real.sqrt 3 / (2 * Real.sqrt 2) * ((l + Real.log (4 * Real.exp 2 / 3)) ^ ((3 : ℝ) / 2) - (l - Real.log 6) ^ ((3 : ℝ) / 2)) / (3 * l) ^ ((3 : ℝ) / 2)) + (2 * 1.93768 / 3) * (Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)) * ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) ^ ((3 : ℝ) / 2) - (l - Real.log 6) ^ ((3 : ℝ) / 2)) / (3 * l) ^ ((3 : ℝ) / 2)) + Real.sqrt 3 / (3 * l) ^ ((3 : ℝ) / 2) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + Real.sqrt (1 / (l - Real.log 3))) + 3.9086) + 1.93768 * Real.sqrt (2 * ((Real.exp Real.eulerMascheroniConstant) * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6))) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) * (1 / Real.sqrt (500 * Real.sqrt 6)) / (3 * l) ^ ((3 : ℝ) / 2) ≤ (24956 : ℝ) / 100000 := by
  have hL2lo : (0.693147180 : ℝ) ≤ Real.log 2 := (by linarith only [Real.log_two_gt_d9]); have hL2hi : Real.log 2 ≤ (0.693147181 : ℝ) := (by linarith only [Real.log_two_lt_d9]); have hL3lo : (1.098612288 : ℝ) ≤ Real.log 3 := (by linarith only [Real.log_three_gt_d9]); have hL3hi : Real.log 3 ≤ (1.098612289 : ℝ) := (by linarith only [Real.log_three_lt_d9]); have hL5lo : (1.609437912 : ℝ) ≤ Real.log 5 := (by linarith only [Real.log_five_gt_d9]); have hL5hi : Real.log 5 ≤ (1.609437913 : ℝ) := by linarith only [Real.log_five_lt_d9]
  have hS2lo : (1.414213 : ℝ) ≤ Real.sqrt 2 := by
    apply rat_le_sqrt_z7m4 (by norm_num); norm_num
  have hS2hi : Real.sqrt 2 ≤ (1.414214 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num); norm_num
  have hS3lo : (1.732050 : ℝ) ≤ Real.sqrt 3 := by
    apply rat_le_sqrt_z7m4 (by norm_num); norm_num
  have hS3hi : Real.sqrt 3 ≤ (1.732051 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num); norm_num
  have hS6lo : (2.449489 : ℝ) ≤ Real.sqrt 6 := by
    apply rat_le_sqrt_z7m4 (by norm_num); norm_num
  have hS6hi : Real.sqrt 6 ≤ (2.449490 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num); norm_num
  have hE_lo : (1.78106 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
    have h := exp_gamma_bounds_z7m4.1; norm_num at h ⊢; linarith only [h]
  have hE_hi : Real.exp Real.eulerMascheroniConstant ≤ (1.78110 : ℝ) := by
    have h := exp_gamma_bounds_z7m4.2; norm_num at h ⊢; linarith only [h]
  have hl_lo : (15.60727002 : ℝ) ≤ l := (by rw [hl_eq]; linarith only [hL2lo, hL3lo, hL5lo]); have hl_hi : l ≤ (15.607270034 : ℝ) := by rw [hl_eq]; linarith only [hL2hi, hL3hi, hL5hi]
  have hlog6lo : (1.79175 : ℝ) ≤ Real.log 6 := by
    rw [log6_eq_z7m4]; linarith only [hL2lo, hL3lo]
  have hlog6hi : Real.log 6 ≤ (1.79177 : ℝ) := by
    rw [log6_eq_z7m4]; linarith only [hL2hi, hL3hi]
  have hexpl : Real.exp l = 6000000 := by
    have hl_log : l = Real.log (6000000 : ℝ) := by
      rw [hl_eq, log_6000000_eq_z7m4]
    rw [hl_log, Real.exp_log (by norm_num)]
  set E : ℝ := Real.exp Real.eulerMascheroniConstant with hEdef; have hE_lo' : (1.78106 : ℝ) ≤ E := (by rw [hEdef]; exact hE_lo); have hE_hi' : E ≤ (1.78110 : ℝ) := (by rw [hEdef]; exact hE_hi); set m : ℝ := l - Real.log 6 with hmdef; set g : ℝ := Real.log m with hgdef; set cA : ℝ := Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3) with hcAdef; set cB : ℝ := Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3) with hcBdef; set cR : ℝ := Real.log (250 * Real.sqrt 6) with hcRdef; set c7 : ℝ := Real.log (8 * Real.exp 2 / 3) with hc7def; set c8 : ℝ := Real.log (4 * Real.exp 2 / 3) with hc8def; set c9 : ℝ := Real.log (500 * Real.sqrt 6 * Real.exp 2) with hc9def; set q : ℝ := Real.log ((l - cR) / c7) with hqdef; set fra : ℝ := E * g + 2.50637 / g with hfradef; set A : ℝ := (l - cA) + (l - Real.log 2) * q with hAdef; set B : ℝ := 0.60428 * (l - cB) + 2 * 0.1281 with hBdef; set D : ℝ := 3 * l with hDdef; set d1 : ℝ := (l + c8) ^ ((3 : ℝ) / 2) - m ^ ((3 : ℝ) / 2) with hd1def; set d2 : ℝ := (l + c9) ^ ((3 : ℝ) / 2) - m ^ ((3 : ℝ) / 2) with hd2def; set n0 : ℝ := l - Real.log 3 with hn0def; set cQ : ℝ := 250 * Real.sqrt 6 / 3 with hcQdef; set u : ℝ := 1 - cQ * Real.exp (-l) with hudef
  have hcAlo : (9.39816 : ℝ) ≤ cA := by
    rw [hcAdef, cA_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcAhi : cA ≤ (9.39818 : ℝ) := by
    rw [hcAdef, cA_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcBlo : (8.01187 : ℝ) ≤ cB := by
    rw [hcBdef, cB_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcBhi : cB ≤ (8.01188 : ℝ) := by
    rw [hcBdef, cB_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcRlo : (6.41734065 : ℝ) ≤ cR := by
    rw [hcRdef, cR_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcRhi : cR ≤ (6.41734066 : ℝ) := by
    rw [hcRdef, cR_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc7lo : (2.98082925 : ℝ) ≤ c7 := by
    rw [hc7def, c7_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc7hi : c7 ≤ (2.98082926 : ℝ) := by
    rw [hc7def, c7_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc8lo : (2.28768 : ℝ) ≤ c8 := by
    rw [hc8def, c8_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc8hi : c8 ≤ (2.28769 : ℝ) := by
    rw [hc8def, c8_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc9lo : (9.11048 : ℝ) ≤ c9 := by
    rw [hc9def, c9_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc9hi : c9 ≤ (9.11049 : ℝ) := by
    rw [hc9def, c9_eq_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcQlo : (204.1240 : ℝ) ≤ cQ := by
    rw [hcQdef]; linarith only [hS6lo]
  have hcQhi : cQ ≤ (204.1242 : ℝ) := by
    rw [hcQdef]; linarith only [hS6hi]
  have hmlo : (13.81550 : ℝ) ≤ m := (by rw [hmdef]; linarith only [hl_lo, hlog6hi]); have hmhi : m ≤ (13.81553 : ℝ) := (by rw [hmdef]; linarith only [hl_hi, hlog6lo]); set v0 : ℝ := m / 13.824 - 1 with hv0def
  have hv0lo : (-0.00063 : ℝ) ≤ v0 := by
    rw [hv0def]; have hpos : (0 : ℝ) < 13.824 := by norm_num
    have h1 : (0.99937 : ℝ) ≤ m / 13.824 := by
      rw [le_div_iff₀ hpos]; linarith only [hmlo]
    linarith only [h1]
  have hv0hi : v0 ≤ (-0.00060 : ℝ) := by
    rw [hv0def]; have hpos : (0 : ℝ) < 13.824 := by norm_num
    have h1 : m / 13.824 ≤ (0.99940 : ℝ) := by
      rw [div_le_iff₀ hpos]; linarith only [hmhi]
    linarith only [h1]
  have hv0abs : |v0| < 1 := abs_lt.mpr ⟨by linarith only [hv0lo], by linarith only [hv0hi]⟩; have hlog1p_m := log_one_add_two_z7m4 v0 hv0abs
  have hprod_m : (v0 + 0.00063) * (v0 + 0.00060) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · linarith only [hv0lo]
    · linarith only [hv0hi]
  have hpoly_m_lo : (-0.000631 : ℝ) ≤ v0 - v0 ^ 2 / 2 := (by nlinarith only [hprod_m, hv0lo, hv0hi]); have hpoly_m_hi : v0 - v0 ^ 2 / 2 ≤ (-0.000599 : ℝ) := (by nlinarith only [hprod_m, hv0lo, hv0hi]); have hv0_ab : |v0| ≤ (0.00063 : ℝ) := abs_le.mpr ⟨by linarith only [hv0lo], by linarith only [hv0hi]⟩
  have herr_m : |v0| ^ 3 / (1 - |v0|) ≤ (0.000000001 : ℝ) := by
    have hw0 : 0 ≤ |v0| := abs_nonneg v0; have h1 : 0 < 1 - |v0| := (by linarith only [hv0_ab]); rw [div_le_iff₀ h1]; have h3 : |v0| ^ 3 ≤ (0.00063 : ℝ) ^ 3 := pow_le_pow_left₀ hw0 hv0_ab 3; nlinarith only [h3, hw0, hv0_ab]
  have herr_abs := abs_le.mp hlog1p_m; have hlog1p_lo : (-0.000632 : ℝ) ≤ Real.log (1 + v0) := (by linarith only [herr_abs.1, herr_m, hpoly_m_lo]); have hlog1p_hi : Real.log (1 + v0) ≤ (-0.000598 : ℝ) := (by linarith only [herr_abs.2, herr_m, hpoly_m_hi]); have hlogA0 : Real.log (13.824 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 - 3 * Real.log 5 := log_13_824_eq_z7m4
  have hlogA0lo : (2.626404 : ℝ) ≤ Real.log (13.824 : ℝ) := by
    rw [hlogA0]; linarith only [hL2lo, hL3lo, hL5hi]
  have hlogA0hi : Real.log (13.824 : ℝ) ≤ (2.626416 : ℝ) := by
    rw [hlogA0]; linarith only [hL2hi, hL3hi, hL5lo]
  have hmlog_eq : Real.log m = Real.log (13.824 : ℝ) + Real.log (1 + v0) := by
    have harg : m = 13.824 * (1 + v0) := by
      rw [hv0def]; have hpos : (13.824 : ℝ) ≠ 0 := (by norm_num); field_simp [hpos]; ring
    rw [harg, Real.log_mul (by norm_num) (ne_of_gt (by linarith only [hv0lo]))]
  have hglo : (2.62577 : ℝ) ≤ g := by
    rw [hgdef, hmlog_eq]; linarith only [hlogA0lo, hlog1p_lo]
  have hghi : g ≤ (2.62582 : ℝ) := by
    rw [hgdef, hmlog_eq]; linarith only [hlogA0hi, hlog1p_hi]
  have hc7pos : 0 < c7 := (by linarith only [hc7lo]); set rr : ℝ := (l - cR) / c7 with hrrdef
  have hrrlo : (3.08300 : ℝ) ≤ rr := by
    rw [hrrdef, le_div_iff₀ hc7pos]; linarith only [hl_lo, hcRhi, hc7hi]
  have hrhi : rr ≤ (3.08302 : ℝ) := by
    rw [hrrdef, div_le_iff₀ hc7pos]; linarith only [hl_hi, hcRlo, hc7lo]
  set vq : ℝ := rr / 3.125 - 1 with hvqdef
  have hvqlo : (-0.01344 : ℝ) ≤ vq := by
    rw [hvqdef]; have hpos : (0 : ℝ) < 3.125 := by norm_num
    have h1 : (0.98656 : ℝ) ≤ rr / 3.125 := by
      rw [le_div_iff₀ hpos]; linarith only [hrrlo]
    linarith only [h1]
  have hvqhi : vq ≤ (-0.01343 : ℝ) := by
    rw [hvqdef]; have hpos : (0 : ℝ) < 3.125 := by norm_num
    have h1 : rr / 3.125 ≤ (0.98657 : ℝ) := by
      rw [div_le_iff₀ hpos]; linarith only [hrhi]
    linarith only [h1]
  have hvqabs : |vq| < 1 := abs_lt.mpr ⟨by linarith only [hvqlo], by linarith only [hvqhi]⟩; have hlog1p_q := log_one_add_two_z7m4 vq hvqabs
  have hprod_q : (vq + 0.01344) * (vq + 0.01343) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · linarith only [hvqlo]
    · linarith only [hvqhi]
  have hpoly_q_lo : (-0.013531 : ℝ) ≤ vq - vq ^ 2 / 2 := (by nlinarith only [hprod_q, hvqlo, hvqhi]); have hpoly_q_hi : vq - vq ^ 2 / 2 ≤ (-0.013520 : ℝ) := (by nlinarith only [hprod_q, hvqlo, hvqhi]); have hvq_ab : |vq| ≤ (0.01344 : ℝ) := abs_le.mpr ⟨by linarith only [hvqlo], by linarith only [hvqhi]⟩
  have herr_q : |vq| ^ 3 / (1 - |vq|) ≤ (0.000003 : ℝ) := by
    have hw0 : 0 ≤ |vq| := abs_nonneg vq; have h1 : 0 < 1 - |vq| := (by linarith only [hvq_ab]); rw [div_le_iff₀ h1]; have h3 : |vq| ^ 3 ≤ (0.01344 : ℝ) ^ 3 := pow_le_pow_left₀ hw0 hvq_ab 3; nlinarith only [h3, hw0, hvq_ab]
  have herr_qabs := abs_le.mp hlog1p_q; have hlog1p_q_lo : (-0.013534 : ℝ) ≤ Real.log (1 + vq) := (by linarith only [herr_qabs.1, herr_q, hpoly_q_lo]); have hlog1p_q_hi : Real.log (1 + vq) ≤ (-0.013517 : ℝ) := (by linarith only [herr_qabs.2, herr_q, hpoly_q_hi]); have hlogQ0 : Real.log (3.125 : ℝ) = 2 * Real.log 5 - 3 * Real.log 2 := log_3_125_eq_z7m4
  have hlogQ0lo : (1.139434 : ℝ) ≤ Real.log (3.125 : ℝ) := by
    rw [hlogQ0]; linarith only [hL2hi, hL5lo]
  have hlogQ0hi : Real.log (3.125 : ℝ) ≤ (1.139435 : ℝ) := by
    rw [hlogQ0]; linarith only [hL2lo, hL5hi]
  have hrlog_eq : Real.log rr = Real.log (3.125 : ℝ) + Real.log (1 + vq) := by
    have harg : rr = 3.125 * (1 + vq) := by
      rw [hvqdef]; have hpos : (3.125 : ℝ) ≠ 0 := (by norm_num); field_simp [hpos]; ring
    rw [harg, Real.log_mul (by norm_num) (ne_of_gt (by linarith only [hvqlo]))]
  have hqdef2 : q = Real.log rr := by rw [hqdef, hrrdef]
  have hqlo : (1.12589 : ℝ) ≤ q := by
    rw [hqdef2, hrlog_eq]; linarith only [hlogQ0lo, hlog1p_q_lo]
  have hqhi : q ≤ (1.12593 : ℝ) := by
    rw [hqdef2, hrlog_eq]; linarith only [hlogQ0hi, hlog1p_q_hi]
  have hEg_b := mul_bounds_nonneg_z7m4 (a := E) (b := g) (alo := 1.78106) (ahi := 1.78110) (blo := 2.62577) (bhi := 2.62582) (by norm_num) hE_lo' hE_hi' (by norm_num) hglo hghi; have hdiv_g := div_bounds_pos_z7m4 (a := 2.50637) (b := g) (alo := 2.50637) (ahi := 2.50637) (blo := 2.62577) (bhi := 2.62582) (by norm_num) le_rfl le_rfl (by norm_num) hglo hghi
  have hfra_lo : (5.63116 : ℝ) ≤ fra := by
    rw [hfradef]; linarith only [hEg_b.1, hdiv_g.1]
  have hfra_hi : fra ≤ (5.63138 : ℝ) := by
    rw [hfradef]; linarith only [hEg_b.2, hdiv_g.2]
  have hlcA_lo : (6.20909 : ℝ) ≤ l - cA := (by linarith only [hl_lo, hcAhi]); have hlcA_hi : l - cA ≤ (6.20912 : ℝ) := (by linarith only [hl_hi, hcAlo]); have hll2_lo : (14.9141 : ℝ) ≤ l - Real.log 2 := (by linarith only [hl_lo, hL2hi]); have hll2_hi : l - Real.log 2 ≤ (14.9142 : ℝ) := (by linarith only [hl_hi, hL2lo]); have hAprod := mul_bounds_nonneg_z7m4 (a := l - Real.log 2) (b := q) (alo := 14.9141) (ahi := 14.9142) (blo := 1.12589) (bhi := 1.12593) (by norm_num) hll2_lo hll2_hi (by norm_num) hqlo hqhi; have hA_lo : (23.0007 : ℝ) ≤ A := (by rw [hAdef]; linarith only [hAprod.1, hlcA_lo]); have hA_hi : A ≤ (23.0015 : ℝ) := (by rw [hAdef]; linarith only [hAprod.2, hlcA_hi]); have hlcB_lo : (7.59539 : ℝ) ≤ l - cB := (by linarith only [hl_lo, hcBhi]); have hlcB_hi : l - cB ≤ (7.59542 : ℝ) := by linarith only [hl_hi, hcBlo]
  have hB_lo : (4.84593 : ℝ) ≤ B := by
    rw [hBdef]; have h := mul_bounds_nonneg_z7m4 (a := 0.60428) (b := l - cB) (alo := 0.60428) (ahi := 0.60428) (blo := 7.59539) (bhi := 7.59542) (by norm_num) le_rfl le_rfl (by norm_num) hlcB_lo hlcB_hi; linarith only [h.1]
  have hB_hi : B ≤ (4.845961 : ℝ) := by
    rw [hBdef]; have h := mul_bounds_nonneg_z7m4 (a := 0.60428) (b := l - cB) (alo := 0.60428) (ahi := 0.60428) (blo := 7.59539) (bhi := 7.59542) (by norm_num) le_rfl le_rfl (by norm_num) hlcB_lo hlcB_hi; linarith only [h.2]
  have hD_lo : (46.82181 : ℝ) ≤ D := (by rw [hDdef]; linarith only [hl_lo]); have hD_hi : D ≤ (46.82184 : ℝ) := (by rw [hDdef]; linarith only [hl_hi]); have hDpos : 0 < D := by linarith only [hD_lo]
  have hsqrtD_lo : (6.842646 : ℝ) ≤ Real.sqrt D := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (6.842646 : ℝ) ^ 2 ≤ (46.82181 : ℝ) := (by norm_num); linarith only [this, hD_lo]
  have hsqrtD_hi : Real.sqrt D ≤ (6.842649 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : (46.82184 : ℝ) ≤ (6.842649 : ℝ) ^ 2 := (by norm_num); linarith only [this, hD_hi]
  have hD32_lo : (320.385 : ℝ) ≤ D ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 hDpos]; have h := mul_bounds_nonneg_z7m4 (a := D) (b := Real.sqrt D) (alo := 46.82181) (ahi := 46.82184) (blo := 6.842646) (bhi := 6.842649) (by norm_num) hD_lo hD_hi (by norm_num) hsqrtD_lo hsqrtD_hi; linarith only [h.1]
  have hx1_lo : (17.89495 : ℝ) ≤ l + c8 := (by linarith only [hl_lo, hc8lo]); have hx1_hi : l + c8 ≤ (17.89497 : ℝ) := by linarith only [hl_hi, hc8hi]
  have hsx1_lo : (4.230242 : ℝ) ≤ Real.sqrt (l + c8) := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (4.230242 : ℝ) ^ 2 ≤ (17.89495 : ℝ) := (by norm_num); linarith only [this, hx1_lo]
  have hsx1_hi : Real.sqrt (l + c8) ≤ (4.230245 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : (17.89497 : ℝ) ≤ (4.230245 : ℝ) ^ 2 := (by norm_num); linarith only [this, hx1_hi]
  have hxm_lo : (3.71692 : ℝ) ≤ Real.sqrt m := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (3.71692 : ℝ) ^ 2 ≤ (13.81550 : ℝ) := (by norm_num); linarith only [this, hmlo]
  have hxm_hi : Real.sqrt m ≤ (3.716925 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : (13.81553 : ℝ) ≤ (3.716925 : ℝ) ^ 2 := (by norm_num); linarith only [this, hmhi]
  have hx1p_lo : (75.69996 : ℝ) ≤ (l + c8) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 (by linarith only [hx1_lo])]; have h := mul_bounds_nonneg_z7m4 (a := l + c8) (b := Real.sqrt (l + c8)) (alo := 17.89495) (ahi := 17.89497) (blo := 4.230242) (bhi := 4.230245) (by norm_num) hx1_lo hx1_hi (by norm_num) hsx1_lo hsx1_hi; linarith only [h.1]
  have hx1p_hi : (l + c8) ^ ((3 : ℝ) / 2) ≤ (75.70011 : ℝ) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 (by linarith only [hx1_lo])]; have h := mul_bounds_nonneg_z7m4 (a := l + c8) (b := Real.sqrt (l + c8)) (alo := 17.89495) (ahi := 17.89497) (blo := 4.230242) (bhi := 4.230245) (by norm_num) hx1_lo hx1_hi (by norm_num) hsx1_lo hsx1_hi; linarith only [h.2]
  have hmp_lo : (51.35110 : ℝ) ≤ m ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 (by linarith only [hmlo])]; have h := mul_bounds_nonneg_z7m4 (a := m) (b := Real.sqrt m) (alo := 13.81550) (ahi := 13.81553) (blo := 3.71692) (bhi := 3.716925) (by norm_num) hmlo hmhi (by norm_num) hxm_lo hxm_hi; linarith only [h.1]
  have hmp_hi : m ^ ((3 : ℝ) / 2) ≤ (51.35130 : ℝ) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 (by linarith only [hmlo])]; have h := mul_bounds_nonneg_z7m4 (a := m) (b := Real.sqrt m) (alo := 13.81550) (ahi := 13.81553) (blo := 3.71692) (bhi := 3.716925) (by norm_num) hmlo hmhi (by norm_num) hxm_lo hxm_hi; linarith only [h.2]
  have hd1_lo : (24.3486 : ℝ) ≤ d1 := (by rw [hd1def]; linarith only [hx1p_lo, hmp_hi]); have hd1_hi : d1 ≤ (24.3491 : ℝ) := (by rw [hd1def]; linarith only [hx1p_hi, hmp_lo]); have hx2_lo : (24.71775 : ℝ) ≤ l + c9 := (by linarith only [hl_lo, hc9lo]); have hx2_hi : l + c9 ≤ (24.71777 : ℝ) := by linarith only [hl_hi, hc9hi]
  have hsx2_lo : (4.971694 : ℝ) ≤ Real.sqrt (l + c9) := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (4.971694 : ℝ) ^ 2 ≤ (24.71775 : ℝ) := (by norm_num); linarith only [this, hx2_lo]
  have hsx2_hi : Real.sqrt (l + c9) ≤ (4.971697 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : (24.71777 : ℝ) ≤ (4.971697 : ℝ) ^ 2 := (by norm_num); linarith only [this, hx2_hi]
  have hx2p_lo : (122.8890 : ℝ) ≤ (l + c9) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 (by linarith only [hx2_lo])]; have h := mul_bounds_nonneg_z7m4 (a := l + c9) (b := Real.sqrt (l + c9)) (alo := 24.71775) (ahi := 24.71777) (blo := 4.971694) (bhi := 4.971697) (by norm_num) hx2_lo hx2_hi (by norm_num) hsx2_lo hsx2_hi; linarith only [h.1]
  have hx2p_hi : (l + c9) ^ ((3 : ℝ) / 2) ≤ (122.8893 : ℝ) := by
    rw [rpow_three_halves_eq_mul_sqrt_z7m4 (by linarith only [hx2_lo])]; have h := mul_bounds_nonneg_z7m4 (a := l + c9) (b := Real.sqrt (l + c9)) (alo := 24.71775) (ahi := 24.71777) (blo := 4.971694) (bhi := 4.971697) (by norm_num) hx2_lo hx2_hi (by norm_num) hsx2_lo hsx2_hi; linarith only [h.2]
  have hd2_lo : (71.5377 : ℝ) ≤ d2 := (by rw [hd2def]; linarith only [hx2p_lo, hmp_hi]); have hd2_hi : d2 ≤ (71.5382 : ℝ) := (by rw [hd2def]; linarith only [hx2p_hi, hmp_lo]); have hn0_lo : (14.508657 : ℝ) ≤ n0 := (by rw [hn0def]; linarith only [hl_lo, hL3hi]); have hn0_hi : n0 ≤ (14.508659 : ℝ) := by rw [hn0def]; linarith only [hl_hi, hL3lo]
  have hs0_lo : (3.80902 : ℝ) ≤ Real.sqrt n0 := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (3.80902 : ℝ) ^ 2 ≤ (14.508657 : ℝ) := (by norm_num); linarith only [this, hn0_lo]
  have hs0_hi : Real.sqrt n0 ≤ (3.80903 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : (14.508659 : ℝ) ≤ (3.80903 : ℝ) ^ 2 := (by norm_num); linarith only [this, hn0_hi]
  have hsqrtS_lo : (34.99634 : ℝ) ≤ Real.sqrt (500 * Real.sqrt 6) := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have hprod := mul_bounds_nonneg_z7m4 (a := (500 : ℝ)) (b := Real.sqrt 6) (alo := 500) (ahi := 500) (blo := 2.449489) (bhi := 2.449490) (by norm_num) le_rfl le_rfl (by norm_num) hS6lo hS6hi; have hh : (34.99634 : ℝ) ^ 2 ≤ 500 * 2.449489 := (by norm_num); linarith only [hh, hprod.1]
  have hsqrtS_hi : Real.sqrt (500 * Real.sqrt 6) ≤ (34.99636 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have hprod := mul_bounds_nonneg_z7m4 (a := (500 : ℝ)) (b := Real.sqrt 6) (alo := 500) (ahi := 500) (blo := 2.449489) (bhi := 2.449490) (by norm_num) le_rfl le_rfl (by norm_num) hS6lo hS6hi
    have : 500 * Real.sqrt 6 ≤ (34.99636 : ℝ) ^ 2 := by
      have hh : (34.99636 : ℝ) ^ 2 ≥ 500 * 2.449490 := (by norm_num); linarith only [hh, hprod.2]
    linarith only [this]
  have hexp_neg_l : Real.exp (-l) = 1 / 6000000 := by
    rw [Real.exp_neg, hexpl, one_div]
  have hexp_neg_half_l : Real.exp (-l / 2) = 1 / (1000 * Real.sqrt 6) := exp_neg_half_eq_z7m4 hexpl
  have hu_lo : (0.9999659 : ℝ) ≤ u := by
    rw [hudef, hexp_neg_l]; have h := mul_bounds_nonneg_z7m4 (a := cQ) (b := 1 / 6000000) (alo := 204.1240) (ahi := 204.1242) (blo := 1 / 6000000) (bhi := 1 / 6000000) (by norm_num) hcQlo hcQhi (by norm_num) le_rfl le_rfl; have h2 : cQ * (1 / 6000000) ≤ (204.1242 : ℝ) / 6000000 := (by linarith only [h.2]); linarith only [h2]
  have hu_hi : u ≤ (0.9999660 : ℝ) := by
    rw [hudef, hexp_neg_l]; have h := mul_bounds_nonneg_z7m4 (a := cQ) (b := 1 / 6000000) (alo := 204.1240) (ahi := 204.1242) (blo := 1 / 6000000) (bhi := 1 / 6000000) (by norm_num) hcQlo hcQhi (by norm_num) le_rfl le_rfl; have h2 : (204.1240 : ℝ) / 6000000 ≤ cQ * (1 / 6000000) := (by linarith only [h.1]); linarith only [h2]
  have hsqrtFra_hi : Real.sqrt fra ≤ (2.373053 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : fra ≤ (2.373053 : ℝ) ^ 2 := by
      have hsq : (2.373053 : ℝ) ^ 2 ≥ (5.63138 : ℝ) := (by norm_num); linarith only [hsq, hfra_hi]
    linarith only [this]
  have hABprod := mul_bounds_nonneg_z7m4 (a := A) (b := B) (alo := 23.0007) (ahi := 23.0015) (blo := 4.84593) (bhi := 4.845961) (by norm_num) hA_lo hA_hi (by norm_num) hB_lo hB_hi
  have hsqrtAB_hi : Real.sqrt (A * B) ≤ (10.55767 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : A * B ≤ (10.55767 : ℝ) ^ 2 := by
      have hsq : (10.55767 : ℝ) ^ 2 ≥ (111.464372 : ℝ) := (by norm_num); have : A * B ≤ 111.464372 := (by linarith only [hABprod.2]); linarith only [hsq, this]
    linarith only [this]
  have hT1 : Real.sqrt 3 * Real.sqrt fra * Real.sqrt (A * B) / (3 * l) ^ ((3 : ℝ) / 2) ≤ (0.135446 : ℝ) := by
    have hprod1 := mul_bounds_nonneg_z7m4 (a := Real.sqrt 3) (b := Real.sqrt fra) (alo := 0) (ahi := 1.732051) (blo := 0) (bhi := 2.373053) (by norm_num) (by positivity) hS3hi (by norm_num) (by positivity) hsqrtFra_hi; have hprod2 := mul_bounds_nonneg_z7m4 (a := Real.sqrt 3 * Real.sqrt fra) (b := Real.sqrt (A * B)) (alo := 0) (ahi := 1.732051 * 2.373053) (blo := 0) (bhi := 10.55767) (by norm_num) (by positivity) hprod1.2 (by norm_num) (by positivity) hsqrtAB_hi; have hden_eq : (3 * l) ^ ((3 : ℝ) / 2) = D ^ ((3 : ℝ) / 2) := (by rw [hDdef]); rw [hd1def] at *; rw [hden_eq]; have hnum0 : 0 ≤ Real.sqrt 3 * Real.sqrt fra * Real.sqrt (A * B) := (by positivity); have hdiv := div_le_div_of_bounds_z7m4 hnum0 (by norm_num : (0:ℝ) ≤ 1.732051*2.373053*10.55767) (by rw [rpow_three_halves_eq_mul_sqrt_z7m4 hDpos]; positivity) (by norm_num) hprod2.2 (by linarith only [hD32_lo] : (320.385:ℝ) ≤ D ^ ((3:ℝ)/2)); have hrat : (1.732051 * 2.373053 * 10.55767) / 320.385 ≤ (0.135446 : ℝ) := (by norm_num); linarith only [hdiv, hrat]
  have hratio_b : Real.sqrt 3 / (2 * Real.sqrt 2) ≤ (0.612374 : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt 2)]; have h2 := mul_bounds_nonneg_z7m4 (a := (2:ℝ)) (b := Real.sqrt 2) (alo := 2) (ahi := 2) (blo := 1.414213) (bhi := 1.414214) (by norm_num) le_rfl le_rfl (by norm_num) hS2lo hS2hi; linarith only [hS3hi, h2.1]
  have hT2a : (2 * 1.93768 / 3) * (Real.sqrt 3 / (2 * Real.sqrt 2) * d1 / (3 * l) ^ ((3 : ℝ) / 2)) ≤ (0.0601200 : ℝ) := by
    have hden_eq : (3 * l) ^ ((3 : ℝ) / 2) = D ^ ((3 : ℝ) / 2) := (by rw [hDdef]); rw [hden_eq]; have hb1 : 0 ≤ d1 := by rw [hd1def]; positivity
    have hrat1 : Real.sqrt 3 / (2 * Real.sqrt 2) * d1 / D ^ ((3 : ℝ) / 2) ≤ (0.612374 * 24.3491) / 320.385 := by
      apply div_le_div_of_bounds_z7m4 (mul_nonneg (by positivity) hb1) (by norm_num : (0:ℝ) ≤ 0.612374 * 24.3491) (by rw [rpow_three_halves_eq_mul_sqrt_z7m4 hDpos]; positivity) (by norm_num)
      · have hmul := mul_bounds_nonneg_z7m4 (a := Real.sqrt 3 / (2 * Real.sqrt 2)) (b := d1) (alo := 0) (ahi := 0.612374) (blo := 0) (bhi := 24.3491) (by norm_num) (by positivity) hratio_b (by norm_num) hb1 hd1_hi
        exact hmul.2
      · linarith only [hD32_lo]
    have hrat2 : (2 * 1.93768 / 3) * ((0.612374 * 24.3491) / 320.385) ≤ (0.0601200 : ℝ) := by
      norm_num
    have hpref0 : (0 : ℝ) ≤ 2 * 1.93768 / 3 := (by norm_num); have h := mul_le_mul_of_nonneg_left hrat1 hpref0; linarith only [h, hrat2]
  have hsqrtu_lo : (0.999982 : ℝ) ≤ Real.sqrt u := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (0.999982 : ℝ) ^ 2 ≤ u := by
      have hsq : (0.999982 : ℝ) ^ 2 ≤ (0.9999659 : ℝ) := (by norm_num); linarith only [hsq, hu_lo]
    linarith only [this]
  have hexphalf_hi : 1 / (1000 * Real.sqrt 6) ≤ (1 / (1000 * 2.449489) : ℝ) := by
    have hpos : (0 : ℝ) < 1000 * 2.449489 := (by norm_num); have h := div_le_div_of_bounds_z7m4 (a := 1) (b := 1000 * Real.sqrt 6) (A := 1) (B := 1000 * 2.449489) (by norm_num) (by norm_num) (by positivity) hpos le_rfl (by linarith only [hS6lo]); simpa using h
  have hT2b : (2 * 1.93768 / 3) * (Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt u * d2 / D ^ ((3 : ℝ) / 2)) ≤ (0.0010303 : ℝ) := by
    have hd2nonneg : 0 ≤ d2 := by rw [hd2def]; positivity
    have hfac1 : Real.sqrt (500 * Real.sqrt 6) / 4 ≤ (34.99636 / 4 : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]; linarith only [hsqrtS_hi]
    have hfac1n : 0 ≤ Real.sqrt (500 * Real.sqrt 6) / 4 := by positivity
    have hfac2 : Real.exp (-l / 2) ≤ (1 / (1000 * 2.449489) : ℝ) := by
      rw [hexp_neg_half_l]; exact hexphalf_hi
    have hfac2n : 0 ≤ Real.exp (-l / 2) := by positivity
    have hfrac := div_bounds_pos_z7m4 (a := Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2)) (b := Real.sqrt u) (alo := 0) (ahi := (34.99636 / 4) * (1 / (1000 * 2.449489))) (blo := 0.999982) (bhi := 2) (by norm_num) (by positivity) (by
        have hh := mul_bounds_nonneg_z7m4 (a := Real.sqrt (500 * Real.sqrt 6) / 4) (b := Real.exp (-l / 2)) (alo := 0) (ahi := 34.99636/4) (blo := 0) (bhi := (1 / (1000 * 2.449489) : ℝ)) (by norm_num) hfac1n hfac1 (by norm_num) hfac2n hfac2
        exact hh.2)
      (by norm_num) hsqrtu_lo (by
        apply sqrt_le_rat_z7m4 (by norm_num)
        norm_num
        linarith only [hu_hi])
    have hfrac_lo : 0 ≤ Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt u := by
      have hn : 0 ≤ Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) := (by positivity); exact div_nonneg hn (Real.sqrt_nonneg u)
    have hd2D : d2 / D ^ ((3 : ℝ) / 2) ≤ (71.5382 / 320.385 : ℝ) := by
      apply div_le_div_of_bounds_z7m4 hd2nonneg (by norm_num) (by rw [rpow_three_halves_eq_mul_sqrt_z7m4 hDpos]; positivity) (by norm_num) hd2_hi (by linarith only [hD32_lo])
    have hprod := mul_bounds_nonneg_z7m4 (a := Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt u) (b := d2 / D ^ ((3 : ℝ) / 2)) (alo := 0) (ahi := (34.99636 / 4) * (1 / (1000 * 2.449489)) / 0.999982) (blo := 0) (bhi := 71.5382 / 320.385) (by norm_num) hfrac_lo hfrac.2 (by norm_num) (by positivity) hd2D; have hrat2 : (2 * 1.93768 / 3) * (((34.99636 / 4) * (1 / (1000 * 2.449489)) / 0.999982) * (71.5382 / 320.385)) ≤ (0.0010303 : ℝ) := (by norm_num); have h := mul_le_mul_of_nonneg_left hprod.2 (by norm_num : (0:ℝ) ≤ 2 * 1.93768 / 3)
    calc (2 * 1.93768 / 3) * (Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt u * d2 / D ^ ((3 : ℝ) / 2)) = (2 * 1.93768 / 3) * ((Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt u) * (d2 / D ^ ((3 : ℝ) / 2))) := by ring
      _ ≤ (2 * 1.93768 / 3) * (((34.99636 / 4) * (1 / (1000 * 2.449489)) / 0.999982) * (71.5382 / 320.385)) := h
      _ ≤ (0.0010303 : ℝ) := hrat2
  have hsqrt2u_lo : (1.414188 : ℝ) ≤ Real.sqrt (2 * u) := by
    apply rat_le_sqrt_z7m4 (by norm_num)
    have : (1.414188 : ℝ) ^ 2 ≤ 2 * u := by
      have hsq : (1.414188 : ℝ) ^ 2 ≤ (1.99993 : ℝ) := (by norm_num); have hu2 : (1.99993 : ℝ) ≤ 2 * u := (by linarith only [hu_lo]); linarith only [hsq, hu2]
    linarith only [this]
  have hsqrt2u_pos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr (by linarith only [hu_lo])
  have hinvsqrt2u : 1 / Real.sqrt (2 * u) ≤ (0.7071196 : ℝ) := by
    rw [div_le_iff₀ hsqrt2u_pos]; have : (1 : ℝ) ≤ 0.7071196 * 1.414188 := (by norm_num); linarith only [hsqrt2u_lo]
  have hsqrt_inv_n0 : Real.sqrt (1 / n0) = 1 / Real.sqrt n0 := by
    rw [one_div, Real.sqrt_inv, one_div]
  have hs0pos : 0 < Real.sqrt n0 := Real.sqrt_pos.mpr (by linarith only [hn0_lo])
  have hinv_s0 : 1 / Real.sqrt n0 ≤ (0.262535 : ℝ) := by
    rw [div_le_iff₀ hs0pos]; have : (1 : ℝ) ≤ 0.262535 * 3.80902 := (by norm_num); linarith only [hs0_lo]
  have hinner_le : 1.93768 / Real.sqrt (2 * u) * (Real.sqrt n0 + Real.sqrt (1 / n0)) + 3.9086 ≤ 1.93768 * 0.7071196 * 4.071565 + 3.9086 := by
    rw [hsqrt_inv_n0]; have hA0 : 0 ≤ 1.93768 / Real.sqrt (2 * u) := by positivity
    have hAhi : 1.93768 / Real.sqrt (2 * u) ≤ 1.93768 * 0.7071196 := by
      have h := mul_le_mul_of_nonneg_left hinvsqrt2u (by norm_num : (0:ℝ) ≤ 1.93768); rw [div_eq_mul_one_div]; exact h
    have hB0 : 0 ≤ Real.sqrt n0 + 1 / Real.sqrt n0 := (by positivity); have hBhi : Real.sqrt n0 + 1 / Real.sqrt n0 ≤ 4.071565 := (by linarith only [hs0_hi, hinv_s0]); have hmul := mul_le_mul hAhi hBhi hB0 (by linarith only [hAhi, hA0]); linarith only [hmul]
  have hT3 : Real.sqrt 3 / D ^ ((3 : ℝ) / 2) * (1.93768 / Real.sqrt (2 * u) * (Real.sqrt n0 + Real.sqrt (1 / n0)) + 3.9086) ≤ (0.0512901 : ℝ) := by
    have hratio3 : Real.sqrt 3 / D ^ ((3 : ℝ) / 2) ≤ (1.732051 / 320.385 : ℝ) := by
      have hD32pos : 0 < D ^ ((3 : ℝ) / 2) := by
        have := rpow_three_halves_eq_mul_sqrt_z7m4 hDpos; rw [this]; positivity
      exact div_le_div_of_bounds_z7m4 (Real.sqrt_nonneg 3) (by norm_num) hD32pos (by norm_num) hS3hi (by linarith only [hD32_lo])
    have hratio3n : 0 ≤ Real.sqrt 3 / D ^ ((3 : ℝ) / 2) := (by positivity); have hinner0 : 0 ≤ 1.93768 / Real.sqrt (2 * u) * (Real.sqrt n0 + Real.sqrt (1 / n0)) + 3.9086 := (by positivity); have hmul := mul_le_mul hratio3 hinner_le hinner0 (by norm_num); have hrat3 : (1.732051 / 320.385) * (1.93768 * 0.7071196 * 4.071565 + 3.9086) ≤ (0.0512901 : ℝ) := (by norm_num); linarith only [hmul, hrat3]
  have hxc9_lo : (24.71775 : ℝ) ≤ l + c9 := (by linarith only [hl_lo, hc9lo]); have hxc9_hi : l + c9 ≤ (24.71777 : ℝ) := (by linarith only [hl_hi, hc9hi]); have hratioR := div_bounds_pos_z7m4 (a := l + c9) (b := c7) (alo := 24.71775) (ahi := 24.71777) (blo := 2.98082925) (bhi := 2.98082926) (by norm_num) hxc9_lo hxc9_hi (by norm_num) hc7lo hc7hi
  have hsqrt_ratio_hi : Real.sqrt ((l + c9) / c7) ≤ (2.879632 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have hsq : (24.71777 : ℝ) / 2.98082925 ≤ (2.879632 : ℝ) ^ 2 := by norm_num
    have : (l + c9) / c7 ≤ (2.879632 : ℝ) ^ 2 := by
      have hle : (24.71777 : ℝ) / 2.98082925 ≤ (2.879632 : ℝ) ^ 2 := (by norm_num); linarith only [hratioR.2, hle]
    linarith only [this]
  have hsqrt2fra_hi : Real.sqrt (2 * fra) ≤ (3.356004 : ℝ) := by
    apply sqrt_le_rat_z7m4 (by norm_num)
    have : 2 * fra ≤ (3.356004 : ℝ) ^ 2 := by
      have hsq : (3.356004 : ℝ) ^ 2 ≥ 11.26276 := (by norm_num); linarith only [hsq, hfra_hi]
    linarith only [this]
  have hT4 : 1.93768 * Real.sqrt (2 * fra) * Real.sqrt ((l + c9) / c7) * (1 / Real.sqrt (500 * Real.sqrt 6)) / D ^ ((3 : ℝ) / 2) ≤ (0.0016702 : ℝ) := by
    have hprod1 := mul_bounds_nonneg_z7m4 (a := 1.93768) (b := Real.sqrt (2 * fra)) (alo := 0) (ahi := 1.93768) (blo := 0) (bhi := 3.356004) (by norm_num) (by positivity) le_rfl (by norm_num) (by positivity) hsqrt2fra_hi; have hprod2 := mul_bounds_nonneg_z7m4 (a := 1.93768 * Real.sqrt (2 * fra)) (b := Real.sqrt ((l + c9) / c7)) (alo := 0) (ahi := 1.93768 * 3.356004) (blo := 0) (bhi := 2.879632) (by norm_num) (by positivity) hprod1.2 (by norm_num) (by positivity) hsqrt_ratio_hi; have hnum_pos : 0 ≤ 1.93768 * Real.sqrt (2 * fra) * Real.sqrt ((l + c9) / c7) := (by positivity); have hsqrtS_pos : 0 < Real.sqrt (500 * Real.sqrt 6) := by positivity
    have hden_pos : 0 < Real.sqrt (500 * Real.sqrt 6) * D ^ ((3 : ℝ) / 2) := mul_pos hsqrtS_pos (by
      have hD32pos : 0 < D ^ ((3 : ℝ) / 2) := by
        have := rpow_three_halves_eq_mul_sqrt_z7m4 hDpos; rw [this]; positivity
      exact hD32pos)
    have hdivrew : 1.93768 * Real.sqrt (2 * fra) * Real.sqrt ((l + c9) / c7) * (1 / Real.sqrt (500 * Real.sqrt 6)) / D ^ ((3 : ℝ) / 2) = 1.93768 * Real.sqrt (2 * fra) * Real.sqrt ((l + c9) / c7) / (Real.sqrt (500 * Real.sqrt 6) * D ^ ((3 : ℝ) / 2)) := by
      field_simp [hsqrtS_pos.ne']
    rw [hdivrew]
    have hD32pos : 0 < D ^ ((3 : ℝ) / 2) := by
      have := rpow_three_halves_eq_mul_sqrt_z7m4 hDpos; rw [this]; positivity
    have hB : 0 < Real.sqrt (500 * Real.sqrt 6) * D ^ ((3 : ℝ) / 2) := hden_pos
    have hABlo : (34.99634 * 320.385 : ℝ) ≤ Real.sqrt (500 * Real.sqrt 6) * D ^ ((3 : ℝ) / 2) := by
      have h := mul_bounds_nonneg_z7m4 (a := Real.sqrt (500 * Real.sqrt 6)) (b := D ^ ((3 : ℝ) / 2)) (alo := 34.99634) (ahi := 34.99636) (blo := 320.385) (bhi := 400) (by norm_num) hsqrtS_lo hsqrtS_hi (by norm_num) (by linarith only [hD32_lo]) (by
          have := rpow_three_halves_eq_mul_sqrt_z7m4 hDpos; rw [this]
          have h := mul_bounds_nonneg_z7m4 (a := D) (b := Real.sqrt D) (alo := 46.82181) (ahi := 46.82184) (blo := 6.842646) (bhi := 6.842649) (by norm_num) hD_lo hD_hi (by norm_num) hsqrtD_lo hsqrtD_hi
          linarith only [h.2])
      linarith only [h.1]
    have hdiv := div_le_div_of_bounds_z7m4 hnum_pos (by norm_num : (0:ℝ) ≤ 1.93768*3.356004*2.879632) hB (by norm_num : (0:ℝ) < 34.99634*320.385) hprod2.2 hABlo; have hrat4 : (1.93768*3.356004*2.879632) / (34.99634*320.385) ≤ (0.0016702 : ℝ) := (by norm_num); linarith only [hdiv, hrat4]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2a) hT2b) hT3) hT4; linarith only [hsum]
private lemma eq_of_log_eq_z7m4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log a = Real.log b) : a = b := Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h
private lemma exp_rpow_third_z7m4 (l : ℝ) : (Real.exp (3 * l)) ^ ((1 : ℝ) / 3) = Real.exp l := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
private lemma exp_rpow_five_sixths_z7m4 (l : ℝ) : (Real.exp (3 * l)) ^ ((5 : ℝ) / 6) = Real.exp (5 * l / 2) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
private lemma log_exp_3l_z7m4 (l : ℝ) : Real.log (Real.exp (3 * l)) = 3 * l := Real.log_exp _
private lemma log_y_z7m4 (l : ℝ) : Real.log (Real.exp l / 6) = l - Real.log 6 := by
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
private lemma log_v_z7m4 (l : ℝ) : Real.log (Real.exp l / 3) = l - Real.log 3 := by
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
private lemma log_3y_z7m4 (l : ℝ) : Real.log (3 * (Real.exp l / 6)) = l - Real.log 2 := by
  have he : 3 * (Real.exp l / 6) = Real.exp l / 2 := (by field_simp; ring); rw [he, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
private lemma log_8e2y_z7m4 (l : ℝ) : Real.log (8 * Real.exp 2 * (Real.exp l / 6)) = l + Real.log (4 * Real.exp 2 / 3) := by
  have he : 8 * Real.exp 2 * (Real.exp l / 6) = (4 * Real.exp 2 / 3) * Real.exp l := by
    field_simp [Real.exp_pos l |>.ne']; ring
  rw [he, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
private lemma log_e2U_z7m4 (l : ℝ) : Real.log (Real.exp 2 * (500 * Real.sqrt 6 * Real.exp l)) = l + Real.log (500 * Real.sqrt 6 * Real.exp 2) := by
  have he : Real.exp 2 * (500 * Real.sqrt 6 * Real.exp l) = (500 * Real.sqrt 6 * Real.exp 2) * Real.exp l := (by ring); rw [he, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
private lemma log_case1_z7m4 (l : ℝ) : Real.log (Real.exp (3 * l) / (500 * Real.sqrt 6 * Real.exp l * Real.exp 2 * (8 * (Real.exp l / 6)))) = l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3) := by
  have h1 : 0 < Real.exp (3 * l) := Real.exp_pos _; have h2 : 0 < 500 * Real.sqrt 6 * Real.exp l * Real.exp 2 * (8 * (Real.exp l / 6)) := (by positivity); rw [Real.log_div h1.ne' h2.ne', Real.log_exp]
  have hden : 500 * Real.sqrt 6 * Real.exp l * Real.exp 2 * (8 * (Real.exp l / 6)) = (2000 * Real.sqrt 6 * Real.exp 2 / 3) * Real.exp (2 * l) := by
    rw [show Real.exp (2 * l) = Real.exp l * Real.exp l by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [Real.exp_pos l |>.ne']; ring
  rw [hden, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
private lemma log_case2_z7m4 (l : ℝ) : Real.log (Real.exp (3 * l) / (500 * Real.sqrt 6 * Real.exp l * Real.exp 2 * (2 * (Real.exp l / 6)))) = l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3) := by
  have h1 : 0 < Real.exp (3 * l) := Real.exp_pos _; have h2 : 0 < 500 * Real.sqrt 6 * Real.exp l * Real.exp 2 * (2 * (Real.exp l / 6)) := (by positivity); rw [Real.log_div h1.ne' h2.ne', Real.log_exp]
  have hden : 500 * Real.sqrt 6 * Real.exp l * Real.exp 2 * (2 * (Real.exp l / 6)) = (500 * Real.sqrt 6 * Real.exp 2 / 3) * Real.exp (2 * l) := by
    rw [show Real.exp (2 * l) = Real.exp l * Real.exp l by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [Real.exp_pos l |>.ne']; ring
  rw [hden, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
private lemma log_case3_z7m4 (l : ℝ) : Real.log (Real.exp (3 * l) / (3 * (500 * Real.sqrt 6 * Real.exp l) * (Real.exp l / 6))) = l - Real.log (250 * Real.sqrt 6) := by
  have h1 : 0 < Real.exp (3 * l) := Real.exp_pos _; have h2 : 0 < 3 * (500 * Real.sqrt 6 * Real.exp l) * (Real.exp l / 6) := (by positivity); rw [Real.log_div h1.ne' h2.ne', Real.log_exp]
  have hden : 3 * (500 * Real.sqrt 6 * Real.exp l) * (Real.exp l / 6) = (250 * Real.sqrt 6) * Real.exp (2 * l) := by
    rw [show Real.exp (2 * l) = Real.exp l * Real.exp l by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [Real.exp_pos l |>.ne']; ring
  rw [hden, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
private lemma y_div_Q_z7m4 (l : ℝ) : (Real.exp l / 6) / (Real.exp (3 * l) / (500 * Real.sqrt 6 * Real.exp l)) = (250 * Real.sqrt 6 / 3) * Real.exp (-l) := by
  have hel : Real.exp (3 * l) = Real.exp l * Real.exp l * Real.exp l := by
    rw [show (3 : ℝ) * l = l + l + l by ring, Real.exp_add, Real.exp_add]
  have hneg : Real.exp (-l) = (Real.exp l)⁻¹ := (by rw [Real.exp_neg]); rw [hel, hneg]; have hne : Real.exp l ≠ 0 := (Real.exp_pos l).ne'; field_simp [hne]; ring
private lemma Q_sub_y_z7m4 (l : ℝ) : Real.exp (3 * l) / (500 * Real.sqrt 6 * Real.exp l) - Real.exp l / 6 = Real.exp (2 * l) / (500 * Real.sqrt 6) * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)) := by
  have hel : Real.exp (3 * l) = Real.exp l * Real.exp l * Real.exp l := by
    rw [show (3 : ℝ) * l = l + l + l by ring, Real.exp_add, Real.exp_add]
  have he2 : Real.exp (2 * l) = Real.exp l * Real.exp l := by
    rw [show (2 : ℝ) * l = l + l by ring, Real.exp_add]
  have hneg : Real.exp (-l) = (Real.exp l)⁻¹ := (by rw [Real.exp_neg]); rw [hel, he2, hneg]; have hne : Real.exp l ≠ 0 := (Real.exp_pos l).ne'; field_simp [hne]; ring
private lemma exp_three_sq_z7m4 (l : ℝ) : (Real.exp (3 * l)) ^ 2 = Real.exp (6 * l) := by
  rw [sq, ← Real.exp_add]; congr 1; ring
private lemma exp_ratio_z7m4 (l : ℝ) : (Real.exp (3 * l)) ^ 2 / Real.exp l = Real.exp (5 * l) := by
  rw [exp_three_sq_z7m4, div_eq_iff (Real.exp_pos l).ne', ← Real.exp_add]; congr 1; ring
private lemma exp_half_five_sq_z7m4 (l : ℝ) : (Real.exp (l * 5 / 2)) ^ 2 = Real.exp (5 * l) := by
  rw [sq, ← Real.exp_add]; congr 1; ring
private lemma exp_half_five_sq2_z7m4 (l : ℝ) : (Real.exp (5 * l / 2)) ^ 2 = Real.exp (5 * l) := by
  rw [sq, ← Real.exp_add]; congr 1; ring
private lemma exp_six_eq_exp_five_mul_l_z7m4 (l : ℝ) : Real.exp (6 * l) = Real.exp l * Real.exp (5 * l) := by
  rw [← Real.exp_add]; congr 1; ring
private lemma factor_T1_z7m4 (l : ℝ) : 2 * Real.exp (3 * l) / Real.sqrt (8 * (Real.exp l / 6)) = Real.sqrt 3 * Real.exp (5 * l / 2) := by
  have ha : 0 ≤ 2 * Real.exp (3 * l) / Real.sqrt (8 * (Real.exp l / 6)) := (by positivity); have hb : 0 ≤ Real.sqrt 3 * Real.exp (5 * l / 2) := by positivity
  refine sq_eq_of_nonneg_z7m4 ha hb ?_
  calc (2 * Real.exp (3 * l) / Real.sqrt (8 * (Real.exp l / 6))) ^ 2 = 4 * (Real.exp (3 * l)) ^ 2 / (8 * (Real.exp l / 6)) := by
          rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]; ring
    _ = 3 * ((Real.exp (3 * l)) ^ 2 / Real.exp l) := by
          have hne : Real.exp l ≠ 0 := (Real.exp_pos l).ne'; field_simp [hne]; ring
    _ = 3 * Real.exp (5 * l) := by rw [exp_ratio_z7m4]
    _ = (Real.sqrt 3 * Real.exp (5 * l / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), exp_half_five_sq2_z7m4]
private lemma factor_T2a_z7m4 (l : ℝ) : Real.exp (3 * l) / Real.sqrt (16 * (Real.exp l / 6)) = Real.exp (5 * l / 2) * (Real.sqrt 3 / (2 * Real.sqrt 2)) := by
  have ha : 0 ≤ Real.exp (3 * l) / Real.sqrt (16 * (Real.exp l / 6)) := (by positivity); have hb : 0 ≤ Real.exp (5 * l / 2) * (Real.sqrt 3 / (2 * Real.sqrt 2)) := by positivity
  refine sq_eq_of_nonneg_z7m4 ha hb ?_
  rw [div_pow, Real.sq_sqrt (by positivity), exp_three_sq_z7m4, mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; have hne : Real.exp l ≠ 0 := (Real.exp_pos l).ne'; field_simp [hne]; rw [exp_half_five_sq_z7m4, exp_six_eq_exp_five_mul_l_z7m4]; ring
private lemma factor_T3_z7m4 (l : ℝ) : Real.exp (3 * l) / Real.sqrt (Real.exp l / 3) = Real.sqrt 3 * Real.exp (5 * l / 2) := by
  have ha : 0 ≤ Real.exp (3 * l) / Real.sqrt (Real.exp l / 3) := (by positivity); have hb : 0 ≤ Real.sqrt 3 * Real.exp (5 * l / 2) := by positivity
  refine sq_eq_of_nonneg_z7m4 ha hb ?_
  rw [div_pow, Real.sq_sqrt (by positivity), exp_three_sq_z7m4, mul_pow, Real.sq_sqrt (by norm_num)]; have hne : Real.exp l ≠ 0 := (Real.exp_pos l).ne'; field_simp [hne]; rw [exp_half_five_sq_z7m4, exp_six_eq_exp_five_mul_l_z7m4]
private lemma factor_T4_z7m4 (l : ℝ) : Real.exp (3 * l) / Real.sqrt (500 * Real.sqrt 6 * Real.exp l) = Real.exp (5 * l / 2) / Real.sqrt (500 * Real.sqrt 6) := by
  have ha : 0 ≤ Real.exp (3 * l) / Real.sqrt (500 * Real.sqrt 6 * Real.exp l) := (by positivity); have hb : 0 ≤ Real.exp (5 * l / 2) / Real.sqrt (500 * Real.sqrt 6) := by positivity
  refine sq_eq_of_nonneg_z7m4 ha hb ?_
  rw [div_pow, Real.sq_sqrt (by positivity), exp_three_sq_z7m4, div_pow, Real.sq_sqrt (by positivity)]; have hne : Real.exp l ≠ 0 := (Real.exp_pos l).ne'; field_simp [hne]; rw [exp_half_five_sq_z7m4, exp_six_eq_exp_five_mul_l_z7m4]
private lemma sqrt_exp2_div_z7m4 (l : ℝ) : Real.sqrt (Real.exp (2 * l) / (500 * Real.sqrt 6)) = Real.exp l / Real.sqrt (500 * Real.sqrt 6) := by
  have hc : 0 < 500 * Real.sqrt 6 := (by positivity); have ha : 0 ≤ Real.sqrt (Real.exp (2 * l) / (500 * Real.sqrt 6)) := (by positivity); have hb : 0 ≤ Real.exp l / Real.sqrt (500 * Real.sqrt 6) := by positivity
  refine sq_eq_of_nonneg_z7m4 ha hb ?_
  rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hc.le]
  have he2 : Real.exp (2 * l) = (Real.exp l) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [he2]
private lemma factor_T2b_z7m4 {l : ℝ} (hl : 7 ≤ l) : Real.exp (3 * l) / 4 / Real.sqrt (Real.exp (3 * l) / (500 * Real.sqrt 6 * Real.exp l) - Real.exp l / 6) = Real.exp (5 * l / 2) * (Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) := by
  have hc : 0 < 500 * Real.sqrt 6 := (by positivity); have hc2 : 0 < 250 * Real.sqrt 6 / 3 := by positivity
  have hsqrt6_lt : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)]; norm_num
  have hc_lt : 250 * Real.sqrt 6 / 3 < 250 := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 3)]; nlinarith
  have hexp1000 : (1000 : ℝ) < Real.exp l := by
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hb : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num); have hnr : (1000 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
    calc (1000 : ℝ) < (2.7182818283 : ℝ) ^ 7 := hnr
      _ < (Real.exp 1) ^ 7 := hb
      _ = Real.exp 7 := h7.symm
      _ ≤ Real.exp l := Real.exp_le_exp.mpr hl
  have hu_pos : 0 < 1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l) := by
    have hneg : Real.exp (-l) = (Real.exp l)⁻¹ := Real.exp_neg l; rw [hneg]
    have hinv : (Real.exp l)⁻¹ < (1 : ℝ) / 1000 := by
      rw [inv_lt_comm₀ (Real.exp_pos l) (by norm_num)]; simpa using hexp1000
    have hcl : (250 * Real.sqrt 6 / 3) * (Real.exp l)⁻¹ < 250 * (1 / 1000) := mul_lt_mul' hc_lt.le hinv (by positivity) (by positivity); nlinarith
  have hQ := Q_sub_y_z7m4 l; rw [hQ, Real.sqrt_mul (by positivity) (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)), sqrt_exp2_div_z7m4]
  have he : Real.exp (5 * l / 2) * Real.exp (-l / 2) = Real.exp (2 * l) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (3 * l) = Real.exp (2 * l) * Real.exp l := by
    rw [← Real.exp_add]; congr 1; ring
  have hnsq : Real.sqrt (500 * Real.sqrt 6) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'; have hue : Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'; have hexp_pos : Real.exp l ≠ 0 := (Real.exp_pos l).ne'
  have hsqrtprod : Real.sqrt (Real.exp (2 * l) / (500 * Real.sqrt 6)) * Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)) = Real.exp l / Real.sqrt (500 * Real.sqrt 6) * Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)) := by
    rw [sqrt_exp2_div_z7m4]
  rw [he3]; field_simp [hnsq, hue, hexp_pos]
  have he' : Real.exp (l * 5 / 2) * Real.exp (-(l / 2)) = Real.exp (2 * l) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he']
private lemma log_tangent_upper_m_z7m4 {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : Real.log x ≤ Real.log a + (x - a) / a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha); rw [Real.log_div hx.ne' ha.ne'] at h; have h' : x / a - 1 = (x - a) / a := (by field_simp); linarith only [h, h']
private lemma log_chord_lower_m_z7m4 {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) : Real.log a + (Real.log b - Real.log a) * (x - a) / (b - a) ≤ Real.log x := by
  have hb : 0 < b := lt_of_lt_of_le ha (le_trans hax hxb); have hba : b - a ≠ 0 := (by linarith); let s : ℝ := (b - x) / (b - a); let t : ℝ := (x - a) / (b - a); have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith); have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hst : s + t = 1 := by
    simp only [s, t]; field_simp [hba]; ring
  have h := (strictConcaveOn_log_Ioi.concaveOn).2 (by simp [ha] : a ∈ Set.Ioi (0 : ℝ)) (by simp [hb] : b ∈ Set.Ioi (0 : ℝ)) hs0 ht0 hst
  have hrepr : s • a + t • b = x := by
    simp only [smul_eq_mul, s, t]; field_simp [hba]; ring
  rw [hrepr] at h; simp only [smul_eq_mul] at h
  have hlin : Real.log a + (Real.log b - Real.log a) * (x - a) / (b - a) = s * Real.log a + t * Real.log b := by
    simp only [s, t]; field_simp [hba]; ring
  linarith only [h, hlin]
private lemma sqrt_le_rat_m_z7m4 {x q : ℝ} (hq : 0 ≤ q) (h : x ≤ q ^ 2) : Real.sqrt x ≤ q := (Real.sqrt_le_iff).mpr ⟨hq, h⟩
private lemma rat_le_sqrt_m_z7m4 {x q : ℝ} (hq : 0 ≤ q) (h : q ^ 2 ≤ x) : q ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq hq]; exact Real.sqrt_le_sqrt h
private lemma exp9_le_10000_m_z7m4 : Real.exp (9 : ℝ) ≤ 10000 := by
  have h9 : Real.exp (9 : ℝ) = (Real.exp 1) ^ (9 : ℕ) := by
    rw [show (9 : ℝ) = (9 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have he1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := le_of_lt Real.exp_one_lt_d9; have hpow : (Real.exp 1) ^ (9 : ℕ) ≤ (2.7182818286 : ℝ) ^ (9 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9; have hnum : (2.7182818286 : ℝ) ^ (9 : ℕ) ≤ 10000 := (by norm_num); linarith only [h9, hpow, hnum]
private lemma hasDerivAt_hdiff_m_z7m4 {c b x : ℝ} (hc : 0 < c) (hb : 0 < b) (hx : 0 < x) (hxb : b < x) : HasDerivAt (fun y : ℝ => (1 + c / y) ^ ((3 : ℝ) / 2) - (1 - b / y) ^ ((3 : ℝ) / 2)) (-((3 : ℝ) / (2 * x ^ 2)) * (c * Real.sqrt (1 + c / x) + b * Real.sqrt (1 - b / x))) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-((x ^ 2)⁻¹)) x := by
    simpa only [neg_inv] using hasDerivAt_inv hx0
  have h1 : HasDerivAt (fun y : ℝ => 1 + c / y) (-(c * (x ^ 2)⁻¹)) x := by
    have h := (hinv.const_mul c).const_add (1:ℝ)
    convert h using 1
    all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
  have h2 : HasDerivAt (fun y : ℝ => 1 - b / y) (b * (x ^ 2)⁻¹) x := by
    have h := (hasDerivAt_const x (1:ℝ)).sub (hinv.const_mul b)
    convert h using 1
    all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
  have hpow : ∀ (t : ℝ) (ht : 0 < t), HasDerivAt (fun y : ℝ => y ^ ((3 : ℝ) / 2)) (((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) t := by
    intro t ht; have h := Real.hasDerivAt_rpow_const (x := t) (p := (3:ℝ)/2) (Or.inr (by norm_num))
    convert h using 1
    norm_num
  have hp1 : HasDerivAt (fun y : ℝ => (1 + c / y) ^ ((3 : ℝ) / 2)) (((3 : ℝ) / 2) * Real.sqrt (1 + c / x) * (-(c * (x ^ 2)⁻¹))) x := by
    have hpos : 0 < 1 + c / x := (by positivity); have h := (hpow (1 + c / x) hpos).comp x h1; simp only [Function.comp_def] at h
    convert h using 1
    rw [← Real.sqrt_eq_rpow]
  have hp2 : HasDerivAt (fun y : ℝ => (1 - b / y) ^ ((3 : ℝ) / 2)) (((3 : ℝ) / 2) * Real.sqrt (1 - b / x) * (b * (x ^ 2)⁻¹)) x := by
    have hbm : 0 < 1 - b / x := by
      rw [sub_pos, div_lt_iff₀ hx]; linarith
    have h := (hpow (1 - b / x) hbm).comp x h2; simp only [Function.comp_def] at h
    convert h using 1
    rw [← Real.sqrt_eq_rpow]
  have hsub := hp1.sub hp2
  convert hsub using 1
  field_simp; ring
private lemma hasDerivAt_sqrt2_m_z7m4 {F1 F2 : ℝ → ℝ} {F1' F2' C x l0 : ℝ} (hx : l0 < x) (hxpos : 0 < x) (hl0 : 0 < l0) (hC : 0 < C) (hF1 : HasDerivAt F1 F1' x) (hF2 : HasDerivAt F2 F2' x) (hF10 : 0 < F1 x) (hF20 : 0 < F2 x) (hpos : ∀ y, l0 < y → 0 < F1 y ∧ 0 < F2 y) : HasDerivAt (fun y : ℝ => C * Real.sqrt (F1 y) * Real.sqrt (F2 y) / y ^ ((3 : ℝ) / 2)) ((C * Real.sqrt (F1 x) * Real.sqrt (F2 x) / x ^ ((3 : ℝ) / 2)) * (F1' / (2 * F1 x) + F2' / (2 * F2 x) - 3 / (2 * x))) x := by
  let logT : ℝ → ℝ := fun y => Real.log C + (1 / 2 : ℝ) * Real.log (F1 y) + (1 / 2 : ℝ) * Real.log (F2 y) - ((3 : ℝ) / 2) * Real.log y
  have hL : HasDerivAt logT (F1' / (2 * F1 x) + F2' / (2 * F2 x) - 3 / (2 * x)) x := by
    have h1 := (hF1.log (ne_of_gt hF10)).const_mul (1 / 2 : ℝ); have h2 := (hF2.log (ne_of_gt hF20)).const_mul (1 / 2 : ℝ); have h3 := (Real.hasDerivAt_log hxpos.ne').const_mul ((3 : ℝ) / 2); have h := (((hasDerivAt_const x (Real.log C)).add h1).add h2).sub h3
    convert h using 1
    field_simp; ring
  have hlogeq : ∀ y, l0 < y → Real.log (C * Real.sqrt (F1 y) * Real.sqrt (F2 y) / y ^ ((3 : ℝ) / 2)) = logT y := by
    intro y hy; have hypos : 0 < y := lt_trans hl0 hy
    obtain ⟨hF1y, hF2y⟩ := hpos y hy
    have hs1 : 0 < Real.sqrt (F1 y) := Real.sqrt_pos.mpr hF1y; have hs2 : 0 < Real.sqrt (F2 y) := Real.sqrt_pos.mpr hF2y; have hcs : 0 < C * Real.sqrt (F1 y) := mul_pos hC hs1; have hnum : C * Real.sqrt (F1 y) * Real.sqrt (F2 y) ≠ 0 := (by positivity); have hden : y ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hypos _).ne'; rw [Real.log_div hnum hden, Real.log_mul (ne_of_gt hcs) (ne_of_gt hs2), Real.log_mul (ne_of_gt hC) (ne_of_gt hs1), Real.log_sqrt hF1y.le, Real.log_sqrt hF2y.le, Real.log_rpow hypos]; simp only [logT]; ring
  have hEq : (fun y : ℝ => C * Real.sqrt (F1 y) * Real.sqrt (F2 y) / y ^ ((3 : ℝ) / 2)) =ᶠ[𝓝 x] (fun y => Real.exp (logT y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hypos : 0 < y := lt_trans hl0 hy
    obtain ⟨hF1y, hF2y⟩ := hpos y hy
    have hs1 : 0 < Real.sqrt (F1 y) := Real.sqrt_pos.mpr hF1y; have hs2 : 0 < Real.sqrt (F2 y) := Real.sqrt_pos.mpr hF2y
    have htarget : 0 < C * Real.sqrt (F1 y) * Real.sqrt (F2 y) / y ^ ((3 : ℝ) / 2) := by
      have : 0 < C * Real.sqrt (F1 y) * Real.sqrt (F2 y) := (by positivity); exact div_pos this (Real.rpow_pos_of_pos hypos _)
    rw [← hlogeq y hy, Real.exp_log htarget]
  have hExp : HasDerivAt (fun y => Real.exp (logT y)) (Real.exp (logT x) * (F1' / (2 * F1 x) + F2' / (2 * F2 x) - 3 / (2 * x))) x := (Real.hasDerivAt_exp (logT x)).comp x hL; have hconv := hExp.congr_of_eventuallyEq hEq; have hxeq : C * Real.sqrt (F1 x) * Real.sqrt (F2 x) / x ^ ((3 : ℝ) / 2) = Real.exp (logT x) := hEq.self_of_nhds
  convert hconv using 1
  rw [← hxeq]
private lemma hasDerivAt_t3_shape_m_z7m4 {Au S : ℝ → ℝ} {Au' S' D x l0 : ℝ} (hx : l0 < x) (hxpos : 0 < x) (hl0 : 0 < l0) (hAu : HasDerivAt Au Au' x) (hS : HasDerivAt S S' x) (hpos : ∀ y, l0 < y → 0 < Au y * S y + D) : HasDerivAt (fun y : ℝ => (1 / (3 * y ^ ((3 : ℝ) / 2))) * (Au y * S y + D)) ((1 / (3 * x ^ ((3 : ℝ) / 2))) * (Au x * S x + D) * ((Au' * S x + Au x * S') / (Au x * S x + D) - 3 / (2 * x))) x := by
  let logT : ℝ → ℝ := fun y => Real.log (1 / 3) + Real.log (Au y * S y + D) - ((3 : ℝ) / 2) * Real.log y; have hHpos : 0 < Au x * S x + D := hpos x hx
  have hL : HasDerivAt logT ((Au' * S x + Au x * S') / (Au x * S x + D) - 3 / (2 * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => Au y * S y + D) (Au' * S x + Au x * S') x := by
      have h := (hAu.mul hS).add_const D
      convert h using 1
      try ring
    have h1 := hlin.log (ne_of_gt hHpos); have h2 := (Real.hasDerivAt_log hxpos.ne').const_mul ((3 : ℝ) / 2); have h := ((hasDerivAt_const x (Real.log (1 / 3))).add h1).sub h2
    convert h using 1
    field_simp; ring
  have hlogeq : ∀ y, l0 < y → Real.log ((1 / (3 * y ^ ((3 : ℝ) / 2))) * (Au y * S y + D)) = logT y := by
    intro y hy; have hypos : 0 < y := lt_trans hl0 hy; have hHy : 0 < Au y * S y + D := hpos y hy; have hden : 3 * y ^ ((3 : ℝ) / 2) ≠ 0 := (by positivity); have hinv : 1 / (3 * y ^ ((3 : ℝ) / 2)) ≠ 0 := (by positivity); have hpowne : y ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hypos _).ne'; rw [Real.log_mul hinv (ne_of_gt hHy), Real.log_div (by norm_num) hden, Real.log_mul (by norm_num) hpowne, Real.log_rpow hypos, Real.log_one]; simp only [logT]; rw [show Real.log (1 / 3) = - Real.log 3 by rw [one_div, Real.log_inv]]; ring
  have hEq : (fun y : ℝ => (1 / (3 * y ^ ((3 : ℝ) / 2))) * (Au y * S y + D)) =ᶠ[𝓝 x] (fun y => Real.exp (logT y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hypos : 0 < y := lt_trans hl0 hy; have hHy : 0 < Au y * S y + D := hpos y hy
    have htarget : 0 < (1 / (3 * y ^ ((3 : ℝ) / 2))) * (Au y * S y + D) := by
      have hden : 0 < 3 * y ^ ((3 : ℝ) / 2) := (by positivity); positivity
    rw [← hlogeq y hy, Real.exp_log htarget]
  have hExp : HasDerivAt (fun y => Real.exp (logT y)) (Real.exp (logT x) * ((Au' * S x + Au x * S') / (Au x * S x + D) - 3 / (2 * x))) x := (Real.hasDerivAt_exp (logT x)).comp x hL; have hconv := hExp.congr_of_eventuallyEq hEq; have hxeq : (1 / (3 * x ^ ((3 : ℝ) / 2))) * (Au x * S x + D) = Real.exp (logT x) := hEq.self_of_nhds
  convert hconv using 1
  rw [← hxeq]
private lemma log_sqrt6_eq_m_z7m4 : Real.log (Real.sqrt 6) = (Real.log 2 + Real.log 3) / 2 := by
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
private lemma log2000_eq_m_z7m4 : Real.log (2000 : ℝ) = 4 * Real.log 2 + 3 * Real.log 5 := by
  rw [show (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
private lemma log500_eq_m_z7m4 : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
  rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
private lemma log250_eq_m_z7m4 : Real.log (250 : ℝ) = Real.log 2 + 3 * Real.log 5 := by
  rw [show (250 : ℝ) = 2 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
private lemma log8_eq_m_z7m4 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
private lemma log4_eq_m_z7m4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
private lemma cA_eq_m_z7m4 : Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3) = 2 + (9 / 2) * Real.log 2 + 3 * Real.log 5 - (1 / 2) * Real.log 3 := by
  have hp1 : (0 : ℝ) < 2000 * Real.sqrt 6 := (by positivity); rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hp1.ne' (Real.exp_pos 2).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, log2000_eq_m_z7m4, log_sqrt6_eq_m_z7m4]; ring
private lemma cB_eq_m_z7m4 : Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3) = 2 + (5 / 2) * Real.log 2 + 3 * Real.log 5 - (1 / 2) * Real.log 3 := by
  have hp1 : (0 : ℝ) < 500 * Real.sqrt 6 := (by positivity); rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hp1.ne' (Real.exp_pos 2).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, log500_eq_m_z7m4, log_sqrt6_eq_m_z7m4]; ring
private lemma cR_eq_m_z7m4 : Real.log (250 * Real.sqrt 6) = (3 / 2) * Real.log 2 + (1 / 2) * Real.log 3 + 3 * Real.log 5 := by
  rw [Real.log_mul (by norm_num) (by positivity), log250_eq_m_z7m4, log_sqrt6_eq_m_z7m4]; ring
private lemma c7_eq_m_z7m4 : Real.log (8 * Real.exp 2 / 3) = 2 + 3 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (Real.exp_pos 2).ne', log8_eq_m_z7m4, Real.log_exp]; ring
private lemma c8_eq_m_z7m4 : Real.log (4 * Real.exp 2 / 3) = 2 + 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (Real.exp_pos 2).ne', log4_eq_m_z7m4, Real.log_exp]; ring
private lemma c9_eq_m_z7m4 : Real.log (500 * Real.sqrt 6 * Real.exp 2) = 2 + (5 / 2) * Real.log 2 + (1 / 2) * Real.log 3 + 3 * Real.log 5 := by
  have hp1 : (0 : ℝ) < 500 * Real.sqrt 6 := (by positivity); rw [Real.log_mul hp1.ne' (Real.exp_pos 2).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, log500_eq_m_z7m4, log_sqrt6_eq_m_z7m4]; ring
private lemma log6_eq_m_z7m4 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
private lemma log_13_824_eq_m_z7m4 : Real.log (13.824 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 - 3 * Real.log 5 := by
  have h : (13.824 : ℝ) = ((12 : ℝ) / 5) ^ (3 : ℕ) := (by norm_num); rw [h, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  rw [h12]; ring
private lemma log_3_125_eq_m_z7m4 : Real.log (3.125 : ℝ) = 2 * Real.log 5 - 3 * Real.log 2 := by
  have h : (3.125 : ℝ) = (25 : ℝ) / 8 := (by norm_num); rw [h, Real.log_div (by norm_num) (by norm_num)]
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [h25, log8_eq_m_z7m4]
private lemma log_6000000_eq_m_z7m4 : Real.log (6000000 : ℝ) = 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
  have h : (6000000 : ℝ) = 2 ^ (7 : ℕ) * 3 * 5 ^ (6 : ℕ) := (by norm_num); rw [h, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
private lemma log_ge_tangent_shift_m_z7m4 {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : Real.log x ≥ Real.log a + 1 - a / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hx); rw [Real.log_div ha.ne' hx.ne'] at h; linarith only [h]
private lemma rpow_three_halves_eq_mul_sqrt_m_z7m4 {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases lt_or_eq_of_le hx with hpos | rfl
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  · rw [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), Real.sqrt_zero, mul_zero]
private lemma h2879_z7m4 : (2.879 : ℝ) ^ 2 * 2.98082926 ≤ 24.71775 := by
  norm_num
private lemma exp85_le_5000_m_z7m4 : Real.exp (8.5 : ℝ) ≤ 5000 := by
  have h8 : Real.exp (8 : ℝ) = (Real.exp 1) ^ (8 : ℕ) := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have he1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := le_of_lt Real.exp_one_lt_d9; have hpow : (Real.exp 1) ^ (8 : ℕ) ≤ (2.7182818286 : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he1 8; have hnum8 : (2.7182818286 : ℝ) ^ (8 : ℕ) ≤ 2981 := (by norm_num); have hexp8 : Real.exp (8 : ℝ) ≤ 2981 := le_trans (le_of_eq h8) (le_trans hpow hnum8)
  have hhalf : Real.exp (0.5 : ℝ) ≤ (1.65 : ℝ) := by
    have hsq : (Real.exp (0.5 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    have hgt : 0 < Real.exp (0.5 : ℝ) := Real.exp_pos _; have he1lt : Real.exp 1 ≤ (2.7225 : ℝ) := le_trans he1 (by norm_num); by_contra hgt65
    push_neg at hgt65
    have : Real.exp 1 = (Real.exp (0.5 : ℝ)) ^ 2 := hsq.symm; have hsqge : (1.65 : ℝ) ^ 2 ≤ (Real.exp (0.5 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hgt65) 2; have h172 : (1.65 : ℝ) ^ 2 = 2.7225 := (by norm_num); linarith
  have hsplit : Real.exp (8.5 : ℝ) = Real.exp 8 * Real.exp 0.5 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hposprod : 0 ≤ Real.exp 0.5 := (Real.exp_pos _).le; have hprod : Real.exp 8 * Real.exp 0.5 ≤ 2981 * 1.65 := mul_le_mul hexp8 hhalf hposprod (by norm_num); have hnum : (2981 : ℝ) * 1.65 ≤ 5000 := (by norm_num); linarith only [hsplit, hprod, hnum]
set_option maxHeartbeats 0 in
private lemma F_norm_tail_z7m4 :
  let l0 : ℝ := 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5; let E : ℝ := Real.exp Real.eulerMascheroniConstant; let k : ℝ := 2.50637; let k2 : ℝ := 1.93768; let k3 : ℝ := 0.60428; let cA : ℝ := Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3); let cB : ℝ := Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3); let cR : ℝ := Real.log (250 * Real.sqrt 6); let c7 : ℝ := Real.log (8 * Real.exp 2 / 3); let c8 : ℝ := Real.log (4 * Real.exp 2 / 3); let c9 : ℝ := Real.log (500 * Real.sqrt 6 * Real.exp 2); let cQ : ℝ := 250 * Real.sqrt 6 / 3; let b : ℝ := Real.log 6; let m : ℝ → ℝ := fun x => x - Real.log 6; let g : ℝ → ℝ := fun x => Real.log (m x); let fra : ℝ → ℝ := fun x => E * g x + k / g x; let q : ℝ → ℝ := fun x => Real.log ((x - cR) / c7); let A : ℝ → ℝ := fun x => (x - cA) + (x - Real.log 2) * q x; let B : ℝ → ℝ := fun x => k3 * (x - cB) + 2 * 0.1281; let u : ℝ → ℝ := fun x => 1 - cQ * Real.exp (-x); let H2a : ℝ → ℝ := fun x => (1 + c8 / x) ^ ((3 : ℝ) / 2) - (1 - b / x) ^ ((3 : ℝ) / 2); let H2b : ℝ → ℝ := fun x => (1 + c9 / x) ^ ((3 : ℝ) / 2) - (1 - b / x) ^ ((3 : ℝ) / 2); let C2b : ℝ := k2 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2)); let C4 : ℝ := k2 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2)); let T1 : ℝ → ℝ := fun x => (1 / 3) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / x ^ ((3 : ℝ) / 2); let T2a : ℝ → ℝ := fun x => (k2 / (9 * Real.sqrt 2)) * H2a x; let T2b : ℝ → ℝ := fun x => C2b * (Real.exp (-x / 2) / Real.sqrt (u x)) * H2b x; let T3 : ℝ → ℝ := fun x => (1 / (3 * x ^ ((3 : ℝ) / 2))) * (k2 / Real.sqrt (2 * u x) * (Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3)) + 3.9086); let T4 : ℝ → ℝ := fun x => C4 * Real.sqrt (fra x) * Real.sqrt ((x + c9) / c7) / x ^ ((3 : ℝ) / 2); let F : ℝ → ℝ := fun x => T1 x + T2a x + T2b x + T3 x + T4 x; let fraD : ℝ → ℝ := fun x => E / m x - k / (m x * (g x) ^ 2); let AD : ℝ → ℝ := fun x => 1 + q x + (x - Real.log 2) / (x - cR); let uD : ℝ → ℝ := fun x => cQ * Real.exp (-x); let H2aD : ℝ → ℝ := fun x => -((3 : ℝ) / (2 * x ^ 2)) * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)); let H2bD : ℝ → ℝ := fun x => -((3 : ℝ) / (2 * x ^ 2)) * (c9 * Real.sqrt (1 + c9 / x) + b * Real.sqrt (1 - b / x)); let T2aD : ℝ → ℝ := fun x => (k2 / (9 * Real.sqrt 2)) * H2aD x; let Au : ℝ → ℝ := fun x => k2 / Real.sqrt (2 * u x); let AuD : ℝ → ℝ := fun x => Au x * (-(uD x / (2 * u x))); let Sfun : ℝ → ℝ := fun x => Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3); let SD : ℝ → ℝ := fun x => 1 / (2 * Real.sqrt (x - Real.log 3)) - 1 / (2 * (x - Real.log 3) * Real.sqrt (x - Real.log 3)); let H3 : ℝ → ℝ := fun x => Au x * Sfun x + 3.9086; let L1 : ℝ → ℝ := fun x => fraD x / (2 * fra x) + AD x / (2 * A x) + k3 / (2 * B x) - 3 / (2 * x); let L2b : ℝ → ℝ := fun x => H2bD x / H2b x - 1 / 2 - uD x / (2 * u x); let L3 : ℝ → ℝ := fun x => (AuD x * Sfun x + Au x * SD x) / H3 x - 3 / (2 * x); let L4 : ℝ → ℝ := fun x => fraD x / (2 * fra x) + 1 / (2 * (x + c9)) - 3 / (2 * x); let Gsum : ℝ → ℝ := fun x => T1 x + T2a x + T2b x + T3 x + T4 x; let Dfun : ℝ → ℝ := fun x => T1 x * L1 x + T2aD x + T2b x * L2b x + T3 x * L3 x + T4 x * L4 x; ∀ (hFG : F = fun x => T1 x + T2a x + T2b x + T3 x + T4 x) (hL2lo : (0.693147180 : ℝ) ≤ Real.log 2) (hL2hi : Real.log 2 ≤ (0.693147181 : ℝ)) (hL3lo : (1.098612288 : ℝ) ≤ Real.log 3) (hL3hi : Real.log 3 ≤ (1.098612289 : ℝ)) (hL5lo : (1.609437912 : ℝ) ≤ Real.log 5) (hL5hi : Real.log 5 ≤ (1.609437913 : ℝ)) (hE_lo : (1.78106 : ℝ) ≤ E) (hE_hi : E ≤ (1.78110 : ℝ)) (hl0lo : (15.60727002 : ℝ) ≤ l0) (hl0hi : l0 ≤ (15.607270034 : ℝ)) (hlog6lo : (1.79175 : ℝ) ≤ b) (hlog6hi : b ≤ (1.79177 : ℝ)) (hcAlo : (9.39816 : ℝ) ≤ cA) (hcAhi : cA ≤ (9.39818 : ℝ)) (hcBlo : (8.01187 : ℝ) ≤ cB) (hcBhi : cB ≤ (8.01188 : ℝ)) (hcRlo : (6.41734065 : ℝ) ≤ cR) (hcRhi : cR ≤ (6.41734066 : ℝ)) (hc7lo : (2.98082925 : ℝ) ≤ c7) (hc7hi : c7 ≤ (2.98082926 : ℝ)) (hc8lo : (2.28768 : ℝ) ≤ c8) (hc9lo : (9.11048 : ℝ) ≤ c9) (hc7pos : 0 < c7) (hbpos : 0 < b) (hc8pos : 0 < c8) (hc9pos : 0 < c9) (hl0pos : 0 < l0) (hexpl0 : Real.exp l0 = 6000000) (hcQhi : cQ ≤ (204.1242 : ℝ)) (hcommon : ∀ y, (15 : ℝ) ≤ y → 0 < y ∧ 0 < m y ∧ 0 < g y ∧ 0 < fra y ∧ 0 < A y ∧ 0 < B y ∧ 0 < u y ∧ 0 < H2a y ∧ 0 < H2b y ∧ cR < y ∧ Real.log 3 < y ∧ 0 < q y) (hDeriv : ∀ x, (15 : ℝ) < x → HasDerivAt Gsum (Dfun x) x) (hDerivWithin : ∀ x ∈ interior (Set.Ici l0), HasDerivWithinAt Gsum (Dfun x) (interior (Set.Ici l0)) x) (hCont : ContinuousOn Gsum (Set.Ici l0)) (hc9hi : c9 ≤ (9.11049 : ℝ)) (hgge : ∀ y, l0 ≤ y → (2.62577 : ℝ) ≤ g y) (hmge : ∀ y, l0 ≤ y → (13.81550002 : ℝ) ≤ m y) (hmrel : ∀ y, l0 ≤ y → (0.885 : ℝ) * y ≤ m y) (hu_ge9999 : ∀ y, l0 ≤ y → (0.9999 : ℝ) ≤ u y) (hu_le1 : ∀ y, l0 ≤ y → u y ≤ 1) (hN2a : ∀ x, l0 ≤ x → T2aD x ≤ -(0.906 / x ^ 2)) (hL2b_le : ∀ x, l0 ≤ x → L2b x ≤ -(1 / 2)) (hsqrt_add_ge : ∀ v : ℝ, 0 ≤ v → v ≤ 8 → 1 + v / 2 - v ^ 2 / 8 ≤ Real.sqrt (1 + v)) (hsqrt_sub_le : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Real.sqrt (1 - v) ≤ 1 - v / 2) (hH2b_lower : ∀ x, l0 ≤ x → x ≤ 17 → (17 : ℝ) / x ≤ H2b x) (hN2b : ∀ x, l0 ≤ x → x ≤ 17 → T2b x * L2b x ≤ -(((9 : ℝ) / 2500) / x)) (hN2b_zero : ∀ x, l0 ≤ x → T2b x * L2b x ≤ 0) (hN3 : ∀ x, l0 ≤ x → T3 x * L3 x ≤ -(0.417 / x ^ 2 + 1.954 / x ^ ((5 : ℝ) / 2) + 0.684 / x ^ 3)) (hN4 : ∀ x, l0 ≤ x → T4 x * L4 x ≤ -(0.083 / x ^ ((5 : ℝ) / 2))) (g_bounds_gen : ∀ (x a bb m0 Lm0lo Lm0hi : ℝ), 0 < a → a ≤ m x → m x ≤ bb → 0 < m0 → Lm0lo ≤ Real.log m0 → Real.log m0 ≤ Lm0hi → Lm0lo + 1 - m0 / a ≤ g x ∧ g x ≤ Lm0hi + bb / m0 - 1) (q_bounds_gen : ∀ (x P Q LPlo LPhi LQlo rlo rhi : ℝ), 0 < P → P < Q → LPlo ≤ Real.log P → Real.log P ≤ LPhi → LQlo ≤ Real.log Q → LPhi < LQlo → rlo ≤ (x - cR) / c7 → (x - cR) / c7 ≤ rhi → 0 < rlo → P ≤ rlo → rhi ≤ Q → LPlo + ((LQlo - LPhi) / (Q - P)) * (rlo - P) ≤ q x ∧ q x ≤ LPhi + (rhi - P) / P), AntitoneOn Gsum (Set.Ici l0) := by
  intro l0 E k k2 k3 cA cB cR c7 c8 c9 cQ b m g fra q A B u H2a H2b C2b C4 T1 T2a T2b T3 T4 F fraD AD uD H2aD H2bD T2aD Au AuD Sfun SD H3 L1 L2b L3 L4 Gsum Dfun hFG hL2lo hL2hi hL3lo hL3hi hL5lo hL5hi hE_lo hE_hi hl0lo hl0hi hlog6lo hlog6hi hcAlo hcAhi hcBlo hcBhi hcRlo hcRhi hc7lo hc7hi hc8lo hc9lo hc7pos hbpos hc8pos hc9pos hl0pos hexpl0 hcQhi hcommon hDeriv hDerivWithin hCont hc9hi hgge hmge hmrel hu_ge9999 hu_le1 hN2a hL2b_le hsqrt_add_ge hsqrt_sub_le hH2b_lower hN2b hN2b_zero hN3 hN4 g_bounds_gen q_bounds_gen
  have hseg : ∀ (x a bb m0 P Q LPlo LPhi LQlo Lm0lo Lm0hi glo ghi qlo qhi flo fhi Alo Ahi Blo Bhi fdhi ADhi p1 p2 p3 s4 sinv K2b : ℝ), l0 ≤ x → a ≤ x → x ≤ bb → 0 < m0 → 0 < P → P < Q → Lm0lo ≤ Real.log m0 → Real.log m0 ≤ Lm0hi → LPlo ≤ Real.log P → Real.log P ≤ LPhi → LQlo ≤ Real.log Q → T2b x * L2b x ≤ -(K2b / x) → ( glo ≤ Lm0lo + 1 - m0 / (a - 1.79177) ∧ Lm0hi + (bb - 1.79175) / m0 - 1 ≤ ghi ∧ qlo ≤ LPlo + ((LQlo - LPhi) / (Q - P)) * ((a - 6.41734066) / 2.98082926 - P) ∧ LPhi + (((bb - 6.41734065) / 2.98082925 - P) / P) ≤ qhi ∧ flo ≤ 1.78106 * glo + 2.50637 / ghi ∧ 1.78110 * ghi + 2.50637 / glo ≤ fhi ∧ Alo ≤ (a - 9.39818) + (a - 0.693147181) * qlo ∧ (bb - 9.39816) + (bb - 0.693147180) * qhi ≤ Ahi ∧ Blo ≤ 0.60428 * (a - 8.01188) + 2 * 0.1281 ∧ 0.60428 * (bb - 8.01187) + 2 * 0.1281 ≤ Bhi ∧ (1.78110 - 2.50637 / ghi ^ 2) / (a - 1.79177) ≤ fdhi ∧ 1 + qhi + (bb - 0.693147180) / (a - 6.41734066) ≤ ADhi ∧ (10 : ℝ) < a ∧ a ≤ bb ∧ 0 < a - 1.79177 ∧ 0 < glo ∧ 0 < ghi ∧ 0 < flo ∧ 0 < Alo ∧ 0 < Blo ∧ 0 < qlo ∧ 0 < fhi ∧ 0 < Ahi ∧ 0 < Bhi ∧ 0 < fdhi ∧ 0 < ADhi ∧ (2.6 : ℝ) ≤ glo ∧ P ≤ (a - 6.41734066) / 2.98082926 ∧ (bb - 6.41734065) / 2.98082925 ≤ Q ∧ LPhi < LQlo ∧ 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p3 ∧ 0 ≤ s4 ∧ 0 ≤ sinv ∧ 0 ≤ K2b ∧ sinv ^ 2 * bb ≤ 1 ∧ bb * Ahi * Bhi * fdhi ^ 2 ≤ 36 * p1 ^ 2 * flo ∧ bb * fhi * Bhi * ADhi ^ 2 ≤ 36 * p2 ^ 2 * Alo ∧ (0.60428 : ℝ) ^ 2 * bb * fhi * Ahi ≤ 36 * p3 ^ 2 * Blo ∧ s4 ^ 2 * bb ≤ flo * Alo * Blo ∧ p1 + p2 + p3 - s4 / 2 ≤ 1.323 + 2.037 * sinv + 0.684 / bb + K2b * a) → Dfun x ≤ 0 := by
    intro x a bb m0 P Q LPlo LPhi LQlo Lm0lo Lm0hi glo ghi qlo qhi flo fhi Alo Ahi Blo Bhi fdhi ADhi p1 p2 p3 s4 sinv K2b hx ha hb hm0pos hPpos hPQ hLm0lo hLm0hi hLPlo hLPhi hLQlo h2b hcert
    rcases hcert with ⟨h_glo_le, h_ghi_ge, h_qlo_le, h_qhi_ge, h_flo_le, h_fhi_ge, h_Alo_le, h_Ahi_ge, h_Blo_le, h_Bhi_ge, h_fdhi_ge, h_ADhi_ge, h_a10, h_ab, h_mlo_pos, h_glo_pos, h_ghi_pos, h_flo_pos, h_Alo_pos, h_Blo_pos, h_qlo_pos, h_fhi_pos, h_Ahi_pos, h_Bhi_pos, h_fdhi_pos, h_ADhi_pos, h_glo26, h_Prlo, h_Qrhi, h_Llt, h_p1, h_p2, h_p3, h_s4, h_sinv, h_K2b, h_sinv2, h_C6, h_C7, h_C8, h_C9, h_C10⟩
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have hbx : b < x := (by linarith only [hl0lo, hlog6hi, hx]); have hbbpos : 0 < bb := (by linarith only [h_a10, h_ab, ha, hx]); have hmlo_m : a - 1.79177 ≤ m x := (by dsimp only [m]; linarith only [ha, hlog6hi]); have hmhi_m : m x ≤ bb - 1.79175 := (by dsimp only [m]; linarith only [hb, hlog6lo]); have hmxpos : 0 < m x := lt_of_lt_of_le h_mlo_pos hmlo_m; have hg := g_bounds_gen x (a - 1.79177) (bb - 1.79175) m0 Lm0lo Lm0hi h_mlo_pos hmlo_m hmhi_m hm0pos hLm0lo hLm0hi; have hglo_le : glo ≤ g x := le_trans h_glo_le hg.1; have hghi_ge : g x ≤ ghi := le_trans hg.2 h_ghi_ge; have hNlo : a - 6.41734066 ≤ x - cR := (by linarith only [ha, hcRhi]); have hNhi : x - cR ≤ bb - 6.41734065 := (by linarith only [hb, hcRlo]); have hNBlo : 0 ≤ a - 6.41734066 := (by linarith only [h_a10]); have hr := div_bounds_pos_z7m4 (a := x - cR) (b := c7) (alo := a - 6.41734066) (ahi := bb - 6.41734065) (blo := 2.98082925) (bhi := 2.98082926) hNBlo hNlo hNhi (by norm_num) hc7lo hc7hi
    have hrlopos : 0 < (a - 6.41734066) / 2.98082926 := by
      have h1 : 0 < a - 6.41734066 := (by linarith only [h_a10]); exact div_pos h1 (by norm_num)
    have hq := q_bounds_gen x P Q LPlo LPhi LQlo ((a - 6.41734066) / 2.98082926) ((bb - 6.41734065) / 2.98082925) hPpos hPQ hLPlo hLPhi hLQlo h_Llt hr.1 hr.2 hrlopos h_Prlo h_Qrhi; have hqlo_le : qlo ≤ q x := le_trans h_qlo_le hq.1; have hqhi_ge : q x ≤ qhi := le_trans hq.2 h_qhi_ge
    have hEg_lo : 1.78106 * glo ≤ E * g x := by
      have h1 := mul_le_mul hE_lo hglo_le (le_of_lt h_glo_pos) (Real.exp_pos _).le; simpa only [E] using h1
    have hkdiv_lo : 2.50637 / ghi ≤ k / g x := by
      rw [div_le_div_iff₀ h_ghi_pos hgpos]; have hk_eq : k = 2.50637 := rfl; rw [hk_eq]; exact mul_le_mul_of_nonneg_left hghi_ge (by norm_num)
    have hfra_lo_expr : 1.78106 * glo + 2.50637 / ghi ≤ fra x := by
      dsimp only [fra]; linarith only [hEg_lo, hkdiv_lo]
    have hflo : flo ≤ fra x := le_trans h_flo_le hfra_lo_expr
    have hEg_hi : E * g x ≤ 1.78110 * ghi := by
      have h1 := mul_le_mul hE_hi hghi_ge hgpos.le (by norm_num : (0:ℝ) ≤ 1.78110); simpa only [E] using h1
    have hkdiv_hi : k / g x ≤ 2.50637 / glo := by
      rw [div_le_div_iff₀ hgpos h_glo_pos]; have hk_eq : k = 2.50637 := rfl; rw [hk_eq]; exact mul_le_mul_of_nonneg_left hglo_le (by norm_num)
    have hfra_hi_expr : fra x ≤ 1.78110 * ghi + 2.50637 / glo := by
      dsimp only [fra]; linarith only [hEg_hi, hkdiv_hi]
    have hfhi : fra x ≤ fhi := le_trans hfra_hi_expr h_fhi_ge
    have hA_lo_expr : (a - 9.39818) + (a - 0.693147181) * qlo ≤ A x := by
      dsimp only [A]; have h1 : a - 9.39818 ≤ x - cA := (by linarith only [ha, hcAhi]); have hx2lo : a - 0.693147181 ≤ x - Real.log 2 := (by linarith only [ha, hL2hi]); have hpos1 : 0 ≤ a - 0.693147181 := (by linarith only [h_a10]); have hpos2 : 0 ≤ qlo := le_of_lt h_qlo_pos
      have hprod : (a - 0.693147181) * qlo ≤ (x - Real.log 2) * q x := by
        apply mul_le_mul hx2lo hqlo_le hpos2 (by linarith only [hx2lo, hpos1])
      linarith only [h1, hprod]
    have hAlo : Alo ≤ A x := le_trans h_Alo_le hA_lo_expr
    have hA_hi_expr : A x ≤ (bb - 9.39816) + (bb - 0.693147180) * qhi := by
      dsimp only [A]; have h1 : x - cA ≤ bb - 9.39816 := (by linarith only [hb, hcAlo]); have hx2hi : x - Real.log 2 ≤ bb - 0.693147180 := (by linarith only [hb, hL2lo]); have hpos1 : 0 ≤ x - Real.log 2 := (by linarith only [hx, hL2hi, hl0lo]); have hpos2 : 0 ≤ qhi := le_trans hqpos.le hqhi_ge
      have hprod : (x - Real.log 2) * q x ≤ (bb - 0.693147180) * qhi := by
        apply mul_le_mul hx2hi hqhi_ge hqpos.le (by linarith only [hx2hi, hpos1])
      linarith only [h1, hprod]
    have hAhi : A x ≤ Ahi := le_trans hA_hi_expr h_Ahi_ge
    have hB_lo_expr : 0.60428 * (a - 8.01188) + 2 * 0.1281 ≤ B x := by
      dsimp only [B, k3]; linarith only [ha, hcBhi]
    have hBlo : Blo ≤ B x := le_trans h_Blo_le hB_lo_expr
    have hB_hi_expr : B x ≤ 0.60428 * (bb - 8.01187) + 2 * 0.1281 := by
      dsimp only [B, k3]; linarith only [hb, hcBlo]
    have hBhi : B x ≤ Bhi := le_trans hB_hi_expr h_Bhi_ge
    have hfdpos : 0 ≤ fraD x := by
      have hg26 : (2.6 : ℝ) ≤ g x := le_trans h_glo26 hglo_le
      have hkg2 : k / (g x) ^ 2 ≤ (2.50637 : ℝ) / (2.6 : ℝ) ^ 2 := by
        have h1 : (2.6 : ℝ) ^ 2 ≤ (g x) ^ 2 := pow_le_pow_left₀ (by norm_num) hg26 2; have hk_eq : k = 2.50637 := rfl; rw [hk_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      have hnum : 0 ≤ E - k / (g x) ^ 2 := by
        have h2 : (2.50637 : ℝ) / (2.6 : ℝ) ^ 2 ≤ E := by
          have h3 : (2.50637 : ℝ) / (2.6 : ℝ) ^ 2 ≤ 1.78106 := (by norm_num); linarith only [h3, hE_lo]
        linarith only [hkg2, h2]
      have hrew : fraD x = (E - k / (g x) ^ 2) / m x := by
        dsimp only [fraD]; field_simp [hmxpos.ne']
      rw [hrew]; exact div_nonneg hnum hmxpos.le
    have hfrac_upper : fraD x ≤ (1.78110 - 2.50637 / ghi ^ 2) / (a - 1.79177) := by
      have hN1 : E - k / (g x) ^ 2 ≤ 1.78110 - 2.50637 / ghi ^ 2 := by
        have h1 : 2.50637 / ghi ^ 2 ≤ k / (g x) ^ 2 := by
          have hk_eq : k = 2.50637 := rfl; rw [hk_eq]; have hg2pos : 0 < g x ^ 2 := (by positivity); have hghi2pos : 0 < ghi ^ 2 := (by positivity); rw [div_le_div_iff₀ hghi2pos hg2pos]; have hsq : g x ^ 2 ≤ ghi ^ 2 := pow_le_pow_left₀ hgpos.le hghi_ge 2; nlinarith only [hsq]
        linarith only [h1, hE_hi]
      have hNmpos : 0 ≤ 1.78110 - 2.50637 / ghi ^ 2 := by
        have hg26 : (2.6 : ℝ) ≤ g x := le_trans h_glo26 hglo_le; have hg26' : (2.6 : ℝ) ≤ ghi := le_trans hg26 hghi_ge
        have h1 : 2.50637 / ghi ^ 2 ≤ (2.50637 : ℝ) / (2.6 : ℝ) ^ 2 := by
          have hsq : (2.6 : ℝ) ^ 2 ≤ ghi ^ 2 := pow_le_pow_left₀ (by norm_num) hg26' 2; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        have h2 : (2.50637 : ℝ) / (2.6 : ℝ) ^ 2 ≤ 0.38 := (by norm_num); linarith only [h1, h2]
      have hrew : fraD x = (E - k / (g x) ^ 2) / m x := by
        dsimp only [fraD]; field_simp [hmxpos.ne']
      rw [hrew]
      by_cases hNpos : 0 ≤ E - k / (g x) ^ 2
      · exact div_le_div_of_bounds_z7m4 (a := E - k / (g x)^2) (b := m x) (A := 1.78110 - 2.50637 / ghi^2) (B := a - 1.79177) hNpos hNmpos hmxpos h_mlo_pos hN1 hmlo_m
      · have hneg : (E - k / (g x) ^ 2) / m x < 0 := div_neg_of_neg_of_pos (not_le.mp hNpos) hmxpos
        have hposR : 0 ≤ (1.78110 - 2.50637 / ghi ^ 2) / (a - 1.79177) := div_nonneg hNmpos h_mlo_pos.le; linarith only [hneg, hposR]
    have hfdhi' : fraD x ≤ fdhi := le_trans hfrac_upper h_fdhi_ge
    have hAD_expr : AD x ≤ 1 + qhi + (bb - 0.693147180) / (a - 6.41734066) := by
      dsimp only [AD]; have hnum0 : 0 ≤ x - Real.log 2 := (by linarith only [hx, hL2hi, hl0lo]); have hA0 : 0 ≤ bb - 0.693147180 := (by linarith only [h_a10, h_ab, hL2lo]); have hden0 : 0 < x - cR := (by linarith only [hcRx]); have hB0 : 0 < a - 6.41734066 := (by linarith only [h_a10]); have hnumle : x - Real.log 2 ≤ bb - 0.693147180 := (by linarith only [hb, hL2lo]); have hdenle : a - 6.41734066 ≤ x - cR := (by linarith only [ha, hcRhi]); have hfrac := div_le_div_of_bounds_z7m4 (a := x - Real.log 2) (b := x - cR) (A := bb - 0.693147180) (B := a - 6.41734066) hnum0 hA0 hden0 hB0 hnumle hdenle; linarith only [hfrac, hqhi_ge]
    have hADhi' : AD x ≤ ADhi := le_trans hAD_expr h_ADhi_ge; have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := rpow_three_halves_eq_mul_sqrt_m_z7m4 hxpos.le; have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hxpos.le; have hsqrtxpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have sqrt_term_le : ∀ (X Y Z p : ℝ), 0 ≤ X → 0 ≤ Y → 0 ≤ Z → 0 ≤ p → X * Y * Z ^ 2 ≤ p ^ 2 → Real.sqrt X * Real.sqrt Y * Z ≤ p := by
      intro X Y Z p hX hY hZ hp h; have hXY : 0 ≤ X * Y := mul_nonneg hX hY
      calc Real.sqrt X * Real.sqrt Y * Z = Real.sqrt (X * Y) * Z := by rw [← Real.sqrt_mul hX]
        _ = Real.sqrt (X * Y) * Real.sqrt (Z ^ 2) := by rw [Real.sqrt_sq hZ]
        _ = Real.sqrt (X * Y * (Z ^ 2)) := by rw [← Real.sqrt_mul hXY]
        _ ≤ Real.sqrt (p ^ 2) := Real.sqrt_le_sqrt h
        _ = p := Real.sqrt_sq hp
    have hT1L1_eq : T1 x * L1 x * x ^ 2 = (1 / 6) * (x / Real.sqrt x) * (Real.sqrt (fra x) / fra x) * (Real.sqrt (A x * B x)) * fraD x + (1 / 6) * (x / Real.sqrt x) * (Real.sqrt (fra x)) * (Real.sqrt (A x * B x)) / A x * AD x + (k3 / 6) * (x / Real.sqrt x) * (Real.sqrt (fra x)) * (Real.sqrt (A x * B x)) / B x - (1 / 2) * (Real.sqrt (fra x)) * (Real.sqrt (A x * B x)) / (Real.sqrt x) := by
      dsimp only [T1, L1]; rw [hx32]; field_simp [hxpos.ne', hsqrtxpos.ne', hfra_pos.ne', hApos.ne', hBpos.ne']; ring
    have hsqrtfrad : Real.sqrt (fra x) / fra x = 1 / Real.sqrt (fra x) := Real.sqrt_div_self'; have hsqrtAd : Real.sqrt (A x) / A x = 1 / Real.sqrt (A x) := Real.sqrt_div_self'; have hsqrtBd : Real.sqrt (B x) / B x = 1 / Real.sqrt (B x) := Real.sqrt_div_self'; have hsqrtABx : Real.sqrt (A x * B x) = Real.sqrt (A x) * Real.sqrt (B x) := Real.sqrt_mul hApos.le (B x)
    have hxdivsqrt : x / Real.sqrt x = Real.sqrt x := by
      field_simp [hsqrtxpos.ne']; rw [hsqx]
    have hsqflo : Real.sqrt flo ^ 2 = flo := Real.sq_sqrt h_flo_pos.le; have hsqAlo : Real.sqrt Alo ^ 2 = Alo := Real.sq_sqrt h_Alo_pos.le; have hsqBlo : Real.sqrt Blo ^ 2 = Blo := Real.sq_sqrt h_Blo_pos.le; have hAhiBhin : 0 ≤ Ahi * Bhi := mul_nonneg h_Ahi_pos.le h_Bhi_pos.le; have hsqAhiBhi : Real.sqrt (Ahi * Bhi) ^ 2 = Ahi * Bhi := Real.sq_sqrt hAhiBhin; have hsqFlo_ne : Real.sqrt flo ≠ 0 := (Real.sqrt_pos.mpr h_flo_pos).ne'; have hsqAlo_ne : Real.sqrt Alo ≠ 0 := (Real.sqrt_pos.mpr h_Alo_pos).ne'; have hsqBlo_ne : Real.sqrt Blo ≠ 0 := (Real.sqrt_pos.mpr h_Blo_pos).ne'; have hsqrtflo_le : Real.sqrt flo ≤ Real.sqrt (fra x) := Real.sqrt_le_sqrt hflo; have hsqrtAlo_le : Real.sqrt Alo ≤ Real.sqrt (A x) := Real.sqrt_le_sqrt hAlo; have hsqrtBlo_le : Real.sqrt Blo ≤ Real.sqrt (B x) := Real.sqrt_le_sqrt hBlo
    have hsqrtABhi : Real.sqrt (A x * B x) ≤ Real.sqrt (Ahi * Bhi) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hAhi hBhi hBpos.le h_Ahi_pos.le
    have h1a : x / Real.sqrt x ≤ Real.sqrt bb := by
      rw [hxdivsqrt]; exact Real.sqrt_le_sqrt hb
    have h1b : Real.sqrt (fra x) / fra x ≤ 1 / Real.sqrt flo := by
      rw [hsqrtfrad]; exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h_flo_pos) hsqrtflo_le
    have h1a_n : 0 ≤ x / Real.sqrt x := by positivity
    have h1b_n : 0 ≤ Real.sqrt (fra x) / fra x := by
      rw [hsqrtfrad]; positivity
    have h1c_n : 0 ≤ Real.sqrt (A x * B x) := Real.sqrt_nonneg _; have hsqrtbb_n : 0 ≤ Real.sqrt bb := Real.sqrt_nonneg _; have hinvflo_n : 0 ≤ 1 / Real.sqrt flo := (by positivity); have hsqrtAhiBhi_n : 0 ≤ Real.sqrt (Ahi * Bhi) := Real.sqrt_nonneg _
    have hprod1 : (x / Real.sqrt x) * (Real.sqrt (fra x) / fra x) * Real.sqrt (A x * B x) * fraD x ≤ Real.sqrt bb * (1 / Real.sqrt flo) * Real.sqrt (Ahi * Bhi) * fdhi := by
      have h12 : (x / Real.sqrt x) * (Real.sqrt (fra x) / fra x) ≤ Real.sqrt bb * (1 / Real.sqrt flo) := mul_le_mul h1a h1b h1b_n hsqrtbb_n; have h123 : (x / Real.sqrt x) * (Real.sqrt (fra x) / fra x) * Real.sqrt (A x * B x) ≤ Real.sqrt bb * (1 / Real.sqrt flo) * Real.sqrt (Ahi * Bhi) := mul_le_mul h12 hsqrtABhi h1c_n (mul_nonneg hsqrtbb_n hinvflo_n); exact mul_le_mul h123 hfdhi' hfdpos (mul_nonneg (mul_nonneg hsqrtbb_n hinvflo_n) hsqrtAhiBhi_n)
    have hsq1 : (Real.sqrt bb * (1 / Real.sqrt flo) * Real.sqrt (Ahi * Bhi) * fdhi) ^ 2 ≤ (6 * p1) ^ 2 := by
      have hsqbb : Real.sqrt bb ^ 2 = bb := Real.sq_sqrt hbbpos.le; rw [mul_pow, mul_pow, mul_pow, one_div, inv_pow, hsqflo, hsqAhiBhi, hsqbb]; have hC6' := h_C6; field_simp [h_flo_pos.ne']; linarith only [hC6']
    have hle1 : Real.sqrt bb * (1 / Real.sqrt flo) * Real.sqrt (Ahi * Bhi) * fdhi ≤ 6 * p1 := by
      have hnonnegL : 0 ≤ Real.sqrt bb * (1 / Real.sqrt flo) * Real.sqrt (Ahi * Bhi) * fdhi := (by positivity); have hnonnegR : 0 ≤ 6 * p1 := (by linarith only [h_p1]); have := Real.sqrt_le_sqrt hsq1; rw [Real.sqrt_sq hnonnegL, Real.sqrt_sq hnonnegR] at this; exact this
    have hbound1 : (1 / 6) * (x / Real.sqrt x) * (Real.sqrt (fra x) / fra x) * Real.sqrt (A x * B x) * fraD x ≤ p1 := by
      have hm := mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0:ℝ) ≤ 1 / 6); have hm' : (1 / 6) * (Real.sqrt bb * (1 / Real.sqrt flo) * Real.sqrt (Ahi * Bhi) * fdhi) ≤ (1 / 6) * (6 * p1) := mul_le_mul_of_nonneg_left hle1 (by norm_num); have hrew : (1 / 6 : ℝ) * (6 * p1) = p1 := (by ring); linarith only [hm, hm', hrew]
    have hterm2eq : (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / A x * AD x = (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (B x) * (1 / Real.sqrt (A x)) * AD x := by
      calc (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / A x * AD x = (x / Real.sqrt x) * Real.sqrt (fra x) * (Real.sqrt (A x) * Real.sqrt (B x)) / A x * AD x := by
              rw [hsqrtABx]
        _ = (x / Real.sqrt x) * Real.sqrt (fra x) * (Real.sqrt (A x) / A x) * Real.sqrt (B x) * AD x := by ring
        _ = (x / Real.sqrt x) * Real.sqrt (fra x) * (1 / Real.sqrt (A x)) * Real.sqrt (B x) * AD x := by
              rw [hsqrtAd]
        _ = (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (B x) * (1 / Real.sqrt (A x)) * AD x := by ring
    have hsqrtfra_le : Real.sqrt (fra x) ≤ Real.sqrt fhi := Real.sqrt_le_sqrt hfhi; have hsqrtB_le : Real.sqrt (B x) ≤ Real.sqrt Bhi := Real.sqrt_le_sqrt hBhi
    have hAD_n : 0 ≤ AD x := by
      dsimp only [AD]; have hqpos' : 0 ≤ q x := hqpos.le; have hfrac : 0 ≤ (x - Real.log 2) / (x - cR) := div_nonneg (by linarith only [hx, hL2hi, hl0lo]) (by linarith only [hcRx]); linarith only [hqpos', hfrac]
    have hinvA_le : 1 / Real.sqrt (A x) ≤ 1 / Real.sqrt Alo := one_div_le_one_div_of_le (Real.sqrt_pos.mpr h_Alo_pos) hsqrtAlo_le
    have hprod2 : (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / A x * AD x ≤ Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) * ADhi := by
      rw [hterm2eq]; have haux1 : (x / Real.sqrt x) * Real.sqrt (fra x) ≤ Real.sqrt bb * Real.sqrt fhi := mul_le_mul h1a hsqrtfra_le (Real.sqrt_nonneg _) hsqrtbb_n; have haux2 : (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (B x) ≤ Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi := mul_le_mul haux1 hsqrtB_le (Real.sqrt_nonneg _) (mul_nonneg hsqrtbb_n (Real.sqrt_nonneg _)); have haux3 : (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (B x) * (1 / Real.sqrt (A x)) ≤ Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) := mul_le_mul haux2 hinvA_le (by positivity) (mul_nonneg (mul_nonneg hsqrtbb_n (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)); exact mul_le_mul haux3 hADhi' hAD_n (by positivity)
    have hsqfhi : Real.sqrt fhi ^ 2 = fhi := Real.sq_sqrt h_fhi_pos.le; have hsqBhi : Real.sqrt Bhi ^ 2 = Bhi := Real.sq_sqrt h_Bhi_pos.le
    have hsq2 : (Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) * ADhi) ^ 2 ≤ (6 * p2) ^ 2 := by
      have hsqbb : Real.sqrt bb ^ 2 = bb := Real.sq_sqrt hbbpos.le; rw [mul_pow, mul_pow, mul_pow, mul_pow, hsqbb, hsqfhi, hsqBhi, one_div, inv_pow, hsqAlo]; field_simp [h_Alo_pos.ne']; ring_nf; nlinarith only [h_C7]
    have hle2 : Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) * ADhi ≤ 6 * p2 := by
      have hnonnegL : 0 ≤ Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) * ADhi := (by positivity); have hnonnegR : 0 ≤ 6 * p2 := (by linarith only [h_p2]); have := Real.sqrt_le_sqrt hsq2; rw [Real.sqrt_sq hnonnegL, Real.sqrt_sq hnonnegR] at this; exact this
    have hbound2 : (1 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / A x * AD x ≤ p2 := by
      have hm := mul_le_mul_of_nonneg_left hprod2 (by norm_num : (0:ℝ) ≤ 1 / 6); have hrew : (1 / 6 : ℝ) * (Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) * ADhi) ≤ (1 / 6 : ℝ) * (6 * p2) := mul_le_mul_of_nonneg_left hle2 (by norm_num); have hrew2 : (1 / 6 : ℝ) * (6 * p2) = p2 := by ring
      calc (1 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / A x * AD x = (1 / 6) * ((x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / A x * AD x) := by ring
        _ ≤ (1 / 6) * (Real.sqrt bb * Real.sqrt fhi * Real.sqrt Bhi * (1 / Real.sqrt Alo) * ADhi) := hm
        _ ≤ (1 / 6) * (6 * p2) := hrew
        _ = p2 := hrew2
    have hterm3eq : (k3 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / B x = (1 / 6) * ((x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (1 / Real.sqrt (B x)) * k3) := by
      calc (k3 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / B x = (k3 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * (Real.sqrt (A x) * Real.sqrt (B x)) / B x := by
              rw [hsqrtABx]
        _ = (k3 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (Real.sqrt (B x) / B x) := by ring
        _ = (k3 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (1 / Real.sqrt (B x)) := by
              rw [hsqrtBd]
        _ = (1 / 6) * ((x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (1 / Real.sqrt (B x)) * k3) := by ring
    have hsqrtA_le : Real.sqrt (A x) ≤ Real.sqrt Ahi := Real.sqrt_le_sqrt hAhi; have hinvB_le : 1 / Real.sqrt (B x) ≤ 1 / Real.sqrt Blo := one_div_le_one_div_of_le (Real.sqrt_pos.mpr h_Blo_pos) hsqrtBlo_le; have hk3pos : 0 < k3 := by dsimp only [k3]; norm_num
    have hprod3 : (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (1 / Real.sqrt (B x)) * k3 ≤ Real.sqrt bb * Real.sqrt fhi * Real.sqrt Ahi * (1 / Real.sqrt Blo) * k3 := by
      have h1 := mul_le_mul h1a hsqrtfra_le (Real.sqrt_nonneg _) hsqrtbb_n; have h2 := mul_le_mul h1 hsqrtA_le (Real.sqrt_nonneg _) (mul_nonneg hsqrtbb_n (Real.sqrt_nonneg _)); have h3 := mul_le_mul h2 hinvB_le (by positivity) (mul_nonneg (mul_nonneg hsqrtbb_n (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)); exact mul_le_mul h3 (le_refl k3) hk3pos.le (by positivity)
    have hsqAhi : Real.sqrt Ahi ^ 2 = Ahi := Real.sq_sqrt h_Ahi_pos.le; have hsqBlo : Real.sqrt Blo ^ 2 = Blo := Real.sq_sqrt h_Blo_pos.le
    have hsq3 : (Real.sqrt bb * Real.sqrt fhi * Real.sqrt Ahi * (1 / Real.sqrt Blo) * k3) ^ 2 ≤ (6 * p3) ^ 2 := by
      dsimp only [k3]; have hsqbb : Real.sqrt bb ^ 2 = bb := Real.sq_sqrt hbbpos.le; rw [mul_pow, mul_pow, mul_pow, mul_pow, hsqbb, hsqfhi, hsqAhi, one_div, inv_pow, hsqBlo]; field_simp [h_Blo_pos.ne']; ring_nf; nlinarith only [h_C8]
    have hle3 : Real.sqrt bb * Real.sqrt fhi * Real.sqrt Ahi * (1 / Real.sqrt Blo) * k3 ≤ 6 * p3 := by
      have hnonnegL : 0 ≤ Real.sqrt bb * Real.sqrt fhi * Real.sqrt Ahi * (1 / Real.sqrt Blo) * k3 := (by positivity); have hnonnegR : 0 ≤ 6 * p3 := (by linarith only [h_p3]); have := Real.sqrt_le_sqrt hsq3; rw [Real.sqrt_sq hnonnegL, Real.sqrt_sq hnonnegR] at this; exact this
    have hbound3 : (k3 / 6) * (x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / B x ≤ p3 := by
      rw [hterm3eq]; have hm := mul_le_mul_of_nonneg_left hprod3 (by norm_num : (0:ℝ) ≤ 1 / 6); have hrew : (1 / 6 : ℝ) * (Real.sqrt bb * Real.sqrt fhi * Real.sqrt Ahi * (1 / Real.sqrt Blo) * k3) ≤ (1 / 6 : ℝ) * (6 * p3) := mul_le_mul_of_nonneg_left hle3 (by norm_num); have hrew2 : (1 / 6 : ℝ) * (6 * p3) = p3 := by ring
      calc (1 / 6) * ((x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (1 / Real.sqrt (B x)) * k3) = (1 / 6) * ((x / Real.sqrt x) * Real.sqrt (fra x) * Real.sqrt (A x) * (1 / Real.sqrt (B x)) * k3) := rfl
        _ ≤ (1 / 6) * (Real.sqrt bb * Real.sqrt fhi * Real.sqrt Ahi * (1 / Real.sqrt Blo) * k3) := hm
        _ ≤ (1 / 6) * (6 * p3) := hrew
        _ = p3 := hrew2
    have hs4le : s4 ≤ (1 / Real.sqrt bb) * Real.sqrt (flo * Alo * Blo) := by
      have hsq : (s4 * Real.sqrt bb) ^ 2 ≤ flo * Alo * Blo := by
        rw [mul_pow, Real.sq_sqrt hbbpos.le]; linarith only [h_C9]
      have h1 : s4 * Real.sqrt bb ≤ Real.sqrt (flo * Alo * Blo) := Real.le_sqrt_of_sq_le hsq; have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg bb)
      have hrew : (s4 * Real.sqrt bb) / Real.sqrt bb = s4 := by
        field_simp [(Real.sqrt_pos.mpr hbbpos).ne']
      have hrew2 : Real.sqrt (flo * Alo * Blo) / Real.sqrt bb = (1 / Real.sqrt bb) * Real.sqrt (flo * Alo * Blo) := (by ring); linarith only [h2, hrew, hrew2]
    have hlow4 : (1 / Real.sqrt bb) * Real.sqrt (flo * Alo * Blo) ≤ Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x := by
      have hprodlow : flo * Alo * Blo ≤ fra x * A x * B x := by
        have h1 : flo * Alo ≤ fra x * A x := mul_le_mul hflo hAlo h_Alo_pos.le (le_trans h_flo_pos.le hflo); have h2 : 0 ≤ flo * Alo := mul_nonneg h_flo_pos.le h_Alo_pos.le; exact mul_le_mul h1 hBlo h_Blo_pos.le (le_trans h2 h1)
      have hsqrtlow : Real.sqrt (flo * Alo * Blo) ≤ Real.sqrt (fra x * A x * B x) := Real.sqrt_le_sqrt hprodlow
      have hAB4 : Real.sqrt (fra x * A x * B x) = Real.sqrt (fra x) * Real.sqrt (A x * B x) := by
        rw [show fra x * A x * B x = fra x * (A x * B x) by ring, Real.sqrt_mul hfra_pos.le]
      rw [hAB4] at hsqrtlow
      have hinv : 1 / Real.sqrt bb ≤ 1 / Real.sqrt x := by
        apply one_div_le_one_div_of_le hsqrtxpos
        exact Real.sqrt_le_sqrt hb
      have hnonneg1 : 0 ≤ 1 / Real.sqrt bb := (by positivity); have hnonneg2 : 0 ≤ Real.sqrt (fra x) * Real.sqrt (A x * B x) := (by positivity); have h := mul_le_mul hinv hsqrtlow (Real.sqrt_nonneg _) (by positivity : (0:ℝ) ≤ 1 / Real.sqrt x); have hrew : (1 / Real.sqrt x) * (Real.sqrt (fra x) * Real.sqrt (A x * B x)) = Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x := (by ring); linarith only [h, hrew]
    have hterm4_bound : -((1 / 2) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x) ≤ -(s4 / 2) := by
      have hmag : s4 ≤ Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x := le_trans hs4le hlow4; have hdiv := div_le_div_of_nonneg_right hmag (by norm_num : (0:ℝ) ≤ 2)
      have h1 : -((1 / 2) * (Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x)) ≤ -(s4 / 2) := by
        have h2 := neg_le_neg hdiv; have heq : Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x / 2 = 1 / 2 * (Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x) := (by ring); rwa [heq] at h2
      have hrew : (1 / 2) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x = (1 / 2) * (Real.sqrt (fra x) * Real.sqrt (A x * B x) / Real.sqrt x) := (by ring); rw [hrew]; exact h1
    have hsum_le : T1 x * L1 x * x ^ 2 ≤ p1 + p2 + p3 - s4 / 2 := by
      rw [hT1L1_eq]; linarith only [hbound1, hbound2, hbound3, hterm4_bound]
    have hT1L1_le : T1 x * L1 x ≤ (p1 + p2 + p3 - s4 / 2) / x ^ 2 := by
      have hx2pos : 0 < x ^ 2 := (by positivity); have h := div_le_div_of_nonneg_right hsum_le hx2pos.le; have hrew : T1 x * L1 x * x ^ 2 / x ^ 2 = T1 x * L1 x := (by field_simp [hxpos.ne']); rw [hrew] at h; exact h
    have hD_le : Dfun x ≤ (p1 + p2 + p3 - s4 / 2) / x ^ 2 - 0.906 / x ^ 2 - (0.417 / x ^ 2 + 1.954 / x ^ ((5 : ℝ) / 2) + 0.684 / x ^ 3) - 0.083 / x ^ ((5 : ℝ) / 2) - K2b / x := by
      dsimp only [Dfun]; have h2a := hN2a x hx; have h3 := hN3 x hx; have h4 := hN4 x hx; linarith only [hT1L1_le, h2a, h2b, h3, h4]
    have hx52 : x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
      rw [show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hxpos, Real.rpow_one, hx32]; ring
    have hx3p : x ^ 3 = x ^ 2 * x := by ring
    have hRHS_eq : (p1 + p2 + p3 - s4 / 2) / x ^ 2 - 0.906 / x ^ 2 - (0.417 / x ^ 2 + 1.954 / x ^ ((5 : ℝ) / 2) + 0.684 / x ^ 3) - 0.083 / x ^ ((5 : ℝ) / 2) - K2b / x = (p1 + p2 + p3 - s4 / 2 - 1.323 - 2.037 * (1 / Real.sqrt x) - 0.684 / x - K2b * x) / x ^ 2 := by
      rw [hx52, hx3p]; field_simp [hxpos.ne', hsqrtxpos.ne']; ring
    have hsinv_le : sinv ≤ 1 / Real.sqrt x := by
      have h1 : sinv ≤ 1 / Real.sqrt bb := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hbbpos)]
        have hsq : (sinv * Real.sqrt bb) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt hbbpos.le]; linarith only [h_sinv2]
        have hnonneg : 0 ≤ sinv * Real.sqrt bb := mul_nonneg h_sinv (Real.sqrt_nonneg _)
        have hle1 : sinv * Real.sqrt bb ≤ 1 := by
          have := Real.le_sqrt_of_sq_le hsq; rwa [Real.sqrt_one] at this
        linarith only [hle1]
      have h2 : 1 / Real.sqrt bb ≤ 1 / Real.sqrt x := by
        apply one_div_le_one_div_of_le hsqrtxpos
        exact Real.sqrt_le_sqrt hb
      linarith only [h1, h2]
    have hnum_le : p1 + p2 + p3 - s4 / 2 - 1.323 - 2.037 * (1 / Real.sqrt x) - 0.684 / x - K2b * x ≤ 0 := by
      have h1 : 2.037 * sinv ≤ 2.037 * (1 / Real.sqrt x) := mul_le_mul_of_nonneg_left hsinv_le (by norm_num)
      have h2 : 0.684 / bb ≤ 0.684 / x := by
        rw [div_le_div_iff₀ hbbpos hxpos]; have := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.684); linarith only [this]
      have h3 : K2b * a ≤ K2b * x := mul_le_mul_of_nonneg_left ha h_K2b; linarith only [h_C10, h1, h2, h3]
    have hfin : (p1 + p2 + p3 - s4 / 2 - 1.323 - 2.037 * (1 / Real.sqrt x) - 0.684 / x - K2b * x) / x ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum_le (by positivity); rw [hRHS_eq] at hD_le; exact le_trans hD_le hfin
  have hlog3lo : (((17165817 : ℝ) / 15625000) : ℝ) ≤ Real.log (3 : ℝ) := by
    have h : Real.log (3 : ℝ) = (1 : ℝ) * Real.log 3 := by
      rw [show (3 : ℝ) = 3 ^ (1:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog3hi : Real.log (3 : ℝ) ≤ (1.098612289 : ℝ) := by
    have h : Real.log (3 : ℝ) = (1 : ℝ) * Real.log 3 := by
      rw [show (3 : ℝ) = 3 ^ (1:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog4lo : (((34657359 : ℝ) / 25000000) : ℝ) ≤ Real.log (4 : ℝ) := by
    have h : Real.log (4 : ℝ) = (2 : ℝ) * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog4hi : Real.log (4 : ℝ) ≤ (((693147181 : ℝ) / 500000000) : ℝ) := by
    have h : Real.log (4 : ℝ) = (2 : ℝ) * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog5lo : (((201179739 : ℝ) / 125000000) : ℝ) ≤ Real.log (5 : ℝ) := by
    have h : Real.log (5 : ℝ) = (1 : ℝ) * Real.log 5 := by
      rw [show (5 : ℝ) = 5 ^ (1:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog5hi : Real.log (5 : ℝ) ≤ (1.609437913 : ℝ) := by
    have h : Real.log (5 : ℝ) = (1 : ℝ) * Real.log 5 := by
      rw [show (5 : ℝ) = 5 ^ (1:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog6lo : (((447939867 : ℝ) / 250000000) : ℝ) ≤ Real.log (6 : ℝ) := by
    have h : Real.log (6 : ℝ) = (1 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (6 : ℝ) = 2 ^ (1:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog6hi : Real.log (6 : ℝ) ≤ (1.79175947 : ℝ) := by
    have h : Real.log (6 : ℝ) = (1 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (6 : ℝ) = 2 ^ (1:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog8lo : (((103972077 : ℝ) / 50000000) : ℝ) ≤ Real.log (8 : ℝ) := by
    have h : Real.log (8 : ℝ) = (3 : ℝ) * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog8hi : Real.log (8 : ℝ) ≤ (2.079441543 : ℝ) := by
    have h : Real.log (8 : ℝ) = (3 : ℝ) * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog9lo : (((17165817 : ℝ) / 7812500) : ℝ) ≤ Real.log (9 : ℝ) := by
    have h : Real.log (9 : ℝ) = (2 : ℝ) * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog9hi : Real.log (9 : ℝ) ≤ (((1098612289 : ℝ) / 500000000) : ℝ) := by
    have h : Real.log (9 : ℝ) = (2 : ℝ) * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog10lo : (((575646273 : ℝ) / 250000000) : ℝ) ≤ Real.log (10 : ℝ) := by
    have h : Real.log (10 : ℝ) = (1 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 5 := by
      rw [show (10 : ℝ) = 2 ^ (1:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog10hi : Real.log (10 : ℝ) ≤ (((1151292547 : ℝ) / 500000000) : ℝ) := by
    have h : Real.log (10 : ℝ) = (1 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 5 := by
      rw [show (10 : ℝ) = 2 ^ (1:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog12lo : (((310613331 : ℝ) / 125000000) : ℝ) ≤ Real.log (12 : ℝ) := by
    have h : Real.log (12 : ℝ) = (2 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ (2:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog12hi : Real.log (12 : ℝ) ≤ (2.484906651 : ℝ) := by
    have h : Real.log (12 : ℝ) = (2 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ (2:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog15lo : (((13540251 : ℝ) / 5000000) : ℝ) ≤ Real.log (15 : ℝ) := by
    have h : Real.log (15 : ℝ) = (1 : ℝ) * Real.log 3 + (1 : ℝ) * Real.log 5 := by
      rw [show (15 : ℝ) = 3 ^ (1:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog15hi : Real.log (15 : ℝ) ≤ (((1354025101 : ℝ) / 500000000) : ℝ) := by
    have h : Real.log (15 : ℝ) = (1 : ℝ) * Real.log 3 + (1 : ℝ) * Real.log 5 := by
      rw [show (15 : ℝ) = 3 ^ (1:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog16lo : (((34657359 : ℝ) / 12500000) : ℝ) ≤ Real.log (16 : ℝ) := by
    have h : Real.log (16 : ℝ) = (4 : ℝ) * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog16hi : Real.log (16 : ℝ) ≤ (((693147181 : ℝ) / 250000000) : ℝ) := by
    have h : Real.log (16 : ℝ) = (4 : ℝ) * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog18lo : (((722592939 : ℝ) / 250000000) : ℝ) ≤ Real.log (18 : ℝ) := by
    have h : Real.log (18 : ℝ) = (1 : ℝ) * Real.log 2 + (2 : ℝ) * Real.log 3 := by
      rw [show (18 : ℝ) = 2 ^ (1:ℕ) * 3 ^ (2:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog18hi : Real.log (18 : ℝ) ≤ (2.890371759 : ℝ) := by
    have h : Real.log (18 : ℝ) = (1 : ℝ) * Real.log 2 + (2 : ℝ) * Real.log 3 := by
      rw [show (18 : ℝ) = 2 ^ (1:ℕ) * 3 ^ (2:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog20lo : (((187233267 : ℝ) / 62500000) : ℝ) ≤ Real.log (20 : ℝ) := by
    have h : Real.log (20 : ℝ) = (2 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 5 := by
      rw [show (20 : ℝ) = 2 ^ (2:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog20hi : Real.log (20 : ℝ) ≤ (((119829291 : ℝ) / 40000000) : ℝ) := by
    have h : Real.log (20 : ℝ) = (2 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 5 := by
      rw [show (20 : ℝ) = 2 ^ (2:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog24lo : (((794513457 : ℝ) / 250000000) : ℝ) ≤ Real.log (24 : ℝ) := by
    have h : Real.log (24 : ℝ) = (3 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (24 : ℝ) = 2 ^ (3:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog24hi : Real.log (24 : ℝ) ≤ (((397256729 : ℝ) / 125000000) : ℝ) := by
    have h : Real.log (24 : ℝ) = (3 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (24 : ℝ) = 2 ^ (3:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog25lo : (((201179739 : ℝ) / 62500000) : ℝ) ≤ Real.log (25 : ℝ) := by
    have h : Real.log (25 : ℝ) = (2 : ℝ) * Real.log 5 := by
      rw [show (25 : ℝ) = 5 ^ (2:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog25hi : Real.log (25 : ℝ) ≤ (((1609437913 : ℝ) / 500000000) : ℝ) := by
    have h : Real.log (25 : ℝ) = (2 : ℝ) * Real.log 5 := by
      rw [show (25 : ℝ) = 5 ^ (2:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog27lo : (((51497451 : ℝ) / 15625000) : ℝ) ≤ Real.log (27 : ℝ) := by
    have h : Real.log (27 : ℝ) = (3 : ℝ) * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ (3:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog27hi : Real.log (27 : ℝ) ≤ (3.295836867 : ℝ) := by
    have h : Real.log (27 : ℝ) = (3 : ℝ) * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ (3:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog30lo : (((170059869 : ℝ) / 50000000) : ℝ) ≤ Real.log (30 : ℝ) := by
    have h : Real.log (30 : ℝ) = (1 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 + (1 : ℝ) * Real.log 5 := by
      rw [show (30 : ℝ) = 2 ^ (1:ℕ) * 3 ^ (1:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog30hi : Real.log (30 : ℝ) ≤ (3.401197383 : ℝ) := by
    have h : Real.log (30 : ℝ) = (1 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 + (1 : ℝ) * Real.log 5 := by
      rw [show (30 : ℝ) = 2 ^ (1:ℕ) * 3 ^ (1:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog32lo : (3.4657359 : ℝ) ≤ Real.log (32 : ℝ) := by
    have h : Real.log (32 : ℝ) = (5 : ℝ) * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ (5:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog32hi : Real.log (32 : ℝ) ≤ (((693147181 : ℝ) / 200000000) : ℝ) := by
    have h : Real.log (32 : ℝ) = (5 : ℝ) * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ (5:ℕ) by norm_num, Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog36lo : (((447939867 : ℝ) / 125000000) : ℝ) ≤ Real.log (36 : ℝ) := by
    have h : Real.log (36 : ℝ) = (2 : ℝ) * Real.log 2 + (2 : ℝ) * Real.log 3 := by
      rw [show (36 : ℝ) = 2 ^ (2:ℕ) * 3 ^ (2:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog36hi : Real.log (36 : ℝ) ≤ (((179175947 : ℝ) / 50000000) : ℝ) := by
    have h : Real.log (36 : ℝ) = (2 : ℝ) * Real.log 2 + (2 : ℝ) * Real.log 3 := by
      rw [show (36 : ℝ) = 2 ^ (2:ℕ) * 3 ^ (2:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog40lo : (((922219863 : ℝ) / 250000000) : ℝ) ≤ Real.log (40 : ℝ) := by
    have h : Real.log (40 : ℝ) = (3 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 5 := by
      rw [show (40 : ℝ) = 2 ^ (3:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog40hi : Real.log (40 : ℝ) ≤ (((115277483 : ℝ) / 31250000) : ℝ) := by
    have h : Real.log (40 : ℝ) = (3 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 5 := by
      rw [show (40 : ℝ) = 2 ^ (3:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog45lo : (((475832811 : ℝ) / 125000000) : ℝ) ≤ Real.log (45 : ℝ) := by
    have h : Real.log (45 : ℝ) = (2 : ℝ) * Real.log 3 + (1 : ℝ) * Real.log 5 := by
      rw [show (45 : ℝ) = 3 ^ (2:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog45hi : Real.log (45 : ℝ) ≤ (3.806662491 : ℝ) := by
    have h : Real.log (45 : ℝ) = (2 : ℝ) * Real.log 3 + (1 : ℝ) * Real.log 5 := by
      rw [show (45 : ℝ) = 3 ^ (2:ℕ) * 5 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hlog48lo : (((241950063 : ℝ) / 62500000) : ℝ) ≤ Real.log (48 : ℝ) := by
    have h : Real.log (48 : ℝ) = (4 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (48 : ℝ) = 2 ^ (4:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2lo, hL3lo, hL5lo]
  have hlog48hi : Real.log (48 : ℝ) ≤ (3.871201013 : ℝ) := by
    have h : Real.log (48 : ℝ) = (4 : ℝ) * Real.log 2 + (1 : ℝ) * Real.log 3 := by
      rw [show (48 : ℝ) = 2 ^ (4:ℕ) * 3 ^ (1:ℕ) by norm_num]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]; ring
    linarith only [h, hL2hi, hL3hi, hL5hi]
  have hDneg : ∀ x ∈ interior (Set.Ici l0), Dfun x ≤ 0 := by
    intro x hxI; have hx : l0 < x := (by simpa [interior_Ici] using hxI); have hxle : l0 ≤ x := le_of_lt hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hxle])
    by_cases hx50 : x ≤ 50
    ·
      by_cases h0 : x ≤ ((391606361 : ℝ) / 25000000)
      · refine hseg x ((780363501 : ℝ) / 50000000) ((391606361 : ℝ) / 25000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) 2.6223131 2.6328839 1.122493 ((226531 : ℝ) / 200000) ((11244891 : ℝ) / 2000000) ((11290431 : ℝ) / 2000000) ((45900177 : ℝ) / 2000000) ((11611597 : ℝ) / 500000) ((24229711 : ℝ) / 5000000) 4.8803829 ((513749 : ℝ) / 5000000) ((18808663 : ℝ) / 5000000) ((190191 : ℝ) / 625000) 2.7187331 2.073261 6.3181373 0.2526649 ((9 : ℝ) / 2500) hxle (by linarith only [hl0lo, hxle]) h0 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h0])) ?_
        norm_num
      by_cases h1 : x ≤ 15.72800041
      · refine hseg x ((391606361 : ℝ) / 25000000) 15.72800041 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) 2.626773 ((3296417 : ℝ) / 1250000) ((5639963 : ℝ) / 5000000) ((5698917 : ℝ) / 5000000) ((14072137 : ℝ) / 2500000) 5.6511619 ((115766863 : ℝ) / 5000000) ((117331583 : ℝ) / 5000000) ((6100471 : ℝ) / 1250000) 4.9189033 ((256029 : ℝ) / 2500000) ((7531431 : ℝ) / 2000000) 0.3065359 ((6818187 : ℝ) / 2500000) ((1301273 : ℝ) / 625000) 6.3592671 ((630381 : ℝ) / 2500000) ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h0)) h1 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h1])) ?_
        norm_num
      by_cases h2 : x ≤ ((789963603 : ℝ) / 50000000)
      · refine hseg x 15.72800041 ((789963603 : ℝ) / 50000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) 2.6317189 2.6418851 ((1417681 : ℝ) / 1250000) ((5738767 : ℝ) / 5000000) ((7044943 : ℝ) / 1250000) ((14144579 : ℝ) / 2500000) 23.381521 23.7392183 ((12297243 : ℝ) / 2500000) ((24809857 : ℝ) / 5000000) 0.1020361 3.7702083 ((77257 : ℝ) / 250000) ((1710521 : ℝ) / 625000) 2.0918467 ((32026203 : ℝ) / 5000000) 0.2515829 ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h1)) h2 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h2])) ?_
        norm_num
      by_cases h3 : x ≤ ((24810791 : ℝ) / 1562500)
      · refine hseg x ((789963603 : ℝ) / 50000000) ((24810791 : ℝ) / 1562500) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((13185977 : ℝ) / 5000000) ((1323597 : ℝ) / 500000) 1.1410233 ((5783293 : ℝ) / 5000000) 5.6438057 ((11330619 : ℝ) / 2000000) ((9455013 : ℝ) / 400000) 24.0454851 ((12404913 : ℝ) / 2500000) 5.0100927 0.1016197 ((18876381 : ℝ) / 5000000) ((389763 : ℝ) / 1250000) ((5495047 : ℝ) / 2000000) ((420561 : ℝ) / 200000) 6.4565967 ((1254757 : ℝ) / 5000000) ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h2)) h3 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h3])) ?_
        norm_num
      by_cases h4 : x ≤ 15.96782087
      · refine hseg x ((24810791 : ℝ) / 1562500) 15.96782087 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) 2.6432489 ((1658201 : ℝ) / 625000) ((717943 : ℝ) / 625000) ((2333203 : ℝ) / 2000000) ((706559 : ℝ) / 125000) ((28368453 : ℝ) / 5000000) 23.9247413 ((121945591 : ℝ) / 5000000) ((25050433 : ℝ) / 5000000) ((2531911 : ℝ) / 500000) ((505793 : ℝ) / 5000000) 3.7809933 ((393643 : ℝ) / 1250000) ((5518943 : ℝ) / 2000000) ((169203 : ℝ) / 80000) 6.513923 ((625629 : ℝ) / 2500000) ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h3)) h4 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h4])) ?_
        norm_num
      by_cases h5 : x ≤ ((100418873 : ℝ) / 6250000)
      · refine hseg x 15.96782087 ((100418873 : ℝ) / 6250000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((1059971 : ℝ) / 400000) 2.6597349 1.15729 ((2355389 : ℝ) / 2000000) 5.6620181 ((28415399 : ℝ) / 5000000) 24.2468679 ((30968231 : ℝ) / 1250000) 5.0638159 5.1237659 ((125811 : ℝ) / 1250000) ((295894 : ℝ) / 78125) ((1591869 : ℝ) / 5000000) 2.7728173 2.1286819 6.5778617 ((124739 : ℝ) / 500000) ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h4)) h5 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h5])) ?_
        norm_num
      by_cases h6 : x ≤ ((64710369 : ℝ) / 4000000)
      · refine hseg x ((100418873 : ℝ) / 6250000) ((64710369 : ℝ) / 4000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((6643201 : ℝ) / 2500000) ((3333883 : ℝ) / 1250000) ((5834319 : ℝ) / 5000000) ((5950297 : ℝ) / 5000000) ((7090637 : ℝ) / 1250000) ((711699 : ℝ) / 125000) 24.6080549 25.2068417 ((25618799 : ℝ) / 5000000) 5.1905827 ((31277 : ℝ) / 312500) ((7589437 : ℝ) / 2000000) 0.3222259 2.7877117 ((2679859 : ℝ) / 1250000) 6.6491127 0.2486239 ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h5)) h6 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h6])) ?_
        norm_num
      by_cases h7 : x ≤ ((521623 : ℝ) / 32000)
      · refine hseg x ((64710369 : ℝ) / 4000000) ((521623 : ℝ) / 32000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) 2.6653569 ((6688287 : ℝ) / 2500000) ((1471919 : ℝ) / 1250000) 1.2038281 5.684011 5.7053539 25.0128913 ((401428 : ℝ) / 15625) ((10381153 : ℝ) / 2000000) ((411327 : ℝ) / 78125) ((62167 : ℝ) / 625000) ((19014617 : ℝ) / 5000000) ((204069 : ℝ) / 625000) ((14021603 : ℝ) / 5000000) ((10804077 : ℝ) / 5000000) 6.7284313 0.2476831 ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h6)) h7 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h7])) ?_
        norm_num
      by_cases h8 : x ≤ ((328753423 : ℝ) / 20000000)
      · refine hseg x ((521623 : ℝ) / 32000) ((328753423 : ℝ) / 20000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((13371027 : ℝ) / 5000000) ((536889 : ℝ) / 200000) 1.1894183 1.2191429 5.6965843 ((28592521 : ℝ) / 5000000) 25.4664699 ((131171679 : ℝ) / 5000000) ((26324897 : ℝ) / 5000000) ((6684679 : ℝ) / 1250000) 0.098787 ((4765217 : ℝ) / 1250000) ((1656349 : ℝ) / 5000000) 2.8228233 ((10898207 : ℝ) / 5000000) 6.8166317 0.2466491 ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h7)) h8 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h8])) ?_
        norm_num
      by_cases h9 : x ≤ ((829490481 : ℝ) / 50000000)
      · refine hseg x ((328753423 : ℝ) / 20000000) ((829490481 : ℝ) / 50000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((3354841 : ℝ) / 1250000) ((6736469 : ℝ) / 2500000) ((3006589 : ℝ) / 2500000) 1.2361559 ((28551441 : ℝ) / 5000000) ((14332983 : ℝ) / 2500000) 25.9744161 26.8424027 5.347737 ((27198387 : ℝ) / 5000000) 0.0980417 3.8225969 ((841373 : ℝ) / 2500000) 2.8434129 ((275069 : ℝ) / 125000) ((34572933 : ℝ) / 5000000) 0.2455157 ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h8)) h9 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h9])) ?_
        norm_num
      by_cases h10 : x ≤ ((209482267 : ℝ) / 12500000)
      · refine hseg x ((829490481 : ℝ) / 50000000) ((209482267 : ℝ) / 12500000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((3368003 : ℝ) / 1250000) 2.705839 ((6086593 : ℝ) / 5000000) 1.2550289 5.7251743 ((14373959 : ℝ) / 2500000) ((66357331 : ℝ) / 2500000) ((34403757 : ℝ) / 1250000) 5.4396713 ((13854157 : ℝ) / 2500000) 0.0972273 3.8343343 ((684793 : ℝ) / 2000000) ((3582871 : ℝ) / 1250000) 2.2237471 ((35116119 : ℝ) / 5000000) ((1221381 : ℝ) / 5000000) ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h9)) h10 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h10])) ?_
        norm_num
      by_cases h11 : x ≤ ((67782049 : ℝ) / 4000000)
      · refine hseg x ((209482267 : ℝ) / 12500000) ((67782049 : ℝ) / 4000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) 2.7058327 2.7183011 1.2336069 ((6379663 : ℝ) / 5000000) ((28706429 : ℝ) / 5000000) 5.7678503 ((135894159 : ℝ) / 5000000) 28.2842747 ((27708283 : ℝ) / 5000000) ((28273107 : ℝ) / 5000000) ((481701 : ℝ) / 5000000) ((7695079 : ℝ) / 2000000) ((1744309 : ℝ) / 5000000) ((7229239 : ℝ) / 2500000) 2.2494381 ((35717613 : ℝ) / 5000000) ((607313 : ℝ) / 2500000) ((9 : ℝ) / 2500) hxle (le_of_lt (not_le.mp h10)) h11 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (hN2b x hxle (by linarith only [h11])) ?_
        norm_num
      by_cases h12 : x ≤ 17.08152647
      · refine hseg x ((67782049 : ℝ) / 4000000) 17.08152647 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((6795489 : ℝ) / 2500000) 2.7273687 ((6258239 : ℝ) / 5000000) ((201741 : ℝ) / 156250) ((28801197 : ℝ) / 5000000) 5.7797877 ((69723923 : ℝ) / 2500000) 28.8430979 ((7068269 : ℝ) / 1250000) 5.7368121 ((238251 : ℝ) / 2500000) ((961941 : ℝ) / 250000) 0.3518381 2.8899537 ((11300449 : ℝ) / 5000000) 7.292549 ((60489 : ℝ) / 250000) 0 hxle (le_of_lt (not_le.mp h11)) h12 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h13 : x ≤ ((430774151 : ℝ) / 25000000)
      · refine hseg x 17.08152647 ((430774151 : ℝ) / 25000000) 15 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((13540251 : ℝ) / 5000000) ((1354025101 : ℝ) / 500000000) ((6817503 : ℝ) / 2500000) 2.7373313 ((6323873 : ℝ) / 5000000) ((1634817 : ℝ) / 1250000) 5.7725781 5.7945547 28.4109523 ((7365463 : ℝ) / 250000) 5.7368059 ((29135577 : ℝ) / 5000000) 0.0946127 ((9646587 : ℝ) / 2500000) ((713929 : ℝ) / 2000000) ((181891 : ℝ) / 62500) 2.2805877 7.3893811 ((1204523 : ℝ) / 5000000) 0 hxle (le_of_lt (not_le.mp h12)) h13 (by norm_num) (by norm_num) (by norm_num) hlog15lo hlog15hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h14 : x ≤ 17.39526147
      · refine hseg x ((430774151 : ℝ) / 25000000) 17.39526147 16 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) 2.7362653 ((13739041 : ℝ) / 5000000) 1.2791971 1.3262261 5.7855869 5.8101033 28.9879159 ((150739407 : ℝ) / 5000000) 5.8271093 ((29631979 : ℝ) / 5000000) ((469309 : ℝ) / 5000000) ((2419231 : ℝ) / 625000) ((1812897 : ℝ) / 5000000) ((5865031 : ℝ) / 2000000) ((575753 : ℝ) / 250000) ((3747687 : ℝ) / 500000) 0.2397643 0 hxle (le_of_lt (not_le.mp h13)) h14 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h15 : x ≤ ((351535033 : ℝ) / 20000000)
      · refine hseg x 17.39526147 ((351535033 : ℝ) / 20000000) 16 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) 2.7471771 ((13795757 : ℝ) / 5000000) ((6475267 : ℝ) / 5000000) 1.3465213 ((14503179 : ℝ) / 2500000) ((14566671 : ℝ) / 2500000) 29.6272113 30.9127247 5.9263897 6.0360667 0.0930481 ((7768963 : ℝ) / 2000000) 0.368731 ((924151 : ℝ) / 312500) ((4655539 : ℝ) / 2000000) 7.6125959 0.2385231 0 hxle (le_of_lt (not_le.mp h14)) h15 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h16 : x ≤ 17.77692073
      · refine hseg x ((351535033 : ℝ) / 20000000) 17.77692073 16 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) 2.758967 2.7716619 ((3281423 : ℝ) / 2500000) ((6844527 : ℝ) / 5000000) 5.8181699 5.8450521 ((75848677 : ℝ) / 2500000) ((158824153 : ℝ) / 5000000) ((30180303 : ℝ) / 5000000) 6.1570249 0.0921661 3.8997903 0.3755033 ((3730817 : ℝ) / 1250000) ((11775407 : ℝ) / 5000000) 7.7418673 ((474353 : ℝ) / 2000000) 0 hxle (le_of_lt (not_le.mp h15)) h16 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h17 : x ≤ ((449932633 : ℝ) / 25000000)
      · refine hseg x 17.77692073 ((449932633 : ℝ) / 25000000) 16 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) 2.7716597 ((696359 : ℝ) / 250000) ((3329719 : ℝ) / 2500000) 1.3935501 ((29181523 : ℝ) / 5000000) ((234617 : ℝ) / 40000) ((77831017 : ℝ) / 2500000) 32.7133567 ((15392547 : ℝ) / 2500000) 6.2901989 0.0912133 ((19584299 : ℝ) / 5000000) 0.3829451 ((1884283 : ℝ) / 625000) ((11925807 : ℝ) / 5000000) ((19710463 : ℝ) / 2500000) 0.2357199 0 hxle (le_of_lt (not_le.mp h16)) h17 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h18 : x ≤ ((911974009 : ℝ) / 50000000)
      · refine hseg x ((449932633 : ℝ) / 25000000) ((911974009 : ℝ) / 50000000) 16 3 4 ((17165817 : ℝ) / 15625000) 1.098612289 ((34657359 : ℝ) / 25000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) 2.7852717 2.8005719 1.3531571 ((7103157 : ℝ) / 5000000) 5.8556853 ((29439821 : ℝ) / 5000000) 32.0143697 ((168840959 : ℝ) / 5000000) ((7862741 : ℝ) / 1250000) 6.4365403 ((450939 : ℝ) / 5000000) ((19679317 : ℝ) / 5000000) 0.3911057 3.0481151 ((12091153 : ℝ) / 5000000) ((40202873 : ℝ) / 5000000) 0.2341497 0 hxle (le_of_lt (not_le.mp h17)) h18 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog3lo hlog3hi hlog4lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h19 : x ≤ ((460849283 : ℝ) / 25000000)
      · refine hseg x ((911974009 : ℝ) / 50000000) ((460849283 : ℝ) / 25000000) 16 3 5 ((17165817 : ℝ) / 15625000) 1.098612289 ((201179739 : ℝ) / 125000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) 2.7998089 ((7031819 : ℝ) / 2500000) ((3363389 : ℝ) / 2500000) ((2884761 : ℝ) / 2000000) 5.8777093 ((3690589 : ℝ) / 625000) ((12978943 : ℝ) / 400000) ((173124151 : ℝ) / 5000000) ((32182671 : ℝ) / 5000000) ((32770337 : ℝ) / 5000000) ((445137 : ℝ) / 5000000) 3.9430247 ((989617 : ℝ) / 2500000) ((1540747 : ℝ) / 500000) 2.4370927 ((10200473 : ℝ) / 1250000) 0.2329111 0 hxle (le_of_lt (not_le.mp h18)) h19 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog3lo hlog3hi hlog5lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h20 : x ≤ 18.81997219
      · refine hseg x ((460849283 : ℝ) / 25000000) 18.81997219 16 4 5 ((34657359 : ℝ) / 25000000) ((693147181 : ℝ) / 500000000) ((201179739 : ℝ) / 125000000) ((34657359 : ℝ) / 12500000) ((693147181 : ℝ) / 250000000) ((14055887 : ℝ) / 5000000) 2.8368527 1.3932797 ((7132471 : ℝ) / 5000000) 5.8903793 ((29721457 : ℝ) / 5000000) ((168768607 : ℝ) / 5000000) 35.279623 6.5540613 ((169683 : ℝ) / 25000) ((441547 : ℝ) / 5000000) ((9837431 : ℝ) / 2500000) ((2035517 : ℝ) / 5000000) 3.1105581 ((1235729 : ℝ) / 500000) 8.3210517 ((1152551 : ℝ) / 5000000) 0 hxle (le_of_lt (not_le.mp h19)) h20 (by norm_num) (by norm_num) (by norm_num) hlog16lo hlog16hi hlog4lo hlog4hi hlog5lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h21 : x ≤ 19.24945703
      · refine hseg x 18.81997219 19.24945703 18 4 5 ((34657359 : ℝ) / 25000000) ((693147181 : ℝ) / 500000000) ((201179739 : ℝ) / 125000000) ((722592939 : ℝ) / 250000000) 2.890371759 ((14166509 : ℝ) / 5000000) ((7150611 : ℝ) / 2500000) ((3555439 : ℝ) / 2500000) ((3656287 : ℝ) / 2500000) 5.9225587 ((14947481 : ℝ) / 2500000) ((88003301 : ℝ) / 2500000) 36.9901749 6.7873139 7.0468491 ((173211 : ℝ) / 2000000) 3.9586739 ((1050339 : ℝ) / 2500000) 3.1669393 ((3152931 : ℝ) / 1250000) ((17147621 : ℝ) / 2000000) 0.2279243 0 hxle (le_of_lt (not_le.mp h20)) h21 (by norm_num) (by norm_num) (by norm_num) hlog18lo hlog18hi hlog4lo hlog4hi hlog5lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h22 : x ≤ 19.72787371
      · refine hseg x 19.24945703 19.72787371 18 4 5 ((34657359 : ℝ) / 25000000) ((693147181 : ℝ) / 500000000) ((201179739 : ℝ) / 125000000) ((722592939 : ℝ) / 250000000) 2.890371759 2.8593073 2.8868231 ((7271633 : ℝ) / 5000000) ((1878299 : ℝ) / 1250000) 5.9608083 6.0182861 ((9209553 : ℝ) / 250000) ((973301 : ℝ) / 25000) 7.046843 ((18339867 : ℝ) / 2500000) ((169593 : ℝ) / 2000000) ((19930027 : ℝ) / 5000000) ((2172531 : ℝ) / 5000000) ((16151469 : ℝ) / 5000000) 2.5794067 8.8564363 0.2251437 0 hxle (le_of_lt (not_le.mp h21)) h22 (by norm_num) (by norm_num) (by norm_num) hlog18lo hlog18hi hlog4lo hlog4hi hlog5lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h23 : x ≤ ((1012940819 : ℝ) / 50000000)
      · refine hseg x 19.72787371 ((1012940819 : ℝ) / 50000000) 18 4 5 ((34657359 : ℝ) / 25000000) ((693147181 : ℝ) / 500000000) ((201179739 : ℝ) / 125000000) ((722592939 : ℝ) / 250000000) 2.890371759 2.8868093 2.9163199 1.4901407 1.547169 ((3750631 : ℝ) / 625000) ((757809 : ℝ) / 125000) ((48367643 : ℝ) / 1250000) 41.1320533 ((36679703 : ℝ) / 5000000) ((9570981 : ℝ) / 1250000) ((414361 : ℝ) / 5000000) 4.0171079 ((281479 : ℝ) / 625000) ((6601231 : ℝ) / 2000000) 2.6429027 ((3667883 : ℝ) / 400000) 0.2221737 0 hxle (le_of_lt (not_le.mp h22)) h23 (by norm_num) (by norm_num) (by norm_num) hlog18lo hlog18hi hlog4lo hlog4hi hlog5lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h24 : x ≤ ((416912649 : ℝ) / 20000000)
      · refine hseg x ((1012940819 : ℝ) / 50000000) ((416912649 : ℝ) / 20000000) 18 4 5 ((34657359 : ℝ) / 25000000) ((693147181 : ℝ) / 500000000) ((201179739 : ℝ) / 125000000) ((722592939 : ℝ) / 250000000) 2.890371759 ((233253 : ℝ) / 80000) ((3686151 : ℝ) / 1250000) ((3824717 : ℝ) / 2500000) ((1995481 : ℝ) / 1250000) 6.0428977 6.1119457 ((203969477 : ℝ) / 5000000) 43.6185937 7.6567787 ((4005693 : ℝ) / 500000) ((161681 : ℝ) / 2000000) ((2026167 : ℝ) / 500000) ((935583 : ℝ) / 2000000) 3.3783723 ((3391619 : ℝ) / 1250000) 9.5155899 ((1095121 : ℝ) / 5000000) 0 hxle (le_of_lt (not_le.mp h23)) h24 (by norm_num) (by norm_num) (by norm_num) hlog18lo hlog18hi hlog4lo hlog4hi hlog5lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h25 : x ≤ ((1072671587 : ℝ) / 50000000)
      · refine hseg x ((416912649 : ℝ) / 20000000) ((1072671587 : ℝ) / 50000000) 20 4 6 ((34657359 : ℝ) / 25000000) ((693147181 : ℝ) / 500000000) ((447939867 : ℝ) / 250000000) ((187233267 : ℝ) / 62500000) ((119829291 : ℝ) / 40000000) 2.9460763 ((7447041 : ℝ) / 2500000) 1.556663 ((3294721 : ℝ) / 2000000) ((30442683 : ℝ) / 5000000) ((3847699 : ℝ) / 625000) ((214090403 : ℝ) / 5000000) ((92509889 : ℝ) / 2000000) 8.0113799 8.378667 ((24579 : ℝ) / 312500) ((204311 : ℝ) / 50000) 0.4844193 3.4622091 ((13905651 : ℝ) / 5000000) ((3946711 : ℝ) / 400000) 0.2158993 0 hxle (le_of_lt (not_le.mp h24)) h25 (by norm_num) (by norm_num) (by norm_num) hlog20lo hlog20hi hlog4lo hlog4hi hlog6lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h26 : x ≤ ((111288243 : ℝ) / 5000000)
      · refine hseg x ((1072671587 : ℝ) / 50000000) ((111288243 : ℝ) / 5000000) 20 5 6 ((201179739 : ℝ) / 125000000) 1.609437913 ((447939867 : ℝ) / 250000000) ((187233267 : ℝ) / 62500000) ((119829291 : ℝ) / 40000000) ((14892621 : ℝ) / 5000000) 3.0190273 ((8087541 : ℝ) / 5000000) 1.6722501 ((12270243 : ℝ) / 2000000) 6.2186701 ((228175911 : ℝ) / 5000000) 48.9207283 ((5236663 : ℝ) / 625000) 8.8646391 ((11969 : ℝ) / 156250) ((5133041 : ℝ) / 1250000) ((632997 : ℝ) / 1250000) 3.5488081 2.8630869 ((51330931 : ℝ) / 5000000) 0.211963 0 hxle (le_of_lt (not_le.mp h25)) h26 (by norm_num) (by norm_num) (by norm_num) hlog20lo hlog20hi hlog5lo hlog5hi hlog6lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h27 : x ≤ ((578773913 : ℝ) / 25000000)
      · refine hseg x ((111288243 : ℝ) / 5000000) ((578773913 : ℝ) / 25000000) 20 5 6 ((201179739 : ℝ) / 125000000) 1.609437913 ((447939867 : ℝ) / 250000000) ((187233267 : ℝ) / 62500000) ((119829291 : ℝ) / 40000000) 3.0184959 3.0636927 1.6666979 1.732187 ((30971051 : ℝ) / 5000000) ((12574161 : ℝ) / 2000000) ((244004889 : ℝ) / 5000000) ((26326961 : ℝ) / 500000) 8.864633 9.4044473 ((184951 : ℝ) / 2500000) ((8299901 : ℝ) / 2000000) 0.5304433 ((114473 : ℝ) / 31250) 2.96129 10.7585351 ((1039167 : ℝ) / 5000000) 0 hxle (le_of_lt (not_le.mp h26)) h27 (by norm_num) (by norm_num) (by norm_num) hlog20lo hlog20hi hlog5lo hlog5hi hlog6lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h28 : x ≤ ((301714553 : ℝ) / 12500000)
      · refine hseg x ((578773913 : ℝ) / 25000000) ((301714553 : ℝ) / 12500000) 20 5 6 ((201179739 : ℝ) / 125000000) 1.609437913 ((447939867 : ℝ) / 250000000) ((187233267 : ℝ) / 62500000) ((119829291 : ℝ) / 40000000) 3.059367 3.113003 ((2151671 : ℝ) / 1250000) 1.798357 ((12508091 : ℝ) / 2000000) 6.3638143 52.4102301 ((113799433 : ℝ) / 2000000) 9.4044411 10.0003929 ((89099 : ℝ) / 1250000) 4.1993703 ((1391803 : ℝ) / 2500000) 3.7890933 3.0702759 11.3008711 0.2035433 0 hxle (le_of_lt (not_le.mp h27)) h28 (by norm_num) (by norm_num) (by norm_num) hlog20lo hlog20hi hlog5lo hlog5hi hlog6lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h29 : x ≤ 25.17478573
      · refine hseg x ((301714553 : ℝ) / 12500000) 25.17478573 24 5 8 ((201179739 : ℝ) / 125000000) 1.609437913 ((103972077 : ℝ) / 50000000) ((794513457 : ℝ) / 250000000) ((397256729 : ℝ) / 125000000) 3.1040069 3.152347 ((1098391 : ℝ) / 625000) 1.8679767 6.3235031 6.4221081 55.9400999 ((307538781 : ℝ) / 5000000) 10.0003867 ((26568517 : ℝ) / 2500000) ((136841 : ℝ) / 2000000) ((2655983 : ℝ) / 625000) 0.5817249 ((1962627 : ℝ) / 500000) 3.1758883 11.854029 ((498261 : ℝ) / 2500000) 0 hxle (le_of_lt (not_le.mp h28)) h29 (by norm_num) (by norm_num) (by norm_num) hlog24lo hlog24hi hlog5lo hlog5hi hlog8lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h30 : x ≤ 26.4728831
      · refine hseg x 25.17478573 26.4728831 24 6 8 ((447939867 : ℝ) / 250000000) 1.79175947 ((103972077 : ℝ) / 50000000) ((794513457 : ℝ) / 250000000) ((397256729 : ℝ) / 125000000) ((15758339 : ℝ) / 5000000) ((4008043 : ℝ) / 1250000) ((1146163 : ℝ) / 625000) 1.9131221 6.3949783 6.5062323 60.6725229 66.3945057 ((53137003 : ℝ) / 5000000) 11.411821 0.0657451 4.2874957 0.6136727 ((20336177 : ℝ) / 5000000) 3.3037329 ((31200997 : ℝ) / 2500000) ((388713 : ℝ) / 2000000) 0 hxle (le_of_lt (not_le.mp h29)) h30 (by norm_num) (by norm_num) (by norm_num) hlog24lo hlog24hi hlog6lo hlog6hi hlog8lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h31 : x ≤ ((1395474189 : ℝ) / 50000000)
      · refine hseg x 26.4728831 ((1395474189 : ℝ) / 50000000) 25 6 8 ((447939867 : ℝ) / 250000000) 1.79175947 ((103972077 : ℝ) / 50000000) ((201179739 : ℝ) / 62500000) ((1609437913 : ℝ) / 500000000) ((6411911 : ℝ) / 2000000) ((8158963 : ℝ) / 2500000) 1.8965009 ((9967233 : ℝ) / 5000000) ((16194949 : ℝ) / 2500000) 6.5945573 ((329829977 : ℝ) / 5000000) ((5821251 : ℝ) / 80000) 11.4118149 12.2799301 ((313151 : ℝ) / 5000000) ((10876237 : ℝ) / 2500000) 0.6476641 ((21220911 : ℝ) / 5000000) 3.4501781 ((66092367 : ℝ) / 5000000) ((473221 : ℝ) / 2500000) 0 hxle (le_of_lt (not_le.mp h30)) h31 (by norm_num) (by norm_num) (by norm_num) hlog25lo hlog25hi hlog6lo hlog6hi hlog8lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h32 : x ≤ 29.49930893
      · refine hseg x ((1395474189 : ℝ) / 50000000) 29.49930893 27 6 8 ((447939867 : ℝ) / 250000000) 1.79175947 ((103972077 : ℝ) / 50000000) ((51497451 : ℝ) / 15625000) 3.295836867 3.2620557 ((8305107 : ℝ) / 2500000) ((9829123 : ℝ) / 5000000) ((10411691 : ℝ) / 5000000) ((32821917 : ℝ) / 5000000) 6.6852311 72.0138477 ((2002133 : ℝ) / 25000) ((3069981 : ℝ) / 250000) ((16550787 : ℝ) / 1250000) ((118999 : ℝ) / 2000000) ((8845299 : ℝ) / 2000000) 0.6845447 ((22192781 : ℝ) / 5000000) ((18059251 : ℝ) / 5000000) 14.0280367 0.1841169 0 hxle (le_of_lt (not_le.mp h31)) h32 (by norm_num) (by norm_num) (by norm_num) hlog27lo hlog27hi hlog6lo hlog6hi hlog8lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h33 : x ≤ ((1560068243 : ℝ) / 50000000)
      · refine hseg x 29.49930893 ((1560068243 : ℝ) / 50000000) 30 6 9 ((447939867 : ℝ) / 250000000) 1.79175947 ((17165817 : ℝ) / 7812500) ((170059869 : ℝ) / 50000000) 3.401197383 ((6636919 : ℝ) / 2000000) 3.3815179 ((4054797 : ℝ) / 2000000) ((435501 : ℝ) / 200000) ((33257861 : ℝ) / 5000000) ((16945257 : ℝ) / 2500000) ((39251349 : ℝ) / 500000) ((441175007 : ℝ) / 5000000) ((26481247 : ℝ) / 2000000) ((3567287 : ℝ) / 250000) 0.0563713 4.4992389 ((1805057 : ℝ) / 2500000) 4.6492769 3.7808903 14.8857893 0.1790247 0 hxle (le_of_lt (not_le.mp h32)) h33 (by norm_num) (by norm_num) (by norm_num) hlog30lo hlog30hi hlog6lo hlog6hi hlog9lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h34 : x ≤ 33.35656867
      · refine hseg x ((1560068243 : ℝ) / 50000000) 33.35656867 30 8 10 ((103972077 : ℝ) / 50000000) 2.079441543 ((575646273 : ℝ) / 250000000) ((170059869 : ℝ) / 50000000) 3.401197383 3.3811221 3.4533581 ((10572639 : ℝ) / 5000000) ((5522821 : ℝ) / 2500000) 6.7477589 6.8920597 ((53946037 : ℝ) / 625000) ((60072563 : ℝ) / 625000) 14.2691419 ((77857473 : ℝ) / 5000000) ((267079 : ℝ) / 5000000) 4.5270509 0.7657599 ((388727 : ℝ) / 80000) 3.9632487 15.7843893 0.1731447 0 hxle (le_of_lt (not_le.mp h33)) h34 (by norm_num) (by norm_num) (by norm_num) hlog30lo hlog30hi hlog8lo hlog8hi hlog10lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h35 : x ≤ ((1792176001 : ℝ) / 50000000)
      · refine hseg x 33.35656867 ((1792176001 : ℝ) / 50000000) 32 9 10 ((17165817 : ℝ) / 7812500) ((1098612289 : ℝ) / 500000000) ((575646273 : ℝ) / 250000000) 3.4657359 ((693147181 : ℝ) / 200000000) 3.4519483 ((17649269 : ℝ) / 5000000) ((88047 : ℝ) / 40000) ((5735231 : ℝ) / 2500000) ((34290881 : ℝ) / 5000000) 7.0130967 ((479281477 : ℝ) / 5000000) 107.0835633 ((38928721 : ℝ) / 2500000) ((34148619 : ℝ) / 2000000) 0.0500541 ((919779 : ℝ) / 200000) 0.8154971 5.1288943 ((20936957 : ℝ) / 5000000) ((84497601 : ℝ) / 5000000) 0.16703 0 hxle (le_of_lt (not_le.mp h34)) h35 (by norm_num) (by norm_num) (by norm_num) hlog32lo hlog32hi hlog9lo hlog9hi hlog10lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h36 : x ≤ 38.61017689
      · refine hseg x ((1792176001 : ℝ) / 50000000) 38.61017689 36 9 12 ((17165817 : ℝ) / 7812500) ((1098612289 : ℝ) / 500000000) ((310613331 : ℝ) / 125000000) ((447939867 : ℝ) / 125000000) ((179175947 : ℝ) / 50000000) ((7052609 : ℝ) / 2000000) 3.6062531 2.2808259 ((11986101 : ℝ) / 5000000) ((13951133 : ℝ) / 2000000) ((35669307 : ℝ) / 5000000) 106.6172207 ((240214973 : ℝ) / 2000000) ((85371517 : ℝ) / 5000000) 18.7461449 ((23323 : ℝ) / 500000) 4.6857677 ((4339457 : ℝ) / 5000000) ((10869637 : ℝ) / 2000000) ((8866327 : ℝ) / 2000000) 18.1352697 0.1609343 0 hxle (le_of_lt (not_le.mp h35)) h36 (by norm_num) (by norm_num) (by norm_num) hlog36lo hlog36hi hlog9lo hlog9hi hlog12lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h37 : x ≤ 41.79998859
      · refine hseg x 38.61017689 41.79998859 40 10 12 ((575646273 : ℝ) / 250000000) ((1151292547 : ℝ) / 500000000) ((310613331 : ℝ) / 125000000) ((922219863 : ℝ) / 250000000) ((115277483 : ℝ) / 31250000) 3.6024663 ((7378171 : ℝ) / 2000000) 2.37551 ((311199 : ℝ) / 125000) 7.09561 ((2906547 : ℝ) / 400000) 119.2842801 ((673705461 : ℝ) / 5000000) ((46865347 : ℝ) / 2500000) ((51684211 : ℝ) / 2500000) 0.0433733 4.7664861 ((1852053 : ℝ) / 2000000) ((28819151 : ℝ) / 5000000) ((2941087 : ℝ) / 625000) ((38965863 : ℝ) / 2000000) ((9667 : ℝ) / 62500) 0 hxle (le_of_lt (not_le.mp h36)) h37 (by norm_num) (by norm_num) (by norm_num) hlog40lo hlog40hi hlog10lo hlog10hi hlog12lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h38 : x ≤ ((113223749 : ℝ) / 2500000)
      · refine hseg x 41.79998859 ((113223749 : ℝ) / 2500000) 40 10 15 ((575646273 : ℝ) / 250000000) ((1151292547 : ℝ) / 500000000) ((13540251 : ℝ) / 5000000) ((922219863 : ℝ) / 250000000) ((115277483 : ℝ) / 31250000) ((1152839 : ℝ) / 312500) ((1180101 : ℝ) / 312500) ((12271173 : ℝ) / 5000000) 2.6066571 ((36170939 : ℝ) / 5000000) 7.4054109 133.287641 152.1387383 ((103368391 : ℝ) / 5000000) 22.7823261 ((200627 : ℝ) / 5000000) 4.8670589 0.9851241 6.1417593 ((10006941 : ℝ) / 2000000) 20.9797323 0.1485939 0 hxle (le_of_lt (not_le.mp h37)) h38 (by norm_num) (by norm_num) (by norm_num) hlog40lo hlog40hi hlog10lo hlog10hi hlog15lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      by_cases h39 : x ≤ 49.44023343
      · refine hseg x ((113223749 : ℝ) / 2500000) 49.44023343 45 12 15 ((310613331 : ℝ) / 125000000) 2.484906651 ((13540251 : ℝ) / 5000000) ((475832811 : ℝ) / 125000000) 3.806662491 3.7721257 3.8655177 ((12811583 : ℝ) / 5000000) 2.687673 ((3683387 : ℝ) / 500000) ((37746593 : ℝ) / 5000000) 150.1612937 171.058301 22.7823199 ((50581063 : ℝ) / 2000000) ((92727 : ℝ) / 2500000) 4.941709 1.0533377 6.5301031 5.3315589 22.5775279 ((284439 : ℝ) / 2000000) 0 hxle (le_of_lt (not_le.mp h38)) h39 (by norm_num) (by norm_num) (by norm_num) hlog45lo hlog45hi hlog12lo hlog12hi hlog15lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
      · refine hseg x 49.44023343 50 48 12 15 ((310613331 : ℝ) / 125000000) 2.484906651 ((13540251 : ℝ) / 5000000) ((241950063 : ℝ) / 62500000) 3.871201013 ((4829779 : ℝ) / 1250000) ((9688849 : ℝ) / 2500000) ((13329453 : ℝ) / 5000000) 2.7033221 ((235263 : ℝ) / 31250) ((37756999 : ℝ) / 5000000) ((424991131 : ℝ) / 2500000) ((34778829 : ℝ) / 200000) ((126452627 : ℝ) / 5000000) ((2002249 : ℝ) / 78125) 0.0338779 4.849383 0.9714153 6.0978687 5.1315583 25.4428441 ((353553 : ℝ) / 2500000) 0 hxle (le_of_lt (not_le.mp h39)) hx50 (by norm_num) (by norm_num) (by norm_num) hlog48lo hlog48hi hlog12lo hlog12hi hlog15lo (by have hz := hN2b_zero x hxle; simpa using hz) ?_
        norm_num
    ·
        have h50 : (50 : ℝ) ≤ x := le_of_lt (not_le.mp hx50)
        have hm96 : (0.96 : ℝ) * x ≤ m x := by
          dsimp only [m]; have h1 : (1.79177 : ℝ) ≤ (0.04 : ℝ) * x := (by linarith only [h50]); linarith only [h1, hlog6hi]
        have hmpos50 : 0 < m x := (by linarith only [hm96, hxpos]); have hn50 : (48 : ℝ) ≤ m x := by dsimp only [m]; linarith only [h50, hlog6hi]
        have heq48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
          rw [show (48 : ℝ) = 2 ^ (4 : ℕ) * 3 by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; ring
        have hg38 : (3.8 : ℝ) ≤ g x := by
          dsimp only [g]
          have hlog48lo : (3.8 : ℝ) ≤ Real.log (48 : ℝ) := by
            rw [heq48]; linarith only [hL2lo, hL3lo]
          exact le_trans hlog48lo (Real.log_le_log (by norm_num : (0 : ℝ) < 48) hn50)
        have hfra_low : (6.7 : ℝ) ≤ fra x := by
          dsimp only [fra]
          have hEg : (1.78106 : ℝ) * 3.8 ≤ E * g x := by
            have h := mul_le_mul hE_lo hg38 (by norm_num) (Real.exp_pos _).le; simpa only [E] using h
          have hkdiv : 0 ≤ k / g x := (by positivity); linarith only [hEg, hkdiv]
        have hfd_nonneg : 0 ≤ fraD x := by
          have hkg2 : k / (g x) ^ 2 ≤ (2.50637 : ℝ) / (3.8 : ℝ) ^ 2 := by
            have h1 : (3.8 : ℝ) ^ 2 ≤ (g x) ^ 2 := pow_le_pow_left₀ (by norm_num) hg38 2; have hk_eq : k = 2.50637 := rfl; rw [hk_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
          have hnum : 0 ≤ E - k / (g x) ^ 2 := by
            have h2 : (2.50637 : ℝ) / (3.8 : ℝ) ^ 2 ≤ 0.18 := (by norm_num); linarith only [hkg2, h2, hE_lo]
          have hrew : fraD x = (E - k / (g x) ^ 2) / m x := by
            dsimp only [fraD]; field_simp [hmpos50.ne']
          rw [hrew]; exact div_nonneg hnum hmpos50.le
        have hnum_le : fraD x ≤ (1.78110 : ℝ) / ((0.96 : ℝ) * x) := by
          have h1 : fraD x ≤ E / m x := by
            dsimp only [fraD]; have hkg : 0 ≤ k / (m x * (g x) ^ 2) := (by positivity); linarith only [hkg]
          have h2 : E / m x ≤ (1.78110 : ℝ) / ((0.96 : ℝ) * x) := by
            rw [div_le_div_iff₀ hmpos50 (by positivity : (0 : ℝ) < 0.96 * x)]; have hA : E * (0.96 * x) ≤ 1.78110 * (0.96 * x) := mul_le_mul_of_nonneg_right hE_hi (by positivity); have hB : (1.78110 : ℝ) * (0.96 * x) ≤ 1.78110 * m x := mul_le_mul_of_nonneg_left hm96 (by norm_num); linarith only [hA, hB]
          linarith only [h1, h2]
        have hfracDovfra : fraD x / fra x ≤ (0.277 : ℝ) / x := by
          have ha0 : 0 ≤ fraD x := hfd_nonneg; have hA0 : 0 ≤ (1.78110 : ℝ) / ((0.96 : ℝ) * x) := (by positivity); have hb0 : 0 < fra x := hfra_pos; have hB0 : 0 < (6.7 : ℝ) := (by norm_num); have h := div_le_div_of_bounds_z7m4 (a := fraD x) (b := fra x) (A := (1.78110 : ℝ) / ((0.96 : ℝ) * x)) (B := 6.7) ha0 hA0 hb0 hB0 hnum_le hfra_low; have hrew : ((1.78110 : ℝ) / ((0.96 : ℝ) * x)) / 6.7 = ((1.78110 / (0.96 * 6.7)) : ℝ) / x := (by field_simp); have hle : (1.78110 : ℝ) / (0.96 * 6.7) ≤ 0.277 := by norm_num
          calc fraD x / fra x ≤ ((1.78110 : ℝ) / ((0.96 : ℝ) * x)) / 6.7 := h
            _ = (1.78110 / (0.96 * 6.7)) / x := hrew
            _ ≤ 0.277 / x := div_le_div_of_nonneg_right hle hxpos.le
        have hfrac_le : fraD x / (2 * fra x) ≤ (0.14 : ℝ) / x := by
          have h := div_le_div_of_nonneg_right hfracDovfra (by norm_num : (0 : ℝ) ≤ 2); have hrew1 : fraD x / fra x / 2 = fraD x / (2 * fra x) := (by field_simp); have hrew2 : (0.277 : ℝ) / x / 2 = (0.1385 : ℝ) / x := (by field_simp; ring); have hle : (0.1385 : ℝ) / x ≤ 0.14 / x := div_le_div_of_nonneg_right (by norm_num) hxpos.le; linarith only [h, hrew1, hrew2, hle]
        have hr146 : (14.6 : ℝ) ≤ (x - cR) / c7 := by
          rw [le_div_iff₀ hc7pos]; have h1 : (50 - 6.41734066 : ℝ) ≤ x - cR := (by linarith only [h50, hcRhi]); have h2 : (14.6 : ℝ) * c7 ≤ 14.6 * 2.98082926 := mul_le_mul_of_nonneg_left hc7hi (by norm_num); have h3 : (14.6 : ℝ) * 2.98082926 ≤ 50 - 6.41734066 := (by norm_num); linarith only [h1, h2, h3]
        have hq267 : (2.67 : ℝ) ≤ q x := by
          dsimp only [q]; have hrpos : 0 < (x - cR) / c7 := (by linarith only [hr146]); have htan := log_ge_tangent_shift_m_z7m4 (by norm_num : (0 : ℝ) < 15) hrpos
          have hdiv : (15 : ℝ) / ((x - cR) / c7) ≤ 15 / 14.6 := by
            rw [div_le_div_iff₀ (by linarith only [hrpos]) (by norm_num : (0 : ℝ) < 14.6)]; nlinarith only [hr146]
          have hlog15 := hlog15lo; have hnum : (2.67 : ℝ) ≤ ((13540251 : ℝ) / 5000000) + 1 - 15 / 14.6 := (by norm_num); linarith only [htan, hdiv, hlog15, hnum]
        have hAD_up : AD x ≤ q x + 2.148 := by
          dsimp only [AD]
          have hfrac : (x - Real.log 2) / (x - cR) ≤ 1.148 := by
            rw [div_le_iff₀ (by linarith only [hcRx])]; have h1 : (0 : ℝ) ≤ cR := (by linarith only [hcRlo]); have h2 : cR ≤ (6.41734066 : ℝ) := hcRhi; have h3 : Real.log 2 ≥ (0.693147180 : ℝ) := (by linarith only [hL2lo]); nlinarith only [h50, h2, h3, hxpos]
          linarith only [hfrac]
        have hA_low50 : (0.812 + 0.986 * q x) * x ≤ A x := by
          dsimp only [A]
          have hx1 : cA ≤ (0.188 : ℝ) * x := by
            have h1 : cA ≤ (9.39818 : ℝ) := hcAhi; nlinarith only [h50, h1]
          have hx2 : Real.log 2 ≤ (0.014 : ℝ) * x := by
            have h1 : Real.log 2 ≤ (0.693147181 : ℝ) := hL2hi; nlinarith only [h50, h1]
          have hqnonneg : 0 ≤ q x := le_of_lt hqpos
          have hprod : (x - Real.log 2) * q x ≥ (0.986 * x) * q x := by
            have hle : (0.986 : ℝ) * x ≤ x - Real.log 2 := (by linarith only [hx2]); exact mul_le_mul_of_nonneg_right hle hqnonneg
          have hxlo : (0.812 : ℝ) * x ≤ x - cA := (by linarith only [hx1]); have hrew : (0.812 + 0.986 * q x) * x = 0.812 * x + (0.986 * x) * q x := (by ring); rw [hrew]; linarith only [hxlo, hprod]
        have hAD_le : AD x / (2 * A x) ≤ (0.70 : ℝ) / x := by
          have hAD_nonneg : 0 ≤ AD x := by
            dsimp only [AD]; have hfrac : 0 ≤ (x - Real.log 2) / (x - cR) := div_nonneg (by linarith only [hxpos, hL2hi, h50]) (by linarith only [hcRx]); linarith only [hqpos.le, hfrac]
          have hqexpr : 0 ≤ q x + 2.148 := (by linarith only [hqpos.le]); have hdenpos : 0 < (0.812 + 0.986 * q x) * x := (by positivity); have hdiv1 : AD x / A x ≤ (q x + 2.148) / ((0.812 + 0.986 * q x) * x) := div_le_div_of_bounds_z7m4 (a := AD x) (b := A x) (A := q x + 2.148) (B := (0.812 + 0.986 * q x) * x) hAD_nonneg hqexpr hApos hdenpos hAD_up hA_low50
          have hqcoef : q x + 2.148 ≤ 1.40 * (0.812 + 0.986 * q x) := by
            nlinarith only [hq267]
          have hDpos : 0 < 0.812 + 0.986 * q x := by positivity
          have hrat : (q x + 2.148) / (0.812 + 0.986 * q x) ≤ 1.40 := by
            rw [div_le_iff₀ hDpos]; exact hqcoef
          have hdiv2 : (q x + 2.148) / ((0.812 + 0.986 * q x) * x) ≤ (1.40 : ℝ) / x := by
            rw [show (q x + 2.148) / ((0.812 + 0.986 * q x) * x) = ((q x + 2.148) / (0.812 + 0.986 * q x)) / x by field_simp]; exact div_le_div_of_nonneg_right hrat hxpos.le
          have haddiv : AD x / (2 * A x) = (AD x / A x) / 2 := (by field_simp); have hrew : (1.40 : ℝ) / x / 2 = (0.70 : ℝ) / x := (by field_simp; ring); have h2 := div_le_div_of_nonneg_right (le_trans hdiv1 hdiv2) (by norm_num : (0 : ℝ) ≤ 2); have hrew1 : AD x / A x / 2 = AD x / (2 * A x) := (by field_simp); linarith only [h2, hrew1, hrew]
        have hB_low50 : (0.506 : ℝ) * x ≤ B x := by
          dsimp only [B, k3]
          have hxb : (0.839 : ℝ) * x ≤ x - cB := by
            have h1 : cB ≤ (0.161 : ℝ) * x := by
              have hcB := hcBhi; nlinarith only [h50, hcB]
            linarith only [h1]
          have h1 : (0.60428 : ℝ) * ((0.839 : ℝ) * x) ≤ 0.60428 * (x - cB) := mul_le_mul_of_nonneg_left hxb (by norm_num)
          have h2 : (0.506 : ℝ) * x ≤ (0.60428 : ℝ) * (0.839 * x) := by
            nlinarith only [h50]
          have h3 : (0 : ℝ) ≤ 2 * 0.1281 := (by norm_num); linarith only [h1, h2, h3]
        have hBterm_le : k3 / (2 * B x) ≤ (0.60 : ℝ) / x := by
          have hBpos50 : 0 < B x := (by linarith only [hB_low50, hxpos]); have hB2 : (1.012 : ℝ) * x ≤ 2 * B x := (by linarith only [hB_low50]); have ha0 : 0 ≤ k3 := (by dsimp only [k3]; norm_num); have hA0 : 0 ≤ (0.60428 : ℝ) := (by norm_num); have hb0 : 0 < 2 * B x := (by linarith only [hBpos50]); have hB0 : 0 < (1.012 : ℝ) * x := (by positivity); have hk_eq : k3 = 0.60428 := rfl; have hdiv := div_le_div_of_bounds_z7m4 (a := k3) (b := 2 * B x) (A := 0.60428) (B := 1.012 * x) ha0 hA0 hb0 hB0 (by rw [hk_eq]) hB2; have hrew : (0.60428 : ℝ) / (1.012 * x) = (0.60428 / 1.012) / x := (by field_simp); have hle : (0.60428 : ℝ) / 1.012 ≤ 0.60 := by norm_num
          calc k3 / (2 * B x) ≤ (0.60428 : ℝ) / (1.012 * x) := hdiv
            _ = (0.60428 / 1.012) / x := hrew
            _ ≤ 0.60 / x := div_le_div_of_nonneg_right hle hxpos.le
        have hL1_le : L1 x ≤ 0 := by
          dsimp only [L1]
          have hsum : fraD x / (2 * fra x) + AD x / (2 * A x) + k3 / (2 * B x) ≤ (1.44 : ℝ) / x := by
            have h1 := hfrac_le; have h2 := hAD_le; have h3 := hBterm_le; have hrew : (0.14 : ℝ) / x + 0.70 / x + 0.60 / x = 1.44 / x := (by field_simp; ring); linarith only [h1, h2, h3, hrew]
          have hcalc : (1.44 : ℝ) / x - 3 / (2 * x) = -(0.06 : ℝ) / x := (by field_simp; ring); have hsub := sub_le_sub_right hsum (3 / (2 * x))
          have hneg : (1.44 : ℝ) / x - 3 / (2 * x) < 0 := by
            rw [hcalc]; exact div_neg_of_neg_of_pos (by norm_num) hxpos
          exact le_trans hsub (le_of_lt hneg)
        have hT1pos : 0 < T1 x := by
          dsimp only [T1]; have hs1 : 0 < Real.sqrt (fra x) := Real.sqrt_pos.mpr hfra_pos; have hs2 : 0 < Real.sqrt (A x * B x) := Real.sqrt_pos.mpr (mul_pos hApos hBpos); have hp : 0 < x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hxpos _; positivity
        have hT1L1_nonpos : T1 x * L1 x ≤ 0 := by
          have h := mul_le_mul_of_nonneg_left hL1_le hT1pos.le; simpa using h
        have h2a := hN2a x hxle; have h2bz := hN2b_zero x hxle; have h3 := hN3 x hxle; have h4 := hN4 x hxle; dsimp only [Dfun]; have h2a' : -(0.906 / x ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity); have h3' : -(0.417 / x ^ 2 + 1.954 / x ^ ((5 : ℝ) / 2) + 0.684 / x ^ 3) ≤ 0 := neg_nonpos.mpr (by positivity); have h4' : -(0.083 / x ^ ((5 : ℝ) / 2)) ≤ 0 := neg_nonpos.mpr (by positivity); linarith only [hT1L1_nonpos, h2a, h2a', h2bz, h3, h3', h4, h4']
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici l0) hCont hDerivWithin hDneg
set_option maxHeartbeats 0 in
private theorem F_norm_antitone_m_z7m4 : AntitoneOn (fun x : ℝ => (1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (x - Real.log 6) + 2.50637 / Real.log (x - Real.log 6)) * Real.sqrt (((x - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (x - Real.log 2) * Real.log ((x - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (x - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / x ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / x) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / x) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-x / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-x))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / x) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / x) ^ ((3 : ℝ) / 2)) + (1 / (3 * x ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-x))) * (Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (x - Real.log 6) + 2.50637 / Real.log (x - Real.log 6)) * Real.sqrt ((x + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / x ^ ((3 : ℝ) / 2)) (Set.Ici (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) := by
  let l0 : ℝ := 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5; let E : ℝ := Real.exp Real.eulerMascheroniConstant; let k : ℝ := 2.50637; let k2 : ℝ := 1.93768; let k3 : ℝ := 0.60428; let cA : ℝ := Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3); let cB : ℝ := Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3); let cR : ℝ := Real.log (250 * Real.sqrt 6); let c7 : ℝ := Real.log (8 * Real.exp 2 / 3); let c8 : ℝ := Real.log (4 * Real.exp 2 / 3); let c9 : ℝ := Real.log (500 * Real.sqrt 6 * Real.exp 2); let cQ : ℝ := 250 * Real.sqrt 6 / 3; let b : ℝ := Real.log 6; let m : ℝ → ℝ := fun x => x - Real.log 6; let g : ℝ → ℝ := fun x => Real.log (m x); let fra : ℝ → ℝ := fun x => E * g x + k / g x; let q : ℝ → ℝ := fun x => Real.log ((x - cR) / c7); let A : ℝ → ℝ := fun x => (x - cA) + (x - Real.log 2) * q x; let B : ℝ → ℝ := fun x => k3 * (x - cB) + 2 * 0.1281; let u : ℝ → ℝ := fun x => 1 - cQ * Real.exp (-x); let H2a : ℝ → ℝ := fun x => (1 + c8 / x) ^ ((3 : ℝ) / 2) - (1 - b / x) ^ ((3 : ℝ) / 2); let H2b : ℝ → ℝ := fun x => (1 + c9 / x) ^ ((3 : ℝ) / 2) - (1 - b / x) ^ ((3 : ℝ) / 2); let C2b : ℝ := k2 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2)); let C4 : ℝ := k2 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2)); let T1 : ℝ → ℝ := fun x => (1 / 3) * Real.sqrt (fra x) * Real.sqrt (A x * B x) / x ^ ((3 : ℝ) / 2); let T2a : ℝ → ℝ := fun x => (k2 / (9 * Real.sqrt 2)) * H2a x; let T2b : ℝ → ℝ := fun x => C2b * (Real.exp (-x / 2) / Real.sqrt (u x)) * H2b x; let T3 : ℝ → ℝ := fun x => (1 / (3 * x ^ ((3 : ℝ) / 2))) * (k2 / Real.sqrt (2 * u x) * (Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3)) + 3.9086); let T4 : ℝ → ℝ := fun x => C4 * Real.sqrt (fra x) * Real.sqrt ((x + c9) / c7) / x ^ ((3 : ℝ) / 2); let F : ℝ → ℝ := fun x => T1 x + T2a x + T2b x + T3 x + T4 x; change AntitoneOn F (Set.Ici l0); have hFG : F = fun x => T1 x + T2a x + T2b x + T3 x + T4 x := rfl; rw [hFG]; have hL2lo : (0.693147180 : ℝ) ≤ Real.log 2 := (by linarith only [Real.log_two_gt_d9]); have hL2hi : Real.log 2 ≤ (0.693147181 : ℝ) := (by linarith only [Real.log_two_lt_d9]); have hL3lo : (1.098612288 : ℝ) ≤ Real.log 3 := (by linarith only [Real.log_three_gt_d9]); have hL3hi : Real.log 3 ≤ (1.098612289 : ℝ) := (by linarith only [Real.log_three_lt_d9]); have hL5lo : (1.609437912 : ℝ) ≤ Real.log 5 := (by linarith only [Real.log_five_gt_d9]); have hL5hi : Real.log 5 ≤ (1.609437913 : ℝ) := by linarith only [Real.log_five_lt_d9]
  have hE_lo : (1.78106 : ℝ) ≤ E := by
    have h := exp_gamma_bounds_z7m4.1; norm_num at h ⊢; linarith only [h]
  have hE_hi : E ≤ (1.78110 : ℝ) := by
    have h := exp_gamma_bounds_z7m4.2; norm_num at h ⊢; linarith only [h]
  have hl0lo : (15.60727002 : ℝ) ≤ l0 := by
    dsimp only [l0]; linarith only [hL2lo, hL3lo, hL5lo]
  have hl0hi : l0 ≤ (15.607270034 : ℝ) := by
    dsimp only [l0]; linarith only [hL2hi, hL3hi, hL5hi]
  have hlog6lo : (1.79175 : ℝ) ≤ b := by
    dsimp only [b]; rw [log6_eq_m_z7m4]; linarith only [hL2lo, hL3lo]
  have hlog6hi : b ≤ (1.79177 : ℝ) := by
    dsimp only [b]; rw [log6_eq_m_z7m4]; linarith only [hL2hi, hL3hi]
  have hcAlo : (9.39816 : ℝ) ≤ cA := by
    dsimp only [cA]; rw [cA_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcAhi : cA ≤ (9.39818 : ℝ) := by
    dsimp only [cA]; rw [cA_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcBlo : (8.01187 : ℝ) ≤ cB := by
    dsimp only [cB]; rw [cB_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcBhi : cB ≤ (8.01188 : ℝ) := by
    dsimp only [cB]; rw [cB_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcRlo : (6.41734065 : ℝ) ≤ cR := by
    dsimp only [cR]; rw [cR_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hcRhi : cR ≤ (6.41734066 : ℝ) := by
    dsimp only [cR]; rw [cR_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc7lo : (2.98082925 : ℝ) ≤ c7 := by
    dsimp only [c7]; rw [c7_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc7hi : c7 ≤ (2.98082926 : ℝ) := by
    dsimp only [c7]; rw [c7_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc8lo : (2.28768 : ℝ) ≤ c8 := by
    dsimp only [c8]; rw [c8_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc9lo : (9.11048 : ℝ) ≤ c9 := by
    dsimp only [c9]; rw [c9_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hc7pos : 0 < c7 := (by linarith only [hc7lo]); have hbpos : 0 < b := (by linarith only [hlog6lo]); have hc8pos : 0 < c8 := (by linarith only [hc8lo]); have hc9pos : 0 < c9 := (by linarith only [hc9lo]); have hl0pos : 0 < l0 := by linarith only [hl0lo]
  have hexpl0 : Real.exp l0 = 6000000 := by
    have hlog : l0 = Real.log 6000000 := (by dsimp only [l0]; rw [log_6000000_eq_m_z7m4]); rw [hlog, Real.exp_log (by norm_num : (0:ℝ) < 6000000)]
  let fraD : ℝ → ℝ := fun x => E / m x - k / (m x * (g x) ^ 2); let AD : ℝ → ℝ := fun x => 1 + q x + (x - Real.log 2) / (x - cR); let uD : ℝ → ℝ := fun x => cQ * Real.exp (-x); let H2aD : ℝ → ℝ := fun x => -((3 : ℝ) / (2 * x ^ 2)) * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)); let H2bD : ℝ → ℝ := fun x => -((3 : ℝ) / (2 * x ^ 2)) * (c9 * Real.sqrt (1 + c9 / x) + b * Real.sqrt (1 - b / x)); let T2aD : ℝ → ℝ := fun x => (k2 / (9 * Real.sqrt 2)) * H2aD x; let Au : ℝ → ℝ := fun x => k2 / Real.sqrt (2 * u x); let AuD : ℝ → ℝ := fun x => Au x * (-(uD x / (2 * u x))); let Sfun : ℝ → ℝ := fun x => Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3); let SD : ℝ → ℝ := fun x => 1 / (2 * Real.sqrt (x - Real.log 3)) - 1 / (2 * (x - Real.log 3) * Real.sqrt (x - Real.log 3)); let H3 : ℝ → ℝ := fun x => Au x * Sfun x + 3.9086; let L1 : ℝ → ℝ := fun x => fraD x / (2 * fra x) + AD x / (2 * A x) + k3 / (2 * B x) - 3 / (2 * x); let L2b : ℝ → ℝ := fun x => H2bD x / H2b x - 1 / 2 - uD x / (2 * u x); let L3 : ℝ → ℝ := fun x => (AuD x * Sfun x + Au x * SD x) / H3 x - 3 / (2 * x); let L4 : ℝ → ℝ := fun x => fraD x / (2 * fra x) + 1 / (2 * (x + c9)) - 3 / (2 * x); let Gsum : ℝ → ℝ := fun x => T1 x + T2a x + T2b x + T3 x + T4 x; let Dfun : ℝ → ℝ := fun x => T1 x * L1 x + T2aD x + T2b x * L2b x + T3 x * L3 x + T4 x * L4 x
  have hcQhi : cQ ≤ (204.1242 : ℝ) := by
    dsimp only [cQ]
    have hs6 : Real.sqrt 6 ≤ (2.449490 : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith only [hs6]
  have hcommon : ∀ y, (15 : ℝ) ≤ y → 0 < y ∧ 0 < m y ∧ 0 < g y ∧ 0 < fra y ∧ 0 < A y ∧ 0 < B y ∧ 0 < u y ∧ 0 < H2a y ∧ 0 < H2b y ∧ cR < y ∧ Real.log 3 < y ∧ 0 < q y := by
    intro y hy; have hy0 : 0 < y := (by linarith only [hy]); have hby : b < y := (by linarith only [hlog6hi, hy]); have hmy : 0 < m y := by dsimp only [m]; linarith only [hlog6hi, hy]
    have hgy : 0 < g y := by
      dsimp only [g]
      apply Real.log_pos
      dsimp only [m]; linarith only [hlog6hi, hy]
    have hEpos : 0 < E := Real.exp_pos _; have hkpos : 0 < k := by dsimp only [k]; norm_num
    have hfra_pos : 0 < fra y := by
      dsimp only [fra]; exact add_pos (mul_pos hEpos hgy) (div_pos hkpos hgy)
    have hcRy : cR < y := (by linarith only [hy, hcRhi]); have hcAy : cA < y := (by linarith only [hy, hcAhi]); have hcBy : cB < y := (by linarith only [hy, hcBhi]); have hlog2y : Real.log 2 < y := (by linarith only [hy, hL2hi]); have hlog3y : Real.log 3 < y := by linarith only [hy, hL3hi]
    have hqpos : 0 < q y := by
      dsimp only [q]
      apply Real.log_pos
      rw [one_lt_div hc7pos]; linarith only [hy, hcRhi, hc7hi]
    have hApos : 0 < A y := by
      dsimp only [A]; exact add_pos (by linarith only [hcAy]) (mul_pos (by linarith only [hlog2y]) hqpos)
    have hBpos : 0 < B y := by
      dsimp only [B]; have h1 : 0 < k3 := (by dsimp only [k3]; norm_num); have h2 : 0 < y - cB := (by linarith only [hcBy]); nlinarith only [h1, h2]
    have hu_pos : 0 < u y := by
      dsimp only [u]
      have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by
        have h := Real.exp_one_gt_d9; linarith only [h]
      have hpow : (2.71 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 15
      have hpoweq : (Real.exp 1) ^ (15 : ℕ) = Real.exp 15 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hgt : (204.1242 : ℝ) < Real.exp 15 := by
        have hnum : (204.1242 : ℝ) < (2.71 : ℝ) ^ (15 : ℕ) := (by norm_num); linarith only [hnum, hpow, hpoweq]
      have hexpneg : Real.exp (-y) ≤ (Real.exp 15)⁻¹ := by
        calc Real.exp (-y) ≤ Real.exp (-15) := Real.exp_le_exp.mpr (by linarith only [hy])
          _ = (Real.exp 15)⁻¹ := by rw [Real.exp_neg]
      have hmul : cQ * Real.exp (-y) ≤ (204.1242 : ℝ) * (Real.exp 15)⁻¹ := mul_le_mul hcQhi hexpneg (Real.exp_pos _).le (by norm_num)
      have hlt : (204.1242 : ℝ) * (Real.exp 15)⁻¹ < 1 := by
        have h2 : (204.1242 : ℝ) / Real.exp 15 < 1 := (div_lt_one (Real.exp_pos 15)).mpr hgt; simpa only [div_eq_mul_inv] using h2
      linarith only [hmul, hlt]
    have hH2apos : 0 < H2a y := by
      dsimp only [H2a]
      have hbase : 0 ≤ 1 - b / y := by
        rw [sub_nonneg, div_le_iff₀ hy0]; linarith only [hby]
      have hlt : 1 - b / y < 1 + c8 / y := by
        have hd : b / y < c8 / y := div_lt_div_of_pos_right (by linarith only [hbpos, hc8lo, hlog6hi]) hy0; have hbp : 0 < b / y := div_pos hbpos hy0; have hcp : 0 < c8 / y := div_pos hc8pos hy0; linarith only [hd, hbp, hcp]
      exact sub_pos.mpr (Real.rpow_lt_rpow hbase hlt (by norm_num : (0:ℝ) < (3:ℝ)/2))
    have hH2bpos : 0 < H2b y := by
      dsimp only [H2b]
      have hbase : 0 ≤ 1 - b / y := by
        rw [sub_nonneg, div_le_iff₀ hy0]; linarith only [hby]
      have hlt : 1 - b / y < 1 + c9 / y := by
        have hd : b / y < c9 / y := div_lt_div_of_pos_right (by linarith only [hbpos, hc9lo, hlog6hi]) hy0; have hbp : 0 < b / y := div_pos hbpos hy0; have hcp : 0 < c9 / y := div_pos hc9pos hy0; linarith only [hd, hbp, hcp]
      exact sub_pos.mpr (Real.rpow_lt_rpow hbase hlt (by norm_num : (0:ℝ) < (3:ℝ)/2))
    exact ⟨hy0, hmy, hgy, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRy, hlog3y, hqpos⟩
  have hDeriv : ∀ x, (15 : ℝ) < x → HasDerivAt Gsum (Dfun x) x := by
    intro x hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x hx.le
    have hbx : b < x := (by linarith only [hlog6hi, hx]); have hlog2x : Real.log 2 < x := (by linarith only [hL2hi, hx]); have hEpos : 0 < E := Real.exp_pos _
    have hmder : HasDerivAt m 1 x := by
      dsimp only [m]; exact (hasDerivAt_id x).sub_const (Real.log 6)
    have hgder : HasDerivAt g (1 / m x) x := by
      have h := (Real.hasDerivAt_log (ne_of_gt hmpos)).comp x hmder; simp only [Function.comp_def] at h
      convert h using 1
      all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
    have hfrader : HasDerivAt fra (fraD x) x := by
      have h1 := (hgder.const_mul E); have h2 := (hasDerivAt_const x k).div hgder (ne_of_gt hgpos); have h := h1.add h2; dsimp only [fra, fraD]
      convert h using 1
      all_goals (first | (funext y; simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp [ne_of_gt hgpos, ne_of_gt hmpos]; ring; done) | (field_simp [ne_of_gt hgpos, ne_of_gt hmpos]; ring_nf; done) | (ring_nf; done))
    have hrder : HasDerivAt (fun y : ℝ => (y - cR) / c7) (1 / c7) x := by
      have h := ((hasDerivAt_id x).sub_const cR).div_const c7
      convert h using 1
      all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
    have hqder : HasDerivAt q (1 / (x - cR)) x := by
      have hrpos : 0 < (x - cR) / c7 := by
        rw [div_pos_iff_of_pos_right hc7pos]; linarith only [hcRx]
      have h := (Real.hasDerivAt_log (ne_of_gt hrpos)).comp x hrder; dsimp only [q]; simp only [Function.comp_def] at h
      convert h using 1
      field_simp [ne_of_gt hc7pos, ne_of_gt (by linarith only [hcRx] : (0:ℝ) < x - cR)]
    have hAder : HasDerivAt A (AD x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - cA) 1 x := (hasDerivAt_id x).sub_const cA
      have h2 : HasDerivAt (fun y : ℝ => (y - Real.log 2) * q y) (1 * q x + (x - Real.log 2) * (1 / (x - cR))) x := by
        have h := ((hasDerivAt_id x).sub_const (Real.log 2)).mul hqder
        convert h using 1
        all_goals (try simp only [id_eq])
        all_goals (try funext y)
        all_goals (try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one])
        all_goals (try dsimp only)
        all_goals ring_nf
      have h := h1.add h2; dsimp only [A, AD]
      convert h using 1
      all_goals (try simp only [id_eq])
      all_goals (try funext y)
      all_goals (try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one])
      all_goals (try dsimp only)
      all_goals ring_nf
    have hBder : HasDerivAt B k3 x := by
      have h := ((hasDerivAt_id x).sub_const cB).const_mul k3 |> fun h => h.add_const (2 * 0.1281); dsimp only [B]
      convert h using 1
      all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
    have hT1 : HasDerivAt T1 (T1 x * L1 x) x := by
      have hABder : HasDerivAt (fun y : ℝ => A y * B y) (AD x * B x + A x * k3) x := by
        have h := hAder.mul hBder
        convert h using 1
        all_goals (first | (ring_nf; done) | (simp only [id_eq]; ring_nf; done) | (field_simp; simp only [id_eq]; ring; done) | (funext y; simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done))
      have hgen := hasDerivAt_sqrt2_m_z7m4 (F1 := fra) (F2 := fun y : ℝ => A y * B y) (F1' := fraD x) (F2' := AD x * B x + A x * k3) (C := (1 / 3 : ℝ)) (x := x) (l0 := 15) hx hxpos (by norm_num) (by norm_num) hfrader hABder hfra_pos (mul_pos hApos hBpos) (fun y hy => by
          obtain ⟨hy0, hym, hyg, hyfra, hyA, hyB, hyu, hyH2a, hyH2b, hcRy, hlog3y, hyq⟩ := hcommon y hy.le
          exact ⟨hyfra, mul_pos hyA hyB⟩)
      have hTeq : T1 = fun y : ℝ => (1 / 3) * Real.sqrt (fra y) * Real.sqrt (A y * B y) / y ^ ((3 : ℝ) / 2) := by
        funext y; rfl
      rw [hTeq]
      convert hgen using 1
      dsimp only [L1, AD]; field_simp [ne_of_gt hfra_pos, ne_of_gt hApos, ne_of_gt hBpos]; ring
    have hT2a : HasDerivAt T2a (T2aD x) x := by
      have hh := hasDerivAt_hdiff_m_z7m4 (c := c8) (b := b) (x := x) hc8pos hbpos hxpos hbx; have h := hh.const_mul (k2 / (9 * Real.sqrt 2)); dsimp only [T2a, T2aD, H2a, H2aD]
      convert h using 1
      all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
    have hT2b : HasDerivAt T2b (T2b x * L2b x) x := by
      have heder : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (-(1 / 2) * Real.exp (-x / 2)) x := by
        have hlin : HasDerivAt (fun y : ℝ => -y / 2) (-(1 / 2)) x := by
          have h := ((hasDerivAt_id x).neg).div_const (2 : ℝ)
          convert h using 1
          all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
        have h := (Real.hasDerivAt_exp (-x / 2)).comp x hlin
        convert h using 1
        all_goals (try simp only [id_eq])
        all_goals (try funext y)
        all_goals (try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one])
        all_goals (try dsimp only)
        all_goals ring_nf
      have huder : HasDerivAt u (uD x) x := by
        have hlin : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg; have hexp := (Real.hasDerivAt_exp (-x)).comp x hlin; have h := (hasDerivAt_const x (1 : ℝ)).sub (hexp.const_mul cQ); dsimp only [u, uD]
        convert h using 1
        all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
      have hsqrtder : HasDerivAt (fun y : ℝ => Real.sqrt (u y)) (uD x / (2 * Real.sqrt (u x))) x := by
        have h := (Real.hasDerivAt_sqrt (ne_of_gt hu_pos)).comp x huder; simp only [Function.comp_def] at h
        convert h using 1
        field_simp
      have hinvder : HasDerivAt (fun y : ℝ => 1 / Real.sqrt (u y)) (-(uD x / (2 * u x)) * (1 / Real.sqrt (u x))) x := by
        have hsqrtne : Real.sqrt (u x) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'; have h := hsqrtder.inv hsqrtne
        convert h using 1
        all_goals (first
          | (funext y; try simp only [Pi.inv_apply, one_div]; try dsimp only; ring_nf; done)
          | (rw [Real.sq_sqrt hu_pos.le]; ring; done)
          | (field_simp [hsqrtne, hxpos.ne', ne_of_gt hu_pos]; ring_nf; try rw [Real.sq_sqrt hu_pos.le]; ring; done))
      have hH2bder := hasDerivAt_hdiff_m_z7m4 (c := c9) (b := b) (x := x) hc9pos hbpos hxpos hbx; have hprod := (heder.mul hinvder).mul hH2bder; have hC := hprod.const_mul C2b; dsimp only [T2b, L2b, H2bD]
      convert hC using 1
      all_goals (try funext y)
      all_goals (try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one])
      all_goals (try field_simp [hxpos.ne', ne_of_gt hH2bpos, ne_of_gt hu_pos, ne_of_gt (Real.sqrt_pos.mpr hu_pos)])
      all_goals (try dsimp only [H2b])
      all_goals (try ring_nf)
      all_goals (try simp only [mul_inv_cancel₀ hxpos.ne', inv_mul_cancel₀ hxpos.ne', one_mul])
      all_goals (try ring_nf)
    have hT3 : HasDerivAt T3 (T3 x * L3 x) x := by
      have huder' : HasDerivAt u (uD x) x := by
        have hlin : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg; have hexp := (Real.hasDerivAt_exp (-x)).comp x hlin; have h := (hasDerivAt_const x (1 : ℝ)).sub (hexp.const_mul cQ); dsimp only [u, uD]
        convert h using 1
        all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
      have hAuder : HasDerivAt Au (AuD x) x := by
        have hlin : HasDerivAt (fun y : ℝ => 2 * u y) (2 * uD x) x := by
          have h := HasDerivAt.const_mul 2 huder'
          convert h using 1
          all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
        have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (2 * u y)) ((2 * uD x) / (2 * Real.sqrt (2 * u x))) x := by
          have h2u : 0 < 2 * u x := (by positivity); have h := (Real.hasDerivAt_sqrt (ne_of_gt h2u)).comp x hlin; simp only [Function.comp_def] at h
          convert h using 1
          field_simp
        have hsqrtne : Real.sqrt (2 * u x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; have h := (hasDerivAt_const x k2).div hsqrt hsqrtne; dsimp only [Au, AuD]
        convert h using 1
        all_goals (try rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ u x * 2)])
        all_goals (try rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * u x)])
        all_goals (try field_simp [hu_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2 * u x)).ne'])
        all_goals (try rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ u x * 2)])
        all_goals (try rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * u x)])
        all_goals (try simp only [id_eq])
        all_goals (try funext y)
        all_goals (try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one])
        all_goals (try dsimp only)
        all_goals ring_nf
      have hnpos : 0 < x - Real.log 3 := by linarith only [hlog3x]
      have hsqrtn : HasDerivAt (fun y : ℝ => Real.sqrt (y - Real.log 3)) (1 / (2 * Real.sqrt (x - Real.log 3))) x := by
        have hlin : HasDerivAt (fun y : ℝ => y - Real.log 3) 1 x := (hasDerivAt_id x).sub_const _; have h := (Real.hasDerivAt_sqrt (ne_of_gt hnpos)).comp x hlin; simp only [Function.comp_def] at h
        convert h using 1
        all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
      have hinvsqrtn : HasDerivAt (fun y : ℝ => 1 / Real.sqrt (y - Real.log 3)) (-(1 / (2 * (x - Real.log 3) * Real.sqrt (x - Real.log 3)))) x := by
        have hsne : Real.sqrt (x - Real.log 3) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'; have h := hsqrtn.inv hsne
        convert h using 1
        all_goals (first
          | (funext y; try simp only [Pi.inv_apply, one_div]; try dsimp only; try rw [show -Real.log 3 + y = y - Real.log 3 by ring]; ring_nf; done)
          | (have hsq : (Real.sqrt (x - Real.log 3)) ^ 2 = x - Real.log 3 := Real.sq_sqrt hnpos.le
             field_simp [hsne, hsq]; ring_nf; try rw [hsq]; ring_nf; done))
      have hSder : HasDerivAt Sfun (SD x) x := by
        have h := hsqrtn.add hinvsqrtn; dsimp only [Sfun, SD]
        convert h using 1
        all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
      have hH3pos : 0 < H3 x := by
        dsimp only [H3, Au, Sfun]
        have hAu : 0 < k2 / Real.sqrt (2 * u x) := by
          have : 0 < k2 := (by norm_num); exact div_pos this (Real.sqrt_pos.mpr (by positivity))
        have hS : 0 < Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3) := by
          have hs : 0 < Real.sqrt (x - Real.log 3) := Real.sqrt_pos.mpr hnpos; have hi : 0 < 1 / Real.sqrt (x - Real.log 3) := (by positivity); linarith
        exact add_pos (mul_pos hAu hS) (by norm_num)
      have hshape := hasDerivAt_t3_shape_m_z7m4 (Au := Au) (S := Sfun) (Au' := AuD x) (S' := SD x) (D := 3.9086) (x := x) (l0 := 15) hx hxpos (by norm_num) hAuder hSder (fun y hy => by
          obtain ⟨hy0, hym, hyg, hyfra, hyA, hyB, hyu, hyH2a, hyH2b, hcRy, hlog3y, hyq⟩ := hcommon y hy.le
          dsimp only [Au, Sfun]
          have hAu : 0 < k2 / Real.sqrt (2 * u y) := by
            have hk2 : 0 < k2 := by dsimp only [k2]; norm_num
            exact div_pos hk2 (Real.sqrt_pos.mpr (by have := hyu; positivity))
          have hS : 0 < Real.sqrt (y - Real.log 3) + 1 / Real.sqrt (y - Real.log 3) := by
            have hs : 0 < Real.sqrt (y - Real.log 3) := Real.sqrt_pos.mpr (by linarith only [hlog3y])
            have hi : 0 < 1 / Real.sqrt (y - Real.log 3) := by positivity
            linarith only [hs, hi]
          exact add_pos (mul_pos hAu hS) (by norm_num))
      have hTeq : T3 = fun y : ℝ => (1 / (3 * y ^ ((3 : ℝ) / 2))) * (Au y * Sfun y + 3.9086) := by
        funext y; dsimp only [T3, Au, Sfun]; try ring
      rw [hTeq]
      convert hshape using 1 <;> (try dsimp only [L3, H3, AuD]) <;> (try field_simp [ne_of_gt hH3pos]) <;> (try ring)
    have hT4 : HasDerivAt T4 (T4 x * L4 x) x := by
      have hc7ne : c7 ≠ 0 := hc7pos.ne'
      have hF2der : HasDerivAt (fun y : ℝ => (y + c9) / c7) (1 / c7) x := by
        have h := ((hasDerivAt_id x).add_const c9).div_const c7
        convert h using 1
        all_goals (first | (funext y; try simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (norm_num; done) | (simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, Function.comp_def, id_eq, one_div, div_eq_mul_inv, mul_one]; try dsimp only; try ring_nf; done) | (field_simp; ring_nf; done) | (ring_nf; done))
      have hF2pos : 0 < (x + c9) / c7 := by
        rw [div_pos_iff_of_pos_right hc7pos]; linarith only [hxpos, hc9pos]
      have hgen := hasDerivAt_sqrt2_m_z7m4 (F1 := fra) (F2 := fun y : ℝ => (y + c9) / c7) (F1' := fraD x) (F2' := 1 / c7) (C := C4) (x := x) (l0 := 15) hx hxpos (by norm_num) (by
          dsimp only [C4]
          have h1 : 0 < k2 := by norm_num
          have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          have h3 : 0 < Real.sqrt (500 * Real.sqrt 6) := by positivity
          have h4 : 0 < (3 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
          positivity)
        hfrader hF2der hfra_pos hF2pos
        (fun y hy => by
          obtain ⟨hy0, hym, hyg, hyfra, hyA, hyB, hyu, hyH2a, hyH2b, hcRy, hlog3y, hyq⟩ := hcommon y hy.le
          have hc9pos' : 0 < c9 := hc9pos
          exact ⟨hyfra, div_pos (by linarith only [hy0, hc9pos']) hc7pos⟩)
      have hTeq : T4 = fun y : ℝ => C4 * Real.sqrt (fra y) * Real.sqrt ((y + c9) / c7) / y ^ ((3 : ℝ) / 2) := by
        funext y; rfl
      rw [hTeq]
      convert hgen using 1 <;> (try dsimp only [L4]) <;> (try field_simp [ne_of_gt hfra_pos, ne_of_gt hc7pos, ne_of_gt hxpos, ne_of_gt (by linarith only [hxpos, hc9pos] : (0:ℝ) < x + c9)]) <;> (try ring)
    have hsum := (((hT1.add hT2a).add hT2b).add hT3).add hT4; dsimp only [Gsum, Dfun]; have hsum' : HasDerivAt (fun y => T1 y + T2a y + T2b y + T3 y + T4 y) (T1 x * L1 x + T2aD x + T2b x * L2b x + T3 x * L3 x + T4 x * L4 x) x := hsum; exact hsum'
  have hDerivWithin : ∀ x ∈ interior (Set.Ici l0), HasDerivWithinAt Gsum (Dfun x) (interior (Set.Ici l0)) x := by
    intro x hxI; have hx : l0 < x := (by simpa [interior_Ici] using hxI); exact (hDeriv x (by linarith only [hl0lo, hx])).hasDerivWithinAt
  have hCont : ContinuousOn Gsum (Set.Ici l0) := by
    intro x hx; have hx' : l0 ≤ x := hx; exact (hDeriv x (by linarith only [hl0lo, hx'])).continuousAt.continuousWithinAt
  have hc9hi : c9 ≤ (9.11049 : ℝ) := by
    dsimp only [c9]; rw [c9_eq_m_z7m4]; linarith only [hL2lo, hL2hi, hL3lo, hL3hi, hL5lo, hL5hi]
  have hgge : ∀ y, l0 ≤ y → (2.62577 : ℝ) ≤ g y := by
    intro y hy; have hmy : 0 < m y := (by dsimp only [m]; linarith only [hl0lo, hlog6hi, hy]); have hmy2 : (13.81550002 : ℝ) ≤ m y := by dsimp only [m]; linarith only [hl0lo, hlog6hi, hy]
    have hlog13824lo : (2.626406205 : ℝ) ≤ Real.log (13.824 : ℝ) := by
      have h : Real.log (13.824 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 - 3 * Real.log 5 := by
        rw [show (13.824 : ℝ) = (12 / 5 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
        have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
          rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
        rw [h12]; ring
      rw [h]; linarith only [hL2lo, hL3lo, hL5hi]
    have hdiv : 13.824 / m y ≤ (1.000616 : ℝ) := by
      rw [div_le_iff₀ hmy]; linarith only [hmy2]
    have hgtan := log_ge_tangent_shift_m_z7m4 (by norm_num : (0:ℝ) < 13.824) hmy; dsimp only [g]; linarith only [hgtan, hlog13824lo, hdiv]
  have hmge : ∀ y, l0 ≤ y → (13.81550002 : ℝ) ≤ m y := by
    intro y hy; dsimp only [m]; linarith only [hl0lo, hlog6hi, hy]
  have hmrel : ∀ y, l0 ≤ y → (0.885 : ℝ) * y ≤ m y := by
    intro y hy; dsimp only [m]
    have h1 : (1.79177 : ℝ) ≤ (0.115 : ℝ) * y := by
      have h2 : (1.79177 : ℝ) ≤ (0.115 : ℝ) * (15.60727002 : ℝ) := (by norm_num); nlinarith only [hl0lo, h2, hy]
    linarith only [h1, hlog6hi]
  have hu_ge9999 : ∀ y, l0 ≤ y → (0.9999 : ℝ) ≤ u y := by
    intro y hy
    have hexpy : Real.exp (-y) ≤ 1 / 6000000 := by
      have h1 : Real.exp (-y) ≤ Real.exp (-l0) := Real.exp_le_exp.mpr (by linarith only [hy]); have h2 : Real.exp (-l0) = 1 / 6000000 := (by rw [Real.exp_neg, hexpl0, one_div]); rw [h2] at h1; exact h1
    have hmul : cQ * Real.exp (-y) ≤ (204.1242 : ℝ) * (1 / 6000000) := mul_le_mul hcQhi hexpy (Real.exp_pos _).le (by norm_num); dsimp only [u]; linarith only [hmul]
  have hu_le1 : ∀ y, l0 ≤ y → u y ≤ 1 := by
    intro y hy; dsimp only [u]; have : 0 ≤ cQ * Real.exp (-y) := (by positivity); linarith only [this]
  have hN2a : ∀ x, l0 ≤ x → T2aD x ≤ -(0.906 / x ^ 2) := by
    intro x hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have hbr1 : (1 : ℝ) ≤ Real.sqrt (1 + c8 / x) := by
      apply rat_le_sqrt_m_z7m4 (by norm_num)
      have : 0 ≤ c8 / x := div_nonneg hc8pos.le hxpos.le; linarith only [this]
    have hbdiv : b / x ≤ (0.1164 : ℝ) := by
      rw [div_le_iff₀ hxpos]; linarith only [hlog6hi, hl0lo, hx]
    have hbr2 : (0.94 : ℝ) ≤ Real.sqrt (1 - b / x) := by
      apply rat_le_sqrt_m_z7m4 (by norm_num)
      linarith only [hbdiv]
    have hbr : 0.906 * 6 * Real.sqrt 2 ≤ k2 * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)) := by
      have hs2 : Real.sqrt 2 ≤ (1.414214 : ℝ) := by
        apply sqrt_le_rat_m_z7m4 (by norm_num); norm_num
      have hc8le : c8 ≤ c8 * Real.sqrt (1 + c8 / x) := (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbr1 hc8pos.le); have hble : b * 0.94 ≤ b * Real.sqrt (1 - b / x) := mul_le_mul_of_nonneg_left hbr2 hbpos.le
      have hsum : (2.28768 + 1.79175 * 0.94 : ℝ) ≤ c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x) := by
        linarith only [hc8le, hble, hc8lo, hlog6lo]
      have hk2lb : (1.93768 : ℝ) ≤ k2 := (by dsimp only [k2]; norm_num); have hk2pos : 0 < k2 := lt_of_lt_of_le (by norm_num) hk2lb; have hkl := mul_le_mul hk2lb hsum (by norm_num) hk2pos.le; linarith only [hkl, hs2]
    have hform : T2aD x = -(k2 / (6 * Real.sqrt 2 * x ^ 2)) * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)) := by
      dsimp only [T2aD, H2aD]; field_simp; ring
    rw [hform]; have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); have hx2pos : 0 < x ^ 2 := by positivity
    have hbr' : 0.906 * (6 * Real.sqrt 2) ≤ k2 * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)) := by
      linarith only [hbr]
    have hcoef : (0.906 : ℝ) ≤ (k2 * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x))) / (6 * Real.sqrt 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hbr']
    have hgoal : (0.906 : ℝ) / x ^ 2 ≤ (k2 / (6 * Real.sqrt 2 * x ^ 2)) * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)) := by
      rw [show (k2 / (6 * Real.sqrt 2 * x ^ 2)) * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x)) = ((k2 * (c8 * Real.sqrt (1 + c8 / x) + b * Real.sqrt (1 - b / x))) / (6 * Real.sqrt 2)) / x ^ 2 by field_simp]; exact div_le_div_of_nonneg_right hcoef hx2pos.le
    linarith only [hgoal]
  have hL2b_le : ∀ x, l0 ≤ x → L2b x ≤ -(1 / 2) := by
    intro x hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have h1 : 0 < x - Real.log 3 := by linarith only [hlog3x]
    have hbnon : 0 ≤ 1 - b / x := by
      rw [sub_nonneg, div_le_iff₀ hxpos]; linarith only [hlog6hi, hl0lo, hx]
    have hbase1 : 0 < Real.sqrt (1 + c9 / x) := Real.sqrt_pos.mpr (by
      have : 0 < c9 / x := div_pos hc9pos hxpos; linarith)
    have hbase2 : 0 ≤ Real.sqrt (1 - b / x) := Real.sqrt_nonneg _
    have hsum : 0 < c9 * Real.sqrt (1 + c9 / x) + b * Real.sqrt (1 - b / x) := by
      have h1' : 0 < c9 * Real.sqrt (1 + c9 / x) := mul_pos hc9pos hbase1; have h2' : 0 ≤ b * Real.sqrt (1 - b / x) := mul_nonneg hbpos.le hbase2; linarith only [h1', h2']
    have hH2bDneg : H2bD x < 0 := by
      dsimp only [H2bD]
      have hneg : -((3 : ℝ) / (2 * x ^ 2)) < 0 := by
        have : 0 < (3 : ℝ) / (2 * x ^ 2) := (by positivity); linarith only [this]
      exact mul_neg_of_neg_of_pos hneg hsum
    have hterm1 : H2bD x / H2b x ≤ 0 := le_of_lt (div_neg_of_neg_of_pos hH2bDneg hH2bpos)
    have huDpos : 0 < uD x / (2 * u x) := by
      dsimp only [uD]; have hcQpos' : 0 < cQ := (by dsimp only [cQ]; positivity); positivity
    dsimp only [L2b]; linarith only [hterm1, huDpos]
  have hsqrt_add_ge : ∀ v : ℝ, 0 ≤ v → v ≤ 8 → 1 + v / 2 - v ^ 2 / 8 ≤ Real.sqrt (1 + v) := by
    intro v hv hv8
    apply Real.le_sqrt_of_sq_le
    have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv 3; have hmul : v ^ 3 * (v - 8) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv3 (by linarith only [hv8]); have hdiff : (1 + v / 2 - v ^ 2 / 8) ^ 2 - (1 + v) = v ^ 3 * (v - 8) / 64 := (by ring); linarith only [hmul, hdiff]
  have hsqrt_sub_le : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Real.sqrt (1 - v) ≤ 1 - v / 2 := by
    intro v hv hv1; rw [Real.sqrt_le_iff]
    constructor <;> nlinarith only [hv, hv1]
  have hH2b_lower : ∀ x, l0 ≤ x → x ≤ 17 → (17 : ℝ) / x ≤ H2b x := by
    intro x hx hx17
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    set v : ℝ := c9 / x; set t : ℝ := b / x; have hv0 : 0 ≤ v := div_nonneg hc9pos.le hxpos.le; have ht0 : 0 ≤ t := div_nonneg hbpos.le hxpos.le
    have hv6 : v ≤ 0.6 := by
      rw [div_le_iff₀ hxpos]; linarith only [hc9hi, hl0lo, hx]
    have ht12 : t ≤ 0.12 := by
      rw [div_le_iff₀ hxpos]; linarith only [hlog6hi, hl0lo, hx]
    have hp1 : (1 + v) ^ ((3 : ℝ) / 2) = (1 + v) * Real.sqrt (1 + v) := by
      rw [rpow_three_halves_eq_mul_sqrt_m_z7m4 (by linarith only [hv0])]
    have hp2 : (1 - t) ^ ((3 : ℝ) / 2) = (1 - t) * Real.sqrt (1 - t) := by
      rw [rpow_three_halves_eq_mul_sqrt_m_z7m4 (by linarith only [ht0, ht12])]
    have hge1 : (1 + 1.5 * v + 0.3 * v ^ 2) ≤ (1 + v) ^ ((3 : ℝ) / 2) := by
      rw [hp1]; have h := mul_le_mul_of_nonneg_left (hsqrt_add_ge v hv0 (by linarith only [hv6])) (by linarith only [hv0] : (0:ℝ) ≤ 1 + v); have hexp : (1 + v) * (1 + v / 2 - v ^ 2 / 8) = 1 + 1.5 * v + (3 / 8) * v ^ 2 - v ^ 3 / 8 := by ring
      have hge2 : (1 + 1.5 * v + 0.3 * v ^ 2) ≤ (1 + v) * (1 + v / 2 - v ^ 2 / 8) := by
        rw [hexp]; nlinarith only [hv0, hv6]
      linarith only [h, hge2]
    have hle2 : (1 - t) ^ ((3 : ℝ) / 2) ≤ 1 - 1.5 * t + t ^ 2 / 2 := by
      rw [hp2]; have h := mul_le_mul_of_nonneg_left (hsqrt_sub_le t ht0 (by linarith only [ht12])) (by linarith only [ht0, ht12] : (0:ℝ) ≤ 1 - t); have hexp : (1 - t) * (1 - t / 2) = 1 - 1.5 * t + t ^ 2 / 2 := (by ring); linarith only [h, hexp]
    have hH : (1.5 * (v + t) + 0.3 * v ^ 2 - t ^ 2 / 2) ≤ H2b x := by
      dsimp only [H2b]; have hv' : 1 + c9 / x = 1 + v := rfl; have ht' : 1 - b / x = 1 - t := rfl; rw [hv', ht']; linarith only [hge1, hle2]
    have hterm1 : (1.5 * (9.11048 + 1.79175) : ℝ) / x ≤ 1.5 * (v + t) := by
      have hvge : (9.11048 : ℝ) / x ≤ v := div_le_div_of_nonneg_right hc9lo hxpos.le; have htge : (1.79175 : ℝ) / x ≤ t := div_le_div_of_nonneg_right hlog6lo hxpos.le; have h1 := mul_le_mul_of_nonneg_left hvge (by norm_num : (0:ℝ) ≤ 1.5); have h2 := mul_le_mul_of_nonneg_left htge (by norm_num : (0:ℝ) ≤ 1.5); have h3 : 1.5 * (9.11048 / x) = 1.5 * 9.11048 / x := (by ring); have h4 : 1.5 * (1.79175 / x) = 1.5 * 1.79175 / x := (by ring); have h5 : 1.5 * (9.11048 + 1.79175) / x = 1.5 * 9.11048 / x + 1.5 * 1.79175 / x := (by ring); linarith only [h1, h2, h3, h4, h5]
    have hterm2 : (1.4 : ℝ) / x ≤ 0.3 * v ^ 2 := by
      have hvge : (9.11048 : ℝ) / x ≤ v := div_le_div_of_nonneg_right hc9lo hxpos.le; have hv2 : ((9.11048 : ℝ) / x) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) hvge 2
      have hx2le : (1 : ℝ) / (17 * x) ≤ 1 / x ^ 2 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 17 * x) (by positivity : (0:ℝ) < x ^ 2)]; nlinarith only [hxpos, hx17]
      have hnum : (1.4 : ℝ) ≤ 0.3 * (9.11048 ^ 2) / 17 := by norm_num
      have h1 : (1.4 : ℝ) / x ≤ (0.3 * 9.11048 ^ 2 / 17) * (1 / x) := by
        have h := mul_le_mul_of_nonneg_right hnum (by positivity : (0:ℝ) ≤ 1 / x); have hr1 : (0.3 * (9.11048:ℝ) ^ 2 / 17) * (1 / x) = (0.3 * 9.11048 ^ 2 / 17) / x := (by ring); have hr2 : (1.4 : ℝ) / x = 1.4 * (1 / x) := (by ring); linarith only [h, hr1, hr2]
      have h2 : (0.3 * 9.11048 ^ 2 / 17) * (1 / x) ≤ (0.3 * 9.11048 ^ 2) * (1 / x ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hx2le (by norm_num : (0:ℝ) ≤ 0.3 * 9.11048 ^ 2)
        have hr : (0.3 * (9.11048:ℝ) ^ 2 / 17) * (1 / x) = (0.3 * 9.11048 ^ 2) * (1 / (17 * x)) := by
          field_simp [hxpos.ne']
        linarith only [h, hr]
      have h3 : (0.3 * 9.11048 ^ 2) * (1 / x ^ 2) = 0.3 * ((9.11048 : ℝ) / x) ^ 2 := by
        field_simp [hxpos.ne']; try ring
      have h4 := mul_le_mul_of_nonneg_left hv2 (by norm_num : (0:ℝ) ≤ 0.3); linarith only [h1, h2, h3, h4]
    have hterm3 : t ^ 2 / 2 ≤ (0.11 : ℝ) / x := by
      have htle : t ≤ (1.79177 : ℝ) / x := (by dsimp only [t]; exact div_le_div_of_nonneg_right hlog6hi hxpos.le); have ht2 : t ^ 2 ≤ ((1.79177 : ℝ) / x) ^ 2 := pow_le_pow_left₀ ht0 htle 2
      have hx2 : ((1.79177 : ℝ) / x) ^ 2 ≤ (0.22 : ℝ) / x := by
        rw [div_pow, div_le_div_iff₀ (by positivity : (0:ℝ) < x ^ 2) hxpos]; have h1 : (1.79177 : ℝ) ^ 2 ≤ 0.22 * (15.60727002 : ℝ) := (by norm_num); have h4 : (15.60727002 : ℝ) ≤ x := le_trans hl0lo hx
        have h3 : (1.79177 : ℝ) ^ 2 ≤ 0.22 * x := by
          have h5 : (0.22 : ℝ) * 15.60727002 ≤ 0.22 * x := mul_le_mul_of_nonneg_left h4 (by norm_num); linarith only [h1, h5]
        nlinarith only [h3, hxpos]
      have hA : ((1.79177 : ℝ) / x) ^ 2 / 2 ≤ (0.22 : ℝ) / x / 2 := div_le_div_of_nonneg_right hx2 (by norm_num : (0:ℝ) ≤ 2); have hAeq : (0.22 : ℝ) / x / 2 = 0.11 / x := (by field_simp; ring); have hB : t ^ 2 / 2 ≤ ((1.79177 : ℝ) / x) ^ 2 / 2 := div_le_div_of_nonneg_right ht2 (by norm_num : (0:ℝ) ≤ 2); linarith only [hA, hAeq, hB]
    have hcomb : (17 : ℝ) / x ≤ 1.5 * (v + t) + 0.3 * v ^ 2 - t ^ 2 / 2 := by
      have hnum : (17 : ℝ) ≤ 1.5 * (9.11048 + 1.79175) + 1.4 - 0.11 := (by norm_num); have hA : (17 : ℝ) / x ≤ (1.5 * (9.11048 + 1.79175) + 1.4 - 0.11) / x := div_le_div_of_nonneg_right hnum hxpos.le; have hB : (1.5 * (9.11048 + 1.79175) + 1.4 - 0.11) / x = (1.5 * (9.11048 + 1.79175) / x) + 1.4 / x - 0.11 / x := by ring
      have hsum : 1.5 * (9.11048 + 1.79175) / x + 1.4 / x ≤ 1.5 * (v + t) + 0.3 * v ^ 2 := by
        linarith only [hterm1, hterm2]
      have hgoal' : (17 : ℝ) / x ≤ 1.5 * (v + t) + 0.3 * v ^ 2 - 0.11 / x := by
        linarith only [hA, hB, hsum]
      linarith only [hgoal', hterm3]
    linarith only [hcomb, hH]
  have hN2b : ∀ x, l0 ≤ x → x ≤ 17 → T2b x * L2b x ≤ -(((9 : ℝ) / 2500) / x) := by
    intro x hx hx17
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have hLle : L2b x ≤ -(1 / 2) := hL2b_le x hx
    have hC2b : (2.17 : ℝ) ≤ C2b := by
      dsimp only [C2b]; have hk2lb : (1.93768 : ℝ) ≤ k2 := by dsimp only [k2]; norm_num
      have hs6 : (2.449489 : ℝ) ≤ Real.sqrt 6 := by
        apply rat_le_sqrt_m_z7m4 (by norm_num); norm_num
      have hsqS : (34.9963 : ℝ) ≤ Real.sqrt (500 * Real.sqrt 6) := by
        apply rat_le_sqrt_m_z7m4 (by norm_num)
        have h500 : (500 : ℝ) * 2.449489 ≤ 500 * Real.sqrt 6 := mul_le_mul_of_nonneg_left hs6 (by norm_num); have hnum : (34.9963 : ℝ) ^ 2 ≤ 500 * 2.449489 := (by norm_num); linarith only [h500, hnum]
      have hs3 : Real.sqrt 3 ≤ (1.732051 : ℝ) := by
        apply sqrt_le_rat_m_z7m4 (by norm_num); norm_num
      have h3half : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 * 1.732051 := by
        rw [rpow_three_halves_eq_mul_sqrt_m_z7m4 (by norm_num : (0:ℝ) ≤ 3)]; have := mul_le_mul_of_nonneg_left hs3 (by norm_num : (0:ℝ) ≤ 3); linarith only [this]
      have hdenpos : 0 < 6 * (3 : ℝ) ^ ((3 : ℝ) / 2) := (by positivity); rw [le_div_iff₀ hdenpos]; have h1 := mul_le_mul hk2lb hsqS (by norm_num) (by norm_num : (0:ℝ) ≤ 1.93768); have h2 : (2.17 : ℝ) * (6 * (3 * 1.732051)) ≤ (1.93768 : ℝ) * 34.9963 := (by norm_num); have hdenle : 6 * (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 * (3 * 1.732051) := (by linarith only [h3half]); have h3 := mul_le_mul_of_nonneg_left hdenle (by norm_num : (0:ℝ) ≤ 2.17); linarith only [h1, h2, h3]
    have hexpge : (1 / 5000 : ℝ) ≤ Real.exp (-x / 2) := by
      have h1 : (-8.5 : ℝ) ≤ -x / 2 := (by linarith only [hx17]); have h2 : Real.exp (-8.5) ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr h1; have h3 : Real.exp (-8.5) = 1 / Real.exp 8.5 := (by rw [Real.exp_neg, one_div]); have h4 : Real.exp (8.5 : ℝ) ≤ 5000 := exp85_le_5000_m_z7m4; have hpos : (0 : ℝ) < Real.exp 8.5 := Real.exp_pos _
      have h5 : (1 / 5000 : ℝ) ≤ 1 / Real.exp 8.5 := by
        rw [le_div_iff₀ hpos]; linarith only [h4]
      linarith only [h2, h3, h5]
    have hsqrtu : (1 : ℝ) ≤ 1 / Real.sqrt (u x) := by
      have hs : 0 < Real.sqrt (u x) := Real.sqrt_pos.mpr hu_pos
      have hle1 : Real.sqrt (u x) ≤ 1 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hu_le1 x hx]⟩
      rw [le_div_iff₀ hs]; linarith only [hle1]
    have hH2b_low : (17 : ℝ) / x ≤ H2b x := hH2b_lower x hx hx17
    have hT2b_ge : (0.0073 : ℝ) / x ≤ T2b x := by
      dsimp only [T2b]; have hprod1 : (2.17 : ℝ) * (1 / 5000 : ℝ) ≤ C2b * Real.exp (-x / 2) := mul_le_mul hC2b hexpge (by norm_num) (by linarith only [hC2b]); have hprod2 : (2.17 : ℝ) * (1 / 5000 : ℝ) * 1 ≤ C2b * Real.exp (-x / 2) * (1 / Real.sqrt (u x)) := mul_le_mul hprod1 hsqrtu (by norm_num) (by positivity); have hprod3 : (2.17 : ℝ) * (1 / 5000 : ℝ) * 1 * ((17 : ℝ) / x) ≤ C2b * Real.exp (-x / 2) * (1 / Real.sqrt (u x)) * H2b x := mul_le_mul hprod2 hH2b_low (by positivity) (by positivity)
      have hrew : (2.17 : ℝ) * (1 / 5000 : ℝ) * 1 * ((17 : ℝ) / x) = (0.007378 : ℝ) / x := by
        field_simp; norm_num
      rw [hrew] at hprod3
      have hnum : (0.0073 : ℝ) / x ≤ (0.007378 : ℝ) / x := by
        gcongr; norm_num
      have hrew2 : C2b * Real.exp (-x / 2) * (1 / Real.sqrt (u x)) * H2b x = C2b * (Real.exp (-x / 2) / Real.sqrt (u x)) * H2b x := by
        ring
      linarith only [hprod3, hnum, hrew2]
    have hT2bpos : 0 < T2b x := by
      dsimp only [T2b]; have h1 : 0 < C2b := by linarith only [hC2b]
      have h2 : 0 < Real.exp (-x / 2) / Real.sqrt (u x) := by
        have hs : 0 < Real.sqrt (u x) := Real.sqrt_pos.mpr hu_pos; positivity
      exact mul_pos (mul_pos h1 h2) hH2bpos
    have hstep1 : T2b x * L2b x ≤ T2b x * (-(1 / 2)) := mul_le_mul_of_nonneg_left hLle hT2bpos.le
    have hstep2 : T2b x * (-(1 / 2)) ≤ -(((9 : ℝ) / 2500) / x) := by
      have h1 : ((9 : ℝ) / 2500) / x ≤ ((0.0073 : ℝ) / x) * (1 / 2) := by
        rw [show ((0.0073 : ℝ) / x) * (1 / 2) = ((73 : ℝ) / 20000) / x by field_simp; ring]; exact div_le_div_of_nonneg_right (by norm_num) hxpos.le
      have h2 : ((0.0073 : ℝ) / x) * (1 / 2) ≤ T2b x * (1 / 2) := mul_le_mul_of_nonneg_right hT2b_ge (by norm_num); have h3 : ((9 : ℝ) / 2500) / x ≤ T2b x / 2 := (by linarith only [h1, h2]); have hrew : T2b x * (-(1 / 2)) = -(T2b x / 2) := (by ring); rw [hrew]; linarith only [h3]
    linarith only [hstep1, hstep2]
  have hN2b_zero : ∀ x, l0 ≤ x → T2b x * L2b x ≤ 0 := by
    intro x hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have hTpos : 0 < T2b x := by
      dsimp only [T2b]
      have h1 : 0 < C2b := by
        dsimp only [C2b]; have hk2p : 0 < k2 := (by dsimp only [k2]; norm_num); have hS : 0 < Real.sqrt (500 * Real.sqrt 6) := (by positivity); have hden : 0 < 6 * (3 : ℝ) ^ ((3 : ℝ) / 2) := (by positivity); positivity
      have h2 : 0 < Real.exp (-x / 2) / Real.sqrt (u x) := by
        have hs : 0 < Real.sqrt (u x) := Real.sqrt_pos.mpr hu_pos; positivity
      exact mul_pos (mul_pos h1 h2) hH2bpos
    have h1 : T2b x * L2b x ≤ T2b x * (-(1 / 2)) := mul_le_mul_of_nonneg_left (hL2b_le x hx) hTpos.le; have h2 : T2b x * (-(1 / 2)) ≤ 0 := (by nlinarith only [hTpos]); linarith only [h1, h2]
  have hN3 : ∀ x, l0 ≤ x → T3 x * L3 x ≤ -(0.417 / x ^ 2 + 1.954 / x ^ ((5 : ℝ) / 2) + 0.684 / x ^ 3) := by
    intro x hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have hnpos : 0 < x - Real.log 3 := (by linarith only [hlog3x]); have hk2pos : 0 < k2 := (by dsimp only [k2]; norm_num); have hspos : 0 < Real.sqrt (x - Real.log 3) := Real.sqrt_pos.mpr hnpos; have hsxpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos; have hu9999 : (0.9999 : ℝ) ≤ u x := hu_ge9999 x hx; have hu1 : u x ≤ 1 := hu_le1 x hx
    have hSpos : 0 < Sfun x := by
      dsimp only [Sfun]; have hi : 0 < 1 / Real.sqrt (x - Real.log 3) := (by positivity); linarith only [hspos, hi]
    have hAu_pos : 0 < Au x := by
      dsimp only [Au]; exact div_pos hk2pos (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2 * u x))
    have hH3pos : 0 < H3 x := by
      dsimp only [H3]; exact add_pos (mul_pos hAu_pos hSpos) (by norm_num)
    have hform : T3 x * L3 x = (1 / (3 * x ^ ((3 : ℝ) / 2))) * (AuD x * Sfun x + Au x * SD x - (3 / (2 * x)) * (Au x * Sfun x + 3.9086)) := by
      dsimp only [T3, L3, H3, Au, Sfun]
      have hH3ne : (k2 / Real.sqrt (2 * u x)) * (Real.sqrt (x - Real.log 3) + 1 / Real.sqrt (x - Real.log 3)) + 3.9086 ≠ 0 := by
        simpa only [H3, Au, Sfun] using (ne_of_gt hH3pos)
      have h2upos : Real.sqrt (2 * u x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * u x)).ne'; field_simp [hH3ne, hxpos.ne', hsxpos.ne', hspos.ne', h2upos]
    have hAu_low : (1.37 : ℝ) ≤ Au x := by
      dsimp only [Au]; have hdenpos : 0 < Real.sqrt (2 * u x) := Real.sqrt_pos.mpr (by positivity); rw [le_div_iff₀ hdenpos]; have hsqrtle : Real.sqrt (2 * u x) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith only [hu1])
      have hs2hi : Real.sqrt 2 ≤ (1.414214 : ℝ) := by
        apply sqrt_le_rat_m_z7m4 (by norm_num); norm_num
      have hk2lb : (1.93768 : ℝ) ≤ k2 := (by dsimp only [k2]; norm_num); have h1 : (1.37 : ℝ) * Real.sqrt (2 * u x) ≤ 1.37 * 1.414214 := mul_le_mul_of_nonneg_left (le_trans hsqrtle hs2hi) (by norm_num); have h2 : (1.37 : ℝ) * 1.414214 ≤ 1.93768 := (by norm_num); linarith only [h1, h2, hk2lb]
    have hAu_hi : Au x ≤ (1.371 : ℝ) := by
      dsimp only [Au]; have hdenpos : 0 < Real.sqrt (2 * u x) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_ge : (1.414 : ℝ) ≤ Real.sqrt (2 * u x) := by
        apply rat_le_sqrt_m_z7m4 (by norm_num)
        have hsq : (1.414 : ℝ) ^ 2 ≤ 2 * (0.9999 : ℝ) := (by norm_num); linarith only [hsq, hu9999]
      rw [div_le_iff₀ hdenpos]; have hk2ub : k2 ≤ (1.93768 : ℝ) := le_of_eq (by dsimp only [k2]); have h1 : (1.93768 : ℝ) ≤ 1.371 * 1.414 := (by norm_num); have h2 : (1.371 : ℝ) * 1.414 ≤ 1.371 * Real.sqrt (2 * u x) := mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num); linarith only [hk2ub, h1, h2]
    have huDpos : 0 < uD x := by dsimp only [uD]; positivity
    have hAuD_le : AuD x ≤ 0 := by
      dsimp only [AuD]; have hf : 0 < uD x / (2 * u x) := div_pos huDpos (by positivity); exact mul_nonpos_of_nonneg_of_nonpos hAu_pos.le (by linarith only [hf])
    have hAuD_S_le : AuD x * Sfun x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hAuD_le hSpos.le
    have hn_ge : (0.917764 : ℝ) * x ≤ x - Real.log 3 := by
      have h1 : (1.098612289 : ℝ) ≤ (0.082236 : ℝ) * x := by
        have h2 : (1.098612289 : ℝ) ≤ 0.082236 * 15.60727002 := (by norm_num); nlinarith only [hl0lo, h2, hx]
      linarith only [h1, hL3hi, hx]
    have hsqrtn_low : (0.958 : ℝ) * Real.sqrt x ≤ Real.sqrt (x - Real.log 3) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hxpos.le]; have hcoef : (0.958 : ℝ) ^ 2 = 0.917764 := (by norm_num); rw [hcoef]; exact hn_ge
    have hSD_le : SD x ≤ (1 / 1.916 : ℝ) * (1 / Real.sqrt x) := by
      dsimp only [SD]; have hnonneg : 0 ≤ 1 / (2 * (x - Real.log 3) * Real.sqrt (x - Real.log 3)) := (by positivity); have h1 : SD x ≤ 1 / (2 * Real.sqrt (x - Real.log 3)) := by linarith only [hnonneg]
      have h2 : 1 / (2 * Real.sqrt (x - Real.log 3)) ≤ 1 / ((0.958 : ℝ) * (2 * Real.sqrt x)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [hsqrtn_low, hxpos]
      have h3 : (1 : ℝ) / ((0.958 : ℝ) * (2 * Real.sqrt x)) = (1 / 1.916 : ℝ) * (1 / Real.sqrt x) := by
        field_simp; ring
      linarith only [h1, h2, h3]
    have hAuSD_ub : Au x * SD x ≤ (0.716 : ℝ) * (1 / Real.sqrt x) := by
      by_cases hsd : 0 ≤ SD x
      · have h := mul_le_mul hAu_hi hSD_le hsd (by norm_num : (0:ℝ) ≤ 1.371)
        have hle2 : (1.371 : ℝ) * ((1 / 1.916 : ℝ) * (1 / Real.sqrt x)) ≤ 0.716 * (1 / Real.sqrt x) := by
          have h1 : (1.371 : ℝ) * (1 / 1.916) ≤ 0.716 := (by norm_num); have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1 / Real.sqrt x); have heq : (1.371 : ℝ) * ((1 / 1.916 : ℝ) * (1 / Real.sqrt x)) = (1.371 * (1 / 1.916)) * (1 / Real.sqrt x) := (by ring); linarith only [h2, heq]
        linarith only [h, hle2]
      · have hle0 : SD x ≤ 0 := le_of_lt (not_le.mp hsd)
        have hnonpos : Au x * SD x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAu_pos.le hle0; have hrhs : 0 ≤ (0.716 : ℝ) * (1 / Real.sqrt x) := (by positivity); linarith only [hnonpos, hrhs]
    have hS_low : (0.958 : ℝ) * Real.sqrt x + 1 / Real.sqrt x ≤ Sfun x := by
      dsimp only [Sfun]
      have h1 : 1 / Real.sqrt x ≤ 1 / Real.sqrt (x - Real.log 3) := by
        apply one_div_le_one_div_of_le hspos
        apply Real.sqrt_le_sqrt
        linarith only [hL3lo]
      linarith only [h1, hsqrtn_low]
    have hH3_low : 1.37 * ((0.958 : ℝ) * Real.sqrt x + 1 / Real.sqrt x) + 3.9086 ≤ H3 x := by
      dsimp only [H3]; have hSnonneg : 0 ≤ (0.958 : ℝ) * Real.sqrt x + 1 / Real.sqrt x := (by positivity); have hmul := mul_le_mul hAu_low hS_low hSnonneg hAu_pos.le; linarith only [hmul]
    have hterm2 : -(3 / (2 * x)) * (Au x * Sfun x + 3.9086) ≤ -(3 / (2 * x)) * (1.37 * ((0.958 : ℝ) * Real.sqrt x + 1 / Real.sqrt x) + 3.9086) := by
      have hneg : -(3 / (2 * x)) ≤ 0 := by
        have : 0 < 3 / (2 * x) := (by positivity); linarith only [this]
      exact mul_le_mul_of_nonpos_left hH3_low hneg
    have hbracket : AuD x * Sfun x + Au x * SD x - (3 / (2 * x)) * (Au x * Sfun x + 3.9086) ≤ -(1.25269 : ℝ) * (1 / Real.sqrt x) - (2.055 : ℝ) * (1 / (x * Real.sqrt x)) - 5.8629 * (1 / x) := by
      have h1 : -(3 / (2 * x)) * (1.37 * ((0.958 : ℝ) * Real.sqrt x + 1 / Real.sqrt x) + 3.9086) = -(3 * 1.37 * 0.958 / 2) * (1 / Real.sqrt x) - (3 * 1.37 / 2) * (1 / (x * Real.sqrt x)) - (3 * 3.9086 / 2) * (1 / x) := by
        field_simp [hxpos.ne', hsxpos.ne']; rw [Real.sq_sqrt hxpos.le]; ring
      linarith only [hAuD_S_le, hAuSD_ub, hterm2, h1]
    have hfacpos : 0 < 1 / (3 * x ^ ((3 : ℝ) / 2)) := (by positivity); have hmul := mul_le_mul_of_nonneg_left hbracket hfacpos.le; have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := rpow_three_halves_eq_mul_sqrt_m_z7m4 hxpos.le
    have hx52 : x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
      rw [show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hxpos, Real.rpow_one, hx32]; ring
    have hx3p : x ^ 3 = x ^ 2 * x := by ring
    have hcalc : (1 / (3 * x ^ ((3 : ℝ) / 2))) * (-(1.25269 : ℝ) * (1 / Real.sqrt x) - (2.055 : ℝ) * (1 / (x * Real.sqrt x)) - 5.8629 * (1 / x)) ≤ -(0.417 / x ^ 2 + 1.954 / x ^ ((5 : ℝ) / 2) + 0.684 / x ^ 3) := by
      rw [hx32, hx52, hx3p]; field_simp [hxpos.ne', hsxpos.ne']; ring_nf; nlinarith only [hxpos, hsxpos, Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x]
    linarith only [hform, hmul, hcalc]
  have hN4 : ∀ x, l0 ≤ x → T4 x * L4 x ≤ -(0.083 / x ^ ((5 : ℝ) / 2)) := by
    intro x hx
    obtain ⟨hxpos, hmpos, hgpos, hfra_pos, hApos, hBpos, hu_pos, hH2apos, hH2bpos, hcRx, hlog3x, hqpos⟩ := hcommon x (by linarith only [hl0lo, hx])
    have hglo : (2.62577 : ℝ) ≤ g x := hgge x hx; have hmrelx : (0.885 : ℝ) * x ≤ m x := hmrel x hx
    have hfra_ge : (5.63 : ℝ) ≤ fra x := by
      dsimp only [fra]; have hkpos : 0 < k := (by dsimp only [k]; norm_num); have hglopos : 0 < (2.62577 : ℝ) := by norm_num
      have hmono : E * (2.62577 : ℝ) + k / (2.62577 : ℝ) ≤ E * g x + k / g x := by
        have hmul : (g x - (2.62577 : ℝ)) * (E - k / (g x * (2.62577 : ℝ))) ≥ 0 := by
          have hkgle : k / (g x * (2.62577 : ℝ)) ≤ k / ((2.62577 : ℝ) ^ 2) := by
            apply div_le_div_of_nonneg_left hkpos.le (by positivity)
            nlinarith only [hglopos, hglo]
          have hnum : k / ((2.62577 : ℝ) ^ 2) ≤ E := by
            have hk : (2.50637 : ℝ) ≤ (2.62577 : ℝ) ^ 2 * 1.78106 := (by norm_num); have hk2 : k / ((2.62577 : ℝ) ^ 2) ≤ (2.50637 : ℝ) / ((2.62577 : ℝ) ^ 2) := div_le_div_of_nonneg_right (by dsimp only [k]; norm_num) (by norm_num); nlinarith only [hk, hk2, hE_lo]
          have hfactor : E - k / (g x * (2.62577 : ℝ)) ≥ 0 := (by linarith only [hkgle, hnum]); exact mul_nonneg (by linarith only [hglo]) hfactor
        have hfield : (g x - (2.62577 : ℝ)) * (E - k / (g x * (2.62577 : ℝ))) = E * g x + k / g x - (E * (2.62577 : ℝ) + k / (2.62577 : ℝ)) := by
          field_simp [hgpos.ne', (by norm_num : (2.62577 : ℝ) ≠ 0)]; ring
        linarith only [hmul, hfield]
      have hbase2 : (1.78106 : ℝ) * 2.62577 ≤ E * (2.62577 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hE_lo (by norm_num : (0:ℝ) ≤ 2.62577); linarith only [this]
      have hbase3 : (2.50637 : ℝ) / (2.62577 : ℝ) ≤ k / (2.62577 : ℝ) := by
        apply div_le_div_of_nonneg_right (by dsimp only [k]; norm_num) (by norm_num)
      have hbs : (5.63 : ℝ) ≤ (1.78106 : ℝ) * 2.62577 + 2.50637 / 2.62577 := (by norm_num); linarith only [hmono, hbase2, hbase3, hbs]
    have hsqrtFra_ge : (2.372 : ℝ) ≤ Real.sqrt (fra x) := by
      apply rat_le_sqrt_m_z7m4 (by norm_num)
      have hsq : (2.372 : ℝ) ^ 2 ≤ (5.63 : ℝ) := (by norm_num); linarith only [hsq, hfra_ge]
    have hsqrtR_ge : (2.879 : ℝ) ≤ Real.sqrt ((x + c9) / c7) := by
      apply rat_le_sqrt_m_z7m4 (by norm_num)
      have hsq : (2.879 : ℝ) ^ 2 ≤ (x + c9) / c7 := by
        have hle : (2.879 : ℝ) ^ 2 * c7 ≤ x + c9 := by
          have h1 : (2.879 : ℝ) ^ 2 * c7 ≤ 2.879 ^ 2 * 2.98082926 := mul_le_mul_of_nonneg_left hc7hi (by norm_num); have h2 : (24.71775 : ℝ) ≤ x + c9 := (by linarith only [hl0lo, hc9lo, hx]); have h3 : (2.879 : ℝ) ^ 2 * 2.98082926 ≤ 24.71775 := h2879_z7m4; linarith only [h1, h2, h3]
        rw [le_div_iff₀ hc7pos]; linarith only [hle]
      linarith only [hsq]
    have hc4lo : (0.015 : ℝ) ≤ C4 := by
      dsimp only [C4]; have hk2lb : (1.93768 : ℝ) ≤ k2 := by dsimp only [k2]; norm_num
      have hs2 : (1.414213 : ℝ) ≤ Real.sqrt 2 := by
        apply rat_le_sqrt_m_z7m4 (by norm_num); norm_num
      have hsS : Real.sqrt (500 * Real.sqrt 6) ≤ (34.99636 : ℝ) := by
        apply sqrt_le_rat_m_z7m4 (by norm_num)
        have hs6 : Real.sqrt 6 ≤ (2.449490 : ℝ) := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        have h500 : 500 * Real.sqrt 6 ≤ 500 * 2.449490 := mul_le_mul_of_nonneg_left hs6 (by norm_num); have hnum : 500 * 2.449490 ≤ (34.99636 : ℝ) ^ 2 := (by norm_num); linarith only [h500, hnum]
      have hs3 : Real.sqrt 3 ≤ (1.732051 : ℝ) := by
        apply sqrt_le_rat_m_z7m4 (by norm_num); norm_num
      have h3half : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 * 1.732051 := by
        rw [rpow_three_halves_eq_mul_sqrt_m_z7m4 (by norm_num : (0:ℝ) ≤ 3)]; have := mul_le_mul_of_nonneg_left hs3 (by norm_num : (0:ℝ) ≤ 3); linarith only [this]
      have hdenpos : 0 < Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2) := (by positivity); rw [le_div_iff₀ hdenpos]; have hnumlow : (1.93768 : ℝ) * 1.414213 ≤ k2 * Real.sqrt 2 := mul_le_mul hk2lb hs2 (by norm_num) (by norm_num); have hdenup : Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ (34.99636 : ℝ) * (3 * 1.732051) := mul_le_mul hsS h3half (by positivity) (by norm_num); have hgoalnum : (0.015 : ℝ) * ((34.99636 : ℝ) * (3 * 1.732051)) ≤ (1.93768 : ℝ) * 1.414213 := (by norm_num); have h1 := mul_le_mul_of_nonneg_left hdenup (by norm_num : (0:ℝ) ≤ 0.015); have h2 := mul_le_mul_of_nonneg_left hnumlow (by norm_num : (0:ℝ) ≤ 1.0); linarith only [h1, h2, hgoalnum]
    have hT4_low : (0.102 : ℝ) / x ^ ((3 : ℝ) / 2) ≤ T4 x := by
      dsimp only [T4]; have hstep1 : (0.015 : ℝ) * 2.372 ≤ C4 * Real.sqrt (fra x) := mul_le_mul hc4lo hsqrtFra_ge (by norm_num) (le_trans (by norm_num : (0:ℝ) ≤ 0.015) hc4lo); have hstep2 : ((0.015 : ℝ) * 2.372) * 2.879 ≤ C4 * Real.sqrt (fra x) * Real.sqrt ((x + c9) / c7) := mul_le_mul hstep1 hsqrtR_ge (by norm_num) (by positivity); have hconst : (0.102 : ℝ) ≤ (0.015 * 2.372) * 2.879 := by norm_num
      have hnum : (0.102 : ℝ) ≤ C4 * Real.sqrt (fra x) * Real.sqrt ((x + c9) / c7) := by
        linarith only [hstep2, hconst]
      have hxpowpos : 0 < x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hxpos _; have := div_le_div_of_nonneg_right hnum hxpowpos.le; simpa [div_eq_mul_inv, mul_comm] using this
    have hfrac_le : fraD x / fra x ≤ (0.36 : ℝ) / x := by
      have h1 : fraD x ≤ E / m x := by
        dsimp only [fraD]; have hkg : 0 ≤ k / (m x * (g x) ^ 2) := (by positivity); linarith only [hkg]
      have h2 : E / m x ≤ (1.7811 : ℝ) / ((0.885 : ℝ) * x) := by
        rw [div_le_div_iff₀ hmpos (by positivity : (0:ℝ) < 0.885 * x)]; have hEhi' : E ≤ (1.7811 : ℝ) := (by linarith only [hE_hi]); have h1' : E * (0.885 * x) ≤ 1.7811 * (0.885 * x) := mul_le_mul_of_nonneg_right hEhi' (by positivity); have h2' : (1.7811 : ℝ) * (0.885 * x) ≤ 1.7811 * m x := mul_le_mul_of_nonneg_left hmrelx (by norm_num); linarith only [h1', h2']
      have h4 : fraD x / fra x ≤ (E / m x) / fra x := div_le_div_of_nonneg_right h1 hfra_pos.le
      have h5 : (E / m x) / fra x ≤ (0.36 : ℝ) / x := by
        have ha0 : 0 ≤ E / m x := (by positivity); have hA0 : 0 ≤ (1.7811 : ℝ) / ((0.885 : ℝ) * x) := (by positivity); have hb0 : 0 < fra x := hfra_pos; have hB0 : 0 < (5.63 : ℝ) := (by norm_num); have hdiv := div_le_div_of_bounds_z7m4 (a := E / m x) (b := fra x) (A := (1.7811 : ℝ) / ((0.885 : ℝ) * x)) (B := 5.63) ha0 hA0 hb0 hB0 h2 hfra_ge; have hrew : ((1.7811 : ℝ) / ((0.885 : ℝ) * x)) / 5.63 = (1.7811 / (0.885 * 5.63)) / x := (by field_simp); have hle : (1.7811 : ℝ) / (0.885 * 5.63) ≤ 0.36 := by norm_num
        calc (E / m x) / fra x ≤ ((1.7811 : ℝ) / ((0.885 : ℝ) * x)) / 5.63 := hdiv
          _ = (1.7811 / (0.885 * 5.63)) / x := hrew
          _ ≤ 0.36 / x := div_le_div_of_nonneg_right hle hxpos.le
      linarith only [h4, h5]
    have hL4_le : L4 x ≤ -(0.82 / x) := by
      dsimp only [L4]
      have h1 : 1 / (2 * (x + c9)) ≤ (0.5 : ℝ) / x := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * (x + c9)) hxpos]; nlinarith only [hxpos, hc9pos]
      have h2 : fraD x / (2 * fra x) ≤ (0.18 : ℝ) / x := by
        have h := div_le_div_of_nonneg_right hfrac_le (by norm_num : (0:ℝ) ≤ 2); have hrew2 : fraD x / (2 * fra x) = fraD x / fra x / 2 := (by field_simp); have hrew : (0.36 : ℝ) / x / 2 = 0.18 / x := (by field_simp; ring); linarith only [h, hrew, hrew2]
      have h3 : (0.18 : ℝ) / x + (0.5 : ℝ) / x - (3 : ℝ) / (2 * x) = -((0.82 : ℝ) / x) := by
        field_simp; ring
      have hsum := add_le_add h2 h1; have hsub := sub_le_sub_right hsum (3 / (2 * x)); exact le_trans hsub (le_of_eq h3)
    have hT4_le : T4 x * L4 x ≤ -((0.102 : ℝ) / x ^ ((3 : ℝ) / 2) * (0.82 / x)) := by
      have hA_nonneg : (0 : ℝ) ≤ 0.102 / x ^ ((3 : ℝ) / 2) := by positivity
      have hL4neg : L4 x ≤ 0 := by
        have hpos : 0 ≤ (0.82 : ℝ) / x := (by positivity); linarith only [hL4_le, hpos]
      have h1 : T4 x * L4 x ≤ (0.102 / x ^ ((3 : ℝ) / 2)) * L4 x := mul_le_mul_of_nonpos_right hT4_low hL4neg; have h2 : (0.102 / x ^ ((3 : ℝ) / 2)) * L4 x ≤ (0.102 / x ^ ((3 : ℝ) / 2)) * (-(0.82 / x)) := mul_le_mul_of_nonneg_left hL4_le hA_nonneg; have hrew : (0.102 : ℝ) / x ^ ((3 : ℝ) / 2) * (-(0.82 / x)) = -((0.102 : ℝ) / x ^ ((3 : ℝ) / 2) * (0.82 / x)) := (by ring); linarith only [h1, h2, hrew]
    have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := rpow_three_halves_eq_mul_sqrt_m_z7m4 hxpos.le
    have hx52 : x ^ ((5 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) * x := by
      rw [show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hxpos, Real.rpow_one]
    have hcalc : (0.102 : ℝ) / x ^ ((3 : ℝ) / 2) * (0.82 / x) = (0.08364 : ℝ) / x ^ ((5 : ℝ) / 2) := by
      rw [hx52, hx32]; field_simp [hxpos.ne', (Real.sqrt_pos.mpr hxpos).ne']; ring
    have hle : -((0.102 : ℝ) / x ^ ((3 : ℝ) / 2) * (0.82 / x)) ≤ -(0.083 / x ^ ((5 : ℝ) / 2)) := by
      rw [hcalc]; have hxp : 0 < x ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hxpos _; have hle' : (0.083 : ℝ) / x ^ ((5 : ℝ) / 2) ≤ (0.08364 : ℝ) / x ^ ((5 : ℝ) / 2) := div_le_div_of_nonneg_right (by norm_num) hxp.le; linarith only [hle']
    exact le_trans hT4_le hle
  have g_bounds_gen : ∀ (x a bb m0 Lm0lo Lm0hi : ℝ), 0 < a → a ≤ m x → m x ≤ bb → 0 < m0 → Lm0lo ≤ Real.log m0 → Real.log m0 ≤ Lm0hi → Lm0lo + 1 - m0 / a ≤ g x ∧ g x ≤ Lm0hi + bb / m0 - 1 := by
    intro x a bb m0 Lm0lo Lm0hi ha0 ham hmb hm0 hlo hhi; have hmpos : 0 < m x := lt_of_lt_of_le ha0 ham
    have hlog_lo : Lm0lo + 1 - m0 / m x ≤ Real.log (m x) := by
      have h := log_ge_tangent_shift_m_z7m4 hm0 hmpos; linarith only [h, hlo]
    have hdiv : m0 / m x ≤ m0 / a := by
      rw [div_le_div_iff₀ hmpos ha0]; have h := mul_le_mul_of_nonneg_left ham hm0.le; linarith only [h]
    have hglo' : Lm0lo + 1 - m0 / a ≤ Real.log (m x) := (by linarith only [hlog_lo, hdiv]); have hup : Real.log (m x) ≤ Real.log m0 + (m x - m0) / m0 := log_tangent_upper_m_z7m4 hm0 hmpos
    have h1 : (m x - m0) / m0 ≤ bb / m0 - 1 := by
      rw [div_le_iff₀ hm0]; have h := hmb; have hden : m0 ≠ 0 := hm0.ne'; field_simp [hden]; linarith only [hmb, hm0]
    have hghi' : Real.log (m x) ≤ Lm0hi + bb / m0 - 1 := by linarith only [hup, h1, hhi]
    constructor
    · dsimp only [g]; linarith only [hglo']
    · dsimp only [g]; linarith only [hghi']
  have q_bounds_gen : ∀ (x P Q LPlo LPhi LQlo rlo rhi : ℝ), 0 < P → P < Q → LPlo ≤ Real.log P → Real.log P ≤ LPhi → LQlo ≤ Real.log Q → LPhi < LQlo → rlo ≤ (x - cR) / c7 → (x - cR) / c7 ≤ rhi → 0 < rlo → P ≤ rlo → rhi ≤ Q → LPlo + ((LQlo - LPhi) / (Q - P)) * (rlo - P) ≤ q x ∧ q x ≤ LPhi + (rhi - P) / P := by
    intro x P Q LPlo LPhi LQlo rlo rhi hP0 hPQ hLPlo hLPhi hLQlo hLlt hrlo hrhhi hrlopos hPrlo hQrhi; have hPr : P ≤ (x - cR) / c7 := le_trans hPrlo hrlo; have hrQ : (x - cR) / c7 ≤ Q := le_trans hrhhi hQrhi; have hrpos : 0 < (x - cR) / c7 := lt_of_lt_of_le hrlopos hrlo; have hup := log_tangent_upper_m_z7m4 hP0 hrpos; have hlow := log_chord_lower_m_z7m4 (a := P) (b := Q) hP0 hPr hrQ hPQ
    constructor
    · have hqdef : q x = Real.log ((x - cR) / c7) := rfl
      rw [hqdef]; have hQP : 0 ≤ Q - P := (by linarith only [hPQ]); have hslope : (LQlo - LPhi) / (Q - P) ≤ (Real.log Q - Real.log P) / (Q - P) := div_le_div_of_nonneg_right (by linarith only [hLQlo, hLPhi]) hQP; have hrP : rlo - P ≤ (x - cR) / c7 - P := (by linarith only [hrlo]); have hrP0 : 0 ≤ rlo - P := (by linarith only [hPrlo]); have hstep : ((LQlo - LPhi) / (Q - P)) * (rlo - P) ≤ ((Real.log Q - Real.log P) / (Q - P)) * ((x - cR) / c7 - P) := mul_le_mul hslope hrP hrP0 (div_nonneg (by linarith only [hLQlo, hLPhi, hLlt]) hQP)
      have hchord' : Real.log P + ((Real.log Q - Real.log P) / (Q - P)) * ((x - cR) / c7 - P) ≤ Real.log ((x - cR) / c7) := by
        have heq : (Real.log Q - Real.log P) * ((x - cR) / c7 - P) / (Q - P) = ((Real.log Q - Real.log P) / (Q - P)) * ((x - cR) / c7 - P) := (by ring); rw [← heq]; exact hlow
      linarith only [hstep, hchord', hLPlo]
    · have hqdef : q x = Real.log ((x - cR) / c7) := rfl
      rw [hqdef]; have h1 : ((x - cR) / c7 - P) / P ≤ (rhi - P) / P := div_le_div_of_nonneg_right (by linarith only [hrhhi]) hP0.le; linarith only [hup, h1, hLPhi]
  exact F_norm_tail_z7m4 hFG hL2lo hL2hi hL3lo hL3hi hL5lo hL5hi hE_lo hE_hi hl0lo hl0hi hlog6lo hlog6hi hcAlo hcAhi hcBlo hcBhi hcRlo hcRhi hc7lo hc7hi hc8lo hc9lo hc7pos hbpos hc8pos hc9pos hl0pos hexpl0 hcQhi hcommon hDeriv hDerivWithin hCont hc9hi hgge hmge hmrel hu_ge9999 hu_le1 hN2a hL2b_le hsqrt_add_ge hsqrt_sub_le hH2b_lower hN2b hN2b_zero hN3 hN4 g_bounds_gen q_bounds_gen
private lemma N_eq_E_z7m4 {l : ℝ} (hl : 7 ≤ l) : ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / l ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1 / (3 * l ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + 1 / Real.sqrt (l - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / l ^ ((3 : ℝ) / 2)) = (Real.sqrt 3 * Real.sqrt ((Real.exp Real.eulerMascheroniConstant) * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / (3 * l) ^ ((3 : ℝ) / 2) + (2 * 1.93768 / 3) * (Real.sqrt 3 / (2 * Real.sqrt 2) * ((l + Real.log (4 * Real.exp 2 / 3)) ^ ((3 : ℝ) / 2) - (l - Real.log 6) ^ ((3 : ℝ) / 2)) / (3 * l) ^ ((3 : ℝ) / 2)) + (2 * 1.93768 / 3) * (Real.sqrt (500 * Real.sqrt 6) / 4 * Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l)) * ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) ^ ((3 : ℝ) / 2) - (l - Real.log 6) ^ ((3 : ℝ) / 2)) / (3 * l) ^ ((3 : ℝ) / 2)) + Real.sqrt 3 / (3 * l) ^ ((3 : ℝ) / 2) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + Real.sqrt (1 / (l - Real.log 3))) + 3.9086) + 1.93768 * Real.sqrt (2 * ((Real.exp Real.eulerMascheroniConstant) * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6))) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) * (1 / Real.sqrt (500 * Real.sqrt 6)) / (3 * l) ^ ((3 : ℝ) / 2)) := by
  have hlpos : 0 < l := by linarith
  have hsqrtinv : Real.sqrt (1 / (l - Real.log 3)) = 1 / Real.sqrt (l - Real.log 3) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) (l - Real.log 3), Real.sqrt_one]
  have h3pow : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
    rw [rpow_three_halves_eq_mul_sqrt_m_z7m4 (by norm_num : (0 : ℝ) ≤ 3)]
  have hl32 : l ^ ((3 : ℝ) / 2) = l * Real.sqrt l := rpow_three_halves_eq_mul_sqrt_m_z7m4 hlpos.le
  have h3l : (3 * l) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 * l ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hlpos.le, h3pow]
  have hc8pos : 0 ≤ Real.log (4 * Real.exp 2 / 3) := by
    apply le_of_lt; apply Real.log_pos
    have h := Real.add_one_le_exp (2 : ℝ); rw [one_lt_div (by norm_num : (0 : ℝ) < 3)]; nlinarith only [h]
  have hc9pos : 0 ≤ Real.log (500 * Real.sqrt 6 * Real.exp 2) := by
    apply le_of_lt; apply Real.log_pos
    have h6 : (2 : ℝ) ≤ Real.sqrt 6 := by
      apply rat_le_sqrt_m_z7m4 (by norm_num); norm_num
    have h := Real.add_one_le_exp (2 : ℝ); have he2 : (3 : ℝ) ≤ Real.exp 2 := (by linarith only [h]); nlinarith only [h6, he2, Real.exp_pos 2, Real.sqrt_nonneg 6]
  have hfac8 : (l + Real.log (4 * Real.exp 2 / 3)) ^ ((3 : ℝ) / 2) = l ^ ((3 : ℝ) / 2) * (1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) := by
    have heq : l + Real.log (4 * Real.exp 2 / 3) = l * (1 + Real.log (4 * Real.exp 2 / 3) / l) := (by field_simp); rw [heq, Real.mul_rpow hlpos.le (by have hh : 0 ≤ Real.log (4 * Real.exp 2 / 3) / l := div_nonneg hc8pos hlpos.le; linarith only [hh])]
  have hfac9 : (l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) ^ ((3 : ℝ) / 2) = l ^ ((3 : ℝ) / 2) * (1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) := by
    have heq : l + Real.log (500 * Real.sqrt 6 * Real.exp 2) = l * (1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) := (by field_simp); rw [heq, Real.mul_rpow hlpos.le (by have hh : 0 ≤ Real.log (500 * Real.sqrt 6 * Real.exp 2) / l := div_nonneg hc9pos hlpos.le; linarith only [hh])]
  have hfacb : (l - Real.log 6) ^ ((3 : ℝ) / 2) = l ^ ((3 : ℝ) / 2) * (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2) := by
    have hlog6lt : Real.log 6 < l := by
      have : Real.log 6 ≤ (1.79177 : ℝ) := by
        rw [log6_eq_m_z7m4]; linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]
      linarith only [this, hl]
    have heq : l - Real.log 6 = l * (1 - Real.log 6 / l) := by field_simp
    rw [heq, Real.mul_rpow hlpos.le (by
      have : Real.log 6 / l < 1 := (div_lt_one hlpos).mpr hlog6lt
      linarith only [this])]
  simp only [h3l, hfac8, hfac9, hfacb, h3pow, hsqrtinv]
  have hsq2fra : Real.sqrt (2 * (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6))) = Real.sqrt 2 * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) := by
    have hpos : (0 : ℝ) ≤ 2 := (by norm_num); rw [Real.sqrt_mul hpos]
  rw [hsq2fra]; have hl32ne : l ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlpos _).ne'; have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'; have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'; have hsSne : Real.sqrt (500 * Real.sqrt 6) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num); have hsq3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num); have hsqS : Real.sqrt (500 * Real.sqrt 6) ^ 2 = 500 * Real.sqrt 6 := Real.sq_sqrt (by positivity); field_simp [hl32ne, hs2ne, hs3ne, hsSne, hsq2, hsq3, hsqS]; ring_nf

private lemma caseBDisplay_norm_l_z7m4 {l : ℝ} (hl : 7 ≤ l) : caseBDisplay (Real.exp (3 * l)) = Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) * ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / l ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1 / (3 * l ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + 1 / Real.sqrt (l - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / l ^ ((3 : ℝ) / 2)) := by
  have hlpos : 0 < l := by linarith
  have hlog6lt : Real.log 6 < l := by
    have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h6, Real.log_two_lt_d9, Real.log_three_lt_d9, hl]
  have hlogllpos : 0 < Real.log (l - Real.log 6) := by
    apply Real.log_pos
    have hlog6le : Real.log 6 ≤ (5 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith only [h]
    linarith only [hlog6le, hl]
  have hfra_nonneg : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6) := by
    have h1 : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) := mul_nonneg (Real.exp_pos _).le hlogllpos.le; have h2 : 0 ≤ (2.50637 : ℝ) / Real.log (l - Real.log 6) := div_nonneg (by norm_num) hlogllpos.le; linarith only [h1, h2]
  have hEpos5 : Real.exp (5 * l / 2) ≠ 0 := (Real.exp_pos _).ne'; have hE3pos : Real.exp (l * 3) ≠ 0 := (Real.exp_pos _).ne'; have hl32ne : l ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlpos _).ne'; have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'; have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'; have hsSne : Real.sqrt (500 * Real.sqrt 6) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexpl2 : Real.exp l ^ (2 : ℕ) * (Real.exp (l * 3))⁻¹ = Real.exp (-l) := by
    have h1 : Real.exp l ^ (2 : ℕ) = Real.exp (2 * l) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have h2 : (Real.exp (l * 3))⁻¹ = Real.exp (-(l * 3)) := (Real.exp_neg (l * 3)).symm; rw [h1, h2, ← Real.exp_add]; congr 1; ring
  have harg : Real.sqrt 6 * Real.exp l ^ 2 * (Real.exp (l * 3))⁻¹ * (-500 / 3) + Real.exp (l * 3) * (Real.exp (l * 3))⁻¹ * 2 = 2 + Real.sqrt 6 * Real.exp (-l) * (-500 / 3) := by
    rw [mul_assoc (Real.sqrt 6) (Real.exp l ^ 2) ((Real.exp (l * 3))⁻¹), hexpl2, mul_inv_cancel₀ hE3pos, one_mul]; ring
  have h3pow : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
    rw [rpow_three_halves_eq_mul_sqrt_m_z7m4 (by norm_num : (0 : ℝ) ≤ 3)]
  have hsqrtinv : Real.sqrt (1 / (l - Real.log 3)) = 1 / Real.sqrt (l - Real.log 3) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) (l - Real.log 3), Real.sqrt_one]
  unfold caseBDisplay U V; dsimp only; rw [exp_rpow_third_z7m4 l]; have hT1fac : 2 * Real.exp (3 * l) * Real.sqrt (frakF (Real.exp l / 6)) / Real.sqrt (8 * (Real.exp l / 6)) = (2 * Real.exp (3 * l) / Real.sqrt (8 * (Real.exp l / 6))) * Real.sqrt (frakF (Real.exp l / 6)) := (by ring); rw [hT1fac, factor_T1_z7m4 l]; rw [factor_T2a_z7m4 l, factor_T3_z7m4 l, factor_T4_z7m4 l]; rw [factor_T2b_z7m4 hl]; unfold frakF; rw [log_y_z7m4 l, log_v_z7m4 l, log_3y_z7m4 l, log_8e2y_z7m4 l, log_case1_z7m4 l, log_case2_z7m4 l, log_case3_z7m4 l, log_e2U_z7m4 l]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6))]; rw [hsqrtinv]; have hl32 : l ^ ((3 : ℝ) / 2) = l * Real.sqrt l := rpow_three_halves_eq_mul_sqrt_m_z7m4 hlpos.le
  have h3l : (3 * l) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 * l ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hlpos.le, h3pow]
  have hc8pos : 0 ≤ Real.log (4 * Real.exp 2 / 3) := by
    apply le_of_lt; apply Real.log_pos
    have h := Real.add_one_le_exp (2 : ℝ); rw [one_lt_div (by norm_num : (0 : ℝ) < 3)]; nlinarith only [h]
  have hc9pos : 0 ≤ Real.log (500 * Real.sqrt 6 * Real.exp 2) := by
    apply le_of_lt; apply Real.log_pos
    have h6 : (2 : ℝ) ≤ Real.sqrt 6 := by
      apply rat_le_sqrt_m_z7m4 (by norm_num); norm_num
    have h := Real.add_one_le_exp (2 : ℝ); have he2 : (3 : ℝ) ≤ Real.exp 2 := (by linarith only [h]); nlinarith only [h6, he2, Real.exp_pos 2, Real.sqrt_nonneg 6]
  have hfac8 : (l + Real.log (4 * Real.exp 2 / 3)) ^ ((3 : ℝ) / 2) = l ^ ((3 : ℝ) / 2) * (1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) := by
    have heq : l + Real.log (4 * Real.exp 2 / 3) = l * (1 + Real.log (4 * Real.exp 2 / 3) / l) := (by field_simp); rw [heq, Real.mul_rpow hlpos.le (by have hh : 0 ≤ Real.log (4 * Real.exp 2 / 3) / l := div_nonneg hc8pos hlpos.le; linarith only [hh])]
  have hfac9 : (l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) ^ ((3 : ℝ) / 2) = l ^ ((3 : ℝ) / 2) * (1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) := by
    have heq : l + Real.log (500 * Real.sqrt 6 * Real.exp 2) = l * (1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) := (by field_simp); rw [heq, Real.mul_rpow hlpos.le (by have hh : 0 ≤ Real.log (500 * Real.sqrt 6 * Real.exp 2) / l := div_nonneg hc9pos hlpos.le; linarith only [hh])]
  have hfacb : (l - Real.log 6) ^ ((3 : ℝ) / 2) = l ^ ((3 : ℝ) / 2) * (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2) := by
    have hlog6lt : Real.log 6 < l := by
      have : Real.log 6 ≤ (1.79177 : ℝ) := by
        rw [log6_eq_m_z7m4]; linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]
      linarith only [this, hl]
    have heq : l - Real.log 6 = l * (1 - Real.log 6 / l) := by field_simp
    rw [heq, Real.mul_rpow hlpos.le (by
      have : Real.log 6 / l < 1 := div_lt_one hlpos |>.mpr hlog6lt
      linarith only [this])]
  simp only [h3l, hfac8, hfac9, hfacb, h3pow]; field_simp [hEpos5, hl32ne, hs2ne, hs3ne, hsSne, hlpos.ne', hE3pos]; ring_nf; rw [harg]

/-- LEAF: P0013 page 72, case b: from 5.36 on page 62, with q/φ(q) ≤ ̥(y), |δ| > 8,
8y < |δq| ≤ x/Q = U and q ≤ y, |S_II| is at most the displayed expression. Class HARD. -/
theorem caseB_display536 (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hb1 : 8 < |δ'|) (hb2 : 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')
    (hy : (q' : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6) :
    ‖II α x‖ ≤ caseBDisplay x := by
  sorry

/-- LEAF: P0013 page 72, "We take the maximum of the ratio of this to x^{5/6}(log x)^{3/2}":
the case b display is at most 0.24956 x^{5/6} (log x)^{3/2} for x ≥ 2.16e20.
Class MEDIUM, a numerical bound; float value 0.2495513 at x = 2.16e20. -/
theorem caseB_ratio (x : ℝ) (hx : 2.16e20 ≤ x) :
    caseBDisplay x ≤ 0.24956 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
  have hxpos : 0 < x := (by linarith); have hlogpos : 0 < Real.log x := Real.log_pos (by linarith); set l : ℝ := Real.log x / 3 with hldef; have h3l : 3 * l = Real.log x := (by rw [hldef]; field_simp); have hexp3 : Real.exp (3 * l) = x := by rw [h3l, Real.exp_log hxpos]
  have hl7_l0 : (7 : ℝ) ≤ 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hlogx0 : 3 * (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) = Real.log (2.16e20) := by
    have hx0eq : (2.16e20 : ℝ) = (6000000 : ℝ) ^ (3 : ℕ) := (by norm_num); rw [hx0eq, Real.log_pow]; rw [log_6000000_eq_m_z7m4]; norm_num
  have hlogge : Real.log (2.16e20) ≤ Real.log x := Real.log_le_log (by norm_num : (0 : ℝ) < 2.16e20) hx
  have hl0le : 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 ≤ l := by
    rw [hldef]; linarith only [hlogx0, hlogge]
  have hl7 : 7 ≤ l := le_trans hl7_l0 hl0le
  have hdisp : caseBDisplay x = Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) * ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / l ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1 / (3 * l ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + 1 / Real.sqrt (l - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / l ^ ((3 : ℝ) / 2)) := by
    rw [← hexp3]; exact caseBDisplay_norm_l_z7m4 hl7
  have hanti : ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / l ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1 / (3 * l ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + 1 / Real.sqrt (l - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / l ^ ((3 : ℝ) / 2)) ≤ ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6) + 2.50637 / Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6)) * Real.sqrt ((((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 2) * Real.log (((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-(7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-(7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2)) + (1 / (3 * (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-(7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)))) * (Real.sqrt ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 3) + 1 / Real.sqrt ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6) + 2.50637 / Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6)) * Real.sqrt (((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) ^ ((3 : ℝ) / 2)) := by
    exact F_norm_antitone_m_z7m4 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hl0le) hl0le
  have hN0 : ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6) + 2.50637 / Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6)) * Real.sqrt ((((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 2) * Real.log (((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-(7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-(7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)) ^ ((3 : ℝ) / 2)) + (1 / (3 * (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-(7 * Real.log 2 + Real.log 3 + 6 * Real.log 5)))) * (Real.sqrt ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 3) + 1 / Real.sqrt ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6) + 2.50637 / Real.log ((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) - Real.log 6)) * Real.sqrt (((7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) ^ ((3 : ℝ) / 2)) ≤ (24956 : ℝ) / 100000 := by
    have hE := F_bound_interval_z7m4 (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) rfl; have hNE := N_eq_E_z7m4 (l := 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) hl7_l0; rw [hNE]; exact hE
  have hP : x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) = Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) := by
    rw [← hexp3]; rw [Real.log_exp, exp_rpow_five_sixths_z7m4 l]
  have hPpos : (0 : ℝ) ≤ Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) := (by positivity); have hprod : Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) * ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / l ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1 / (3 * l ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + 1 / Real.sqrt (l - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / l ^ ((3 : ℝ) / 2)) ≤ Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) * ((24956 : ℝ) / 100000) := mul_le_mul_of_nonneg_left (le_trans hanti hN0) hPpos; rw [hdisp]
  calc Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) * ((1 / 3) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt (((l - Real.log (2000 * Real.sqrt 6 * Real.exp 2 / 3)) + (l - Real.log 2) * Real.log ((l - Real.log (250 * Real.sqrt 6)) / Real.log (8 * Real.exp 2 / 3))) * (0.60428 * (l - Real.log (500 * Real.sqrt 6 * Real.exp 2 / 3)) + 2 * 0.1281)) / l ^ ((3 : ℝ) / 2) + (1.93768 / (9 * Real.sqrt 2)) * ((1 + Real.log (4 * Real.exp 2 / 3) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1.93768 * Real.sqrt (500 * Real.sqrt 6) / (6 * (3 : ℝ) ^ ((3 : ℝ) / 2))) * (Real.exp (-l / 2) / Real.sqrt (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * ((1 + Real.log (500 * Real.sqrt 6 * Real.exp 2) / l) ^ ((3 : ℝ) / 2) - (1 - Real.log 6 / l) ^ ((3 : ℝ) / 2)) + (1 / (3 * l ^ ((3 : ℝ) / 2))) * (1.93768 / Real.sqrt (2 * (1 - (250 * Real.sqrt 6 / 3) * Real.exp (-l))) * (Real.sqrt (l - Real.log 3) + 1 / Real.sqrt (l - Real.log 3)) + 3.9086) + (1.93768 * Real.sqrt 2 / (Real.sqrt (500 * Real.sqrt 6) * (3 : ℝ) ^ ((3 : ℝ) / 2))) * Real.sqrt (Real.exp Real.eulerMascheroniConstant * Real.log (l - Real.log 6) + 2.50637 / Real.log (l - Real.log 6)) * Real.sqrt ((l + Real.log (500 * Real.sqrt 6 * Real.exp 2)) / Real.log (8 * Real.exp 2 / 3)) / l ^ ((3 : ℝ) / 2)) ≤ Real.exp (5 * l / 2) * (3 * l) ^ ((3 : ℝ) / 2) * ((24956 : ℝ) / 100000) := hprod
    _ = (24956 : ℝ) / 100000 * (x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2)) := by
        rw [hP]; ring
    _ = 0.24956 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
        norm_num; ring


/-- Assembly of Decomp119LeavesII.caseB from the two leaves, exact parent statement. -/
theorem caseB_of_leaves (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hb1 : 8 < |δ'|) (hb2 : 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')
    (hy : (q' : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6) :
    ‖II α x‖ ≤ 0.24956 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) :=
  le_trans (caseB_display536 x α hx a' q' δ' h2α hg hq1 hδ hb1 hb2 hy) (caseB_ratio x hx)

end LeanLab.HelfgottArcs.Decomp119LeavesIIS124CaseB

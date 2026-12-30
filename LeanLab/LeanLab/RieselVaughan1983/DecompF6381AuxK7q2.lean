import LeanLab.RieselVaughan1983.DecompF6381CertK7q2
import LeanLab.RieselVaughan1983.Lemma4From393
namespace LeanLab.RieselVaughan1983.DecompF6381AuxK7q2
open Real Finset Filter Topology MeasureTheory
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option maxErrors 30

private lemma S_nonneg_k7q2 (n : ℕ) :
    0 ≤ (if n.Prime then Real.log n / ((n : ℝ) ^ 2 - 1) else 0) := by
  split_ifs with hp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · exact le_rfl

private lemma S_term_nonneg_k7q2 (n : ℕ) :
    0 ≤ Real.log n / ((n : ℝ) ^ 2 - 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)

private lemma S_summable_k7q2 :
    Summable (fun n : ℕ => if n.Prime then Real.log n / ((n : ℝ) ^ 2 - 1) else 0) := by
  refine summable_prime_of_le_k7q2 _ (fun n : ℕ => 8 * (n : ℝ) ^ (-(7 / 4 : ℝ)))
    ((summable_nat_rpow_neg_k7q2 (-(7 / 4)) (by norm_num)).mul_left 8) S_term_nonneg_k7q2 ?_
  intro n
  split_ifs with hp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
      log_le_four_rpow_k7q2 (n : ℝ) hn0
    have hdenpos : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hinv : 1 / ((n : ℝ) ^ 2 - 1) ≤ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hdenpos (by positivity)]
      nlinarith
    calc Real.log (n : ℝ) / ((n : ℝ) ^ 2 - 1)
        = Real.log (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) := by ring
      _ ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 / (n : ℝ) ^ 2) :=
          mul_le_mul hlog hinv (by positivity) (by positivity)
      _ = 8 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
          have hcomb : (n : ℝ) ^ (1 / 4 : ℝ) * (1 / (n : ℝ) ^ 2) = (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
            have h2eq : (1 / (n : ℝ) ^ 2) = (n : ℝ) ^ (-(2 : ℝ)) := by
              rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ ((2 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
              rw [one_div, Real.rpow_neg hn0.le]
              norm_num
            rw [h2eq, ← Real.rpow_add hn0]
            norm_num
          calc (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 / (n : ℝ) ^ 2)
              = 8 * ((n : ℝ) ^ (1 / 4 : ℝ) * (1 / (n : ℝ) ^ 2)) := by ring
            _ = 8 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by rw [hcomb]
  · positivity

private lemma A0_decomp_k7q2 :
    LeanLab.RieselVaughan1983.Lemma2.A0 =
      (∑' n : ℕ, (if n.Prime then Real.log n / ((n : ℝ) ^ 2 - 1) else 0)) +
      (∑' n : ℕ, (if n.Prime then Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) else 0)) := by
  have hSs := S_summable_k7q2
  have hBs := B_summable_k7q2
  have hpoint : (fun n : ℕ => (if n.Prime then Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) else 0))
      = fun n : ℕ => (if n.Prime then Real.log n / ((n : ℝ) ^ 2 - 1) else 0) +
          (if n.Prime then Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) else 0) := by
    funext n
    by_cases hp : n.Prime
    · simp only [if_pos hp]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hn0.ne', h1, h2]
      ring
    · simp [hp]
  unfold LeanLab.RieselVaughan1983.Lemma2.A0
  rw [hpoint, hSs.tsum_add hBs]

private lemma S_eq_Ab_k7q2 :
    (∑' n : ℕ, (if n.Prime then Real.log n / ((n : ℝ) ^ 2 - 1) else 0))
      = Real.log 2 + (12 / Real.pi ^ 2) *
        (∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) := by
  rw [prime_sum_eq_neg_deriv_re_k7q2, S_complex_eq_k7q2]
  rw [Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [eta_logmul_realsum_k7q2]
  rw [← Complex.ofReal_tsum]
  simp only [Complex.ofReal_re]

private lemma c_upper_k7q2 : (12 : ℝ) / Real.pi ^ 2 ≤ 12158542038 / 10 ^ 10 := by
  have h := Real.pi_gt_d20
  have h' : ((314159265358979323846 : ℝ) / 10 ^ 20) < Real.pi := by
    have heq : ((314159265358979323846 : ℝ) / 10 ^ 20) = 3.14159265358979323846 := by norm_num
    rw [heq]; exact h
  have hsq : ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 2 ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt h') 2
  have h1 : (12 : ℝ) / Real.pi ^ 2 ≤ 12 / ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (12 : ℝ) / ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 2 ≤ 12158542038 / 10 ^ 10 := by norm_num
  linarith

private lemma B_part_lower_k7q2 :
    (((185405617617466 : ℝ) / 10 ^ 15) ≤
      ∑' n : ℕ, (if n.Prime then Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) else 0)) := by
  let F : ℕ → ℝ := fun n => Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))
  let G : ℕ → ℤ := fun p => ⌊(((Nat.log 2 p : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((p : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 p) / (((p : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 p)) ^ (2 * k + 1))))) * 10 ^ 15 / (((p : ℕ) : ℚ) * ((((p : ℕ) : ℚ)) ^ 2 - 1))⌋
  have hG : ∀ n : ℕ, 2 ≤ n → (((G n : ℤ) : ℝ)) * (1 / 10 ^ 15) ≤ F n := by
    intro n hn
    have hq : (((((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((n : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / (((n : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))))) : ℚ) : ℝ) ≤ Real.log n := by
      simpa using log_lo_le_k7q2 n 10 (by omega)
    have hD : (0 : ℚ) < (((n : ℕ) : ℚ) * ((((n : ℕ) : ℚ)) ^ 2 - 1)) := by
      have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hDeq : (((((n : ℕ) : ℚ) * ((((n : ℕ) : ℚ)) ^ 2 - 1)) : ℚ) : ℝ) = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by push_cast; ring
    have h := floor_div_le_of_log_k7q2 ((((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((n : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / (((n : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1)))))) n hn ((((n : ℕ) : ℚ) * ((((n : ℕ) : ℚ)) ^ 2 - 1))) hD hDeq hq
    simpa [G, F, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hsplit := prime_lower_split_k7q2 65536 (by norm_num) (by norm_num) F G hG
  have hpart : (((185405617617466 : ℝ)) * (1 / 10 ^ 15) ≤
      ∑ n ∈ Finset.Icc 2 65536, (if n.Prime then F n else 0)) := by
    have h2 := hsplit
    rw [B_int_k7q2] at h2
    simpa [F, G, div_eq_mul_inv, mul_comm] using h2
  have hBsum : Summable (fun n : ℕ => if n.Prime then F n else 0) := by
    simpa [F] using B_summable_k7q2
  have hnonneg : ∀ n : ℕ, 0 ≤ (if n.Prime then F n else 0) := by
    intro n
    split_ifs with hp
    · exact B_nonneg_k7q2 n
    · exact le_rfl
  have hle := hBsum.sum_le_tsum (Finset.Icc 2 65536) (fun n hn => hnonneg n)
  calc ((185405617617466 : ℝ) / 10 ^ 15)
      = ((185405617617466 : ℝ)) * (1 / 10 ^ 15) := by ring
    _ ≤ ∑ n ∈ Finset.Icc 2 65536, (if n.Prime then F n else 0) := hpart
    _ ≤ ∑' n : ℕ, (if n.Prime then F n else 0) := hle

private lemma A3_lower_k7q2 : (602347628 / 10 ^ 8 : ℝ) ≤ LeanLab.RieselVaughan1983.Lemma2.A3 := by
  have hlin : LeanLab.RieselVaughan1983.Lemma2.A3 =
      4 * eulerMascheroniConstant + Real.log 2 + 4 * LeanLab.RieselVaughan1983.Lemma2.A0 := by
    unfold LeanLab.RieselVaughan1983.Lemma2.A3 LeanLab.RieselVaughan1983.Lemma2.A1
    ring
  rw [hlin, A0_decomp_k7q2, S_eq_Ab_k7q2]
  have hAb := Ab_lower_k7q2
  have hcU := c_upper_k7q2
  have hcpos : (0 : ℝ) < 12 / Real.pi ^ 2 := by positivity
  have hprod : (12 / Real.pi ^ 2) * (-103748176044605459 / 1024000000000000000 : ℝ)
      ≤ (12 / Real.pi ^ 2) * (∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left hAb hcpos.le
  have hprod2 : ((12158542038 / 10 ^ 10 : ℝ) * (-103748176044605459 / 1024000000000000000 : ℝ))
      ≤ (12 / Real.pi ^ 2) * (-103748176044605459 / 1024000000000000000 : ℝ) := by
    have hnn : (-103748176044605459 / 1024000000000000000 : ℝ) ≤ 0 := by norm_num
    nlinarith [hcU, hnn]
  have hg := gamma_lo_k7q2
  have hB := B_part_lower_k7q2
  have hl := log_two_bounds16_k7q2.1
  norm_num at hl hg hB ⊢
  linarith [hprod, hprod2, hg, hB, hl]


private lemma log_lo_rat_nonneg_k7q2 (m K : ℕ) (hm : 1 ≤ m) :
    0 ≤ ((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) := by
  have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hpm : (2 : ℚ) ^ Nat.log 2 m ≤ (m : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hz0 : 0 ≤ ((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m) := by
    apply div_nonneg
    · linarith
    · have hp0 : (0 : ℚ) ≤ (2 : ℚ) ^ Nat.log 2 m := by positivity
      linarith
  have hfirst : 0 ≤ (Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) :=
    mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hsum : 0 ≤ ∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
      ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)) := by
    apply Finset.sum_nonneg
    intro k hk
    have hcoef : (0 : ℚ) ≤ (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) := by positivity
    exact mul_nonneg hcoef (pow_nonneg hz0 _)
  linarith

private lemma C_part_upper_k7q2 :
    (∑ n ∈ Finset.Icc (2 : ℕ) 65536, (if n.Prime then
      ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0))
      ≤ (1259835616015036 : ℝ) / 10 ^ 15 := by
  let F : ℕ → ℝ := fun n => ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2
  let G : ℕ → ℤ := fun p => ⌈(((6 * (((p : ℕ) : ℚ)) ^ 2 - 6 * ((p : ℕ) : ℚ) + 4) / ((((p : ℕ) : ℚ)) ^ 2 * ((((p : ℕ) : ℚ)) - 1) ^ 2 * ((((p : ℕ) : ℚ)) + 1)))) * ((((Nat.log 2 p : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((p : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 p) / (((p : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 p)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 10 + 1))) ^ 2) * 10 ^ 15⌉
  have hG : ∀ n : ℕ, 2 ≤ n → F n ≤ (((G n : ℤ) : ℝ)) * (1 / 10 ^ 15) := by
    intro n hn
    let c : ℚ := (((6 * (((n : ℕ) : ℚ)) ^ 2 - 6 * ((n : ℕ) : ℚ) + 4) / ((((n : ℕ) : ℚ)) ^ 2 * ((((n : ℕ) : ℚ)) - 1) ^ 2 * ((((n : ℕ) : ℚ)) + 1))))
    let q : ℚ := (((Nat.log 2 n : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((n : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / (((n : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 10 + 1)))
    have hGn : (G n : ℤ) = ⌈c * q ^ 2 * 10 ^ 15⌉ := by rfl
    have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have hcq : 0 ≤ c := by
      dsimp [c]
      apply div_nonneg
      · nlinarith
      · push_cast
        have hnQ' : (2 : ℚ) ≤ n := hnQ
        have hpos : (0 : ℚ) < (n : ℚ) := by linarith
        have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
        have h2 : (0 : ℚ) < (n : ℚ) + 1 := by linarith
        exact le_of_lt (mul_pos (mul_pos (pow_pos hpos 2) (pow_pos h1 2)) h2)
    have hc : 0 ≤ (c : ℝ) := by exact_mod_cast hcq
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hq : Real.log (n : ℝ) ≤ (q : ℝ) := by
      dsimp [q]
      simpa using log_le_hi_k7q2 n 10 (by omega)
    have h := le_ceil_mul_log_sq_k7q2 c n hn hc q hlog0 hq
    have hF : F n = (c : ℝ) * Real.log (n : ℝ) ^ 2 := by
      dsimp [F, c]
      push_cast
      ring
    have hR : (((⌈c * q ^ 2 * 10 ^ 15⌉ : ℤ)) : ℝ) / 10 ^ 15 =
        (((G n : ℤ) : ℝ)) * (1 / 10 ^ 15) := by
      rw [← hGn]
      ring
    rw [hF, ← hR]
    exact h
  have hsplit := prime_upper_split_k7q2 65536 (by norm_num) (by norm_num) F G hG
  have hpart : (∑ n ∈ Finset.Icc 2 65536, (if n.Prime then F n else 0)) ≤
      (1259835616015036 : ℝ) / 10 ^ 15 := by
    have := hsplit
    rw [C_int_k7q2] at this
    simpa [F, G, div_eq_mul_inv, mul_comm] using this
  simpa [F] using hpart

private lemma V_part_lower_k7q2 :
    ((((79272013711369 : ℝ) / 10 ^ 15) ≤
      ∑' n : ℕ, (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 else 0))) := by
  let F : ℕ → ℝ := fun n => Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2
  let G : ℕ → ℤ := fun p => ⌊((((Nat.log 2 p : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((p : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 p) / (((p : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 p)) ^ (2 * k + 1))))) ^ 2) * 10 ^ 15 / (((((p : ℕ) : ℚ)) ^ 2 - 1) ^ 2)⌋
  have hG : ∀ n : ℕ, 2 ≤ n → (((G n : ℤ) : ℝ)) * (1 / 10 ^ 15) ≤ F n := by
    intro n hn
    let q : ℚ := (((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((n : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / (((n : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1)))))
    have hGn : (G n : ℤ) = ⌊q ^ 2 * 10 ^ 15 / (((((n : ℕ) : ℚ)) ^ 2 - 1) ^ 2)⌋ := by rfl
    have hq : (q : ℝ) ≤ Real.log n := by
      dsimp [q]
      simpa using log_lo_le_k7q2 n 12 (by omega)
    have hq0 : 0 ≤ (q : ℝ) := by
      dsimp [q]
      have h := log_lo_rat_nonneg_k7q2 n 12 (by omega)
      exact_mod_cast h
    have hD : (0 : ℚ) < (((((n : ℕ) : ℚ)) ^ 2 - 1) ^ 2) := by
      have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have h1 : (0:ℚ) < (n:ℚ)^2 - 1 := by nlinarith
      positivity
    have hDeq : (((((((n : ℕ) : ℚ)) ^ 2 - 1) ^ 2) : ℚ) : ℝ) = ((n : ℝ) ^ 2 - 1) ^ 2 := by push_cast; ring
    have h := floor_sq_div_le_of_log_k7q2 q n hn ((((((n : ℕ) : ℚ)) ^ 2 - 1) ^ 2)) hD hDeq hq hq0
    have hR : (((⌊q ^ 2 * 10 ^ 15 / (((((n : ℕ) : ℚ)) ^ 2 - 1) ^ 2)⌋ : ℤ)) : ℝ) / 10 ^ 15 =
        (((G n : ℤ) : ℝ)) * (1 / 10 ^ 15) := by
      rw [← hGn]
      ring
    rw [hR] at h
    exact h
  have hsplit := prime_lower_split_k7q2 5000 (by norm_num) (by norm_num) F G hG
  have hpart : (((79272013711369 : ℝ)) * (1 / 10 ^ 15) ≤
      ∑ n ∈ Finset.Icc 2 5000, (if n.Prime then F n else 0)) := by
    have := hsplit
    rw [Vlo_int_k7q2] at this
    simpa [F, G, div_eq_mul_inv, mul_comm] using this
  have hVsum : Summable (fun n : ℕ => if n.Prime then F n else 0) := by
    simpa [F] using V_summable_k7q2
  have hnonneg : ∀ n : ℕ, 0 ≤ (if n.Prime then F n else 0) := by
    intro n; split_ifs with hp
    · exact V_nonneg_k7q2 n
    · exact le_rfl
  have hle := hVsum.sum_le_tsum (Finset.Icc 2 5000) (fun n hn => hnonneg n)
  calc ((79272013711369 : ℝ) / 10 ^ 15)
      = ((79272013711369 : ℝ)) * (1 / 10 ^ 15) := by ring
    _ ≤ ∑ n ∈ Finset.Icc 2 5000, (if n.Prime then F n else 0) := hpart
    _ ≤ ∑' n : ℕ, (if n.Prime then F n else 0) := hle

private lemma g_hasDerivAt_k7q2 (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 7 * Real.log x ^ 2 / x ^ 3)
      (7 * (2 * Real.log t - 3 * Real.log t ^ 2) / t ^ 4) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun x : ℝ => Real.log x ^ 2) (2 * Real.log t / t) t := by
    have := hlog.pow 2
    convert this using 1
    field_simp; ring
  have hdiv := (h1.const_mul 7).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht.ne')
  convert hdiv using 1
  field_simp
  ring

private lemma F_hasDerivAt_k7q2 (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => -(7 / 2) * (Real.log x ^ 2 + Real.log x + 1 / 2) / x ^ 2)
      (7 * Real.log t ^ 2 / t ^ 3) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun x : ℝ => Real.log x ^ 2 + Real.log x + 1 / 2)
      (2 * Real.log t / t + 1 / t) t := by
    have hp := hlog.pow 2
    have hadd := (hp.add hlog).add_const (1 / 2)
    convert hadd using 1
    field_simp; ring
  have hdiv := (h1.const_mul (-(7/2))).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne')
  convert hdiv using 1
  field_simp
  ring

private lemma F_tendsto_zero_k7q2 :
    Tendsto (fun x : ℝ => -(7 / 2) * (Real.log x ^ 2 + Real.log x + 1 / 2) / x ^ 2)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x ^ 2) atTop (𝓝 0) := by
    have := h1.pow 2
    convert this using 1
    field_simp; ring
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ 2) atTop (𝓝 0) := by
    have := h1.mul hinv
    convert this using 1
    field_simp; ring
  have h4 : Tendsto (fun x : ℝ => (1 / 2) / x ^ 2) atTop (𝓝 0) := by
    have := hinv.pow 2
    convert this.const_mul (1/2) using 1
    field_simp; ring
  have hsum := (h2.add h3).add h4
  have h := hsum.const_mul (-(7/2))
  convert h using 1
  field_simp
  ring

private lemma integral_g_eq_k7q2 (a : ℝ) (ha : 0 < a) :
    (∫ t in Set.Ioi a, 7 * Real.log t ^ 2 / t ^ 3) =
      -( -(7 / 2) * (Real.log a ^ 2 + Real.log a + 1 / 2) / a ^ 2) := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt
      (fun x : ℝ => -(7 / 2) * (Real.log x ^ 2 + Real.log x + 1 / 2) / x ^ 2)
      (7 * Real.log x ^ 2 / x ^ 3) x := by
    intro x hx
    exact F_hasDerivAt_k7q2 x (lt_of_lt_of_le ha (Set.mem_Ici.mp hx))
  have hnonneg : ∀ x ∈ Set.Ioi a, 0 ≤ 7 * Real.log x ^ 2 / x ^ 3 := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha (Set.mem_Ioi.mp hx)
    positivity
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg F_tendsto_zero_k7q2
  linarith

private lemma integral_g_le_k7q2 :
    (∫ t in Set.Ioi (65536 : ℝ), 7 * Real.log t ^ 2 / t ^ 3) ≤ (11 : ℝ) / 10 ^ 8 := by
  have h := integral_g_eq_k7q2 65536 (by norm_num)
  rw [h]
  have hlog : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = (2 : ℝ) ^ 16 by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  have hl := log_two_bounds16_k7q2.2
  have hl0 := log_two_bounds16_k7q2.1
  norm_num at hl hl0 ⊢
  nlinarith [hl, hl0]

private lemma g_antitone_k7q2 :
    AntitoneOn (fun t : ℝ => 7 * Real.log t ^ 2 / t ^ 3) (Set.Ici (65536 : ℝ)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (65536 : ℝ))
  · refine ContinuousOn.div ?_ (continuousOn_id.pow 3) ?_
    · refine continuousOn_const.mul ((Real.continuousOn_log.mono ?_).pow 2)
      intro x hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 65536) (Set.mem_Ici.mp hx)).ne'
      simpa using hx0
    · intro x hx; have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
      exact pow_ne_zero 3 hx0.ne'
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0:ℝ) < 65536) hx
    exact (g_hasDerivAt_k7q2 x hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0:ℝ) < 65536) hx
    have hx2 : (2 : ℝ) ≤ x := by
      have hx' : (65536 : ℝ) < x := Set.mem_Ioi.mp hx
      linarith
    have hlog : (2 / 3 : ℝ) ≤ Real.log x := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx2
      have h2 := Real.log_two_gt_d9
      linarith
    have hlog0 : 0 ≤ Real.log x := by linarith
    have hkey : 2 * Real.log x - 3 * Real.log x ^ 2 ≤ 0 := by
      have h2 : 2 - 3 * Real.log x ≤ 0 := by linarith
      have hprod := mul_nonpos_of_nonneg_of_nonpos hlog0 h2
      nlinarith [hprod]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

private lemma C_tail_le_k7q2 :
    (∑' k : ℕ, (if Nat.Prime (k + 65537) then
      ((6 * ((k + 65537 : ℕ) : ℝ) ^ 2 - 6 * ((k + 65537 : ℕ) : ℝ) + 4) /
        (((k + 65537 : ℕ) : ℝ) ^ 2 * (((k + 65537 : ℕ) : ℝ) - 1) ^ 2 *
          (((k + 65537 : ℕ) : ℝ) + 1))) *
        Real.log ((k + 65537 : ℕ) : ℝ) ^ 2 else 0)) ≤ (11 : ℝ) / 10 ^ 8 := by
  let g : ℝ → ℝ := fun t => 7 * Real.log t ^ 2 / t ^ 3
  have hgint : IntegrableOn g (Set.Ioi (65536 : ℝ)) := by
    have hderiv : ∀ x ∈ Set.Ici (65536 : ℝ), HasDerivAt
        (fun x : ℝ => -(7 / 2) * (Real.log x ^ 2 + Real.log x + 1 / 2) / x ^ 2)
        (g x) x := by
      intro x hx
      exact F_hasDerivAt_k7q2 x (by linarith [Set.mem_Ici.mp hx])
    have hnonneg : ∀ x ∈ Set.Ioi (65536 : ℝ), 0 ≤ g x := by
      intro x hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      dsimp [g]; positivity
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg F_tendsto_zero_k7q2
  have hanti : AntitoneOn g (Set.Ici (65536 : ℝ)) := g_antitone_k7q2
  have hgsum_nat : Summable (fun n : ℕ => g (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi hgint (fun t ht => by
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp [g]; positivity)
  have hg_shift : Summable (fun k : ℕ => g ((k + 65537 : ℕ) : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => g (n : ℝ)) 65537).mpr hgsum_nat
    convert h using 2 <;> try (push_cast; ring)
  have hf_shift : Summable (fun k : ℕ => if Nat.Prime (k + 65537) then
      ((6 * ((k + 65537 : ℕ) : ℝ) ^ 2 - 6 * ((k + 65537 : ℕ) : ℝ) + 4) /
        (((k + 65537 : ℕ) : ℝ) ^ 2 * (((k + 65537 : ℕ) : ℝ) - 1) ^ 2 *
          (((k + 65537 : ℕ) : ℝ) + 1))) *
        Real.log ((k + 65537 : ℕ) : ℝ) ^ 2 else 0) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => if n.Prime then
      ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0) 65537).mpr C_summable_k7q2
    convert h using 2 <;> try (push_cast; ring)
  have hle : (∑' k : ℕ, (if Nat.Prime (k + 65537) then
      ((6 * ((k + 65537 : ℕ) : ℝ) ^ 2 - 6 * ((k + 65537 : ℕ) : ℝ) + 4) /
        (((k + 65537 : ℕ) : ℝ) ^ 2 * (((k + 65537 : ℕ) : ℝ) - 1) ^ 2 *
          (((k + 65537 : ℕ) : ℝ) + 1))) *
        Real.log ((k + 65537 : ℕ) : ℝ) ^ 2 else 0)) ≤
      ∑' k : ℕ, g ((k + 65537 : ℕ) : ℝ) := by
    refine hf_shift.tsum_le_tsum ?_ hg_shift
    intro k
    by_cases hp : Nat.Prime (k + 65537)
    · rw [if_pos hp]
      have hn4 : (4 : ℝ) ≤ ((k + 65537 : ℕ) : ℝ) := by
        have : (4 : ℕ) ≤ k + 65537 := by omega
        exact_mod_cast this
      have hn0 : (0 : ℝ) < ((k + 65537 : ℕ) : ℝ) := by linarith
      have hcoef : (6 * ((k + 65537 : ℕ) : ℝ) ^ 2 - 6 * ((k + 65537 : ℕ) : ℝ) + 4) /
          (((k + 65537 : ℕ) : ℝ) ^ 2 * (((k + 65537 : ℕ) : ℝ) - 1) ^ 2 *
            (((k + 65537 : ℕ) : ℝ) + 1)) ≤ 7 / ((k + 65537 : ℕ) : ℝ) ^ 3 := by
        have hden : 0 < ((k + 65537 : ℕ) : ℝ) ^ 2 * (((k + 65537 : ℕ) : ℝ) - 1) ^ 2 *
            (((k + 65537 : ℕ) : ℝ) + 1) := by
          have h1 : 0 < ((k + 65537 : ℕ) : ℝ) - 1 := by linarith
          have h2 : 0 < ((k + 65537 : ℕ) : ℝ) + 1 := by linarith
          positivity
        rw [div_le_div_iff₀ hden (by positivity)]
        nlinarith [sq_nonneg (((k + 65537 : ℕ) : ℝ) - 4), hn4,
          mul_nonneg (by linarith : 0 ≤ ((k + 65537 : ℕ) : ℝ) - 4)
            (sq_nonneg (((k + 65537 : ℕ) : ℝ) - 4))]
      have hsq := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Real.log ((k + 65537 : ℕ) : ℝ)))
      dsimp [g]
      calc ((6 * ((k + 65537 : ℕ) : ℝ) ^ 2 - 6 * ((k + 65537 : ℕ) : ℝ) + 4) /
          (((k + 65537 : ℕ) : ℝ) ^ 2 * (((k + 65537 : ℕ) : ℝ) - 1) ^ 2 *
            (((k + 65537 : ℕ) : ℝ) + 1))) * Real.log ((k + 65537 : ℕ) : ℝ) ^ 2
          ≤ (7 / ((k + 65537 : ℕ) : ℝ) ^ 3) * Real.log ((k + 65537 : ℕ) : ℝ) ^ 2 := hsq
        _ = 7 * Real.log ((k + 65537 : ℕ) : ℝ) ^ 2 / ((k + 65537 : ℕ) : ℝ) ^ 3 := by ring
    · rw [if_neg hp]
      have hn0 : (0 : ℝ) ≤ ((k + 65537 : ℕ) : ℝ) := by positivity
      dsimp [g]
      positivity
  have hint := hanti.tsum_comp_add_le_integral 65536 hgint (fun t ht => by
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    dsimp [g]; positivity)
  have hint' : (∑' k : ℕ, g ((k + 65537 : ℕ) : ℝ)) ≤ (11 : ℝ) / 10 ^ 8 := by
    have := hint.trans integral_g_le_k7q2
    convert this using 2
  exact hle.trans hint'

private lemma C_sum_upper_k7q2 :
    (∑' n : ℕ, (if n.Prime then
      ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0))
      ≤ (1259835616015036 : ℝ) / 10 ^ 15 + (11 : ℝ) / 10 ^ 8 := by
  have hsplit := C_summable_k7q2.sum_add_tsum_nat_add 65537
  have hpart := C_part_upper_k7q2
  have htail := C_tail_le_k7q2
  have hset : (Finset.range 65537 : Finset ℕ) =
      insert 0 (insert 1 (Finset.Icc (2 : ℕ) 65536)) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : ¬ Nat.Prime 0 := by norm_num [Nat.prime_def_lt]
  have h1 : ¬ Nat.Prime 1 := by norm_num [Nat.prime_def_lt]
  have hrange : (∑ n ∈ Finset.range 65537, (if n.Prime then
      ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0))
      = ∑ n ∈ Finset.Icc (2 : ℕ) 65536, (if n.Prime then
      ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0) := by
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [h0, h1]
  linarith [hsplit, hpart, htail, hrange]

private lemma U_term_nonneg_k7q2 (n : ℕ) :
    0 ≤ Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg (sq_nonneg _) (by nlinarith)

private lemma U_summable_k7q2 :
    Summable (fun n : ℕ => if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) else 0) := by
  refine summable_prime_of_le_k7q2 _ (fun n : ℕ => 32 * (n : ℝ) ^ (-(3 / 2 : ℝ)))
    ((summable_nat_rpow_neg_k7q2 (-(3 / 2)) (by norm_num)).mul_left 32) U_term_nonneg_k7q2 ?_
  intro n
  split_ifs with hp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
      log_le_four_rpow_k7q2 (n : ℝ) hn0
    have hlog2 : Real.log (n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (n : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
        simpa using this
      have h2 : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn0.le]
        norm_num
      linarith
    have hden : (n : ℝ) ^ 2 - 1 ≥ (n : ℝ) ^ 2 / 2 := by nlinarith
    have h1 : Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤
        Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have h2 : Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 / 2) ≤
        (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / ((n : ℝ) ^ 2 / 2) :=
      div_le_div_of_nonneg_right hlog2 (by positivity)
    refine h1.trans (h2.trans ?_)
    have hcomb : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
        have h2eq : (1 / (n : ℝ) ^ 2) = (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ ((2 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
          rw [one_div, Real.rpow_neg hn0.le]
          norm_num
        rw [div_eq_mul_one_div, h2eq]
      rw [hdiv, ← Real.rpow_add hn0]
      norm_num
    have hstep : (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / ((n : ℝ) ^ 2 / 2) =
        32 * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2) := by field_simp; ring
    rw [hstep, hcomb]
  · positivity

private lemma c_lower_k7q2 : (12158542037 / 10 ^ 10 : ℝ) ≤ (12 : ℝ) / Real.pi ^ 2 := by
  have h := Real.pi_lt_d20
  have h' : Real.pi < ((314159265358979323847 : ℝ) / 10 ^ 20) := by
    have heq : ((314159265358979323847 : ℝ) / 10 ^ 20) = 3.14159265358979323847 := by norm_num
    rw [heq]; exact h
  have hsq : Real.pi ^ 2 ≤ ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le (le_of_lt h') 2
  have h1 : (12 : ℝ) / ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 2 ≤ (12 : ℝ) / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (12158542037 / 10 ^ 10 : ℝ) ≤ (12 : ℝ) / ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 2 := by norm_num
  linarith

private lemma g1_upper_k7q2 : stieltjes1 ≤ (-72815839 : ℝ) / 10 ^ 9 := by
  have h := g1_le_k7q2
  have hbound :
      (((66200968105026021286 : ℝ) / 10 ^ 18) - ((11512925464970 : ℝ) / 10 ^ 12) ^ 2 / 2
        - ((11512925464970 : ℝ) / 10 ^ 12) / (2 * 100000)
        + (((11512925464971 : ℝ) / 10 ^ 12) + 4) / (8 * (100000 : ℝ) ^ 2))
      ≤ (-72815839 : ℝ) / 10 ^ 9 := by norm_num
  exact h.trans hbound

private lemma eta_logmul2_realsum_k7q2 :
    LSeries (LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1)))) 2 =
      ((∑' n : ℕ, ((-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
  have hl : LSeries.abscissaOfAbsConv (LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1)))) < (2 : ℂ).re := by
    simpa [LSeries.abscissaOfAbsConv_logMul] using eta_abscissa_lt_two_k7q2
  have hsum_term : Summable (LSeries.term (LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1)))) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hl
  have hL : LSeries (LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1)))) 2 =
      ∑' n : ℕ, LSeries.term (LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1)))) 2 (n + 1) := by
    rw [LSeries]; have h := hsum_term.sum_add_tsum_nat_add 1; simpa [LSeries.term_zero] using h.symm
  rw [hL]
  apply tsum_congr
  intro n
  have hn : n + 1 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn]
  have hlog : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log ((n : ℝ) + 1)) : ℂ) := by
    have hreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hreal]
    exact (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))).symm
  have hpow_sign : (-1 : ℂ) ^ ((n + 1) + 1) = (-1 : ℂ) ^ n := by
    rw [show n + 1 + 1 = n + 2 by omega, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
  have hden : (((n + 1 : ℕ) : ℂ) ^ (2 : ℂ)) = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hreal]; push_cast; ring
  simp only [LSeries.logMul]
  rw [hlog, hpow_sign, hden]
  push_cast
  ring

private lemma f_hasDerivAt_k7q2 (s : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z))
      ((2 : ℂ) ^ (1 - s) * Complex.log 2) s := by
  have hlin : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) s := by
    have h := (hasDerivAt_const (x := s) (c := (1 : ℂ))).sub (hasDerivAt_id s)
    convert h using 1
    · funext z; rfl
    · norm_num
  have hcp := hlin.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  have hsub := (hasDerivAt_const (x := s) (c := (1 : ℂ))).sub hcp
  convert hsub using 1
  ring

private lemma cpow_two_sub_two_k7q2 : (2 : ℂ) ^ (1 - (2 : ℂ)) = (1 / 2 : ℂ) := by
  have hneg : (1 - (2 : ℂ)) = (-1 : ℂ) := by norm_num
  rw [hneg, Complex.cpow_neg_one]; norm_num

private lemma f_deriv_one_k7q2 :
    iteratedDeriv 1 (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 = Complex.log 2 / 2 := by
  rw [iteratedDeriv_one]
  rw [(f_hasDerivAt_k7q2 2).deriv, cpow_two_sub_two_k7q2]
  ring

private lemma f_deriv_two_k7q2 :
    iteratedDeriv 2 (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 =
      - (Complex.log 2) ^ 2 / 2 := by
  have hderiv_f : deriv (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
      fun z : ℂ => (2 : ℂ) ^ (1 - z) * Complex.log 2 := by
    funext z; exact (f_hasDerivAt_k7q2 z).deriv
  have hlin : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) 2 := by
    have h := (hasDerivAt_const (x := (2 : ℂ)) (c := (1 : ℂ))).sub (hasDerivAt_id (2 : ℂ))
    convert h using 1
    · funext z; rfl
    · norm_num
  have hcp := hlin.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  have hd : HasDerivAt (fun z : ℂ => (2 : ℂ) ^ (1 - z) * Complex.log 2)
      (((2 : ℂ) ^ (1 - (2 : ℂ)) * Complex.log 2 * (-1)) * Complex.log 2) 2 :=
    hcp.mul_const (Complex.log 2)
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, hderiv_f]
  rw [hd.deriv, cpow_two_sub_two_k7q2]
  ring

private lemma eta_iteratedDeriv_one_k7q2 :
    iteratedDeriv 1 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 =
      - LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 := by
  rw [iteratedDeriv_one]
  exact eta_hasDerivAt_k7q2.deriv

private lemma eta_iteratedDeriv_two_k7q2 :
    iteratedDeriv 2 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 =
      LSeries (LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1)))) 2 := by
  have h := LSeries_iteratedDeriv (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1)) 2 (s := 2) eta_abscissa_lt_two_k7q2
  rw [h]
  have hfun : (LSeries.logMul^[2]) (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) =
      LSeries.logMul (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) := by
    funext n; simp [Function.iterate_succ, Function.iterate_zero, LSeries.logMul]
  rw [hfun, show ((-1 : ℂ) ^ 2) = 1 by norm_num, one_mul]

private lemma analytic_f_and_zeta_k7q2 :
    ContDiffAt ℂ 2 (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 ∧
      ContDiffAt ℂ 2 riemannZeta 2 := by
  constructor
  · have hlin : AnalyticAt ℂ (fun z : ℂ => 1 - z) 2 := analyticAt_const.sub analyticAt_id
    have hbase : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) 2 := analyticAt_const
    have hpow : AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) 2 :=
      hbase.cpow hlin (by simp)
    have hf : AnalyticAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 :=
      analyticAt_const.sub hpow
    exact hf.contDiffAt
  · exact (analyticOn_riemannZeta 2 (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))).contDiffAt

private lemma eta_relation_nhds_k7q2 :
    (fun z : ℂ => LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) z) =ᶠ[nhds (2 : ℂ)]
      fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
  have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by simp
  filter_upwards [hopen.mem_nhds hmem] with s hs
  exact eta_relation_k7q2 s hs

private lemma eta_test0_k7q2 :
    LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) 2 = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
  have h := eta_relation_k7q2 2 (by norm_num)
  have hc := cpow_two_sub_two_k7q2
  rw [hc, riemannZeta_two] at h
  rw [h]
  have hp : ((Real.pi : ℂ)) ^ 2 / 6 = (((Real.pi ^ 2 / 6 : ℝ)) : ℂ) := by push_cast; ring
  rw [hp]
  push_cast; ring

private lemma eta_test1_k7q2 :
    iteratedDeriv 1 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 =
      - ((∑' n : ℕ, ((-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
  rw [eta_iteratedDeriv_one_k7q2, eta_logmul_realsum_k7q2]

private lemma eta_test2_k7q2 :
    iteratedDeriv 2 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 =
      ((∑' n : ℕ, ((-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
  rw [eta_iteratedDeriv_two_k7q2, eta_logmul2_realsum_k7q2]

private lemma eta_product_eq0_k7q2 :
    LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) 2 = (1 / 2 : ℂ) * riemannZeta 2 := by
  have h := eta_relation_k7q2 2 (by norm_num)
  rw [cpow_two_sub_two_k7q2] at h
  rw [h]; ring

private lemma eta_product_eq1_k7q2 :
    iteratedDeriv 1 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 =
      (Complex.log 2 / 2) * riemannZeta 2 + (1 / 2 : ℂ) * deriv riemannZeta 2 := by
  have hcd := analytic_f_and_zeta_k7q2
  have hf1 : ContDiffAt ℂ 1 (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 := hcd.1.of_le (by norm_num)
  have hz1 : ContDiffAt ℂ 1 riemannZeta 2 := hcd.2.of_le (by norm_num)
  have hrel := eta_relation_nhds_k7q2
  have hmul := iteratedDeriv_mul (n := 1) (x := (2 : ℂ)) hf1 hz1
  have heq : iteratedDeriv 1 (fun z : ℂ => LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) z) 2 =
      iteratedDeriv 1 ((fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) * riemannZeta) 2 :=
    hrel.iteratedDeriv_eq 1
  rw [heq, hmul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_one, one_mul,
    Nat.sub_zero, zero_add]
  have hf0 : (1 : ℂ) - (2 : ℂ) ^ (1 - (2 : ℂ)) = 1 / 2 := by
    rw [cpow_two_sub_two_k7q2]; norm_num
  have hf1v := f_deriv_one_k7q2
  have hfd1 : deriv (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 = Complex.log 2 / 2 := by
    rw [← iteratedDeriv_one]; exact hf1v
  rw [hf0, hfd1]
  have hsub11 : (1 : ℕ) - 1 = 0 := by norm_num
  rw [hsub11, iteratedDeriv_zero]
  norm_num
  ring

private lemma eta_product_eq2_k7q2 :
    iteratedDeriv 2 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 =
      (-(Complex.log 2) ^ 2 / 2) * riemannZeta 2 +
        2 * (Complex.log 2 / 2) * deriv riemannZeta 2 +
        (1 / 2 : ℂ) * iteratedDeriv 2 riemannZeta 2 := by
  have hcd := analytic_f_and_zeta_k7q2
  have hrel := eta_relation_nhds_k7q2
  have hmul := iteratedDeriv_mul (n := 2) (x := (2 : ℂ)) hcd.1 hcd.2
  have heq : iteratedDeriv 2 (fun z : ℂ => LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) z) 2 =
      iteratedDeriv 2 ((fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) * riemannZeta) 2 :=
    hrel.iteratedDeriv_eq 2
  rw [heq, hmul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_one, one_mul,
    Nat.choose_two_right, Nat.sub_zero, Nat.sub_self, zero_add]
  have hf2v := f_deriv_two_k7q2
  have hf1v := f_deriv_one_k7q2
  have hf0 : (1 : ℂ) - (2 : ℂ) ^ (1 - (2 : ℂ)) = 1 / 2 := by
    rw [cpow_two_sub_two_k7q2]; norm_num
  have hfd1 : deriv (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 2 = Complex.log 2 / 2 := by
    rw [← iteratedDeriv_one]; exact hf1v
  have hsub21 : (2 : ℕ) - 1 = 1 := by norm_num
  rw [hsub21, iteratedDeriv_one]
  rw [hf2v, hfd1, hf0]
  norm_num
  ring

private lemma T_complex_eq_eta_k7q2 :
    iteratedDeriv 2 riemannZeta 2 / riemannZeta 2 -
      (deriv riemannZeta 2 / riemannZeta 2) ^ 2 =
    (((∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2))
        * (12 / Real.pi ^ 2)
      - ((-(∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)))
          * (12 / Real.pi ^ 2)) ^ 2
      + 2 * (Real.log 2) ^ 2 : ℝ) : ℂ) := by
  have hZ0ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    have hp : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero 2 hp) (by norm_num)
  have hlog2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)))
  have hE0 := eta_product_eq0_k7q2
  have hE1 := eta_product_eq1_k7q2
  have hE2 := eta_product_eq2_k7q2
  have hT0 := eta_test0_k7q2
  have hT1 := eta_test1_k7q2
  have hT2 := eta_test2_k7q2
  have hE0ne : LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) 2 ≠ 0 := by
    rw [hT0]
    have hp : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi2 : ((Real.pi : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hp
    have hcast : ((Real.pi ^ 2 / 12 : ℝ) : ℂ) = ((Real.pi : ℂ)) ^ 2 / 12 := by push_cast; ring
    rw [hcast]
    exact div_ne_zero hpi2 (by norm_num)
  set Z0 : ℂ := riemannZeta 2
  set Z1 : ℂ := deriv riemannZeta 2
  set Z2 : ℂ := iteratedDeriv 2 riemannZeta 2
  set E0 : ℂ := LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) 2
  set E1 : ℂ := iteratedDeriv 1 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2
  set E2 : ℂ := iteratedDeriv 2 (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2
  have hZ0eq : Z0 = E0 / (1 / 2 : ℂ) := by
    rw [hE0]; field_simp; try ring
  have hZ1eq : Z1 = (E1 - (Complex.log 2 / 2) * Z0) / (1 / 2 : ℂ) := by
    rw [hE1]; field_simp; try ring
  have hZ2eq : Z2 = (E2 - (-(Complex.log 2) ^ 2 / 2) * Z0 - 2 * (Complex.log 2 / 2) * Z1) / (1 / 2 : ℂ) := by
    rw [hE2]; field_simp; try ring
  have hZ0ne' : Z0 ≠ 0 := by
    rw [hZ0eq]; exact div_ne_zero hE0ne (by norm_num)
  have hTrel : Z2 / Z0 - (Z1 / Z0) ^ 2 =
      E2 / E0 - (E1 / E0) ^ 2 - (-(Complex.log 2) ^ 2 / 2) / (1 / 2 : ℂ) +
        ((Complex.log 2 / 2) / (1 / 2 : ℂ)) ^ 2 := by
    rw [hZ2eq, hZ1eq, hZ0eq]
    field_simp [hE0ne]
    ring
  have hmain : Z2 / Z0 - (Z1 / Z0) ^ 2 =
      (((((∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ)
        * (12 / (Real.pi : ℂ) ^ 2) -
      (((-((∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) : ℝ)) : ℂ)
          * (12 / (Real.pi : ℂ) ^ 2)) ^ 2 +
      2 * ((Real.log 2 : ℝ) : ℂ) ^ 2)) := by
    rw [hTrel, hT0, hT1, hT2, hlog2]
    simp only [Complex.ofReal_tsum]
    have hpi : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi2 : ((Real.pi : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hpi
    have hcastE0 : ((Real.pi ^ 2 / 12 : ℝ) : ℂ) = ((Real.pi : ℂ)) ^ 2 / 12 := by push_cast; ring
    rw [hcastE0]
    field_simp [hpi2]
    ring
  have hcastR : (((∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2))
        * (12 / Real.pi ^ 2)
      - ((-(∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)))
          * (12 / Real.pi ^ 2)) ^ 2
      + 2 * (Real.log 2) ^ 2 : ℝ) : ℂ)
      = (((((∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ)
        * (12 / (Real.pi : ℂ) ^ 2) -
      (((-((∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) : ℝ)) : ℂ)
          * (12 / (Real.pi : ℂ) ^ 2)) ^ 2 +
      2 * ((Real.log 2 : ℝ) : ℂ) ^ 2)) := by
    simp only [Complex.ofReal_tsum]
    push_cast; ring
  rw [hcastR]
  simpa [Z0, Z1, Z2] using hmain

private lemma vonMangoldt_weighted_abscissa_k7q2 :
    LSeries.abscissaOfAbsConv (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) < (2 : ℂ).re := by
  have hsumm : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hle := hsumm.abscissaOfAbsConv_le
  refine lt_of_le_of_lt hle ?_
  norm_num

private lemma weighted_vonMangoldt_summable_k7q2 :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ 2) := by
  have hlog2 : Summable (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
    have htail : Summable (fun k : ℕ => Real.log (((k + 1 : ℕ) : ℝ)) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
      have hbase : Summable (fun k : ℕ => 16 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
        have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ (-(3 / 2 : ℝ)))) :=
          (Real.summable_nat_rpow).mpr (by norm_num)
        have h1 := (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ (-(3 / 2 : ℝ)))) 1).mpr h0
        have h2 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
          refine h1.congr (fun k => ?_); push_cast; ring
        exact h2.mul_left 16
      refine Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (by positivity)) (fun k => ?_) hbase
      have hxcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hxcast]
      have hx : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog : Real.log ((k : ℝ) + 1) ≤ 4 * ((k : ℝ) + 1) ^ (1 / 4 : ℝ) :=
        log_le_four_rpow_k7q2 _ hx
      have hlog2' : Real.log ((k : ℝ) + 1) ^ 2 ≤ 16 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log ((k : ℝ) + 1) ^ 2 ≤ (4 * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg hk1) hlog 2
          simpa using this
        have h2 : (4 * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = 16 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx.le]
          norm_num
        linarith
      have hcomb : (((k : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        have h2eq : (1 / ((k : ℝ) + 1) ^ 2) = ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
          rw [show ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ ((2 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
          rw [one_div, Real.rpow_neg hx.le]
          norm_num
        rw [div_eq_mul_one_div, h2eq, ← Real.rpow_add hx]
        norm_num
      calc Real.log ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) ^ 2
          ≤ (16 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((k : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right hlog2' (by positivity)
        _ = 16 * ((((k : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((k : ℝ) + 1) ^ 2) := by ring
        _ = 16 * (((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by rw [hcomb]
    exact (summable_nat_add_iff (f := fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ 2) 1).mp htail
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hlog2
  · have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      exact div_nonneg (mul_nonneg hΛ (Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hn)))) (by positivity)
  · by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_of_lt (Nat.pos_of_ne_zero hn))
      have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log (n := n)
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      calc ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) / (n : ℝ) ^ 2
          ≤ Real.log (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hΛle hlog0
        _ = Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring

private lemma T_complex_eq_logmul_vonMangoldt_k7q2 :
    iteratedDeriv 2 riemannZeta 2 / riemannZeta 2 -
      (deriv riemannZeta 2 / riemannZeta 2) ^ 2 =
    LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2 := by
  let LamC : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have habs : LSeries.abscissaOfAbsConv LamC < (2 : ℂ).re := vonMangoldt_weighted_abscissa_k7q2
  have hZ0ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    have hp : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero 2 hp) (by norm_num)
  have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by simp
  have hLval : LSeries LamC =ᶠ[nhds (2 : ℂ)]
      fun s : ℂ => - deriv riemannZeta s / riemannZeta s := by
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    simpa [LamC] using h
  have hζeq : riemannZeta =ᶠ[nhds (2 : ℂ)] LSeries (1 : ℕ → ℂ) := by
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact (LSeries_one_eq_riemannZeta hs).symm
  have hζd_eq : deriv riemannZeta =ᶠ[nhds (2 : ℂ)]
      fun s : ℂ => - LSeries (LSeries.logMul (1 : ℕ → ℂ)) s := by
    have hd := hζeq.deriv
    filter_upwards [hd, hopen.mem_nhds hmem] with s hs hs1
    rw [hs]
    have habs1 : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re := by
      rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs1
    exact (LSeries_deriv_eqOn (f := (1 : ℕ → ℂ))) habs1
  have hζ_deriv_has : HasDerivAt (deriv riemannZeta)
      (LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) 2) 2 := by
    have habs1 : LSeries.abscissaOfAbsConv (LSeries.logMul (1 : ℕ → ℂ)) < (2 : ℂ).re := by
      rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one]
      norm_cast
    have h := LSeries_hasDerivAt (f := LSeries.logMul (1 : ℕ → ℂ)) (s := 2) habs1
    have hbase : HasDerivAt (fun s : ℂ => - LSeries (LSeries.logMul (1 : ℕ → ℂ)) s)
        (LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) 2) 2 := by
      simpa [Pi.neg_def] using h.neg
    exact hbase.congr_of_eventuallyEq hζd_eq
  have hZ2eq : iteratedDeriv 2 riemannZeta 2 =
      LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) 2 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    exact hζ_deriv_has.deriv
  have hζ0 : HasDerivAt riemannZeta (deriv riemannZeta 2) 2 :=
    (differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).hasDerivAt
  have hζd0 : HasDerivAt (deriv riemannZeta) (iteratedDeriv 2 riemannZeta 2) 2 := by
    rw [hZ2eq]; exact hζ_deriv_has
  have hR : deriv (fun s : ℂ => - deriv riemannZeta s / riemannZeta s) 2 =
      - (iteratedDeriv 2 riemannZeta 2 / riemannZeta 2 -
        (deriv riemannZeta 2 / riemannZeta 2) ^ 2) := by
    have hquot : HasDerivAt (fun s : ℂ => - deriv riemannZeta s / riemannZeta s)
        (((-iteratedDeriv 2 riemannZeta 2) * riemannZeta 2 -
          (-deriv riemannZeta 2) * deriv riemannZeta 2) / (riemannZeta 2) ^ 2) 2 :=
      (hζd0.neg).div hζ0 hZ0ne
    rw [hquot.deriv]
    field_simp [hZ0ne]
    ring
  have hLderiv_obj : HasDerivAt (LSeries LamC) (- LSeries (LSeries.logMul LamC) 2) 2 :=
    LSeries_hasDerivAt habs
  have hLderiv_eq : deriv (LSeries LamC) 2 = deriv (fun s : ℂ => - deriv riemannZeta s / riemannZeta s) 2 :=
    Filter.EventuallyEq.deriv_eq hLval
  have h1 : deriv (LSeries LamC) 2 = - LSeries (LSeries.logMul LamC) 2 := hLderiv_obj.deriv
  have h2 : deriv (LSeries LamC) 2 =
      - (iteratedDeriv 2 riemannZeta 2 / riemannZeta 2 -
        (deriv riemannZeta 2 / riemannZeta 2) ^ 2) := by rw [hLderiv_eq, hR]
  have h3 : - LSeries (LSeries.logMul LamC) 2 =
      - (iteratedDeriv 2 riemannZeta 2 / riemannZeta 2 -
        (deriv riemannZeta 2 / riemannZeta 2) ^ 2) := by rw [← h1, h2]
  exact (neg_inj.mp h3).symm

private lemma T_realsum_k7q2 :
    (LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2).re
      = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ 2 := by
  let LamC : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have habs : LSeries.abscissaOfAbsConv LamC < (2 : ℂ).re := vonMangoldt_weighted_abscissa_k7q2
  have habs' : LSeries.abscissaOfAbsConv (LSeries.logMul LamC) < (2 : ℂ).re := by
    simpa [LSeries.abscissaOfAbsConv_logMul] using habs
  have hsumm : Summable (LSeries.term (LSeries.logMul LamC) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re habs' 
  have hL : LSeries (LSeries.logMul LamC) 2 = ∑' n : ℕ, LSeries.term (LSeries.logMul LamC) 2 n := rfl
  rw [hL, Complex.re_tsum hsumm]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
      exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    have hden : ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
    simp only [LSeries.logMul, LamC]
    rw [hlog, hden]
    have hcast : (((Real.log (n : ℝ)) : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        (((n : ℝ) ^ 2 : ℝ) : ℂ)) =
        (((ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) / (n : ℝ) ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]

private lemma T_prime_power_tsum_k7q2 :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ 2) =
      ∑' p : ℕ, (if p.Prime then Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) ^ 2 else 0) := by
  have hsumm := weighted_vonMangoldt_summable_k7q2
  have hsupp : Function.support (fun n : ℕ => ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ 2) ⊆
      {n | IsPrimePow n} := by
    intro n hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by intro h; apply hn; simp [h]
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hsumm hsupp]
  have hinner : ∀ p : Nat.Primes,
      (∑' k : ℕ, ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) *
        Real.log (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) /
          ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2)) =
        Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2) := by
    intro p
    have hp : Nat.Prime (p : ℕ) := p.prop
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    set r : ℝ := (((p : ℝ) ^ 2)⁻¹) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      rw [hr, inv_lt_one₀ hp2pos]
      nlinarith
    have hterms : (fun k : ℕ => ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) *
        Real.log (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) /
          ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2)) =
        fun k : ℕ => Real.log (p : ℝ) ^ 2 * (((k : ℝ) + 1) * r ^ (k + 1)) := by
      funext k
      have hΛ : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 1 ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlog : Real.log ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ)) = ((k : ℝ) + 1) * Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
        push_cast; ring
      have hden : ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = ((p : ℝ) ^ 2) ^ (k + 1) := by
        rw [Nat.cast_pow]; push_cast; rw [← pow_mul, ← pow_mul]
        congr 1; ring
      rw [hΛ, hlog, hden]
      rw [hr, inv_pow]
      have hne : ((p : ℝ) ^ 2) ^ (k + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [hterms, tsum_mul_left]
    have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
    have hgeom : (∑' n : ℕ, ((n : ℝ) * r ^ n)) = r / (1 - r) ^ 2 :=
      tsum_coe_mul_geometric_of_norm_lt_one hnorm
    have hsumf : Summable (fun n : ℕ => (n : ℝ) * r ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
    have hshift : (∑' k : ℕ, (((k : ℝ) + 1) * r ^ (k + 1))) = r / (1 - r) ^ 2 := by
      have hcongr : (fun k : ℕ => (((k : ℝ) + 1) * r ^ (k + 1))) =
          fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
        funext k; push_cast; ring
      rw [hcongr, ← hgeom]
      have h := hsumf.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul] at h
      linarith [h]
    rw [hshift]
    have hrval : r / (1 - r) ^ 2 = (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2) := by
      rw [hr]
      have hp2ne : ((p : ℝ) ^ 2) ≠ 0 := by positivity
      have hq : ((p : ℝ) ^ 2) - 1 ≠ 0 := by nlinarith
      field_simp [hp2ne, hq]
      try ring
    rw [hrval]
    ring
  have h1 : (∑' p : Nat.Primes, ∑' k : ℕ,
      ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) *
        Real.log (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) /
          ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2)) =
      ∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2) := by
    apply tsum_congr; exact hinner
  rw [h1]
  have hts : (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2)) =
      ∑' p : ℕ, (if p.Prime then Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2) else 0) := by
    change (∑' x : {p : ℕ // p.Prime},
      (fun p : ℕ => Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2)) (x : ℕ)) = _
    have hsub := tsum_subtype {p : ℕ | p.Prime}
      (fun p : ℕ => Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2))
    trans ∑' p : ℕ, Set.indicator {p : ℕ | p.Prime}
        (fun p : ℕ => Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / (((p : ℝ) ^ 2 - 1) ^ 2)) p
    · exact hsub
    · apply tsum_congr
      intro p
      by_cases hp : p.Prime
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp]
  exact hts

private lemma A2_eq_CU_k7q2 :
    LeanLab.RieselVaughan1983.Lemma2.A2 =
      (∑' n : ℕ, (if n.Prime then
        ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0)) +
      8 * (∑' n : ℕ, (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) else 0)) := by
  have hCsum := C_summable_k7q2
  have hUsum := U_summable_k7q2
  have hpoint : (fun n : ℕ => if n.Prime then
      (8 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) * Real.log (n : ℝ) ^ 2 else 0) =
      fun n : ℕ => (if n.Prime then
        ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0) +
        8 * (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) else 0) := by
    funext n
    by_cases hp : n.Prime
    · simp only [if_pos hp]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hn0.ne', h1, h2]
      ring
    · simp [hp]
  unfold LeanLab.RieselVaughan1983.Lemma2.A2
  rw [hpoint, hCsum.tsum_add (hUsum.mul_left 8), tsum_mul_left]

private lemma T_real_formula_k7q2 :
    (LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2).re =
      (∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2))
        * (12 / Real.pi ^ 2)
      - ((-(∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)))
          * (12 / Real.pi ^ 2)) ^ 2
      + 2 * (Real.log 2) ^ 2 := by
  have h := congrArg Complex.re T_complex_eq_eta_k7q2
  rw [T_complex_eq_logmul_vonMangoldt_k7q2] at h
  simpa only [Complex.ofReal_re] using h

private lemma T_upper_k7q2 :
    (LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2).re
      ≤ (884481835 : ℝ) / 10 ^ 9 := by
  let A : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)
  let B : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2)
  have hTf : (LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2).re =
      B * (12 / Real.pi ^ 2) - ((-A) * (12 / Real.pi ^ 2)) ^ 2 + 2 * (Real.log 2) ^ 2 := by
    rw [T_real_formula_k7q2]
  rw [hTf]
  have hAlo : (-103748176044605459 : ℝ) / 1024000000000000000 ≤ A := Ab_lower_k7q2
  have hAhi : A ≤ (-101316578162136255 : ℝ) / 1000000000000000000 := by simpa using Ab_upper_k7q2
  have hBhi : B ≤ (-128961477091343 : ℝ) / 2560000000000000 := (eta_pp_bounds_k7q2).2
  have hclo := c_lower_k7q2
  have hchi := c_upper_k7q2
  have hlhi := log_two_bounds16_k7q2.2
  have hAneg : A ≤ 0 := by linarith
  have hBneg : B ≤ 0 := by linarith
  set c : ℝ := 12 / Real.pi ^ 2 with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hBc : B * c ≤ ((-128961477091343 : ℝ) / 2560000000000000) * (12158542037 / 10 ^ 10) := by
    have h1 : B * c ≤ ((-128961477091343 : ℝ) / 2560000000000000) * c :=
      mul_le_mul_of_nonneg_right hBhi hcpos.le
    have h2 : ((-128961477091343 : ℝ) / 2560000000000000) * c ≤
        ((-128961477091343 : ℝ) / 2560000000000000) * (12158542037 / 10 ^ 10) := by
      have hcl' : (12158542037 / 10 ^ 10 : ℝ) ≤ c := by rw [hc]; exact hclo
      nlinarith [hBhi, hcpos, hcl']
    linarith
  have hA_hi_neg : A ≤ (-101316578162136255 : ℝ) / 1000000000000000000 := hAhi
  have hAx : (-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10) ≤ (-A) * c := by
    have hAm : (-(-101316578162136255 : ℝ) / 1000000000000000000) ≤ -A := by linarith
    have hcl' : (12158542037 / 10 ^ 10 : ℝ) ≤ c := by rw [hc]; exact hclo
    have hmul : (-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10) ≤
        (-A) * c := by
      have hv1 : 0 ≤ -A := by linarith
      have hx1 : (-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10) ≤
          (-A) * (12158542037 / 10 ^ 10) :=
        mul_le_mul_of_nonneg_right hAm (by norm_num)
      have hx2 : (-A) * (12158542037 / 10 ^ 10) ≤ (-A) * c :=
        mul_le_mul_of_nonneg_left hcl' hv1
      linarith
    exact hmul
  have hxpos : 0 ≤ (-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10) := by norm_num
  have hx2 : ((-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10)) ^ 2 ≤ ((-A) * c) ^ 2 :=
    pow_le_pow_left₀ hxpos hAx 2
  have hlhi' : Real.log 2 ≤ ((6931471805599454 : ℝ) / 10 ^ 16) := by simpa using hlhi
  have hl2sq : (Real.log 2) ^ 2 ≤ ((6931471805599454 : ℝ) / 10 ^ 16) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlhi' 2
  have hrat :
      ((-128961477091343 : ℝ) / 2560000000000000) * (12158542037 / 10 ^ 10)
        - ((-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10)) ^ 2
        + 2 * ((6931471805599454 : ℝ) / 10 ^ 16) ^ 2 ≤ (884481835 : ℝ) / 10 ^ 9 := by norm_num
  have hBht : B * c - ((-A) * c) ^ 2 + 2 * (Real.log 2) ^ 2 ≤
      ((-128961477091343 : ℝ) / 2560000000000000) * (12158542037 / 10 ^ 10)
        - ((-(-101316578162136255 : ℝ) / 1000000000000000000) * (12158542037 / 10 ^ 10)) ^ 2
        + 2 * ((6931471805599454 : ℝ) / 10 ^ 16) ^ 2 := by
    nlinarith [hBc, hx2, hl2sq]
  linarith


private lemma T_eq_UV_k7q2 :
    (LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2).re =
      (∑' n : ℕ, (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) else 0)) +
      (∑' n : ℕ, (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 else 0)) := by
  rw [T_realsum_k7q2, T_prime_power_tsum_k7q2]
  have hU := U_summable_k7q2
  have hV := V_summable_k7q2
  have hfun : (fun p : ℕ => if p.Prime then
      Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) ^ 2 else 0) =
      fun p : ℕ => (if p.Prime then Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 0) +
        (if p.Prime then Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) ^ 2 else 0) := by
    funext p
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [h1]
      ring
    · simp [hp]
  rw [hfun, hU.tsum_add hV]

private lemma A2_upper_k7q2 :
    LeanLab.RieselVaughan1983.Lemma2.A2 ≤ (7701514296324084 : ℝ) / 10 ^ 15 := by
  rw [A2_eq_CU_k7q2]
  let Csum : ℝ := ∑' n : ℕ, (if n.Prime then
    ((6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
      ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) * Real.log (n : ℝ) ^ 2 else 0)
  let Usum : ℝ := ∑' n : ℕ, (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) else 0)
  let Vsum : ℝ := ∑' n : ℕ, (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 else 0)
  have hC : Csum ≤ (1259835616015036 : ℝ) / 10 ^ 15 + (11 : ℝ) / 10 ^ 8 := C_sum_upper_k7q2
  have hV : (79272013711369 : ℝ) / 10 ^ 15 ≤ Vsum := V_part_lower_k7q2
  have hTuv : (LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) 2).re =
      Usum + Vsum := T_eq_UV_k7q2
  have hT := T_upper_k7q2
  have hU : Usum ≤ (884481835 : ℝ) / 10 ^ 9 - (79272013711369 : ℝ) / 10 ^ 15 := by linarith
  have hnum : (1259835616015036 : ℝ) / 10 ^ 15 + (11 : ℝ) / 10 ^ 8
      + 8 * ((884481835 : ℝ) / 10 ^ 9 - (79272013711369 : ℝ) / 10 ^ 15)
      = (7701514296324084 : ℝ) / 10 ^ 15 := by norm_num
  linarith

theorem leaf_A7_lower_k7q2 :
    -(9260623 / 1000000 : ℝ) ≤ LeanLab.RieselVaughan1983.Lemma4From393.A7 (3 / 2) := by
  let A3v : ℝ := LeanLab.RieselVaughan1983.Lemma2.A3
  let A2v : ℝ := LeanLab.RieselVaughan1983.Lemma2.A2
  let gam : ℝ := eulerMascheroniConstant
  let g1v : ℝ := stieltjes1
  let ln2 : ℝ := Real.log 2
  let l : ℝ := Real.log (3 / 2)
  let pv : ℝ := Real.pi
  let lb : ℝ := 602347628 / 10 ^ 8
  let xh : ℝ := (6931471805599454 : ℝ) / 10 ^ 16
  let yh : ℝ := (10986122888 : ℝ) / 10 ^ 10 - (6931471805599453 : ℝ) / 10 ^ 16
  let xl : ℝ := (6931471805599453 : ℝ) / 10 ^ 16
  let yl : ℝ := (10986122885 : ℝ) / 10 ^ 10 - (6931471805599454 : ℝ) / 10 ^ 16
  let ghi : ℝ := ((((11667578183235819423 : ℚ) / 10 ^ 18) - 16 * (6931471805599453 / 10 ^ 16) -
      1 / 131072 + 1 / 34359738368 : ℚ) : ℝ)
  let pil : ℝ := (314159265358979323846 : ℝ) / 10 ^ 20
  have hA7eq : LeanLab.RieselVaughan1983.Lemma4From393.A7 (3 / 2) =
      (2 / 3) * pv ^ 2 + A3v ^ 2 - 8 * gam ^ 2 - 16 * g1v + ln2 ^ 2 - 4 * A2v
        - 4 * A3v * ln2 + l ^ 2 - 2 * A3v * l + 4 * ln2 * l := by
    have hl : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
    unfold LeanLab.RieselVaughan1983.Lemma4From393.A7
      LeanLab.RieselVaughan1983.Lemma3.A7one LeanLab.RieselVaughan1983.Lemma2.A4
    dsimp [A3v, A2v, gam, g1v, ln2, l, pv]
    rw [hl]
    ring
  have hA3lo : lb ≤ A3v := A3_lower_k7q2
  have hgam_lo : (0 : ℝ) ≤ gam := by
    have h := gamma_lo_k7q2
    have hpos : (0 : ℝ) < ((((11667578183235753955 : ℚ) / 10 ^ 18) -
        16 * (6931471805599454 / 10 ^ 16) - 1 / 131072 : ℚ) : ℝ) := by norm_num
    dsimp [gam]; linarith
  have hgam_hi : gam ≤ ghi := by dsimp [gam, ghi]; exact gamma_hi_k7q2
  have hg1 : g1v ≤ (-72815839 : ℝ) / 10 ^ 9 := by dsimp [g1v]; exact g1_upper_k7q2
  have hA2 : A2v ≤ (7701514296324084 : ℝ) / 10 ^ 15 := by dsimp [A2v]; exact A2_upper_k7q2
  have h2lo : (6931471805599453 : ℝ) / 10 ^ 16 ≤ Real.log 2 := by
    have h := log_two_bounds16_k7q2.1
    norm_num at h ⊢
    exact h
  have h2hi : Real.log 2 ≤ (6931471805599454 : ℝ) / 10 ^ 16 := by
    have h := log_two_bounds16_k7q2.2
    norm_num at h ⊢
    exact h
  have hln2hi : ln2 ≤ xh := by dsimp [ln2, xh]; exact h2hi
  have hln2lo : xl ≤ ln2 := by dsimp [ln2, xl]; exact h2lo
  have hl_hi : l ≤ yh := by
    have h3 := Real.log_three_lt_d9
    have hl : l = Real.log 3 - Real.log 2 := by
      dsimp [l]; rw [Real.log_div (by norm_num) (by norm_num)]
    dsimp [ln2, xh, yh]
    have h3' : Real.log 3 < (10986122888 : ℝ) / 10 ^ 10 := by
      have h : (10986122888 : ℝ) / 10 ^ 10 = 1.0986122888 := by norm_num
      rw [h]; exact h3
    linarith
  have hl_lo : yl ≤ l := by
    have h3 := Real.log_three_gt_d9
    have hl : l = Real.log 3 - Real.log 2 := by
      dsimp [l]; rw [Real.log_div (by norm_num) (by norm_num)]
    dsimp [ln2, yl]
    have h3' : (10986122885 : ℝ) / 10 ^ 10 < Real.log 3 := by
      have h : (10986122885 : ℝ) / 10 ^ 10 = 1.0986122885 := by norm_num
      rw [h]; exact h3
    linarith
  have hlbpos : (0 : ℝ) < lb := by dsimp [lb]; norm_num
  have hconst : (0 : ℝ) ≤ 2 * lb - 4 * xh - 2 * yh := by dsimp [lb, xh, yh]; norm_num
  have hpv : pil ≤ pv := by
    dsimp [pv, pil]
    have heq : ((314159265358979323846 : ℝ) / 10 ^ 20) = 3.14159265358979323846 := by norm_num
    rw [heq]
    exact le_of_lt Real.pi_gt_d20
  have hpvpos : 0 ≤ pv := by dsimp [pv]; positivity
  have hA3step : lb ^ 2 - 4 * lb * ln2 - 2 * lb * l ≤ A3v ^ 2 - 4 * A3v * ln2 - 2 * A3v * l := by
    have hfac : (A3v ^ 2 - 4 * A3v * ln2 - 2 * A3v * l) -
        (lb ^ 2 - 4 * lb * ln2 - 2 * lb * l) =
        (A3v - lb) * (A3v + lb - 4 * ln2 - 2 * l) := by ring
    have hfac0 : 0 ≤ (A3v - lb) * (A3v + lb - 4 * ln2 - 2 * l) := by
      apply mul_nonneg (by linarith [hA3lo])
      linarith [hA3lo, hln2hi, hl_hi, hconst]
    linarith [hfac, hfac0]
  have hT : lb ^ 2 - 4 * lb * xh - 2 * lb * yh ≤ lb ^ 2 - 4 * lb * ln2 - 2 * lb * l := by
    have h1 : lb * ln2 ≤ lb * xh := mul_le_mul_of_nonneg_left hln2hi (le_of_lt hlbpos)
    have h2 : lb * l ≤ lb * yh := mul_le_mul_of_nonneg_left hl_hi (le_of_lt hlbpos)
    linarith
  have hxlpos : (0 : ℝ) < xl := by dsimp [xl]; norm_num
  have hylpos : (0 : ℝ) < yl := by dsimp [yl]; norm_num
  have hGstep : ln2 ^ 2 + l ^ 2 + 4 * ln2 * l ≥ xl ^ 2 + yl ^ 2 + 4 * xl * yl := by
    have hdiff : (ln2 ^ 2 + l ^ 2 + 4 * ln2 * l) -
        (xl ^ 2 + yl ^ 2 + 4 * xl * yl) =
        (ln2 - xl) * (ln2 + xl + 4 * l) + (l - yl) * (l + yl + 4 * xl) := by ring
    have h1 : 0 ≤ (ln2 - xl) * (ln2 + xl + 4 * l) := by
      apply mul_nonneg (by linarith [hln2lo])
      linarith [hln2lo, hl_lo, hxlpos, hylpos]
    have h2 : 0 ≤ (l - yl) * (l + yl + 4 * xl) := by
      apply mul_nonneg (by linarith [hl_lo])
      linarith [hln2lo, hl_lo, hxlpos, hylpos]
    linarith [hdiff, h1, h2]
  have hgamstep : - 8 * gam ^ 2 ≥ - 8 * ghi ^ 2 := by
    have hsq : gam ^ 2 ≤ ghi ^ 2 := pow_le_pow_left₀ hgam_lo hgam_hi 2
    nlinarith
  have hg1step : - 16 * g1v ≥ - 16 * ((-72815839 : ℝ) / 10 ^ 9) := by nlinarith
  have hA2step : - 4 * A2v ≥ - 4 * ((7701514296324084 : ℝ) / 10 ^ 15) := by nlinarith
  have hpistep : (2 / 3) * pv ^ 2 ≥ (2 / 3) * pil ^ 2 := by
    have hsq : pil ^ 2 ≤ pv ^ 2 := pow_le_pow_left₀ (by dsimp [pil]; positivity) hpv 2
    exact mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hrat :
      -(9260623 / 1000000 : ℝ) ≤
        (2 / 3) * pil ^ 2 + lb ^ 2
        + (xl ^ 2 + yl ^ 2 + 4 * xl * yl)
        - 4 * lb * xh - 2 * lb * yh
        - 8 * ghi ^ 2 - 16 * ((-72815839 : ℝ) / 10 ^ 9)
        - 4 * ((7701514296324084 : ℝ) / 10 ^ 15) := by
    dsimp [pil, lb, xl, yl, xh, yh, ghi]
    norm_num
  have hA3prime : lb ^ 2 - 4 * lb * xh - 2 * lb * yh ≤
      A3v ^ 2 - 4 * A3v * ln2 - 2 * A3v * l := le_trans hT hA3step
  have hsum : (2 / 3) * pil ^ 2 + (lb ^ 2 - 4 * lb * xh - 2 * lb * yh) + (-8 * ghi ^ 2)
      + (-16 * ((-72815839 : ℝ) / 10 ^ 9)) + (-4 * ((7701514296324084 : ℝ) / 10 ^ 15))
      + (xl ^ 2 + yl ^ 2 + 4 * xl * yl) ≤
      (2 / 3) * pv ^ 2 + (A3v ^ 2 - 4 * A3v * ln2 - 2 * A3v * l) + (-8 * gam ^ 2)
      + (-16 * g1v) + (-4 * A2v) + (ln2 ^ 2 + l ^ 2 + 4 * ln2 * l) := by
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hpistep hA3prime) hgamstep) hg1step) hA2step) hGstep
  have hEge : (2 / 3) * pv ^ 2 + A3v ^ 2 - 8 * gam ^ 2 - 16 * g1v + ln2 ^ 2 - 4 * A2v
      - 4 * A3v * ln2 + l ^ 2 - 2 * A3v * l + 4 * ln2 * l ≥
      (2 / 3) * pil ^ 2 + lb ^ 2 + (xl ^ 2 + yl ^ 2 + 4 * xl * yl)
        - 4 * lb * xh - 2 * lb * yh - 8 * ghi ^ 2
        - 16 * ((-72815839 : ℝ) / 10 ^ 9)
        - 4 * ((7701514296324084 : ℝ) / 10 ^ 15) := by
    convert hsum using 1 <;> ring
  linarith [hA7eq, hEge, hrat]

end
end LeanLab.RieselVaughan1983.DecompF6381AuxK7q2

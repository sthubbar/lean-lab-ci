import LeanLab.LZPowersOfTwo.Burst8MinorBad

open Real MeasureTheory Filter Finset
open LeanLab.LZPowersOfTwo.Burst8P2
noncomputable section

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem tower_step_ge_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) : ∀ k, k + 1 ≤ T k := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      rw [hstep k]
      have hlt := Nat.lt_two_pow_self (n := T k)
      omega

private theorem tower_lt_succ_x9m4v (T : ℕ → ℕ)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) (k : ℕ) : T k < T (k + 1) := by
  rw [hstep k]
  exact Nat.lt_two_pow_self

private theorem tower_mono_x9m4v (T : ℕ → ℕ) (hstep : ∀ k, T (k + 1) = 2 ^ T k)
    {k n : ℕ} (hkn : k ≤ n) : T k ≤ T n := by
  induction hkn with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (le_of_lt (tower_lt_succ_x9m4v T hstep m))

private theorem tower_gap_x9m4v (T : ℕ → ℕ) (hstep : ∀ k, T (k + 1) = 2 ^ T k)
    (n j : ℕ) : T (n + 1 + j) ≥ T (n + 1) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have harg : n + 1 + (j + 1) = (n + 1 + j) + 1 := by omega
      rw [harg, hstep (n + 1 + j)]
      have hlt := Nat.lt_two_pow_self (n := T (n + 1 + j))
      omega

private theorem tower_summable_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ T k) := by
  have hge := tower_step_ge_x9m4v T h0 hstep
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    have h0s : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
    exact (summable_nat_add_iff 1).2 h0s
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeo
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hge k)

private theorem tower_tail_props_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) (n : ℕ) :
    let f : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ T k
    0 < (∑' k : ℕ, f k) - ∑ k ∈ range (n + 1), f k ∧
      (∑' k : ℕ, f k) - ∑ k ∈ range (n + 1), f k ≤
        2 * (1 / 2 : ℝ) ^ (2 ^ T n) := by
  intro f
  have hsum := tower_summable_x9m4v T h0 hstep
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  have hshift_sum : Summable (fun j : ℕ => f (j + (n + 1))) := by
    dsimp [f]
    exact (summable_nat_add_iff (n + 1)).2 hsum
  have htail_eq : (∑' k : ℕ, f k) - ∑ k ∈ range (n + 1), f k =
      ∑' j : ℕ, f (j + (n + 1)) := by
    linarith
  have hpos : 0 < ∑' j : ℕ, f (j + (n + 1)) :=
    hshift_sum.tsum_pos (fun j => by dsimp [f]; positivity) 0 (by dsimp [f]; positivity)
  have hstepn : T (n + 1) = 2 ^ T n := hstep n
  have hterm : ∀ j : ℕ, f (j + (n + 1)) ≤ (1 / 2 : ℝ) ^ (2 ^ T n + j) := by
    intro j
    dsimp [f]
    have hj : T (j + (n + 1)) ≥ 2 ^ T n + j := by
      have := tower_gap_x9m4v T hstep n j
      rw [hstepn] at this
      have heq : j + (n + 1) = n + 1 + j := by omega
      rw [heq]
      exact this
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hgeo2 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (2 ^ T n + j)) := by
    have hg : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
    have hfun : (fun j : ℕ => (1 / 2 : ℝ) ^ (2 ^ T n + j)) =
        fun j : ℕ => (1 / 2 : ℝ) ^ (2 ^ T n) * (1 / 2 : ℝ) ^ j := by
      funext j; exact pow_add _ _ _
    rw [hfun]
    exact hg.mul_left _
  have hle_tsum : ∑' j : ℕ, f (j + (n + 1)) ≤
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (2 ^ T n + j) :=
    Summable.tsum_le_tsum hterm hshift_sum hgeo2
  have hsum_geo : ∑' j : ℕ, (1 / 2 : ℝ) ^ (2 ^ T n + j) =
      2 * (1 / 2 : ℝ) ^ (2 ^ T n) := by
    rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (2 ^ T n + j)) =
        fun j => (1 / 2 : ℝ) ^ (2 ^ T n) * (1 / 2 : ℝ) ^ j by
      funext j; rw [pow_add]]
    rw [tsum_mul_left]
    have hg : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
      have h0g := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      rw [h0g]
      norm_num
    rw [hg]
    ring
  refine ⟨?_, ?_⟩
  · rw [htail_eq]; exact hpos
  · rw [htail_eq]
    calc ∑' j : ℕ, f (j + (n + 1)) ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (2 ^ T n + j) := hle_tsum
      _ = 2 * (1 / 2 : ℝ) ^ (2 ^ T n) := hsum_geo

end X9m4v

namespace X9m4v

private theorem linear_le_two_pow_x9m4v : ∀ k : ℕ, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ (1 : ℕ) := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

private theorem sq_le_two_pow_x9m4v : ∀ N : ℕ, 4 ≤ N → N ^ 2 ≤ 2 ^ N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hlin := linear_le_two_pow_x9m4v k (by omega)
      have hsq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      conv_rhs => rw [pow_succ]
      rw [hsq]
      nlinarith

private theorem mul_lt_two_pow_add_five_x9m4v (N : ℕ) :
    N * (N + 4) + 1 < 2 ^ (N + 4) := by
  have hcases : N < 4 ∨ 4 ≤ N := by omega
  rcases hcases with hsmall | hbig
  · interval_cases N <;> norm_num
  · have hsq := sq_le_two_pow_x9m4v N hbig
    have hpow : 2 ^ (N + 4) = 16 * 2 ^ N := by
      rw [pow_add]; norm_num; ring
    rw [hpow]
    have hN1 : N ≤ 2 ^ N := le_of_lt Nat.lt_two_pow_self
    have hN2 : 4 * N ≤ 4 * 2 ^ N := Nat.mul_le_mul_left 4 hN1
    have hsum : N * (N + 4) + 1 = N * N + 4 * N + 1 := by ring
    rw [hsum]
    nlinarith

private theorem pow_mul_le_pow_mul_x9m4v {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 ^ a * b ≤ 2 ^ b * a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have h2a : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hmul : 2 ^ k ≤ 2 ^ k * a := by
        simpa using Nat.mul_le_mul_left (2 ^ k) ha
      rw [pow_succ]
      calc 2 ^ a * (k + 1) = 2 ^ a * k + 2 ^ a := by ring
        _ ≤ 2 ^ k * a + 2 ^ k := Nat.add_le_add ih h2a
        _ ≤ 2 ^ k * a + 2 ^ k * a := Nat.add_le_add_left hmul _
        _ = 2 ^ k * 2 * a := by ring

private theorem tower_pow_gt_mul_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) (N : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ N * T n + 1 < 2 ^ T n := by
  refine ⟨N + 3, by omega, ?_⟩
  have hge := tower_step_ge_x9m4v T h0 hstep (N + 3)
  have hmono : 2 ^ (N + 4) * T (N + 3) ≤ 2 ^ T (N + 3) * (N + 4) :=
    pow_mul_le_pow_mul_x9m4v (by omega : 1 ≤ N + 4) (by omega : N + 4 ≤ T (N + 3))
  have hmul := mul_lt_two_pow_add_five_x9m4v N
  -- want N * Tn + 1 < 2^(Tn)
  have hTpos : 0 < T (N + 3) := by omega
  have hkey : (N * (N + 4) + 1) * T (N + 3) < 2 ^ (N + 4) * T (N + 3) := by
    exact Nat.mul_lt_mul_of_pos_right (mul_lt_two_pow_add_five_x9m4v N) hTpos
  -- from hmono: 2^T(N+3)*(N+4) ≥ 2^(N+4)*T(N+3)
  have hchain : (N * (N + 4) + 1) * T (N + 3) < 2 ^ T (N + 3) * (N + 4) :=
    hkey.trans_le hmono
  have hTge : N + 4 ≤ T (N + 3) := hge
  have hle : (N * T (N + 3) + 1) * (N + 4) ≤ (N * (N + 4) + 1) * T (N + 3) := by
    have h1 : (N * T (N + 3) + 1) * (N + 4) =
        N * T (N + 3) * (N + 4) + (N + 4) := by ring
    have h2 : (N * (N + 4) + 1) * T (N + 3) =
        N * T (N + 3) * (N + 4) + T (N + 3) := by ring
    rw [h1, h2]
    exact Nat.add_le_add_left hTge _
  have hlt2 : (N * T (N + 3) + 1) * (N + 4) < (2 ^ T (N + 3)) * (N + 4) :=
    lt_of_le_of_lt hle hchain
  exact Nat.lt_of_mul_lt_mul_right hlt2

private theorem tower_lambda_liouville_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) :
    Liouville (-(1 + (∑' k : ℕ, (1 / 2 : ℝ) ^ T k))) := by
  intro N
  have hsum := tower_summable_x9m4v T h0 hstep
  obtain ⟨n, hn1, hnQ⟩ := tower_pow_gt_mul_x9m4v T h0 hstep N
  set Q : ℕ := 2 ^ T n with hQdef
  set S : ℕ := ∑ k ∈ range (n + 1), 2 ^ (T n - T k) with hSdef
  set tau : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ T k with htaudef
  have hQpos : 0 < Q := by positivity
  have hQreal : (Q : ℝ) = (2 : ℝ) ^ T n := by
    rw [hQdef]; push_cast; ring
  have hpartial : ∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k = (S : ℝ) / (Q : ℝ) := by
    have hterm : ∀ k ∈ range (n + 1),
        (1 / 2 : ℝ) ^ T k = (2 : ℝ) ^ (T n - T k) / (2 : ℝ) ^ T n := by
      intro k hk
      have hkn : k ≤ n := by
        have := mem_range.mp hk; omega
      have hTle : T k ≤ T n := tower_mono_x9m4v T hstep hkn
      have hpos2 : (0 : ℝ) < 2 := by norm_num
      have hpos2n : (2 : ℝ) ^ T n ≠ 0 := by positivity
      have hps := pow_sub₀ (2 : ℝ) (by norm_num) hTle
      have hhalfinv : (1 / 2 : ℝ) ^ T k = ((2 : ℝ) ^ T k)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
      rw [hhalfinv, hps]
      field_simp [hpos2n]
    calc ∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k
        = ∑ k ∈ range (n + 1), (2 : ℝ) ^ (T n - T k) / (2 : ℝ) ^ T n :=
          Finset.sum_congr rfl hterm
      _ = (∑ k ∈ range (n + 1), (2 : ℝ) ^ (T n - T k)) / (2 : ℝ) ^ T n := by
          rw [Finset.sum_div]
      _ = (S : ℝ) / (2 : ℝ) ^ T n := by
          congr 1
          rw [hSdef]; push_cast; ring
      _ = (S : ℝ) / (Q : ℝ) := by rw [hQreal]
  have htail := tower_tail_props_x9m4v T h0 hstep n
  -- tail is tau - partial
  have htail_eq : tau - (S : ℝ) / (Q : ℝ) =
      (∑' k : ℕ, (1 / 2 : ℝ) ^ T k) - ∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k := by
    rw [hpartial, htaudef]
  have htail_pos : 0 < tau - (S : ℝ) / (Q : ℝ) := by rw [htail_eq]; exact htail.1
  have htail_le : tau - (S : ℝ) / (Q : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ Q := by
    rw [htail_eq]
    simpa [hQdef] using htail.2
  -- basic bounds
  have hQge4 : 4 ≤ Q := by
    have hge := tower_step_ge_x9m4v T h0 hstep n
    -- T n ≥ n+1 ≥ 2 since n≥1; so Q=2^(Tn)≥4
    rw [hQdef]
    have hT2 : 2 ≤ T n := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ T n := Nat.pow_le_pow_right (by norm_num) hT2
  have hb1 : (1 : ℤ) < (Q : ℤ) := by omega
  let b : ℤ := (Q : ℤ)
  let a : ℤ := -((Q + S : ℕ) : ℤ)
  have hx : -(1 + tau) ≠ (a : ℝ) / (b : ℝ) := by
    intro heq
    have hbne : (b : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (Q : ℝ) := by positivity
      simp [b, this.ne']
    have hratio : (a : ℝ) / (b : ℝ) = -(1 + (S : ℝ) / (Q : ℝ)) := by
      simp only [a, b]
      push_cast
      field_simp [show (Q : ℝ) ≠ 0 by positivity]
    rw [hratio] at heq
    have : tau - (S : ℝ) / (Q : ℝ) = 0 := by linarith
    linarith [htail_pos]
  have hdist : |(-(1 + tau)) - (a : ℝ) / (b : ℝ)| =
      tau - (S : ℝ) / (Q : ℝ) := by
    have hbne : (b : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (Q : ℝ) := by positivity
      simp [b, this.ne']
    have hratio : (a : ℝ) / (b : ℝ) = -(1 + (S : ℝ) / (Q : ℝ)) := by
      simp only [a, b]
      push_cast
      field_simp [show (Q : ℝ) ≠ 0 by positivity]
    rw [hratio]
    have hneg : (-(1 + tau)) - (-(1 + (S : ℝ) / (Q : ℝ))) =
        -(tau - (S : ℝ) / (Q : ℝ)) := by ring
    rw [hneg, abs_neg, abs_of_pos htail_pos]
  -- Liouvillian bound
  have hbR : (b : ℝ) = (2 : ℝ) ^ T n := by simp [b, hQreal]
  have h2pow : 2 * (1 / 2 : ℝ) ^ Q = (1 / 2 : ℝ) ^ (Q - 1) := by
    have hp := pow_succ (1 / 2 : ℝ) (Q - 1)
    have hQeq : Q - 1 + 1 = Q := by omega
    rw [hQeq] at hp
    rw [hp]
    ring
  have hExp : N * T n < Q - 1 := by omega
  set kk : ℕ := Q - 1 - N * T n with hkkdef
  have hkk : 1 ≤ kk := by omega
  have hsplit : (1 / 2 : ℝ) ^ (Q - 1) =
      (1 / 2 : ℝ) ^ kk * (1 / 2 : ℝ) ^ (N * T n) := by
    rw [← pow_add]
    congr 1
    omega
  have hklt : (1 / 2 : ℝ) ^ kk < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpospow : 0 < (1 / 2 : ℝ) ^ (N * T n) := by positivity
  have hsmall : 2 * (1 / 2 : ℝ) ^ Q < 1 / ((b : ℝ) ^ N) := by
    calc 2 * (1 / 2 : ℝ) ^ Q = (1 / 2 : ℝ) ^ (Q - 1) := h2pow
      _ = (1 / 2 : ℝ) ^ kk * (1 / 2 : ℝ) ^ (N * T n) := hsplit
      _ < 1 * (1 / 2 : ℝ) ^ (N * T n) := by
          exact mul_lt_mul_of_pos_right hklt hpospow
      _ = (1 / 2 : ℝ) ^ (N * T n) := one_mul _
      _ = 1 / ((b : ℝ) ^ N) := by
          rw [hbR]
          have h1 : (1 / 2 : ℝ) ^ (N * T n) = 1 / (2 : ℝ) ^ (N * T n) := by
            rw [one_div_pow]
          rw [h1, ← pow_mul]
          congr 1
          ring
  refine ⟨a, b, hb1, hx, ?_⟩
  rw [hdist]
  exact lt_of_le_of_lt htail_le hsmall

end X9m4v

namespace X9m4v

private theorem tower_tau_bounds_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) :
    (13 / 16 : ℝ) < (∑' k : ℕ, (1 / 2 : ℝ) ^ T k) ∧
      (∑' k : ℕ, (1 / 2 : ℝ) ^ T k) ≤ 1 := by
  have hsum := tower_summable_x9m4v T h0 hstep
  have hge := tower_step_ge_x9m4v T h0 hstep
  constructor
  · have hT0 : T 0 = 1 := h0
    have hT1 : T 1 = 2 := by rw [hstep 0, hT0]; norm_num
    have hT2 : T 2 = 4 := by rw [hstep 1, hT1]; norm_num
    have hT3 : T 3 = 16 := by rw [hstep 2, hT2]; norm_num
    have hsum4_le : ∑ k ∈ range 4, (1 / 2 : ℝ) ^ T k ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ T k :=
      hsum.sum_le_tsum (range 4) (fun k _ => by positivity)
    have hpartial : ∑ k ∈ range 4, (1 / 2 : ℝ) ^ T k =
        (1 / 2 : ℝ) ^ T 0 + (1 / 2 : ℝ) ^ T 1 +
          (1 / 2 : ℝ) ^ T 2 + (1 / 2 : ℝ) ^ T 3 := by
      simp [Finset.sum_range_succ]
    have hval : (13 / 16 : ℝ) < ∑ k ∈ range 4, (1 / 2 : ℝ) ^ T k := by
      rw [hpartial, hT0, hT1, hT2, hT3]
      norm_num
    exact hval.trans_le hsum4_le
  · have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
      have h0s : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
      exact (summable_nat_add_iff 1).2 h0s
    have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ T k ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      fun k => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hge k)
    have hle := Summable.tsum_le_tsum hterm hsum hgeo
    have hval : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
      have hfun : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) =
          fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
        funext k; exact pow_succ _ _
      rw [hfun, tsum_mul_right]
      have hg : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
        have h0g := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        rw [h0g]; norm_num
      rw [hg]; norm_num
    exact hle.trans_eq hval

private theorem transcendental_of_liouville_x9m4v {x : ℝ} (h : Liouville x) :
    Transcendental ℚ x := by
  have hZ : Transcendental ℤ x := h.transcendental
  intro hQ
  exact hZ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hQ)

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem re_character293_x9m4v (u : ℝ) :
    (character293 u).re = Real.cos (2 * Real.pi * u) := by
  unfold character293
  rw [Complex.exp_ofReal_mul_I_re]

private theorem primeSum_re_expand_x9m4v (ε X β : ℝ) :
    (primeSum293 ε X β).re =
      ∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        Real.log p * Real.cos (2 * Real.pi * ((p : ℝ) * β)) := by
  unfold primeSum293
  rw [← Complex.reCLM_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Complex.reCLM_apply]
  rw [Complex.mul_re, re_character293_x9m4v]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem primeSum_near_int_lower_x9m4v (ε X β : ℝ) (k : ℤ)
    (hX : 1 ≤ X) (ht : |β - k| ≤ 1 / (100 * X)) :
    (1 / 2) * (∑ p ∈ (range (⌊X⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)), Real.log p) ≤
      ‖primeSum293 ε X β‖ := by
  set F := (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ))
  have hXpos : 0 < X := by linarith
  have hre : (primeSum293 ε X β).re =
      ∑ p ∈ F, Real.log p * Real.cos (2 * Real.pi * ((p : ℝ) * (β - k))) := by
    have hbase := primeSum_re_expand_x9m4v ε X β
    rw [hbase]
    apply Finset.sum_congr rfl
    intro p hp
    have hpk : (p : ℝ) * β = (p : ℝ) * (β - k) + (((p : ℤ) * k : ℤ) : ℝ) := by
      push_cast; ring
    have hch : character293 ((p : ℝ) * β) = character293 ((p : ℝ) * (β - k)) := by
      rw [hpk, character_add293, character_int353, mul_one]
    have hcos : Real.cos (2 * Real.pi * ((p : ℝ) * β)) =
        Real.cos (2 * Real.pi * ((p : ℝ) * (β - k))) := by
      have hh := congrArg Complex.re hch
      rw [re_character293_x9m4v, re_character293_x9m4v] at hh
      exact hh
    rw [hcos]
  calc (1 / 2) * (∑ p ∈ F, Real.log p)
      = ∑ p ∈ F, (1 / 2) * Real.log p := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ F, Real.log p * Real.cos (2 * Real.pi * ((p : ℝ) * (β - k))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpF := Finset.mem_filter.mp hp
        have hpr : p.Prime := hpF.2.1
        have hpXfloor : p ≤ ⌊X⌋₊ := by
          have := Finset.mem_range.mp hpF.1
          omega
        have hpX : (p : ℝ) ≤ X :=
          (Nat.cast_le.mpr hpXfloor).trans (Nat.floor_le hXpos.le)
        have hplog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        have hpabs : |β - k| ≤ 1 / (100 * X) := ht
        have hpb : |(p : ℝ) * (β - k)| ≤ 1 / 100 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
          calc (p : ℝ) * |β - k| ≤ X * (1 / (100 * X)) := by
                apply mul_le_mul hpX hpabs (abs_nonneg _) hXpos.le
            _ = 1 / 100 := by field_simp
        have hxle : |2 * Real.pi * ((p : ℝ) * (β - k))| ≤ 1 / 10 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hpi : Real.pi ≤ 4 := Real.pi_le_four
          calc (2 * Real.pi) * |(p : ℝ) * (β - k)| ≤ (2 * 4) * (1 / 100) := by
                exact mul_le_mul (by linarith) hpb (abs_nonneg _) (by positivity)
            _ ≤ 1 / 10 := by norm_num
        have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((p : ℝ) * (β - k))) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((p : ℝ) * (β - k)))
          have hx2 : (2 * Real.pi * ((p : ℝ) * (β - k))) ^ 2 ≤ 1 / 100 := by
            have := abs_le.mp hxle
            nlinarith [this.1, this.2]
          linarith
        nlinarith
    _ = (primeSum293 ε X β).re := hre.symm
    _ ≤ ‖primeSum293 ε X β‖ := Complex.re_le_norm _

private theorem primeSum_mass_lower_x9m4v (X β : ℝ) (k : ℤ) (X0 : ℝ)
    (hX0 : ∀ N : ℕ, X0 ≤ (N : ℝ) →
      Real.log 2 * (N : ℝ) ≤ ∑ p ∈ (Icc N (8 * N)).filter Nat.Prime, Real.log p)
    (hX : 200 ≤ X)
    (hx0le : X0 ≤ ((Nat.ceil (X / 100) : ℕ) : ℝ))
    (ht : |β - k| ≤ 1 / (100 * X)) :
    X * Real.log 2 / 1000 ≤ ‖primeSum293 (1 / 100) X β‖ := by
  set N : ℕ := Nat.ceil (X / 100) with hNdef
  have hXpos : 0 < X := by linarith
  have hNge : X / 100 ≤ (N : ℝ) := Nat.le_ceil (X / 100)
  have hNle : (N : ℝ) ≤ X / 100 + 1 := by
    have hlt : X / 100 < ((⌊X / 100⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (X / 100)
    have hNceil : N ≤ ⌊X / 100⌋₊ + 1 := by
      rw [hNdef]
      exact (Nat.ceil_le).mpr hlt.le
    have : (N : ℝ) ≤ ((⌊X / 100⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hNceil
    have hfloor : ((⌊X / 100⌋₊ : ℕ) : ℝ) ≤ X / 100 := Nat.floor_le (by positivity)
    push_cast at this
    linarith
  have hN200 : 8 * (N : ℝ) ≤ X := by
    nlinarith
  have hmass := hX0 N hx0le
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNmass : Real.log 2 * (X / 100) ≤
      ∑ p ∈ (Icc N (8 * N)).filter Nat.Prime, Real.log p := by
    calc Real.log 2 * (X / 100) ≤ Real.log 2 * (N : ℝ) := by
          apply mul_le_mul_of_nonneg_left hNge hlog2pos.le
      _ ≤ _ := hmass
  set F := (range (⌊X⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ (1 / 100 : ℝ) * X ≤ (p : ℝ))
  have hsub : (Icc N (8 * N)).filter Nat.Prime ⊆ F := by
    intro p hp
    have hpI := Finset.mem_filter.mp hp
    have hpIcc := Finset.mem_Icc.mp hpI.1
    have hpprime := hpI.2
    have hpN : (N : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpIcc.1
    have hp8N : (p : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hpIcc.2
    have hpX : (p : ℝ) ≤ X := le_trans hp8N hN200
    have hpNle : (p : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast ((Nat.le_floor_iff hXpos.le).mpr hpX : p ≤ ⌊X⌋₊)
    have hplow : (1 / 100 : ℝ) * X ≤ (p : ℝ) := by
      have := hNge
      linarith
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, hpprime, hplow⟩
    have hpfloor : p ≤ ⌊X⌋₊ := (Nat.le_floor_iff hXpos.le).mpr hpX
    omega
  have hsum_sub : ∑ p ∈ (Icc N (8 * N)).filter Nat.Prime, Real.log p ≤
      ∑ p ∈ F, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
  have hmassX : X * Real.log 2 / 100 ≤ ∑ p ∈ F, Real.log p := by
    calc X * Real.log 2 / 100 = Real.log 2 * (X / 100) := by ring
      _ ≤ ∑ p ∈ (Icc N (8 * N)).filter Nat.Prime, Real.log p := hNmass
      _ ≤ ∑ p ∈ F, Real.log p := hsum_sub
  have hlow := primeSum_near_int_lower_x9m4v (1 / 100) X β k (by linarith) ht
  calc X * Real.log 2 / 1000 = (1 / 2) * (X * Real.log 2 / 100) / 5 := by ring
    _ ≤ (1 / 2) * (X * Real.log 2 / 100) := by
        have : 0 ≤ (1 / 2) * (X * Real.log 2 / 100) := by positivity
        linarith
    _ ≤ (1 / 2) * ∑ p ∈ F, Real.log p := by
        apply mul_le_mul_of_nonneg_left hmassX (by norm_num)
    _ ≤ ‖primeSum293 (1 / 100) X β‖ := hlow

private theorem powerSum_near_int_lower_x9m4v (L β : ℝ) (k : ℤ)
    (hL : 15 ≤ L) (hδ : (2 : ℝ) ^ (⌊L⌋₊) * |β - k| ≤ 1 / 100) :
    nuTr * L < ‖powerSum293 L β‖ := by
  set M : ℕ := ⌊L⌋₊ with hMdef
  have hM1 : 1 ≤ M := by
    have hfloor : L < (M : ℝ) + 1 := by
      rw [hMdef]; exact Nat.lt_floor_add_one L
    have : (15 : ℝ) ≤ L := by exact_mod_cast hL
    have hMr : (14 : ℝ) < (M : ℝ) := by linarith
    have h1r : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h1r
  have hδnonneg : 0 ≤ |β - k| := abs_nonneg _
  have hre : (powerSum293 L β).re =
      ∑ m ∈ Icc 1 M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ m * (β - k))) := by
    unfold powerSum293
    rw [hMdef, ← Complex.reCLM_apply, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Complex.reCLM_apply]
    have hch : character293 ((2 : ℝ) ^ m * β) =
        character293 ((2 : ℝ) ^ m * (β - k)) := by
      have hsplit : (2 : ℝ) ^ m * β =
          (2 : ℝ) ^ m * (β - k) + ((((2 : ℤ) ^ m * k : ℤ) : ℝ)) := by
        push_cast; ring
      rw [hsplit, character_add293, character_int353, mul_one]
    rw [hch, re_character293_x9m4v]
  have hsum_lower : (99 / 100 : ℝ) * (M : ℝ) ≤
      ∑ m ∈ Icc 1 M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ m * (β - k))) := by
    have hcard : ((Icc 1 M).card : ℝ) = (M : ℝ) := by
      rw [Nat.card_Icc]
      have hsub : M + 1 - 1 = M := by omega
      rw [hsub]
    have hterm : ∀ m ∈ Icc 1 M,
        (99 / 100 : ℝ) ≤ Real.cos (2 * Real.pi * ((2 : ℝ) ^ m * (β - k))) := by
      intro m hm
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hpowle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M :=
        pow_le_pow_right₀ (by norm_num) hmM
      have hnonneg : 0 ≤ (2 : ℝ) ^ m := by positivity
      have habs : |(2 : ℝ) ^ m * (β - k)| ≤ 1 / 100 := by
        rw [abs_mul, abs_of_nonneg hnonneg]
        calc (2 : ℝ) ^ m * |β - k| ≤ (2 : ℝ) ^ M * |β - k| :=
              mul_le_mul_of_nonneg_right hpowle hδnonneg
          _ ≤ 1 / 100 := hδ
      have hxle : |2 * Real.pi * ((2 : ℝ) ^ m * (β - k))| ≤ 1 / 10 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        calc (2 * Real.pi) * |(2 : ℝ) ^ m * (β - k)| ≤ (2 * 4) * (1 / 100) := by
              exact mul_le_mul (by linarith) habs (abs_nonneg _) (by positivity)
          _ ≤ 1 / 10 := by norm_num
      have h1 := Real.one_sub_sq_div_two_le_cos
        (x := 2 * Real.pi * ((2 : ℝ) ^ m * (β - k)))
      have hx2 : (2 * Real.pi * ((2 : ℝ) ^ m * (β - k))) ^ 2 ≤ 1 / 100 := by
        have := abs_le.mp hxle
        nlinarith [this.1, this.2]
      linarith
    calc (99 / 100 : ℝ) * (M : ℝ)
        = ∑ m ∈ Icc 1 M, (99 / 100 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
      _ ≤ ∑ m ∈ Icc 1 M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ m * (β - k))) :=
          Finset.sum_le_sum hterm
  have hfloor_lt : L < (M : ℝ) + 1 := by
    rw [hMdef]; exact Nat.lt_floor_add_one L
  have hlow : (92 / 100 : ℝ) * L < (99 / 100 : ℝ) * (M : ℝ) := by
    have hLr : (15 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hnu : nuTr < 92 / 100 := by
    unfold nuTr
    norm_num
  have h1 : nuTr * L < (92 / 100 : ℝ) * L := by
    have hLpos : 0 < L := by linarith
    exact mul_lt_mul_of_pos_right hnu hLpos
  calc nuTr * L < (92 / 100 : ℝ) * L := h1
    _ < (99 / 100 : ℝ) * (M : ℝ) := hlow
    _ ≤ ∑ m ∈ Icc 1 M, Real.cos (2 * Real.pi * ((2 : ℝ) ^ m * (β - k))) := hsum_lower
    _ = (powerSum293 L β).re := hre.symm
    _ ≤ ‖powerSum293 L β‖ := Complex.re_le_norm _

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem tower_T_three_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) : T 3 = 16 := by
  have h1 : T 1 = 2 := by rw [hstep 0, h0]; norm_num
  have h2 : T 2 = 4 := by rw [hstep 1, h1]; norm_num
  have h3 : T 3 = 16 := by rw [hstep 2, h2]; norm_num
  exact h3

private theorem tower_T_ge_16_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n) : 16 ≤ T n := by
  have h3 := tower_T_three_x9m4v T h0 hstep
  have hm := tower_mono_x9m4v T hstep hn
  rwa [h3] at hm

private theorem four_mul_le_two_pow_x9m4v : ∀ t : ℕ, 4 ≤ t → 4 * t ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

private theorem sqrt_le_quarter_x9m4v (Q : ℕ) (hQ : 16 ≤ Q) :
    Nat.sqrt Q ≤ Q / 4 := by
  have hdiv : Q ≤ 4 * (Q / 4) + 3 := by
    have h := Nat.div_add_mod Q 4
    have hm := Nat.mod_lt Q (by norm_num : (0 : ℕ) < 4)
    omega
  have hm4 : 4 ≤ Q / 4 := by omega
  have hlt : Q < (Q / 4 + 1) * (Q / 4 + 1) := by
    nlinarith
  have hsqrtlt : Nat.sqrt Q < Q / 4 + 1 :=
    (Nat.sqrt_lt' (m := Q) (n := Q / 4 + 1)).mpr (by simpa [pow_two] using hlt)
  omega

private theorem tower_Q_big_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n) :
    Nat.sqrt (2 ^ T n) + T n + 31 ≤ 2 ^ T n := by
  have hT := tower_T_ge_16_x9m4v T h0 hstep hn
  set t : ℕ := T n with htdef
  set Q : ℕ := 2 ^ t with hQdef
  have hQ64 : 64 ≤ Q := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsqrt := sqrt_le_quarter_x9m4v Q (by omega)
  have h4t : 4 * t ≤ Q := by
    have := four_mul_le_two_pow_x9m4v t (by omega)
    simpa [Q] using this
  have htle : t ≤ Q / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0 : ℕ) < 4)]
    simpa [mul_comm] using h4t
  have hdvd : 4 ∣ Q := by
    have ht2 : 2 ≤ t := by omega
    have hpow : 2 ^ 2 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht2
    simpa using hpow
  have hQ4 : Q = 4 * (Q / 4) := (Nat.mul_div_cancel' hdvd).symm
  have hm16 : 16 ≤ Q / 4 := by omega
  omega

private theorem cutoff_bounds_step_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n) :
    let τ : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ T k
    let l1 : ℝ := 3 * (1 + τ)
    let X : ℝ := (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21)
    let L : ℝ := cutoff293 2 (fun _ => l1) (1 / 100) X
    (Nat.sqrt (2 ^ T n) : ℝ) + 9 ≤ L ∧
      L ≤ (Nat.sqrt (2 ^ T n) : ℝ) + 21 ∧
      (87 / 16 : ℝ) < l1 ∧ l1 ≤ 6 := by
  intro τ l1 X L
  have htau := tower_tau_bounds_x9m4v T h0 hstep
  have hl1low : (87 / 16 : ℝ) < l1 := by
    dsimp [l1]
    linarith [htau.1]
  have hl1up : l1 ≤ 6 := by
    dsimp [l1]
    linarith [htau.2]
  have hl1pos : 0 < l1 := by linarith
  refine ⟨?_, ?_, hl1low, hl1up⟩
  · -- lower bound on L
    have hsum : ∑ i : Fin 2, |(fun _ => l1) i| = 2 * l1 := by
      simp only [Fin.sum_univ_two, abs_of_pos hl1pos]
      ring
    have hXpos : 0 < X := by
      dsimp [X]; positivity
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLdef : L = Real.log ((1 / 100 : ℝ) * X / (2 * ∑ i : Fin 2, |(fun _ => l1) i|)) /
        Real.log 2 := by
      dsimp [L, cutoff293]
      rw [Real.logb]
    rw [hsum] at hLdef
    have hy_eq : (1 / 100 : ℝ) * X / (2 * (2 * l1)) = X / (400 * l1) := by
      field_simp [hl1pos.ne']; ring
    rw [hy_eq] at hLdef
    have hk : X = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21) := rfl
    have hypos : 0 < X / (400 * l1) := by positivity
    have hylow : (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21 - 12) ≤ X / (400 * l1) := by
      have hk12 : Nat.sqrt (2 ^ T n) + 21 = (Nat.sqrt (2 ^ T n) + 9) + 12 := by omega
      have hpow : X = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 9) * 2 ^ 12 := by
        dsimp [X]
        rw [show Nat.sqrt (2 ^ T n) + 21 = (Nat.sqrt (2 ^ T n) + 9) + 12 by omega, pow_add]
      have hdenle : 400 * l1 ≤ 2 ^ 12 := by
        have : (2 : ℝ) ^ 12 = 4096 := by norm_num
        have h2400 : 400 * l1 ≤ 2400 := by linarith
        norm_num
        linarith
      have hk12' : Nat.sqrt (2 ^ T n) + 21 - 12 = Nat.sqrt (2 ^ T n) + 9 := by omega
      rw [hk12', hpow]
      have hdenpos : 0 < 400 * l1 := by positivity
      have hfrac : 1 ≤ (2 : ℝ) ^ 12 / (400 * l1) := by
        rw [le_div_iff₀ hdenpos]
        simpa using hdenle
      have hpowpos : 0 ≤ (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 9) := by positivity
      calc (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 9)
          = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 9) * 1 := by ring
        _ ≤ (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 9) * ((2 : ℝ) ^ 12 / (400 * l1)) :=
              mul_le_mul_of_nonneg_left hfrac hpowpos
        _ = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 9) * (2 : ℝ) ^ 12 / (400 * l1) := by ring
    have hloglo : ((Nat.sqrt (2 ^ T n) + 9 : ℕ) : ℝ) * Real.log 2 ≤
        Real.log (X / (400 * l1)) := by
      have := Real.log_le_log (by positivity) hylow
      have hpowlog : Real.log ((2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21 - 12)) =
          ((Nat.sqrt (2 ^ T n) + 9 : ℕ) : ℝ) * Real.log 2 := by
        have hk : Nat.sqrt (2 ^ T n) + 21 - 12 = Nat.sqrt (2 ^ T n) + 9 := by omega
        rw [hk, Real.log_pow]
      rwa [hpowlog] at this
    have : ((Nat.sqrt (2 ^ T n) + 9 : ℕ) : ℝ) ≤
        Real.log (X / (400 * l1)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      simpa [mul_comm] using hloglo
    rw [hLdef]
    simpa [mul_comm] using this
  · -- upper bound on L
    have hsum : ∑ i : Fin 2, |(fun _ => l1) i| = 2 * l1 := by
      simp only [Fin.sum_univ_two, abs_of_pos hl1pos]
      ring
    have hLdef : L = Real.log ((1 / 100 : ℝ) * X / (2 * ∑ i : Fin 2, |(fun _ => l1) i|)) /
        Real.log 2 := by
      dsimp [L, cutoff293]; rw [Real.logb]
    rw [hsum] at hLdef
    have hy_eq : (1 / 100 : ℝ) * X / (2 * (2 * l1)) = X / (400 * l1) := by
      field_simp [hl1pos.ne']; ring
    rw [hy_eq] at hLdef
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hypos : 0 < X / (400 * l1) := by
      dsimp [X]; positivity
    have hy_le : X / (400 * l1) ≤ X := by
      apply div_le_self (by dsimp [X]; positivity)
      nlinarith
    have hloghi : Real.log (X / (400 * l1)) ≤ Real.log X :=
      Real.log_le_log hypos hy_le
    have hlogX : Real.log X = ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) * Real.log 2 := by
      dsimp [X]; rw [Real.log_pow]
    rw [hLdef]
    have : Real.log (X / (400 * l1)) / Real.log 2 ≤
        ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      calc Real.log (X / (400 * l1)) ≤ Real.log X := hloghi
        _ = ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) * Real.log 2 := hlogX
    simpa using this

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem tower_partial_mul_Q_x9m4v (T : ℕ → ℕ)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) (n : ℕ) :
    (2 : ℝ) ^ (T n) * (∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k) =
      ((∑ k ∈ range (n + 1), 2 ^ (T n - T k) : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  have hcast : ((∑ k ∈ range (n + 1), 2 ^ (T n - T k) : ℕ) : ℝ) =
      ∑ k ∈ range (n + 1), (2 : ℝ) ^ (T n - T k) := by
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by
    have := mem_range.mp hk; omega
  have hTle : T k ≤ T n := tower_mono_x9m4v T hstep hkn
  have hinv : (1 / 2 : ℝ) ^ T k = ((2 : ℝ) ^ T k)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [hinv, ← pow_sub₀ (2 : ℝ) (by norm_num) hTle]

private theorem tower_l1_alpha0_near_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 1 ≤ n) :
    let τ : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ T k
    let l1 : ℝ := 3 * (1 + τ)
    let Q : ℕ := 2 ^ T n
    let S : ℕ := ∑ k ∈ range (n + 1), 2 ^ (T n - T k)
    |l1 * ((Q : ℝ) / 3) - (((Q + S : ℕ) : ℤ) : ℝ)| ≤
      2 * (1 / 2 : ℝ) ^ (Q - T n) := by
  intro τ l1 Q S
  have htail := tower_tail_props_x9m4v T h0 hstep n
  have hQreal : (Q : ℝ) = (2 : ℝ) ^ (T n) := by
    dsimp [Q]; push_cast; ring
  have hQpos : 0 < (Q : ℝ) := by
    rw [hQreal]; positivity
  have hmul := tower_partial_mul_Q_x9m4v T hstep n
  have hpartial : (∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k) =
      (S : ℝ) / (Q : ℝ) := by
    have hm : (Q : ℝ) * ∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k = (S : ℝ) := by
      rw [hQreal]
      have hcast : ((∑ k ∈ range (n + 1), 2 ^ (T n - T k) : ℕ) : ℝ) = (S : ℝ) := by
        dsimp [S]
      rw [← hcast]
      exact hmul
    rw [eq_div_iff hQpos.ne', mul_comm]
    exact hm
  have htail_eq : τ - (S : ℝ) / (Q : ℝ) =
      (∑' k : ℕ, (1 / 2 : ℝ) ^ T k) -
        ∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ T k := by
    dsimp [τ]
    rw [hpartial]
  have hpos : 0 < τ - (S : ℝ) / (Q : ℝ) := by
    rw [htail_eq]; exact htail.1
  have hle : τ - (S : ℝ) / (Q : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ Q := by
    rw [htail_eq]
    simpa [Q] using htail.2
  have hl1eq : l1 * ((Q : ℝ) / 3) =
      (Q : ℝ) + (S : ℝ) + (Q : ℝ) * (τ - (S : ℝ) / (Q : ℝ)) := by
    dsimp [l1]
    have hτ : τ = (S : ℝ) / (Q : ℝ) + (τ - (S : ℝ) / (Q : ℝ)) := by ring
    rw [hτ]
    field_simp [hQpos.ne']
    ring
  have hdiff : l1 * ((Q : ℝ) / 3) - (((Q + S : ℕ) : ℤ) : ℝ) =
      (Q : ℝ) * (τ - (S : ℝ) / (Q : ℝ)) := by
    rw [hl1eq]
    push_cast
    ring
  rw [hdiff, abs_of_pos (mul_pos hQpos hpos)]
  have hTQ : T n ≤ Q := by
    dsimp [Q]
    exact le_of_lt (Nat.lt_two_pow_self (n := T n))
  have hpowid : (Q : ℝ) * 2 * (1 / 2 : ℝ) ^ Q =
      2 * (1 / 2 : ℝ) ^ (Q - T n) := by
    have hinv : (((1 / 2 : ℝ) ^ T n))⁻¹ = (Q : ℝ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
      dsimp [Q]; push_cast; ring
    have hp := pow_sub₀ (1 / 2 : ℝ) (by norm_num) hTQ
    rw [hinv] at hp
    calc (Q : ℝ) * 2 * (1 / 2 : ℝ) ^ Q
        = 2 * ((1 / 2 : ℝ) ^ Q * (Q : ℝ)) := by ring
      _ = 2 * (1 / 2 : ℝ) ^ (Q - T n) := by rw [← hp]
  calc (Q : ℝ) * (τ - (S : ℝ) / (Q : ℝ))
      ≤ (Q : ℝ) * (2 * (1 / 2 : ℝ) ^ Q) :=
        mul_le_mul_of_nonneg_left hle hQpos.le
    _ = 2 * (1 / 2 : ℝ) ^ (Q - T n) := by
        rw [← hpowid]; ring

private theorem l1_alpha_near_int_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n) (α : ℝ)
    (hα : |α - (((2 ^ T n : ℕ) : ℝ) / 3)| ≤
      1 / (1000 * (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21))) :
    let τ : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ T k
    let l1 : ℝ := 3 * (1 + τ)
    let X : ℝ := (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21)
    ∃ k : ℤ, |l1 * α - (k : ℝ)| ≤ 1 / (100 * X) := by
  intro τ l1 X
  set Q : ℕ := 2 ^ T n with hQdef
  set S : ℕ := ∑ k ∈ range (n + 1), 2 ^ (T n - T k) with hSdef
  have htau := tower_tau_bounds_x9m4v T h0 hstep
  have hl1low : (87 / 16 : ℝ) < l1 := by dsimp [l1]; linarith [htau.1]
  have hl1up : l1 ≤ 6 := by dsimp [l1]; linarith [htau.2]
  have hl1pos : 0 < l1 := by linarith
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hα' : |α - ((Q : ℝ) / 3)| ≤ 1 / (1000 * X) := by
    simpa [Q, X] using hα
  have hα0 := tower_l1_alpha0_near_x9m4v T h0 hstep (n := n) (by omega)
  have hα0' : |l1 * ((Q : ℝ) / 3) - (((Q + S : ℕ) : ℤ) : ℝ)| ≤
      2 * (1 / 2 : ℝ) ^ (Q - T n) := by
    simpa [τ, l1, Q, S] using hα0
  -- tail bound to 1/(512 X)
  set s : ℕ := Nat.sqrt Q with hsdef
  have hQeq : Q = 2 ^ T n := hQdef
  have hbig := tower_Q_big_x9m4v T h0 hstep hn
  have hbig' : s + T n + 31 ≤ Q := by simpa [s, Q] using hbig
  have hE : s + 30 ≤ Q - T n - 1 := by omega
  have hQT1 : 1 ≤ Q - T n := by omega
  have htail_small : 2 * (1 / 2 : ℝ) ^ (Q - T n) ≤ 1 / (512 * X) := by
    have hLHS : 2 * (1 / 2 : ℝ) ^ (Q - T n) =
        (1 / 2 : ℝ) ^ (Q - T n - 1) := by
      have hq : Q - T n = (Q - T n - 1) + 1 := by omega
      conv_lhs => rw [hq, pow_succ]
      ring
    have hRHS : 1 / (512 * X) = (1 / 2 : ℝ) ^ (s + 30) := by
      dsimp [X]
      have hden : (512 : ℝ) * (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21) =
          (2 : ℝ) ^ (s + 30) := by
        have h512 : (512 : ℝ) = 2 ^ 9 := by norm_num
        have hsq : Nat.sqrt (2 ^ T n) = s := by simp [s, Q, hQdef]
        rw [h512, hsq, ← pow_add]
        congr 1; omega
      rw [hden, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
    rw [hLHS, hRHS]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hE
  -- combine
  have hstep1 : |l1 * α - (((Q + S : ℕ) : ℤ) : ℝ)| ≤
      l1 * |α - ((Q : ℝ) / 3)| + 2 * (1 / 2 : ℝ) ^ (Q - T n) := by
    have htri : |l1 * α - (((Q + S : ℕ) : ℤ) : ℝ)| ≤
        |l1 * α - l1 * ((Q : ℝ) / 3)| +
          |l1 * ((Q : ℝ) / 3) - (((Q + S : ℕ) : ℤ) : ℝ)| := by
      have := abs_add_le (l1 * α - l1 * ((Q : ℝ) / 3))
        (l1 * ((Q : ℝ) / 3) - (((Q + S : ℕ) : ℤ) : ℝ))
      have hsum : (l1 * α - l1 * ((Q : ℝ) / 3)) +
          (l1 * ((Q : ℝ) / 3) - (((Q + S : ℕ) : ℤ) : ℝ)) =
          l1 * α - (((Q + S : ℕ) : ℤ) : ℝ) := by ring
      rwa [hsum] at this
    have hfirst : |l1 * α - l1 * ((Q : ℝ) / 3)| =
        l1 * |α - ((Q : ℝ) / 3)| := by
      rw [show l1 * α - l1 * ((Q : ℝ) / 3) = l1 * (α - (Q : ℝ) / 3) by ring,
        abs_mul, abs_of_pos hl1pos]
    rw [hfirst] at htri
    linarith [htri, hα0']
  have hfirst_le : l1 * |α - ((Q : ℝ) / 3)| ≤ 6 / (1000 * X) := by
    calc l1 * |α - ((Q : ℝ) / 3)| ≤ 6 * (1 / (1000 * X)) :=
          mul_le_mul hl1up hα' (abs_nonneg _) (by norm_num)
      _ = 6 / (1000 * X) := by ring
  have hconst : (6 : ℝ) / 1000 + 1 / 512 ≤ 1 / 100 := by norm_num
  have hcombine : 6 / (1000 * X) + 1 / (512 * X) ≤ 1 / (100 * X) := by
    calc 6 / (1000 * X) + 1 / (512 * X)
        = ((6 : ℝ) / 1000 + 1 / 512) / X := by field_simp [hXpos.ne']
      _ ≤ (1 / 100) / X := div_le_div_of_nonneg_right hconst hXpos.le
      _ = 1 / (100 * X) := by field_simp
  refine ⟨((Q + S : ℕ) : ℤ), ?_⟩
  calc |l1 * α - (((Q + S : ℕ) : ℤ) : ℝ)|
      ≤ 6 / (1000 * X) + 1 / (512 * X) := by
        have h1 := hfirst_le
        have h2 := htail_small
        linarith [hstep1]
    _ ≤ 1 / (100 * X) := hcombine

private theorem l2_alpha_near_int_x9m4v (T : ℕ → ℕ) {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ}
    (hα : |α - (((2 ^ T n : ℕ) : ℝ) / 3)| ≤
      1 / (1000 * (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21))) :
    let X : ℝ := (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21)
    |(-3 : ℝ) * α - ((-(((2 ^ T n : ℕ) : ℤ)) : ℝ))| ≤ 1 / (100 * X) := by
  intro X
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hdiff : (-3 : ℝ) * α - ((-(((2 ^ T n : ℕ) : ℤ)) : ℝ)) =
      -3 * (α - (((2 ^ T n : ℕ) : ℝ) / 3)) := by push_cast; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc (3 : ℝ) * |α - (((2 ^ T n : ℕ) : ℝ) / 3)|
      ≤ 3 * (1 / (1000 * X)) := by
        exact mul_le_mul_of_nonneg_left hα (by norm_num)
    _ = 3 / (1000 * X) := by ring
    _ ≤ 1 / (100 * X) := by
        have : (3 : ℝ) / (1000 * X) = (3 / 1000) / X := by field_simp [hXpos.ne']
        have hc : (3 : ℝ) / 1000 ≤ 1 / 100 := by norm_num
        rw [this]
        calc (3 / 1000 : ℝ) / X ≤ (1 / 100) / X :=
              div_le_div_of_nonneg_right hc hXpos.le
          _ = 1 / (100 * X) := by field_simp

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem tower_T_even_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, T n = 2 * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hstep m]
  have hpos : 0 < T m := by
    have := tower_step_ge_x9m4v T h0 hstep m
    omega
  refine ⟨2 ^ (T m - 1), ?_⟩
  conv_lhs => rw [show T m = (T m - 1) + 1 by omega]
  rw [pow_succ]
  ring

private theorem four_pow_mod_three_x9m4v : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]

private theorem tower_Q_mod_three_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ T n) % 3 = 1 := by
  obtain ⟨k, hk⟩ := tower_T_even_x9m4v T h0 hstep hn
  have hpow : 2 ^ T n = 4 ^ k := by
    rw [hk, pow_mul]
    norm_num
  rw [hpow]
  exact four_pow_mod_three_x9m4v k

private theorem kernel_lower_step_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n)
    (X L α : ℝ)
    (hXdef : X = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21))
    (hLge : (Nat.sqrt (2 ^ T n) : ℝ) + 9 ≤ L)
    (hLle : L ≤ (Nat.sqrt (2 ^ T n) : ℝ) + 21)
    (hα : |α - (((2 ^ T n : ℕ) : ℝ) / 3)| ≤ 1 / (1000 * X)) :
    1 / (1024 * (L ^ 2 + 3) ^ 2) ≤ kernel293 1 α := by
  set Q : ℕ := 2 ^ T n with hQdef
  set s : ℕ := Nat.sqrt Q with hsdef
  have hQeq : Q = 2 ^ T n := hQdef
  have hQ16 : 16 ≤ Q := by
    have hT := tower_T_ge_16_x9m4v T h0 hstep hn
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ T n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hXpos : 0 < X := by rw [hXdef]; positivity
  have hXge1 : 1 ≤ X := by
    rw [hXdef]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hw : 1 / (1000 * X) ≤ 1 / 1000 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hα' : |α - ((Q : ℝ) / 3)| ≤ 1 / (1000 * X) := by
    simpa [Q] using hα
  have hαpos : 0 < α := by
    have hQreal : (Q : ℝ) = (2 : ℝ) ^ T n := by dsimp [Q]; push_cast; ring
    have hQcast : (Q : ℝ) ≥ 16 := by exact_mod_cast hQ16
    have hw1000 : 1 / (1000 * X) ≤ 1 / 1000 := hw
    have habs := abs_le.mp hα'
    have : α ≥ (Q : ℝ) / 3 - 1 / 1000 := by linarith [habs.1]
    linarith
  -- Q mod 3
  have hmod : Q % 3 = 1 := by
    have hm := tower_Q_mod_three_x9m4v T h0 hstep (n := n) (by omega)
    simpa [Q] using hm
  set q : ℕ := Q / 3 with hqdef
  have hQeq3 : Q = 3 * q + 1 := by
    have hdm := Nat.div_add_mod Q 3
    rw [hmod] at hdm
    omega
  have hα0eq : ((Q : ℝ) / 3) = (q : ℝ) + 1 / 3 := by
    have hcast : (Q : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast hQeq3
    linarith
  have hsin0 : |Real.sin (Real.pi * ((Q : ℝ) / 3))| = Real.sqrt 3 / 2 := by
    have h1 : Real.sin (Real.pi * ((Q : ℝ) / 3)) =
        (-1 : ℝ) ^ q * Real.sin (Real.pi / 3) := by
      rw [hα0eq]
      have harg : Real.pi * ((q : ℝ) + 1 / 3) =
          Real.pi / 3 + ((q : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_add_int_mul_pi, zpow_natCast]
    rw [h1, abs_mul, Real.sin_pi_div_three]
    have hsqpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
    rw [abs_of_nonneg hsqpos]
    have habsone : |(-1 : ℝ) ^ q| = 1 := by
      rw [abs_pow]
      norm_num
    rw [habsone, one_mul]
  have hsqrt12 : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hαdist : |α - ((Q : ℝ) / 3)| ≤ 1 / 1000 := by
    exact le_trans hα' hw
  have hpiw : Real.pi * |α - ((Q : ℝ) / 3)| ≤ 1 / 4 := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc Real.pi * |α - ((Q : ℝ) / 3)|
        ≤ 4 * (1 / 1000) := by
          exact mul_le_mul hpi4 hαdist (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hargdiff : |Real.pi * α - Real.pi * ((Q : ℝ) / 3)| =
      Real.pi * |α - ((Q : ℝ) / 3)| := by
    rw [show Real.pi * α - Real.pi * ((Q : ℝ) / 3) =
      Real.pi * (α - (Q : ℝ) / 3) by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hlip := Real.abs_sin_sub_sin_le (Real.pi * α)
    (Real.pi * ((Q : ℝ) / 3))
  have hsin_abs : (1 / 4 : ℝ) ≤ |Real.sin (Real.pi * α)| := by
    have h1 := abs_abs_sub_abs_le_abs_sub (Real.sin (Real.pi * α))
      (Real.sin (Real.pi * ((Q : ℝ) / 3)))
    rw [hsin0] at h1
    have h2 : Real.sqrt 3 / 2 -
        |Real.sin (Real.pi * α) - Real.sin (Real.pi * ((Q : ℝ) / 3))| ≤
        |Real.sin (Real.pi * α)| := by
      have h := (abs_le.mp h1).1
      linarith
    have h3 : |Real.sin (Real.pi * α) - Real.sin (Real.pi * ((Q : ℝ) / 3))| ≤
        Real.pi * |α - ((Q : ℝ) / 3)| := by
      rw [← hargdiff]; exact hlip
    linarith [h2, h3, hpiw, hsqrt12]
  have hsin_sq : (1 / 16 : ℝ) ≤ (Real.sin (Real.pi * α)) ^ 2 := by
    have hsq_abs := sq_abs (Real.sin (Real.pi * α))
    nlinarith [hsin_abs, abs_nonneg (Real.sin (Real.pi * α))]
  -- alpha small
  have hα_le_L2 : α ≤ L ^ 2 + 3 := by
    have hQlt : (Q : ℝ) < ((s : ℝ) + 1) ^ 2 := by
      have hnat : Q < (s + 1) ^ 2 := by
        rw [hsdef, hQdef]
        simpa [pow_two] using Nat.lt_succ_sqrt' (2 ^ T n)
      exact_mod_cast hnat
    have hs0 : (0 : ℕ) ≤ s := Nat.zero_le s
    have hQ3 : (Q : ℝ) / 3 + 1 ≤ ((s : ℝ) + 9) ^ 2 := by
      have hs_cast : (0 : ℝ) ≤ (s : ℝ) := by positivity
      nlinarith [hQlt, sq_nonneg ((s : ℝ) + 9)]
    have hL2ge : ((s : ℝ) + 9) ^ 2 ≤ L ^ 2 := by
      have hLnonneg : 0 ≤ L := by linarith
      have h1 : (s : ℝ) + 9 ≤ L := by simpa [s, Q] using hLge
      nlinarith
    have hαle : α ≤ (Q : ℝ) / 3 + 1 := by
      have h := abs_le.mp hα'
      have hw1 : 1 / (1000 * X) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith [h.2]
    linarith
  have hden_pos : 0 < Real.pi ^ 2 * α ^ 2 := by positivity
  have hden_le : Real.pi ^ 2 * α ^ 2 ≤ 16 * (L ^ 2 + 3) ^ 2 := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
    have hαsq : α ^ 2 ≤ (L ^ 2 + 3) ^ 2 := by
      have : 0 ≤ L ^ 2 + 3 := by positivity
      nlinarith [hα_le_L2, hαpos]
    nlinarith [hpi2, hαsq, sq_nonneg Real.pi, sq_nonneg α]
  have hkern : kernel293 1 α =
      (Real.sin (Real.pi * α)) ^ 2 / (Real.pi ^ 2 * α ^ 2) := by
    unfold kernel293
    simp only [one_mul, mul_one]
    have hαne : α ≠ 0 := ne_of_gt hαpos
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hαne)]
    rw [div_pow, mul_pow]
  rw [hkern]
  have hquot : (1 / 16 : ℝ) / (16 * (L ^ 2 + 3) ^ 2) ≤
      (Real.sin (Real.pi * α)) ^ 2 / (Real.pi ^ 2 * α ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    exact mul_le_mul hsin_sq hden_le (by positivity) (by positivity)
  have htarget : (1 : ℝ) / (1024 * (L ^ 2 + 3) ^ 2) ≤
      (1 / 16 : ℝ) / (16 * (L ^ 2 + 3) ^ 2) := by
    have hM : 0 < L ^ 2 + 3 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hM]
  linarith

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

/-- Elementary Chebyshev lower bound for theta. -/
private theorem theta_linear_lower_x9m4v :
    ∃ X₀ : ℝ, ∀ n : ℕ, X₀ ≤ n →
      (n : ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta n := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by positivity : (0 : ℝ) < Real.log 2 / 16)
  obtain ⟨X, hX⟩ := eventually_atTop.mp he
  refine ⟨max X 16, ?_⟩
  intro n hn
  have hn16 : (16 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hnp : (0 : ℝ) < n := by linarith
  have hb := hX (n : ℝ) ((le_max_left _ _).trans hn)
  simp only [Real.rpow_one, Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (Real.log_natCast_nonneg n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow] at hb
  have hs : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_iff]
    exact ⟨hnp.le, by nlinarith⟩
  have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < n + 1)
      (by linarith : (n : ℝ) + 1 ≤ 2 * n)
    rwa [Real.log_mul (by norm_num) hnp.ne'] at h
  have hsmall : Real.log n ≤ Real.log 2 / 16 * n :=
    hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hconst : Real.log 2 ≤ Real.log 2 / 16 * n := by nlinarith
  have hplus : Real.log ((n : ℝ) + 1) ≤ Real.log 2 / 8 * n := by linarith
  have herr : 2 * Real.sqrt n * Real.log n ≤ Real.log 2 / 8 * n := by
    calc
      _ ≤ 2 * Real.sqrt n * (Real.log 2 / 16 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = Real.log 2 / 8 * (Real.sqrt n) ^ 2 := by ring
      _ = Real.log 2 / 8 * n := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have htheta := Chebyshev.theta_ge n
  nlinarith

/-- A fixed ratio prime interval has positive linear logarithmic mass eventually.
This follows from the elementary Chebyshev bounds. -/
private theorem interval_prime_mass_x9m4v :
    ∃ X₀ : ℝ, ∀ X : ℕ, X₀ ≤ X →
      Real.log 2 * (X : ℝ) ≤
        ∑ p ∈ (Icc X (8 * X)).filter Nat.Prime, Real.log p := by
  classical
  obtain ⟨Y, hY⟩ := theta_linear_lower_x9m4v
  refine ⟨max Y 3, ?_⟩
  intro X hX
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hlow := hY (8 * X) (by push_cast; nlinarith [(le_max_left _ _).trans hX])
  have hupp := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hupp
  let S := (Icc X (8 * X)).filter Nat.Prime
  let P := (Icc 0 X).filter Nat.Prime
  have hsub : (Icc 0 (8 * X)).filter Nat.Prime ⊆ P ∪ S := by
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    by_cases h : p ≤ X
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h⟩, hprime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨by omega, (mem_Icc.mp hp).2⟩, hprime⟩)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => Real.log p) (fun p _ _ => Real.log_natCast_nonneg p)
  have hi : 0 ≤ ∑ p ∈ P ∩ S, Real.log p :=
    sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  have he := Finset.sum_union_inter (s₁ := P) (s₂ := S) (f := fun p : ℕ => Real.log p)
  have hcover : Chebyshev.theta (8 * X : ℕ) ≤
      Chebyshev.theta X + ∑ p ∈ S, Real.log p := by
    simp only [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    change (∑ p ∈ (Icc 0 (8 * X)).filter Nat.Prime, Real.log p) ≤
      (∑ p ∈ P, Real.log p) + ∑ p ∈ S, Real.log p
    linarith
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  push_cast at hlow hcover
  dsimp only [S] at hcover
  nlinarith



end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem tower_Q_ge_65536_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n) :
    65536 ≤ 2 ^ T n := by
  have hT := tower_T_ge_16_x9m4v T h0 hstep hn
  calc (65536 : ℕ) = 2 ^ 16 := by norm_num
    _ ≤ 2 ^ T n := Nat.pow_le_pow_right (by norm_num) hT

private theorem in_subset_m2_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n)
    (α τ l1 X L : ℝ)
    (hτ : τ = ∑' k : ℕ, (1 / 2 : ℝ) ^ T k)
    (hl1 : l1 = 3 * (1 + τ))
    (hX : X = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21))
    (hL : L = cutoff293 2 (fun _ => l1) (1 / 100) X)
    (hα : |α - (((2 ^ T n : ℕ) : ℝ) / 3)| ≤ 1 / (1000 * X)) :
    α ∈ m2set 2 nuTr (fun _ => l1) (1 / 100) X := by
  set Q : ℕ := 2 ^ T n with hQdef
  set s : ℕ := Nat.sqrt Q with hsdef
  have hQeq : Q = 2 ^ T n := hQdef
  have hcut := cutoff_bounds_step_x9m4v T h0 hstep hn
  have hLge : (s : ℝ) + 9 ≤ L := by
    simpa [hτ, hl1, hX, hL, s, Q] using hcut.1
  have hLle : L ≤ (s : ℝ) + 21 := by
    simpa [hτ, hl1, hX, hL, s, Q] using hcut.2.1
  have hl1low : (87 / 16 : ℝ) < l1 := by
    simpa [hτ, hl1] using hcut.2.2.1
  have hl1up : l1 ≤ 6 := by
    simpa [hτ, hl1] using hcut.2.2.2
  have hl1pos : 0 < l1 := by linarith
  have hXpos : 0 < X := by rw [hX]; positivity
  have hXge1 : 1 ≤ X := by
    rw [hX]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hQge : 65536 ≤ Q := by
    have := tower_Q_ge_65536_x9m4v T h0 hstep hn
    simpa [Q] using this
  have hα' : |α - ((Q : ℝ) / 3)| ≤ 1 / (1000 * X) := by
    simpa [Q] using hα
  have hwle1000 : 1 / (1000 * X) ≤ 1 / 1000 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hαpos : 0 < α := by
    have hQcast : (Q : ℝ) ≥ 65536 := by exact_mod_cast hQge
    have habs := abs_le.mp hα'
    have : α ≥ (Q : ℝ) / 3 - 1 / 1000 := by linarith [habs.1]
    linarith
  have hαgt1 : 1 < α := by
    have hQcast : (Q : ℝ) ≥ 65536 := by exact_mod_cast hQge
    have habs := abs_le.mp hα'
    have : α ≥ (Q : ℝ) / 3 - 1 / 1000 := by linarith [habs.1]
    linarith
  -- minor membership
  have hminor : α ∈ minor293 X L := by
    constructor
    · -- lower bound
      have hpowle : X ^ (1 / 3 : ℝ) ≤ X :=
        Real.rpow_le_self_of_one_le hXge1 (by norm_num)
      have hle1 : X ^ (1 / 3 : ℝ) / X ≤ 1 := by
        rw [div_le_one hXpos]; exact hpowle
      rw [abs_of_pos hαpos]
      linarith
    · -- upper bound
      rw [abs_of_pos hαpos]
      have hQlt : (Q : ℝ) < ((s : ℝ) + 1) ^ 2 := by
        have hnat : Q < (s + 1) ^ 2 := by
          rw [hsdef, hQdef]
          simpa [pow_two] using Nat.lt_succ_sqrt' (2 ^ T n)
        exact_mod_cast hnat
      have hαle : α ≤ (Q : ℝ) / 3 + 1 := by
        have h := abs_le.mp hα'
        have hw1 : 1 / (1000 * X) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        linarith [h.2]
      have hQ3 : (Q : ℝ) / 3 + 1 ≤ ((s : ℝ) + 9) ^ 2 := by
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
        nlinarith [hQlt, sq_nonneg ((s : ℝ) + 9)]
      have hL2ge : ((s : ℝ) + 9) ^ 2 ≤ L ^ 2 := by
        have hLnn : 0 ≤ L := by linarith
        nlinarith [hLge]
      linarith
  -- badPower membership
  have hbad : α ∈ badPower353 2 nuTr (fun _ => l1) (1 / 100) X := by
    obtain ⟨k, hk⟩ := l1_alpha_near_int_x9m4v T h0 hstep hn α
      (by simpa [hτ, hl1, hX, Q, s] using hα)
    have hpowL : (2 : ℝ) ^ (⌊L⌋₊) ≤ X := by
      have hLpos : 0 ≤ L := by linarith
      have hfloor : ((⌊L⌋₊ : ℕ) : ℝ) ≤ L := Nat.floor_le hLpos
      have hr1 : (2 : ℝ) ^ (⌊L⌋₊) ≤ (2 : ℝ) ^ L := by
        rw [← Real.rpow_natCast (2 : ℝ) (⌊L⌋₊)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
      have hr2 : (2 : ℝ) ^ L ≤ X := by
        have hLle' : L ≤ ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) := by
          simpa [s, Q] using hLle
        rw [hX, ← Real.rpow_natCast (2 : ℝ) (Nat.sqrt (2 ^ T n) + 21)]
        exact Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ))
          (by norm_num : (1 : ℝ) ≤ 2) hLle'
      exact hr1.trans hr2
    have hs15 : 15 ≤ s := by
      rw [hsdef, Nat.le_sqrt]
      have hg : 65536 ≤ Q := hQge
      norm_num
      omega
    have hL15 : (15 : ℝ) ≤ L := by
      have hs15r : (15 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs15
      linarith [hLge]
    have hkR : |l1 * α - (k : ℝ)| ≤
        1 / (100 * (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21)) := by
      simpa [hτ, hl1] using hk
    have hδ : (2 : ℝ) ^ (⌊L⌋₊) * |l1 * α - (k : ℝ)| ≤ 1 / 100 := by
      have hmul := mul_le_mul hpowL hkR (abs_nonneg _) hXpos.le
      have hcalc : X * (1 / (100 * (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21))) = 1 / 100 := by
        rw [hX]
        have hs : s = Nat.sqrt (2 ^ T n) := by simp [s, Q]
        rw [hs]
        field_simp
      linarith [hmul, hcalc]
    have hpower := powerSum_near_int_lower_x9m4v L (l1 * α) k hL15 hδ
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hcut' : cutoff293 2 (fun _ => l1) (1 / 100) X = L := hL.symm
    rw [hcut']
    simpa using hpower
  have hcut'' : cutoff293 2 (fun _ => l1) (1 / 100) X = L := hL.symm
  change α ∈ minor293 X (cutoff293 2 (fun _ => l1) (1 / 100) X) ∩
    badPower353 2 nuTr (fun _ => l1) (1 / 100) X
  rw [hcut'']
  exact ⟨hminor, hbad⟩

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem integral_lower_in_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) {n : ℕ} (hn : 3 ≤ n)
    (τ l1 X L : ℝ)
    (hτ : τ = ∑' k : ℕ, (1 / 2 : ℝ) ^ T k)
    (hl1 : l1 = 3 * (1 + τ))
    (hX : X = (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21))
    (hL : L = cutoff293 2 (fun _ => l1) (1 / 100) X)
    (X0m : ℝ)
    (hX0m : ∀ N : ℕ, X0m ≤ (N : ℝ) →
      Real.log 2 * (N : ℝ) ≤ ∑ p ∈ (Icc N (8 * N)).filter Nat.Prime, Real.log p)
    (hX200 : 200 ≤ X)
    (hx0le : X0m ≤ ((Nat.ceil (X / 100) : ℕ) : ℝ)) :
    (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12 * 500) *
        X ^ 3 / (L ^ 2 + 3) ^ 2 ≤
      ∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) X,
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α := by
  set Q : ℕ := 2 ^ T n with hQdef
  set s : ℕ := Nat.sqrt Q with hsdef
  have hQeq : Q = 2 ^ T n := hQdef
  have hcut := cutoff_bounds_step_x9m4v T h0 hstep hn
  have hLge : (s : ℝ) + 9 ≤ L := by
    simpa [hτ, hl1, hX, hL, s, Q] using hcut.1
  have hLle : L ≤ (s : ℝ) + 21 := by
    simpa [hτ, hl1, hX, hL, s, Q] using hcut.2.1
  have hl1pos : 0 < l1 := by
    have hlow : (87 / 16 : ℝ) < l1 := by
      simpa [hτ, hl1] using hcut.2.2.1
    linarith
  have hXpos : 0 < X := by rw [hX]; positivity
  have hLpos : 0 < L := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
    linarith
  set w : ℝ := 1 / (1000 * X) with hwdef
  set In : Set ℝ := Set.Icc (((Q : ℝ) / 3) - w) (((Q : ℝ) / 3) + w) with hIndef
  -- In subset m2set
  have hIn_sub : In ⊆ m2set 2 nuTr (fun _ => l1) (1 / 100) X := by
    intro α hα
    have hαabs : |α - ((Q : ℝ) / 3)| ≤ 1 / (1000 * X) := by
      rw [abs_le]
      constructor
      · linarith [hα.1]
      · linarith [hα.2]
    have hαform : |α - (((2 ^ T n : ℕ) : ℝ) / 3)| ≤ 1 / (1000 * X) := by
      simpa [Q] using hαabs
    exact in_subset_m2_x9m4v T h0 hstep hn α τ l1 X L hτ hl1 hX hL hαform
  -- pointwise lower bound
  have hpoint : ∀ α ∈ In,
      (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12) * X ^ 4 / (L ^ 2 + 3) ^ 2 ≤
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α := by
    intro α hα
    have hαabs : |α - ((Q : ℝ) / 3)| ≤ 1 / (1000 * X) := by
      rw [abs_le]
      constructor
      · linarith [hα.1]
      · linarith [hα.2]
    have hαform : |α - (((2 ^ T n : ℕ) : ℝ) / 3)| ≤ 1 / (1000 * X) := by
      simpa [Q] using hαabs
    obtain ⟨k1, hk1⟩ := l1_alpha_near_int_x9m4v T h0 hstep hn α
      (by simpa [hτ, hl1, hX] using hαform)
    have hk2raw := l2_alpha_near_int_x9m4v (T := T) (α := α) hn
      (by simpa [hX] using hαform)
    let k2 : ℤ := -(((2 ^ T n : ℕ) : ℤ))
    have hk1' : |l1 * α - (k1 : ℝ)| ≤ 1 / (100 * X) := by
      simpa [hτ, hl1, hX] using hk1
    have hk2' : |(-3 : ℝ) * α - (k2 : ℝ)| ≤ 1 / (100 * X) := by
      simpa [k2, hX] using hk2raw
    have hs1 := primeSum_mass_lower_x9m4v X (l1 * α) k1 X0m hX0m hX200 hx0le hk1'
    have hs2 := primeSum_mass_lower_x9m4v X ((-3) * α) k2 X0m hX0m hX200 hx0le hk2'
    have hker := kernel_lower_step_x9m4v T h0 hstep hn X L α hX hLge hLle hαform
    have hprod : (X * Real.log 2 / 1000) * (X * Real.log 2 / 1000) ≤
        ‖primeSum293 (1 / 100) X (l1 * α)‖ *
          ‖primeSum293 (1 / 100) X ((-3) * α)‖ :=
      mul_le_mul hs1 hs2 (by positivity) (by positivity)
    have hprod2 : ((X * Real.log 2 / 1000) ^ 2) ^ 2 ≤
        (‖primeSum293 (1 / 100) X (l1 * α)‖ *
          ‖primeSum293 (1 / 100) X ((-3) * α)‖) ^ 2 := by
      have hleft : (X * Real.log 2 / 1000) * (X * Real.log 2 / 1000) =
          (X * Real.log 2 / 1000) ^ 2 := by ring
      rw [← hleft]
      exact pow_le_pow_left₀ (by positivity) hprod 2
    have hsq : (X * Real.log 2 / 1000) ^ 4 ≤
        ‖primeSum293 (1 / 100) X (l1 * α) *
          primeSum293 (1 / 100) X ((-3) * α)‖ ^ 2 := by
      rw [norm_mul, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      exact hprod2
    have hmul := mul_le_mul hsq hker (by positivity) (by positivity)
    have hMpos : 0 < L ^ 2 + 3 := by positivity
    have heq : (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12) * X ^ 4 /
          (L ^ 2 + 3) ^ 2 =
        (X * Real.log 2 / 1000) ^ 4 * (1 / (1024 * (L ^ 2 + 3) ^ 2)) := by
      have h1000 : (1000 : ℝ) ^ 4 = (10 : ℝ) ^ 12 := by norm_num
      field_simp [hMpos.ne']
      rw [← h1000]
    rw [heq]
    unfold twoPrimeMoment
    exact hmul
  have hf_nonneg : ∀ α : ℝ, 0 ≤ twoPrimeMoment l1 (-3) 1 (1 / 100) X α := by
    intro α
    unfold twoPrimeMoment
    apply mul_nonneg
    · exact sq_nonneg _
    · exact kernel_nonneg293 1 α
  have hf_int := twoPrimeMoment_integrable_p2 l1 (-3) 1 (1 / 100) X
  have hle1 : (∫ α in In, twoPrimeMoment l1 (-3) 1 (1 / 100) X α) ≤
      ∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) X,
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α := by
    refine MeasureTheory.setIntegral_mono_set (μ := volume)
      (f := twoPrimeMoment l1 (-3) 1 (1 / 100) X) (s := In)
      (t := m2set 2 nuTr (fun _ => l1) (1 / 100) X)
      hf_int.integrableOn ?_ ?_
    · exact Filter.Eventually.of_forall hf_nonneg
    · exact Filter.Eventually.of_forall (fun x hx => hIn_sub hx)
  have hIn_meas : MeasurableSet In := measurableSet_Icc
  have hIn_fin : volume In < ⊤ := by
    simpa [In] using measure_Icc_lt_top (μ := volume)
      (a := ((Q : ℝ) / 3) - w) (b := ((Q : ℝ) / 3) + w)
  have hconst_int : IntegrableOn
      (fun _ : ℝ => (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12) *
        X ^ 4 / (L ^ 2 + 3) ^ 2) In volume :=
    integrableOn_const (by exact ne_of_lt hIn_fin)
  have hle2 : (∫ α in In, (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12) *
        X ^ 4 / (L ^ 2 + 3) ^ 2) ≤
      ∫ α in In, twoPrimeMoment l1 (-3) 1 (1 / 100) X α :=
    MeasureTheory.setIntegral_mono_on hconst_int hf_int.integrableOn hIn_meas hpoint
  have hMpos : 0 < L ^ 2 + 3 := by positivity
  have hconst_val : (∫ α in In, (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12) *
        X ^ 4 / (L ^ 2 + 3) ^ 2) =
      (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12 * 500) *
        X ^ 3 / (L ^ 2 + 3) ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    have hvol : volume.real In = 1 / (500 * X) := by
      rw [hIndef, Real.volume_real_Icc]
      have hsub : ((Q : ℝ) / 3 + w) - ((Q : ℝ) / 3 - w) = 2 * w := by ring
      rw [hsub]
      have h2wpos : 0 ≤ 2 * w := by
        rw [hwdef]; positivity
      rw [max_eq_left h2wpos]
      rw [hwdef]
      field_simp [hXpos.ne']
      norm_num
    rw [hvol]
    field_simp [hXpos.ne', hMpos.ne']
  calc (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12 * 500) *
        X ^ 3 / (L ^ 2 + 3) ^ 2
      = ∫ α in In, (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12) *
        X ^ 4 / (L ^ 2 + 3) ^ 2 := hconst_val.symm
    _ ≤ ∫ α in In, twoPrimeMoment l1 (-3) 1 (1 / 100) X α := hle2
    _ ≤ ∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) X,
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α := hle1

end X9m4v

namespace X9m4v

open LeanLab.LZPowersOfTwo

private theorem sq_le_two_pow_succ_x9m4v : ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 1) := by
  intro n
  by_cases h : n < 4
  · interval_cases n <;> norm_num
  · have hge : 4 ≤ n := by omega
    have h1 := sq_le_two_pow_x9m4v n hge
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private theorem tower_Xf_tendsto_x9m4v (T : ℕ → ℕ) (h0 : T 0 = 1)
    (hstep : ∀ k, T (k + 1) = 2 ^ T k) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21)) atTop atTop := by
  have hge : ∀ n : ℕ, n ≤ Nat.sqrt (2 ^ T n) := by
    intro n
    rw [Nat.le_sqrt]
    have h1 := sq_le_two_pow_succ_x9m4v n
    have hTn := tower_step_ge_x9m4v T h0 hstep n
    have h2 : 2 ^ (n + 1) ≤ 2 ^ T n :=
      Nat.pow_le_pow_right (by norm_num) hTn
    have hnn : n * n = n ^ 2 := by ring
    rw [hnn]
    omega
  have hmono : ∀ n : ℕ, (2 : ℝ) ^ n * (2 : ℝ) ^ 21 ≤
      (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21) := by
    intro n
    have hk : n + 21 ≤ Nat.sqrt (2 ^ T n) + 21 := by
      have hn := hge n
      omega
    have hpow : (2 : ℝ) ^ (n + 21) ≤
        (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21) :=
      pow_le_pow_right₀ (by norm_num) hk
    rw [pow_add] at hpow
    exact hpow
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)
  have h2m : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (2 : ℝ) ^ 21) atTop atTop :=
    h2.atTop_mul_const' (by positivity : (0 : ℝ) < (2 : ℝ) ^ 21)
  exact tendsto_atTop_mono hmono h2m

private theorem growth_ineq_x9m4v (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop,
      C * (X ^ (14 / 5 + 1 / 100 : ℝ) + X ^ (13 / 5 + 1 / 100 : ℝ)) <
        c * X ^ 3 / (Real.log X) ^ 4 := by
  have hlit := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 19 / 100)).bound
    (by positivity : (0 : ℝ) < c / (64 * (2 * C + 1)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlit
  filter_upwards [eventually_ge_atTop (max M 2)] with X hX
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog4pos : 0 < (Real.log X) ^ 4 := by positivity
  rw [lt_div_iff₀ hlog4pos]
  have hb := hM X ((le_max_left _ _).trans hX)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le (4 : ℝ)),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le (19 / 100))] at hb
  have hlog4eq : Real.log X ^ (4 : ℝ) = (Real.log X) ^ 4 :=
    Real.rpow_natCast (Real.log X) 4
  rw [hlog4eq] at hb
  have hsum_le : X ^ (14 / 5 + 1 / 100 : ℝ) + X ^ (13 / 5 + 1 / 100 : ℝ) ≤
      2 * X ^ (281 / 100 : ℝ) := by
    have h2exp : (13 / 5 + 1 / 100 : ℝ) ≤ 281 / 100 := by norm_num
    have h1eq : (14 / 5 + 1 / 100 : ℝ) = 281 / 100 := by norm_num
    have hle1 : X ^ (14 / 5 + 1 / 100 : ℝ) = X ^ (281 / 100 : ℝ) := by rw [h1eq]
    have hle2 : X ^ (13 / 5 + 1 / 100 : ℝ) ≤ X ^ (281 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) h2exp
    linarith
  have hXnonneg : 0 ≤ X := hXpos.le
  have hsum_nonneg : 0 ≤ X ^ (14 / 5 + 1 / 100 : ℝ) + X ^ (13 / 5 + 1 / 100 : ℝ) := by
    positivity
  have hstep1 : C * (X ^ (14 / 5 + 1 / 100 : ℝ) + X ^ (13 / 5 + 1 / 100 : ℝ)) *
      (Real.log X) ^ 4 ≤ C * (2 * X ^ (281 / 100 : ℝ)) * (Real.log X) ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hsum_le hC
  have hstep2 : C * (2 * X ^ (281 / 100 : ℝ)) * (Real.log X) ^ 4 ≤
      C * (2 * X ^ (281 / 100 : ℝ)) *
        (c / (64 * (2 * C + 1)) * X ^ (19 / 100 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left hb
    positivity
  have hprod : X ^ (281 / 100 : ℝ) * X ^ (19 / 100 : ℝ) = X ^ 3 := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_natCast X 3]
    congr 1
    norm_num
  have hstep3 : C * (2 * X ^ (281 / 100 : ℝ)) *
        (c / (64 * (2 * C + 1)) * X ^ (19 / 100 : ℝ)) =
      (2 * C / (64 * (2 * C + 1))) * c * X ^ 3 := by
    rw [← hprod]
    field_simp
  have hcoeff : 2 * C / (64 * (2 * C + 1)) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < 64 * (2 * C + 1))]
    linarith
  have hstep4 : (2 * C / (64 * (2 * C + 1))) * c * X ^ 3 < c * X ^ 3 := by
    have hX3pos : 0 < X ^ 3 := by positivity
    nlinarith [mul_lt_mul_of_pos_right hcoeff (mul_pos hc hX3pos)]
  linarith [hstep1, hstep2, hstep3, hstep4]

theorem not_cook_harman_tr_p2_aux_x9m4v :
    ¬ (type_of% @LeanLab.LZPowersOfTwo.Burst8P2.cook_harman_tr_p2) := by
  intro hcook
  let T : ℕ → ℕ := fun n => Nat.rec 1 (fun _ t => 2 ^ t) n
  have h0 : T 0 = 1 := rfl
  have hstep : ∀ k, T (k + 1) = 2 ^ T k := by intro k; rfl
  let τ : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ T k
  let l1 : ℝ := 3 * (1 + τ)
  let μ : ℕ → ℝ := fun _ => l1
  let Xf : ℕ → ℝ := fun n => (2 : ℝ) ^ (Nat.sqrt (2 ^ T n) + 21)
  have hliou : Liouville (-(1 + τ)) := by
    simpa [τ] using tower_lambda_liouville_x9m4v T h0 hstep
  have hirr : Irrational (-(1 + τ)) := hliou.irrational
  have htr : Transcendental ℚ (-(1 + τ)) := transcendental_of_liouville_x9m4v hliou
  have htau := tower_tau_bounds_x9m4v T h0 hstep
  have hl1low : (87 / 16 : ℝ) < l1 := by dsimp [l1]; linarith [htau.1]
  have hl1up : l1 ≤ 6 := by dsimp [l1]; linarith [htau.2]
  have hl1pos : 0 < l1 := by linarith
  have hlam_eq : l1 / (-3) = -(1 + τ) := by
    dsimp [l1]
    field_simp
  have h1 : 1 < l1 := by linarith
  have h2 : (-3 : ℝ) < -1 := by norm_num
  have hr : 1 ≤ |l1 / (-3)| := by
    rw [hlam_eq]
    have hgt1 : 1 < 1 + τ := by linarith [htau.1]
    have hneg : -(1 + τ) < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith
  have hi : Irrational (l1 / (-3)) := by simpa [hlam_eq] using hirr
  have ht : LeanLab.LZPowersOfTwo.IsTr (l1 / (-3)) := by
    show Transcendental ℚ (l1 / (-3))
    simpa [hlam_eq] using htr
  have hμ : ∀ i : ℕ, μ i ≠ 0 := fun i => ne_of_gt hl1pos
  have hε' : (1 / 100 : ℝ) < 1 / (8 * l1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hspec := hcook 2 l1 (-3) μ 1 (1 / 100)
    (by norm_num) h1 h2 hr hi ht hμ (by norm_num) (by norm_num) hε'
    (1 / 100) (by norm_num)
  rcases hspec with ⟨C, hC, hCforall⟩
  obtain ⟨X0m, hX0m⟩ := interval_prime_mass_x9m4v
  have hXt := tower_Xf_tendsto_x9m4v T h0 hstep
  have hX200ev : ∀ᶠ n : ℕ in atTop, 200 ≤ Xf n :=
    hXt.eventually (eventually_ge_atTop (200 : ℝ))
  have hMev : ∀ᶠ n : ℕ in atTop, 100 * max X0m 0 + 100 ≤ Xf n :=
    hXt.eventually (eventually_ge_atTop (100 * max X0m 0 + 100))
  have hx0ev : ∀ᶠ n : ℕ in atTop,
      X0m ≤ ((Nat.ceil (Xf n / 100) : ℕ) : ℝ) := by
    filter_upwards [hMev] with n hn
    have h1' : Xf n / 100 ≥ max X0m 0 := by linarith
    have h2' : X0m ≤ max X0m 0 := le_max_left _ _
    have h3' : Xf n / 100 ≤ ((Nat.ceil (Xf n / 100) : ℕ) : ℝ) := Nat.le_ceil _
    linarith
  have hN0ev := hX200ev.and hx0ev
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hN0ev
  have hCev : ∀ᶠ n : ℕ in atTop,
      (∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) (Xf n),
          twoPrimeMoment l1 (-3) 1 (1 / 100) (Xf n) α) ≤
        C * ((Xf n) ^ (14 / 5 + 1 / 100 : ℝ) + (Xf n) ^ (13 / 5 + 1 / 100 : ℝ)) := by
    filter_upwards [hXt.eventually hCforall] with n hn
    simpa using hn
  obtain ⟨Nup, hNup⟩ := eventually_atTop.mp hCev
  let c_main : ℝ := (Real.log 2) ^ 4 / (1024 * (10 : ℝ) ^ 12 * 500)
  have hc_main : 0 < c_main := by dsimp [c_main]; positivity
  have hGev : ∀ᶠ n : ℕ in atTop,
      C * ((Xf n) ^ (14 / 5 + 1 / 100 : ℝ) + (Xf n) ^ (13 / 5 + 1 / 100 : ℝ)) <
        (c_main / 64) * (Xf n) ^ 3 / (Real.log (Xf n)) ^ 4 := by
    exact hXt.eventually (growth_ineq_x9m4v (c_main / 64) C (by positivity) hC)
  obtain ⟨Ng, hNg⟩ := eventually_atTop.mp hGev
  set n : ℕ := max N0 (max Nup (max Ng 3)) with hndef
  have hnN0 : N0 ≤ n := le_max_left _ _
  have hnNup : Nup ≤ n :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hnNg : Ng ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn3 : 3 ≤ n := by omega
  set X : ℝ := Xf n with hXdef
  set L : ℝ := cutoff293 2 (fun _ => l1) (1 / 100) X with hLdef
  have hxy := hN0 n hnN0
  have hX200 : 200 ≤ X := hxy.1
  have hx0le : X0m ≤ ((Nat.ceil (X / 100) : ℕ) : ℝ) := hxy.2
  have hlow := integral_lower_in_x9m4v T h0 hstep hn3 τ l1 X L
    rfl rfl rfl rfl X0m hX0m hX200 hx0le
  have hlow' : c_main * X ^ 3 / (L ^ 2 + 3) ^ 2 ≤
      ∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) X,
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α := by
    simpa [c_main] using hlow
  have hcut := cutoff_bounds_step_x9m4v T h0 hstep hn3
  have hLle : L ≤ (Nat.sqrt (2 ^ T n) : ℝ) + 21 := by
    simpa [τ, l1, X, L] using hcut.2.1
  have hLge : (Nat.sqrt (2 ^ T n) : ℝ) + 9 ≤ L := by
    simpa [τ, l1, X, L] using hcut.1
  have hlogX : Real.log X =
      ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [X, Xf]
    rw [Real.log_pow]
  have hlog1 : 1 ≤ Real.log X := by
    rw [hlogX]
    have hcast : ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) =
        (Nat.sqrt (2 ^ T n) : ℝ) + 21 := by push_cast; ring
    rw [hcast]
    have hs0 : (0 : ℝ) ≤ ((Nat.sqrt (2 ^ T n) : ℕ) : ℝ) := by positivity
    have hl2 := Real.log_two_gt_d9
    nlinarith
  have hLle_log : L ≤ 2 * Real.log X := by
    have hl2 := Real.log_two_gt_d9
    have hks : (Nat.sqrt (2 ^ T n) : ℝ) + 21 =
        ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) := by push_cast; ring
    have hk : ((Nat.sqrt (2 ^ T n) + 21 : ℕ) : ℝ) ≤ 2 * Real.log X := by
      rw [hlogX]
      have hlt : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt hl2
      nlinarith
    rw [hks] at hLle
    linarith [hLle, hk]
  have hLpos : 0 ≤ L := by linarith [hLge]
  have hLsq : L ^ 2 + 3 ≤ 8 * (Real.log X) ^ 2 := by
    have hlogpos : 0 < Real.log X := by linarith
    nlinarith [hLle_log, hlog1, hLpos, sq_nonneg (L - 2 * Real.log X)]
  have hLnneg : 0 ≤ L ^ 2 + 3 := by positivity
  have hden_sq : (L ^ 2 + 3) ^ 2 ≤ 64 * (Real.log X) ^ 4 := by
    have hpow := pow_le_pow_left₀ hLnneg hLsq 2
    have hrhs : (8 * (Real.log X) ^ 2) ^ 2 = 64 * (Real.log X) ^ 4 := by ring
    rwa [hrhs] at hpow
  have hlogpos : 0 < Real.log X := by linarith
  have hlow_log : (c_main / 64) * X ^ 3 / (Real.log X) ^ 4 ≤
      c_main * X ^ 3 / (L ^ 2 + 3) ^ 2 := by
    have hpos1 : 0 < (Real.log X) ^ 4 := by positivity
    have hpos2 : 0 < (L ^ 2 + 3) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hX3nn : 0 ≤ c_main * X ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hden_sq hX3nn
    nlinarith
  have h1low : (c_main / 64) * X ^ 3 / (Real.log X) ^ 4 ≤
      ∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) X,
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α :=
    hlow_log.trans hlow'
  have hupper : (∫ α in m2set 2 nuTr (fun _ => l1) (1 / 100) X,
        twoPrimeMoment l1 (-3) 1 (1 / 100) X α) ≤
      C * (X ^ (14 / 5 + 1 / 100 : ℝ) + X ^ (13 / 5 + 1 / 100 : ℝ)) := by
    simpa [X] using hNup n hnNup
  have hgrowth : C * (X ^ (14 / 5 + 1 / 100 : ℝ) + X ^ (13 / 5 + 1 / 100 : ℝ)) <
      (c_main / 64) * X ^ 3 / (Real.log X) ^ 4 := by
    simpa [X] using hNg n hnNg
  linarith [h1low, hupper, hgrowth]

end X9m4v

theorem not_cook_harman_tr_p2 :
    ¬ (type_of% @LeanLab.LZPowersOfTwo.Burst8P2.cook_harman_tr_p2) :=
  X9m4v.not_cook_harman_tr_p2_aux_x9m4v

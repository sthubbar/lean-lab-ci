import LeanLab.HelfgottMajor.SPLIT_vonMangoldt_tsum_eleven_tenths_le
import LeanLab.LiuWang2002.Decomp352a

/-!
# Split of `psi_le_rosser_schoenfeld` (`HelfgottMajor/SPLIT_vonMangoldt_tsum_eleven_tenths_le`)

The target is Rosser and Schoenfeld 1962, Theorem 12, display 3.35 on page 71:
`ψ(x) ≤ 1.03883 x` for `x > 0`.  Its proof, page 77 of the paper, has two ranges:

* `x ≤ 2000`: "By comparison with Gram's Table of `ψ(x)`, Theorem 12 was verified for
  `x ≤ 2000`", the maximum of `ψ(x)/x` there being taken at `x = 113`; since `ψ` is constant
  between integers this is a finite check on `N ≤ 2000`, `psi_le_of_le_two_thousand`, proved
  here by a kernel check of `lcm(1, ..., N) · 100000^N ≤ 282590^N` and `2.82590 ≤ e^{1.03883}`;
* `2000 ≤ x`: "one can complete the proof of Theorem 12 by proving that `ψ(x) ≤ 1.03882 x`
  for `2000 ≤ x`", from Theorem 18, Table III and display 4.12, leaf
  `psi_le_of_two_thousand_le`.

The reduction from real `x` to `⌊x⌋` and the assembly are proved here.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.SplitPsiRosserSchoenfeld

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open Real

/-- `lcmRec n = lcm(1, ..., n)` by the recursion `lcmRec (n + 1) = lcm (lcmRec n) (n + 1)`, a computable form of
Mathlib's `Nat.lcmUpto` for the kernel check below; equal to it by `lcmRec_eq_lcmUpto`.  Helper for
the finite range of Rosser and Schoenfeld 1962 Theorem 12, page 77. -/
def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmRec n) (n + 1)

/-- The kernel checker for `lcm(1, ..., n) · 100000^n ≤ 282590^n`, run with accumulators for
`lcmRec n`, `100000^n` and `282590^n` from `n` on for `k` steps; sound by `chkAux_sound`.  Helper for
the finite range of Rosser and Schoenfeld 1962 Theorem 12, page 77. -/
def chkAux : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, l, a, b => decide (l * a ≤ b) &&
      chkAux k (n + 1) (Nat.lcm l (n + 1)) (a * 100000) (b * 282590)

/-- Soundness of the checker `chkAux`, by induction on the number of steps. -/
theorem chkAux_sound : ∀ k n, chkAux k n (lcmRec n) (100000 ^ n) (282590 ^ n) = true →
    ∀ j < k, lcmRec (n + j) * 100000 ^ (n + j) ≤ 282590 ^ (n + j) := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    simp only [chkAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simpa using h.1
    · have h2 : chkAux k (n + 1) (lcmRec (n + 1)) (100000 ^ (n + 1)) (282590 ^ (n + 1)) = true := by
        simpa [lcmRec, pow_succ] using h.2
      have := ih (n + 1) h2 j (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

/-- The kernel check up to `n = 2000`, by `decide +kernel`. -/
theorem chk : chkAux 2001 0 1 1 1 = true := by decide +kernel

/-- `lcm(1, ..., N) · 100000^N ≤ 282590^N` for `N ≤ 2000`, tightest at `N = 113`. -/
theorem lcmRec_le (N : ℕ) (hN : N ≤ 2000) : lcmRec N * 100000 ^ N ≤ 282590 ^ N := by
  have := chkAux_sound 2001 0 (by simpa [lcmRec] using chk) N (by omega)
  simpa using this

/-- The recursion `lcmRec` computes Mathlib's `Nat.lcmUpto`. -/
theorem lcmRec_eq_lcmUpto (n : ℕ) : lcmRec n = Nat.lcmUpto n := by
  induction n with
  | zero => simp [lcmRec, Nat.lcmUpto]
  | succ n ih =>
    rw [lcmRec, ih, Nat.lcmUpto, Nat.lcmUpto,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), Finset.lcm_insert]
    exact Nat.lcm_comm _ _

/-- `2.82590 ≤ e^{1.03883}`, from `e > 2.7182818283` and the cubic Taylor lower bound for
`e^{0.03883}`; the true value is `2.8259088`. -/
theorem exp_ge : (2.82590 : ℝ) ≤ Real.exp 1.03883 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.03883 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  have h3 : Real.exp 1.03883 = Real.exp 1 * Real.exp 0.03883 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.03883]

/-- Rosser and Schoenfeld 1962, page 77, the range `x ≤ 2000` of Theorem 12, verified there
against Gram's table, proved here; on integers `N ≤ 2000`, `ψ(N) = log lcm(1, ..., N) ≤ 1.03883 N`, tight at
`N = 113` where `ψ(113)/113 = 1.038826...`.  Proof: Mathlib's `psi_eq_log_lcmUpto`, the kernel
check `lcmRec_le` and `exp_ge`. -/
theorem psi_le_of_le_two_thousand (N : ℕ) (hN : N ≤ 2000) :
    Chebyshev.psi N ≤ 1.03883 * N := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hpos : (0 : ℝ) < (Nat.lcmUpto N : ℝ) := by exact_mod_cast Nat.lcmUpto_pos N
  rw [Real.log_le_iff_le_exp hpos]
  have key : (Nat.lcmUpto N : ℝ) ≤ (2.82590 : ℝ) ^ N := by
    have h := lcmRec_le N hN
    rw [lcmRec_eq_lcmUpto] at h
    have h' : (Nat.lcmUpto N : ℝ) * 100000 ^ N ≤ 282590 ^ N := by exact_mod_cast h
    have hp : (0 : ℝ) < 100000 ^ N := by positivity
    rw [show (2.82590 : ℝ) = 282590 / 100000 by norm_num, div_pow, le_div_iff₀ hp]
    exact h'
  refine key.trans ?_
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_ge N

private theorem log_factorial_eq_sum_primesLE_w4n7 {m n : ℕ} (hmn : m ≤ n) :
    Real.log ((m.factorial : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((m.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ m := (Nat.Prime.dvd_factorial hpp).1 (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hle.trans hmn⟩, hpp⟩
  · intro p _; simp

private theorem log_factorial_eq_sum_w4n7 {n : ℕ} (S : Finset (ℕ × ℤ))
    (hpos : ∀ s ∈ S, 1 ≤ s.1) :
    (∑ s ∈ S, (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ)) =
      ∑ p ∈ Nat.primesLE n, Real.log p *
        ∑ s ∈ S, ((s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℝ) := by
  have hterm : ∀ s ∈ S,
      (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ) =
        ∑ p ∈ Nat.primesLE n,
          (s.2 : ℝ) * ((((n / s.1).factorial.factorization p : ℕ) : ℝ) * Real.log p) := by
    intro s hs
    rw [log_factorial_eq_sum_primesLE_w4n7 (Nat.div_le_self n s.1), Finset.mul_sum]
  calc (∑ s ∈ S, (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ))
      = ∑ s ∈ S, ∑ p ∈ Nat.primesLE n,
          (s.2 : ℝ) * ((((n / s.1).factorial.factorization p : ℕ) : ℝ) * Real.log p) :=
        Finset.sum_congr rfl hterm
    _ = ∑ p ∈ Nat.primesLE n, ∑ s ∈ S,
          (s.2 : ℝ) * ((((n / s.1).factorial.factorization p : ℕ) : ℝ) * Real.log p) :=
        Finset.sum_comm
    _ = ∑ p ∈ Nat.primesLE n, Real.log p *
        ∑ s ∈ S, ((s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        push_cast
        ring

private theorem factorial_factorization_eq_sum_w4n7 {m n p : ℕ} (hp : p.Prime) (hmn : m ≤ n) :
    ((m.factorial.factorization p : ℕ) : ℤ) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((m / p ^ i : ℕ) : ℤ) := by
  have hb : Nat.log p m < Nat.log p n + 1 :=
    lt_of_le_of_lt (Nat.log_mono_right hmn) (Nat.lt_succ_self _)
  rw [Nat.factorization_factorial hp hb]
  simp

private theorem bracket_general_w4n7 {S : Finset (ℕ × ℤ)} :
    ∀ (n : ℕ) (p : ℕ), Nat.Prime p →
      (∑ s ∈ S, (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ)) =
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          ∑ s ∈ S, s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) := by
  intro n p hp
  have hterm : ∀ s ∈ S,
      (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) =
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) := by
    intro s _
    rw [factorial_factorization_eq_sum_w4n7 hp (Nat.div_le_self n s.1), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  calc (∑ s ∈ S, (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ))
      = ∑ s ∈ S, ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) := Finset.sum_congr rfl hterm
    _ = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          ∑ s ∈ S, s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) := Finset.sum_comm

private theorem bracket_lower_w4n7 {S : Finset (ℕ × ℤ)} {q : ℕ} (hq : 2 ≤ q)
    (hSall : ∀ k : ℕ, 1 ≤ k →
      (k < q → (1 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)) ∧
      (q ≤ k → (0 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)))
    {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (Nat.log p n : ℤ) - (Nat.log p (n / q) : ℤ) ≤
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        ∑ s ∈ S, s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) := by
  set a := Nat.log p n with ha
  set b := Nat.log p (n / q) with hb
  have hb_le_a : b ≤ a := by
    apply Nat.log_mono_right
    exact Nat.div_le_self n q
  have hterm : ∀ i ∈ Finset.Ico 1 (a + 1),
      (if i ≤ b then (0 : ℤ) else 1) ≤
        ∑ s ∈ S, s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi1 : 1 ≤ i := hi.1
    have hia : i ≤ a := by omega
    have hpow_pos : 0 < p ^ i := pow_pos hp.pos i
    have hpow_le : p ^ i ≤ n := Nat.pow_le_of_le_log (by omega) hia
    have hk1 : 1 ≤ n / p ^ i := (Nat.one_le_div_iff hpow_pos).mpr hpow_le
    split_ifs with hib
    · have hnq_pos : 0 < n / q := by
        by_contra h0
        have hzero : n / q = 0 := le_antisymm (Nat.le_of_not_lt h0) (Nat.zero_le _)
        have hb0 : b = 0 := by rw [hb, hzero]; exact Nat.log_of_lt hp.pos
        omega
      have hpi_le : p ^ i ≤ n / q := Nat.pow_le_of_le_log (by omega) hib
      have hqk : q ≤ n / p ^ i := by
        apply (Nat.le_div_iff_mul_le hpow_pos).mpr
        have h1 : (n / q) * q ≤ n := Nat.div_mul_le_self n q
        have h2 : p ^ i * q ≤ (n / q) * q :=
          Nat.mul_le_mul_right q hpi_le
        nlinarith
      exact (hSall (n / p ^ i) hk1).2 hqk
    · have hklt : n / p ^ i < q := by
        by_contra h
        have hqk : q ≤ n / p ^ i := by omega
        have hqpi : q * p ^ i ≤ n := (Nat.le_div_iff_mul_le hpow_pos).mp hqk
        have hpi_le : p ^ i ≤ n / q := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
          nlinarith
        have hib2 : i ≤ b := Nat.le_log_of_pow_le hp.one_lt hpi_le
        omega
      exact (hSall (n / p ^ i) hk1).1 hklt
  have hsum_le : ∑ i ∈ Finset.Ico 1 (a + 1), (if i ≤ b then (0 : ℤ) else 1) ≤
      ∑ i ∈ Finset.Ico 1 (a + 1),
        ∑ s ∈ S, s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) :=
    Finset.sum_le_sum hterm
  have hrhs : ∑ i ∈ Finset.Ico 1 (a + 1), (if i ≤ b then (0 : ℤ) else 1) =
      (a : ℤ) - b := by
    have hfil : (Finset.Ico 1 (a + 1)).filter (fun i => ¬ i ≤ b) =
        Finset.Ico (b + 1) (a + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    calc ∑ i ∈ Finset.Ico 1 (a + 1), (if i ≤ b then (0 : ℤ) else 1)
        = ∑ i ∈ Finset.Ico 1 (a + 1), (if i ∈ Finset.Ico (b + 1) (a + 1) then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_Ico] at hi
          by_cases h : i ≤ b <;> simp [h, Finset.mem_Ico] <;> omega
      _ = ∑ i ∈ Finset.Ico 1 (a + 1), (if i ∈ Finset.Ico (b + 1) (a + 1) then (1 : ℤ) else 0) := rfl
      _ = ∑ i ∈ (Finset.Ico 1 (a + 1)).filter (fun i => i ∈ Finset.Ico (b + 1) (a + 1)), (1 : ℤ) := by
          rw [Finset.sum_filter]
      _ = (((Finset.Ico 1 (a + 1)).filter (fun i => i ∈ Finset.Ico (b + 1) (a + 1))).card : ℤ) := by simp
      _ = (a : ℤ) - b := by
          have hf2 : (Finset.Ico 1 (a + 1)).filter (fun i => i ∈ Finset.Ico (b + 1) (a + 1)) =
              Finset.Ico (b + 1) (a + 1) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_Ico]
            omega
          rw [hf2, Nat.card_Ico]
          omega
  linarith

private theorem psi_sub_psi_div_eq_w4n7 (n q : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / q : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE n,
        ((Nat.log p n : ℝ) - (Nat.log p (n / q) : ℝ)) * Real.log p := by
  have hsub : ∑ p ∈ Nat.primesLE (n / q), (p.log (n / q) : ℝ) * Real.log p =
      ∑ p ∈ Nat.primesLE n, (p.log (n / q) : ℝ) * Real.log p := by
    apply Finset.sum_subset
    · intro p hp
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self n q), (Nat.mem_primesLE.mp hp).2⟩
    · intro p hp1 hp2
      have hlt : n / q < p := by
        by_contra h
        apply hp2
        exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hp1).2⟩
      rw [Nat.log_of_lt hlt]
      simp
  rw [Chebyshev.psi_eq_sum_mul_log_prime n,
    Chebyshev.psi_eq_sum_mul_log_prime (n / q), hsub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem psi_sub_le_combo_w4n7 {S : Finset (ℕ × ℤ)} {q : ℕ} (hq : 2 ≤ q)
    (hpos : ∀ s ∈ S, 1 ≤ s.1)
    (hSall : ∀ k : ℕ, 1 ≤ k →
      (k < q → (1 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)) ∧
      (q ≤ k → (0 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)))
    {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / q : ℕ) : ℝ) ≤
      ∑ s ∈ S, (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ) := by
  rw [psi_sub_psi_div_eq_w4n7 n q, log_factorial_eq_sum_w4n7 S hpos]
  apply Finset.sum_le_sum
  intro p hp
  have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hlog : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  have hbr := bracket_lower_w4n7 hq hSall hpp hn
  have hbg := bracket_general_w4n7 (S := S) n p hpp
  have hcast : ((∑ s ∈ S, (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℤ) : ℝ) =
      ∑ s ∈ S, ((s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have hlhs : (Nat.log p n : ℝ) - (Nat.log p (n / q) : ℝ) ≤
      ((∑ s ∈ S, (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℤ) : ℝ) := by
    have h2 : ((∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          ∑ s ∈ S, s.2 * (((n / p ^ i) / s.1 : ℕ) : ℤ) : ℤ) : ℝ) =
        ((∑ s ∈ S, (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [hbg]
    rw [← h2]
    have hcastL : ((Nat.log p n : ℤ) - (Nat.log p (n / q) : ℤ) : ℝ) =
        (Nat.log p n : ℝ) - (Nat.log p (n / q) : ℝ) := by push_cast; ring
    rw [← hcastL]
    exact_mod_cast hbr
  calc ((Nat.log p n : ℝ) - (Nat.log p (n / q) : ℝ)) * Real.log p
      ≤ ((∑ s ∈ S, (s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℤ) : ℝ) *
          Real.log p := mul_le_mul_of_nonneg_right hlhs hlog
    _ = Real.log p * ∑ s ∈ S, ((s.2 : ℤ) * (((n / s.1).factorial.factorization p : ℕ) : ℤ) : ℝ) := by
        rw [hcast]; ring

private theorem log_factorial_div_upper_w4n7 {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    Real.log (((n / j).factorial : ℕ) : ℝ) ≤
      ((n : ℝ) / j) * Real.log ((n : ℝ) / j) - ((n : ℝ) / j) +
        Real.log ((n : ℝ) / j) + 1 := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) / j := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < j))]
    simpa using (show (j : ℝ) ≤ n by exact_mod_cast hjn)
  have h := Real.sum_log_le hx1
  rw [Nat.floor_div_eq_div, Real.sum_log_eq_log_factorial] at h
  exact h

private theorem log_factorial_div_lower_w4n7 {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ((n : ℝ) / j) * Real.log ((n : ℝ) / j) - ((n : ℝ) / j) -
        Real.log ((n : ℝ) / j) + 1 ≤
      Real.log (((n / j).factorial : ℕ) : ℝ) := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) / j := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < j))]
    simpa using (show (j : ℝ) ≤ n by exact_mod_cast hjn)
  have h := Real.le_sum_log hx1
  rw [Nat.floor_div_eq_div, Real.sum_log_eq_log_factorial] at h
  exact h

private theorem combo_le_linear_w4n7 {S : Finset (ℕ × ℤ)} {L n : ℕ}
    (hLpos : 0 < L) (hpos : ∀ s ∈ S, 1 ≤ s.1) (hden : ∀ s ∈ S, s.1 ∣ L)
    (hnL : L ≤ n) (hsumL : ∑ s ∈ S, s.2 * ((L / s.1 : ℕ) : ℤ) = 0) :
    (∑ s ∈ S, (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ)) ≤
      (n : ℝ) * (-∑ s ∈ S, (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ)) +
        (∑ s ∈ S, |(s.2 : ℝ)|) * (Real.log (n : ℝ) + 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsumR : ∑ s ∈ S, (s.2 : ℝ) / (s.1 : ℝ) = 0 := by
    have hcast : ((∑ s ∈ S, s.2 * ((L / s.1 : ℕ) : ℤ) : ℤ) : ℝ) =
        (L : ℝ) * ∑ s ∈ S, (s.2 : ℝ) / (s.1 : ℝ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hsd : s.1 ∣ L := hden s hs
      obtain ⟨c, hc⟩ := hsd
      have hs1pos : 0 < s.1 := by have := hpos s hs; omega
      have hsR : (s.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hs1pos)
      have hdivNat : L / s.1 = c := by
        rw [hc, Nat.mul_div_cancel_left c hs1pos]
      rw [hdivNat]
      have hcR : (L : ℝ) = (s.1 : ℝ) * (c : ℝ) := by exact_mod_cast hc
      push_cast
      rw [hcR]
      field_simp [hsR]
    rw [hsumL] at hcast
    push_cast at hcast
    have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hLpos)
    rcases mul_eq_zero.mp hcast.symm with h | h
    · exact absurd h hLne
    · exact h
  have hterm : ∀ s ∈ S,
      (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ) ≤
        (s.2 : ℝ) * (((n : ℝ) / (s.1 : ℝ)) * Real.log ((n : ℝ) / (s.1 : ℝ)) -
          ((n : ℝ) / (s.1 : ℝ))) + |(s.2 : ℝ)| * (Real.log (n : ℝ) + 1) := by
    intro s hs
    have hsj : 1 ≤ s.1 := hpos s hs
    have hsn : s.1 ≤ n := le_trans (Nat.le_of_dvd (by omega) (hden s hs)) hnL
    have hx1 : (1 : ℝ) ≤ (n : ℝ) / (s.1 : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < s.1 by omega))]
      simpa using (show (s.1 : ℝ) ≤ n by exact_mod_cast hsn)
    have hxpos : 0 < (n : ℝ) / (s.1 : ℝ) := by linarith
    have hxle : (n : ℝ) / (s.1 : ℝ) ≤ n := by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < s.1 by omega))]
      have h1 : (1 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hsj
      nlinarith [hnpos]
    have hlogx : Real.log ((n : ℝ) / (s.1 : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hxpos hxle
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    set xr : ℝ := (n : ℝ) / (s.1 : ℝ) with hxr
    set mainr : ℝ := xr * Real.log xr - xr with hmainr
    have hlogx' : Real.log xr ≤ Real.log (n : ℝ) := by rw [hxr]; exact hlogx
    by_cases hu : 0 ≤ (s.2 : ℝ)
    · have hup := log_factorial_div_upper_w4n7 hsj hsn
      have hupper : Real.log (((n / s.1).factorial : ℕ) : ℝ) ≤ mainr + Real.log xr + 1 := by
        rw [hxr, hmainr]; linarith
      have h1 := mul_le_mul_of_nonneg_left hupper hu
      have habs : |(s.2 : ℝ)| = (s.2 : ℝ) := abs_of_nonneg hu
      have h2 : (s.2 : ℝ) * Real.log xr ≤ (s.2 : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogx' hu
      rw [habs]
      calc (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ)
          ≤ (s.2 : ℝ) * (mainr + Real.log xr + 1) := h1
        _ = (s.2 : ℝ) * mainr + (s.2 : ℝ) * Real.log xr + (s.2 : ℝ) := by ring
        _ ≤ (s.2 : ℝ) * mainr + (s.2 : ℝ) * Real.log (n : ℝ) + (s.2 : ℝ) := by linarith
        _ = (s.2 : ℝ) * mainr + (s.2 : ℝ) * (Real.log (n : ℝ) + 1) := by ring
    · have hlt : (s.2 : ℝ) < 0 := lt_of_not_ge hu
      have hlo := log_factorial_div_lower_w4n7 hsj hsn
      have hlow : mainr - Real.log xr + 1 ≤ Real.log (((n / s.1).factorial : ℕ) : ℝ) := by
        rw [hxr, hmainr]; linarith
      have hpos' : 0 ≤ -(s.2 : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left hlow hpos'
      have h1 : (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ) ≤
          (s.2 : ℝ) * (mainr - Real.log xr + 1) := by nlinarith [hm]
      have h2 : (-(s.2 : ℝ)) * Real.log xr ≤ (-(s.2 : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogx' hpos'
      have habs : |(s.2 : ℝ)| = -(s.2 : ℝ) := abs_of_neg hlt
      rw [habs]
      calc (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ)
          ≤ (s.2 : ℝ) * (mainr - Real.log xr + 1) := h1
        _ = (s.2 : ℝ) * mainr + (-(s.2 : ℝ)) * Real.log xr + (s.2 : ℝ) := by ring
        _ ≤ (s.2 : ℝ) * mainr + (-(s.2 : ℝ)) * Real.log (n : ℝ) + (s.2 : ℝ) := by linarith
        _ ≤ (s.2 : ℝ) * mainr + (-(s.2 : ℝ)) * Real.log (n : ℝ) + (-(s.2 : ℝ)) := by linarith
        _ = (s.2 : ℝ) * mainr + (-(s.2 : ℝ)) * (Real.log (n : ℝ) + 1) := by ring
  have hsum1 : ∑ s ∈ S, (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ) ≤
      ∑ s ∈ S, ((s.2 : ℝ) * (((n : ℝ) / (s.1 : ℝ)) * Real.log ((n : ℝ) / (s.1 : ℝ)) -
          ((n : ℝ) / (s.1 : ℝ))) + |(s.2 : ℝ)| * (Real.log (n : ℝ) + 1)) :=
    Finset.sum_le_sum hterm
  have hlin : ∑ s ∈ S, ((s.2 : ℝ) * (((n : ℝ) / (s.1 : ℝ)) * Real.log ((n : ℝ) / (s.1 : ℝ)) -
          ((n : ℝ) / (s.1 : ℝ))) + |(s.2 : ℝ)| * (Real.log (n : ℝ) + 1)) =
      (n : ℝ) * (-∑ s ∈ S, (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ)) +
        (∑ s ∈ S, |(s.2 : ℝ)|) * (Real.log (n : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    have hlogdiv : ∀ s ∈ S, Real.log ((n : ℝ) / (s.1 : ℝ)) =
        Real.log (n : ℝ) - Real.log (s.1 : ℝ) := by
      intro s hs
      have hs1 : s.1 ≠ 0 := by have := hpos s hs; omega
      rw [Real.log_div hnpos.ne' (by exact_mod_cast hs1)]
    calc ∑ s ∈ S, (s.2 : ℝ) * (((n : ℝ) / (s.1 : ℝ)) * Real.log ((n : ℝ) / (s.1 : ℝ)) -
            ((n : ℝ) / (s.1 : ℝ)))
        = ∑ s ∈ S, ((n : ℝ) * Real.log (n : ℝ) * ((s.2 : ℝ) / (s.1 : ℝ)) -
            (n : ℝ) * ((s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ)) -
            (n : ℝ) * ((s.2 : ℝ) / (s.1 : ℝ))) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [hlogdiv s hs]
          have hs1 : (s.1 : ℝ) ≠ 0 := by
            have := hpos s hs
            exact_mod_cast (show s.1 ≠ 0 by omega)
          field_simp [hs1]
      _ = (n : ℝ) * Real.log (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) / (s.1 : ℝ) -
            (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ) -
            (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) / (s.1 : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (n : ℝ) * (-∑ s ∈ S, (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ)) := by
          rw [hsumR]; ring
  linarith [hsum1, hlin]

private theorem psi_le_of_le_2000_real_w4n7 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2000) :
    Chebyshev.psi y ≤ 1.03883 * y := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have hfl : ⌊y⌋₊ ≤ 2000 := Nat.floor_le_of_le hy
  have hflR : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hpos : (0 : ℝ) ≤ 1.03883 := by norm_num
  calc Chebyshev.psi (⌊y⌋₊ : ℝ) ≤ 1.03883 * (⌊y⌋₊ : ℝ) :=
        psi_le_of_le_two_thousand ⌊y⌋₊ hfl
    _ ≤ 1.03883 * y := mul_le_mul_of_nonneg_left hflR hpos

private theorem rpow_sum_bound_w4n7 {x : ℝ} (hx : 2000 ≤ x) :
    x ^ ((2 : ℝ)⁻¹) + x ^ ((3 : ℝ)⁻¹) + x ^ ((5 : ℝ)⁻¹) ≤ (0.0336 : ℝ) * x := by
  have hx0 : 0 ≤ x := by linarith
  set a := x ^ ((2 : ℝ)⁻¹) with ha
  set b := x ^ ((3 : ℝ)⁻¹) with hb
  set c := x ^ ((5 : ℝ)⁻¹) with hc
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.rpow_nonneg hx0 _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.rpow_nonneg hx0 _
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.rpow_nonneg hx0 _
  have ha2 : a ^ 2 = x := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hb3 : b ^ 3 = x := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hc5 : c ^ 5 = x := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have ha44 : (44 : ℝ) ≤ a :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ha0 (by rw [ha2]; norm_num; linarith)
  have hb12 : (12 : ℝ) ≤ b :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hb0 (by rw [hb3]; norm_num; linarith)
  have hc4 : (4 : ℝ) ≤ c :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hc0 (by rw [hc5]; norm_num; linarith)
  have hax : a ≤ x / 44 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right ha44 ha0, ha2]
  have hbx : b ≤ x / 144 := by
    rw [le_div_iff₀ (by norm_num)]
    have hb2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) hb12 2
    norm_num at hb2
    nlinarith [mul_le_mul_of_nonneg_right hb2 hb0, hb3]
  have hcx : c ≤ x / 256 := by
    rw [le_div_iff₀ (by norm_num)]
    have hc4p := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hc4 4
    norm_num at hc4p
    nlinarith [mul_le_mul_of_nonneg_right hc4p hc0, hc5]
  have hcomb : x / 44 + x / 144 + x / 256 ≤ (0.0336 : ℝ) * x := by
    have hcst : (851 : ℝ) / 25344 < 0.0336 := by norm_num
    have heq : x / 44 + x / 144 + x / 256 = ((851 : ℝ) / 25344) * x := by
      field_simp; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcst.le hx0
  linarith

private theorem theta_lt_w4n7 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 10 ^ 8) :
    Chebyshev.theta x < 1.001093 * x :=
  LeanLab.LiuWang2002.Task352.theta_small x hx0 hx

private theorem psi_le_of_le_11533_w4n7 {y : ℝ} (hy0 : 2000 ≤ y) (hy : y ≤ 11533) :
    Chebyshev.psi y ≤ 1.03883 * y := by
  have hyp : 0 < y := by linarith
  have hy0' : 0 ≤ y := by linarith
  have hy8 : y ≤ 10 ^ 8 := by norm_num at hy ⊢; linarith
  have hθ := theta_lt_w4n7 hyp hy8
  have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  set a := y ^ ((2 : ℝ)⁻¹) with ha
  set b := y ^ ((3 : ℝ)⁻¹) with hb
  set c := y ^ ((5 : ℝ)⁻¹) with hc
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.rpow_nonneg hy0' _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.rpow_nonneg hy0' _
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.rpow_nonneg hy0' _
  have ha2 : a ^ 2 = y := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hy0']; norm_num
  have hb3 : b ^ 3 = y := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hy0']; norm_num
  have hc5 : c ^ 5 = y := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hy0']; norm_num
  have ha_le : a ≤ 2000 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2000)
      (by rw [ha2]; norm_num; linarith)
  have hb_le : b ≤ 2000 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2000)
      (by rw [hb3]; norm_num; linarith)
  have hc_le : c ≤ 2000 :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2000)
      (by rw [hc5]; norm_num; linarith)
  have hpa := psi_le_of_le_2000_real_w4n7 ha0 ha_le
  have hpb := psi_le_of_le_2000_real_w4n7 hb0 hb_le
  have hpc := psi_le_of_le_2000_real_w4n7 hc0 hc_le
  have hsum := rpow_sum_bound_w4n7 hy0
  have hsum' : 1.03883 * (a + b + c) ≤ 1.03883 * ((0.0336 : ℝ) * y) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hcoef : (1.001093 : ℝ) * y + 1.03883 * ((0.0336 : ℝ) * y) ≤ 1.03883 * y := by
    nlinarith
  linarith

private theorem psi_le_of_le_1e8_w4n7 {x : ℝ} (hx : 2000 ≤ x) (hx' : x ≤ 10 ^ 8) :
    Chebyshev.psi x ≤ 1.03882 * x := by
  have hx0 : 0 < x := by linarith
  have hx0' : 0 ≤ x := by linarith
  have hθ := theta_lt_w4n7 hx0 hx'
  have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  set a := x ^ ((2 : ℝ)⁻¹) with ha
  set b := x ^ ((3 : ℝ)⁻¹) with hb
  set c := x ^ ((5 : ℝ)⁻¹) with hc
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.rpow_nonneg hx0' _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.rpow_nonneg hx0' _
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.rpow_nonneg hx0' _
  have ha2 : a ^ 2 = x := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0']; norm_num
  have hb3 : b ^ 3 = x := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hx0']; norm_num
  have hc5 : c ^ 5 = x := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hx0']; norm_num
  have ha_le : a ≤ 11533 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 11533)
      (by rw [ha2]; norm_num; linarith)
  have hb_le : b ≤ 2000 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2000)
      (by rw [hb3]; norm_num; linarith)
  have hc_le : c ≤ 2000 :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2000)
      (by rw [hc5]; norm_num; linarith)
  have hpa : Chebyshev.psi a ≤ 1.03883 * a := by
    by_cases ha2000 : a ≤ 2000
    · exact psi_le_of_le_2000_real_w4n7 ha0 ha2000
    · exact psi_le_of_le_11533_w4n7 (by linarith) ha_le
  have hpb : Chebyshev.psi b ≤ 1.03883 * b :=
    psi_le_of_le_2000_real_w4n7 hb0 hb_le
  have hpc : Chebyshev.psi c ≤ 1.03883 * c :=
    psi_le_of_le_2000_real_w4n7 hc0 hc_le
  have hsum := rpow_sum_bound_w4n7 hx
  have hsum' : 1.03883 * (a + b + c) ≤ 1.03883 * ((0.0336 : ℝ) * x) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hcoef : (1.001093 : ℝ) * x + 1.03883 * ((0.0336 : ℝ) * x) ≤ 1.03882 * x := by
    nlinarith
  linarith


private theorem combo_periodic_w4n7 {S : Finset (ℕ × ℤ)} {L : ℕ} (hLpos : 0 < L)
    (hpos : ∀ s ∈ S, 1 ≤ s.1) (hden : ∀ s ∈ S, s.1 ∣ L)
    (hsumL : ∑ s ∈ S, s.2 * ((L / s.1 : ℕ) : ℤ) = 0) (k : ℕ) :
    (∑ s ∈ S, s.2 * (((k + L) / s.1 : ℕ) : ℤ)) =
      ∑ s ∈ S, s.2 * (((k / s.1 : ℕ) : ℤ)) := by
  have hterm : ∀ s ∈ S, s.2 * (((k + L) / s.1 : ℕ) : ℤ) =
      s.2 * (((k / s.1 : ℕ) : ℤ)) + s.2 * ((L / s.1 : ℕ) : ℤ) := by
    intro s hs
    obtain ⟨c, hc⟩ := hden s hs
    have hs1pos : 0 < s.1 := by have := hpos s hs; omega
    have hdiv : (k + L) / s.1 = k / s.1 + L / s.1 := by
      rw [hc, Nat.add_mul_div_left k c hs1pos, Nat.mul_div_cancel_left c hs1pos]
    rw [hdiv]
    push_cast
    ring
  calc ∑ s ∈ S, s.2 * (((k + L) / s.1 : ℕ) : ℤ)
      = ∑ s ∈ S, (s.2 * (((k / s.1 : ℕ) : ℤ)) + s.2 * ((L / s.1 : ℕ) : ℤ)) :=
        Finset.sum_congr rfl hterm
    _ = ∑ s ∈ S, s.2 * (((k / s.1 : ℕ) : ℤ)) := by
        rw [Finset.sum_add_distrib, hsumL, add_zero]

private theorem combo_eq_mod_w4n7 {S : Finset (ℕ × ℤ)} {L : ℕ} (hLpos : 0 < L)
    (hpos : ∀ s ∈ S, 1 ≤ s.1) (hden : ∀ s ∈ S, s.1 ∣ L)
    (hsumL : ∑ s ∈ S, s.2 * ((L / s.1 : ℕ) : ℤ) = 0) (k : ℕ) :
    (∑ s ∈ S, s.2 * (((k / s.1 : ℕ) : ℤ))) =
      ∑ s ∈ S, s.2 * ((((k % L) / s.1 : ℕ) : ℤ)) := by
  have hshift : ∀ m r : ℕ, (∑ s ∈ S, s.2 * (((r + L * m) / s.1 : ℕ) : ℤ)) =
      ∑ s ∈ S, s.2 * (((r / s.1 : ℕ) : ℤ)) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
        intro r
        have h : r + L * (m + 1) = (r + L * m) + L := by ring
        rw [h, combo_periodic_w4n7 hLpos hpos hden hsumL (r + L * m), ih r]
  have hk := Nat.mod_add_div k L
  conv_lhs => rw [← hk]
  exact hshift (k / L) (k % L)

private theorem combo_Sall_w4n7 {S : Finset (ℕ × ℤ)} {q L : ℕ}
    (hLpos : 0 < L) (hqL : q ≤ L)
    (hpos : ∀ s ∈ S, 1 ≤ s.1) (hden : ∀ s ∈ S, s.1 ∣ L)
    (hsumL : ∑ s ∈ S, s.2 * ((L / s.1 : ℕ) : ℤ) = 0)
    (hcheck : ∀ k ∈ Finset.Icc 1 L,
      (k < q → (1 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)) ∧
      (q ≤ k → (0 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) :
    (k < q → (1 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)) ∧
    (q ≤ k → (0 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)) := by
  rw [combo_eq_mod_w4n7 hLpos hpos hden hsumL k]
  set r := k % L with hrdef
  have hrlt : r < L := Nat.mod_lt k hLpos
  have hkpos : 0 < k := by omega
  by_cases hr0 : r = 0
  · rw [hr0]
    have hkL : L ≤ k := by
      have hdiv : L ∣ k := Nat.dvd_of_mod_eq_zero hr0
      exact Nat.le_of_dvd hkpos hdiv
    constructor
    · intro hkq; omega
    · intro _; simp
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hrI : r ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hr1, by omega⟩
    have hc := hcheck r hrI
    have hrle : r ≤ k := by
      have h := Nat.mod_add_div k L
      rw [← h]
      exact Nat.le_add_right r _
    constructor
    · intro hkq
      exact hc.1 (by omega)
    · intro hkq
      by_cases hrq : r < q
      · have := hc.1 hrq; omega
      · exact hc.2 (by omega)

private theorem exp_nineteen_gt_w4n7 : (10 ^ 8 : ℝ) ≤ Real.exp 19 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.7 : ℝ) ^ 19 ≤ Real.exp 1 ^ 19 :=
    pow_le_pow_left₀ (by norm_num) h1 19
  have h3 : Real.exp 1 ^ 19 = Real.exp 19 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (10 ^ 8 : ℝ) ≤ (2.7 : ℝ) ^ 19 := by norm_num
  linarith

private theorem psi_le_large_of_combo_w4n7
    (S : Finset (ℕ × ℤ)) {A : ℝ}
    (hpos : ∀ s ∈ S, 1 ≤ s.1) (hden : ∀ s ∈ S, s.1 ∣ 83160)
    (hsumL : ∑ s ∈ S, s.2 * ((83160 / s.1 : ℕ) : ℤ) = 0)
    (hSall : ∀ k : ℕ, 1 ≤ k →
      (k < 500 → (1 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)) ∧
      (500 ≤ k → (0 : ℤ) ≤ ∑ s ∈ S, s.2 * ((k / s.1 : ℕ) : ℤ)))
    (hB : ∑ s ∈ S, |(s.2 : ℝ)| = 270)
    (hAdef : A = -∑ s ∈ S, (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ))
    (hAup : A ≤ 1.036259) :
    ∀ n : ℕ, 100000000 ≤ n → Chebyshev.psi (n : ℝ) ≤ 1.03882 * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hn1 : 1 ≤ n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    set m := n / 500 with hmdef
    have hm_lt : m < n := by
      rw [hmdef]
      exact Nat.div_lt_self (show 0 < n by omega) (by norm_num : 1 < 500)
    have hm_ge : 2000 ≤ m := by
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 500)).mpr
      omega
    have hmle : (m : ℝ) ≤ (n : ℝ) / 500 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 500)]
      have h1 : (m : ℝ) * 500 ≤ (n : ℝ) := by
        have h := Nat.div_mul_le_self n 500
        rw [hmdef]
        exact_mod_cast h
      simpa [mul_comm] using h1
    have hrec : Chebyshev.psi (n : ℝ) - Chebyshev.psi (m : ℝ) ≤
        ∑ s ∈ S, (s.2 : ℝ) * Real.log (((n / s.1).factorial : ℕ) : ℝ) := by
      have h := psi_sub_le_combo_w4n7 (S := S) (q := 500) (by norm_num) hpos hSall (n := n) hn1
      simpa [hmdef] using h
    have hlin := combo_le_linear_w4n7 (S := S) (L := 83160) (n := n)
      (by norm_num) hpos hden (by omega) hsumL
    rw [← hAdef, hB] at hlin
    have hψm : Chebyshev.psi (m : ℝ) ≤ 1.03882 * (m : ℝ) := by
      by_cases hm8 : 100000000 ≤ m
      · exact ih m hm_lt hm8
      · have hmle8 : (m : ℝ) ≤ 10 ^ 8 := by
          exact_mod_cast (by omega : m ≤ 100000000)
        exact psi_le_of_le_1e8_w4n7 (x := (m : ℝ)) (by exact_mod_cast hm_ge) hmle8
    have hexp1 : Real.exp 1 ≤ (10 ^ 8 : ℝ) := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hlogratio : Real.log (n : ℝ) / (n : ℝ) ≤
        Real.log (10 ^ 8 : ℝ) / (10 ^ 8 : ℝ) := by
      have hmem1 : (10 ^ 8 : ℝ) ∈ Set.Ici (Real.exp 1) := by
        show Real.exp 1 ≤ (10 ^ 8 : ℝ)
        exact hexp1
      have hmem2 : (n : ℝ) ∈ Set.Ici (Real.exp 1) := by
        show Real.exp 1 ≤ (n : ℝ)
        have : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact Real.log_div_self_antitoneOn hmem1 hmem2 (by exact_mod_cast hn)
    have hlogle : Real.log (10 ^ 8 : ℝ) ≤ 19 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_nineteen_gt_w4n7
    have hinv : (1 : ℝ) / (n : ℝ) ≤ 1 / (10 ^ 8 : ℝ) := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hn
    have hlogpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hquot : (Real.log (n : ℝ) + 1) / (n : ℝ) ≤ 20 / (10 ^ 8 : ℝ) := by
      rw [add_div]
      have h2 : Real.log (n : ℝ) / (n : ℝ) ≤ 19 / (10 ^ 8 : ℝ) := by
        have h := div_le_div_of_nonneg_right hlogle (by norm_num : (0 : ℝ) ≤ 10 ^ 8)
        exact hlogratio.trans (by simpa using h)
      have := hinv
      linarith
    have hq20 : 270 * (Real.log (n : ℝ) + 1) ≤ (54 / 1000000 : ℝ) * (n : ℝ) := by
      have h1 : Real.log (n : ℝ) + 1 ≤ (20 / (10 ^ 8 : ℝ)) * (n : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right hquot hnR.le
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
        have h3 : (Real.log (n : ℝ) + 1) / (n : ℝ) * (n : ℝ) = Real.log (n : ℝ) + 1 := by
          field_simp [hnne]
        rw [h3] at h2
        exact h2
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 270)
      calc 270 * (Real.log (n : ℝ) + 1)
          ≤ 270 * ((20 / (10 ^ 8 : ℝ)) * (n : ℝ)) := h4
        _ = (54 / 1000000 : ℝ) * (n : ℝ) := by ring
    have hscalar : (1.03882 : ℝ) * (m : ℝ) + (n : ℝ) * A +
        270 * (Real.log (n : ℝ) + 1) ≤ 1.03882 * (n : ℝ) := by
      have hmul1 : 1.03882 * (m : ℝ) ≤ 1.03882 * ((n : ℝ) / 500) :=
        mul_le_mul_of_nonneg_left hmle (by norm_num)
      have hAn : (n : ℝ) * A ≤ (n : ℝ) * 1.036259 :=
        mul_le_mul_of_nonneg_left hAup hnR.le
      have hcomb : (1.03882 / 500 + 1.036259 + 54 / 1000000 : ℝ) * (n : ℝ) ≤
          1.03882 * (n : ℝ) := by
        have hc : (1.03882 / 500 + 1.036259 + 54 / 1000000 : ℝ) ≤ 1.03882 := by norm_num
        exact mul_le_mul_of_nonneg_right hc hnR.le
      have h1 : 1.03882 * ((n : ℝ) / 500) = (1.03882 / 500) * (n : ℝ) := by ring
      linarith [hmul1, hAn, hq20, hcomb, h1]
    have hstep : Chebyshev.psi (n : ℝ) ≤
        1.03882 * (m : ℝ) + ((n : ℝ) * A + 270 * (Real.log (n : ℝ) + 1)) := by
      linarith [hrec, hlin, hψm]
    linarith [hstep, hscalar]

private theorem cert_nodup_w4n7 : ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).Nodup := by decide +kernel

private theorem cert_pos_list_w4n7 : ∀ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)), 1 ≤ s.1 := by
  decide +kernel

private theorem cert_den_list_w4n7 : ∀ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)), s.1 ∣ 83160 := by
  decide +kernel

private theorem cert_sumL_list_w4n7 :
    (([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).map (fun s => s.2 * ((83160 / s.1 : ℕ) : ℤ))).sum = 0 := by
  decide +kernel

private theorem cert_B_list_w4n7 :
    (([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).map (fun s : ℕ × ℤ => |s.2|)).sum = 270 := by
  decide +kernel

private theorem cert_sumToFinset_w4n7 {M : Type*} [AddCommMonoid M]
    (g : ℕ × ℤ → M) :
    ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, g s
      = (([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).map g).sum :=
  List.sum_toFinset g cert_nodup_w4n7

private theorem cert_Breal_list_w4n7 :
    ((∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, |s.2| : ℤ) : ℝ) = 270 := by
  rw [cert_sumToFinset_w4n7 (fun s : ℕ × ℤ => |s.2|), cert_B_list_w4n7]
  norm_num

private theorem cert_B_w4n7 :
    ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, |(s.2 : ℝ)| = 270 := by
  calc ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, |(s.2 : ℝ)|
      = ((∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, |s.2| : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [Int.cast_abs]
    _ = 270 := cert_Breal_list_w4n7

private theorem cert_log_1_w4n7 : Real.log (((1 : ℕ) : ℝ)) = 0 := by simp
private theorem cert_log_2_w4n7 : Real.log (((2 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 := by
  have h : (((2 : ℕ) : ℝ)) = (2:ℝ)^(1) := by norm_num
  rw [h]
  simp only [Real.log_pow]
  ring
private theorem cert_log_3_w4n7 : Real.log (((3 : ℕ) : ℝ)) = (1:ℝ) * Real.log 3 := by
  have h : (((3 : ℕ) : ℝ)) = (3:ℝ)^(1) := by norm_num
  rw [h]
  simp only [Real.log_pow]
  ring
private theorem cert_log_5_w4n7 : Real.log (((5 : ℕ) : ℝ)) = (1:ℝ) * Real.log 5 := by
  have h : (((5 : ℕ) : ℝ)) = (5:ℝ)^(1) := by norm_num
  rw [h]
  simp only [Real.log_pow]
  ring
private theorem cert_log_6_w4n7 : Real.log (((6 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 := by
  have h : (((6 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_7_w4n7 : Real.log (((7 : ℕ) : ℝ)) = (1:ℝ) * Real.log 7 := by
  have h : (((7 : ℕ) : ℝ)) = (7:ℝ)^(1) := by norm_num
  rw [h]
  simp only [Real.log_pow]
  ring
private theorem cert_log_10_w4n7 : Real.log (((10 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 := by
  have h : (((10 : ℕ) : ℝ)) = (2:ℝ)^(1) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_11_w4n7 : Real.log (((11 : ℕ) : ℝ)) = (1:ℝ) * Real.log 11 := by
  have h : (((11 : ℕ) : ℝ)) = (11:ℝ)^(1) := by norm_num
  rw [h]
  simp only [Real.log_pow]
  ring
private theorem cert_log_15_w4n7 : Real.log (((15 : ℕ) : ℝ)) = (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((15 : ℕ) : ℝ)) = (3:ℝ)^(1) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_18_w4n7 : Real.log (((18 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 := by
  have h : (((18 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_20_w4n7 : Real.log (((20 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 := by
  have h : (((20 : ℕ) : ℝ)) = (2:ℝ)^(2) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_21_w4n7 : Real.log (((21 : ℕ) : ℝ)) = (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((21 : ℕ) : ℝ)) = (3:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_22_w4n7 : Real.log (((22 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 11 := by
  have h : (((22 : ℕ) : ℝ)) = (2:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_24_w4n7 : Real.log (((24 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 := by
  have h : (((24 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_28_w4n7 : Real.log (((28 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 7 := by
  have h : (((28 : ℕ) : ℝ)) = (2:ℝ)^(2) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_30_w4n7 : Real.log (((30 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((30 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_35_w4n7 : Real.log (((35 : ℕ) : ℝ)) = (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((35 : ℕ) : ℝ)) = (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_36_w4n7 : Real.log (((36 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 := by
  have h : (((36 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_42_w4n7 : Real.log (((42 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((42 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_44_w4n7 : Real.log (((44 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 11 := by
  have h : (((44 : ℕ) : ℝ)) = (2:ℝ)^(2) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_54_w4n7 : Real.log (((54 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 := by
  have h : (((54 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_60_w4n7 : Real.log (((60 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((60 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_63_w4n7 : Real.log (((63 : ℕ) : ℝ)) = (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((63 : ℕ) : ℝ)) = (3:ℝ)^(2) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_70_w4n7 : Real.log (((70 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((70 : ℕ) : ℝ)) = (2:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_84_w4n7 : Real.log (((84 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((84 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_88_w4n7 : Real.log (((88 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 11 := by
  have h : (((88 : ℕ) : ℝ)) = (2:ℝ)^(3) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_90_w4n7 : Real.log (((90 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((90 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_99_w4n7 : Real.log (((99 : ℕ) : ℝ)) = (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((99 : ℕ) : ℝ)) = (3:ℝ)^(2) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_105_w4n7 : Real.log (((105 : ℕ) : ℝ)) = (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((105 : ℕ) : ℝ)) = (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_108_w4n7 : Real.log (((108 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 := by
  have h : (((108 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_110_w4n7 : Real.log (((110 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((110 : ℕ) : ℝ)) = (2:ℝ)^(1) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_120_w4n7 : Real.log (((120 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((120 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_126_w4n7 : Real.log (((126 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((126 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_132_w4n7 : Real.log (((132 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((132 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_168_w4n7 : Real.log (((168 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((168 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_180_w4n7 : Real.log (((180 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((180 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_189_w4n7 : Real.log (((189 : ℕ) : ℝ)) = (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((189 : ℕ) : ℝ)) = (3:ℝ)^(3) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_198_w4n7 : Real.log (((198 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((198 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_210_w4n7 : Real.log (((210 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((210 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_216_w4n7 : Real.log (((216 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 := by
  have h : (((216 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_220_w4n7 : Real.log (((220 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((220 : ℕ) : ℝ)) = (2:ℝ)^(2) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_231_w4n7 : Real.log (((231 : ℕ) : ℝ)) = (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((231 : ℕ) : ℝ)) = (3:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_252_w4n7 : Real.log (((252 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((252 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_264_w4n7 : Real.log (((264 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((264 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_270_w4n7 : Real.log (((270 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((270 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_297_w4n7 : Real.log (((297 : ℕ) : ℝ)) = (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((297 : ℕ) : ℝ)) = (3:ℝ)^(3) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_315_w4n7 : Real.log (((315 : ℕ) : ℝ)) = (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((315 : ℕ) : ℝ)) = (3:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_330_w4n7 : Real.log (((330 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((330 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_378_w4n7 : Real.log (((378 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((378 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_385_w4n7 : Real.log (((385 : ℕ) : ℝ)) = (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((385 : ℕ) : ℝ)) = (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_396_w4n7 : Real.log (((396 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((396 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_420_w4n7 : Real.log (((420 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((420 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_440_w4n7 : Real.log (((440 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((440 : ℕ) : ℝ)) = (2:ℝ)^(3) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_462_w4n7 : Real.log (((462 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((462 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_495_w4n7 : Real.log (((495 : ℕ) : ℝ)) = (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((495 : ℕ) : ℝ)) = (3:ℝ)^(2) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_504_w4n7 : Real.log (((504 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((504 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(2) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_540_w4n7 : Real.log (((540 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((540 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_594_w4n7 : Real.log (((594 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((594 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_616_w4n7 : Real.log (((616 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((616 : ℕ) : ℝ)) = (2:ℝ)^(3) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_630_w4n7 : Real.log (((630 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((630 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_660_w4n7 : Real.log (((660 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((660 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_693_w4n7 : Real.log (((693 : ℕ) : ℝ)) = (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((693 : ℕ) : ℝ)) = (3:ℝ)^(2) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_756_w4n7 : Real.log (((756 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((756 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_770_w4n7 : Real.log (((770 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((770 : ℕ) : ℝ)) = (2:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_792_w4n7 : Real.log (((792 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((792 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(2) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_840_w4n7 : Real.log (((840 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((840 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_924_w4n7 : Real.log (((924 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((924 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_945_w4n7 : Real.log (((945 : ℕ) : ℝ)) = (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((945 : ℕ) : ℝ)) = (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1080_w4n7 : Real.log (((1080 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 := by
  have h : (((1080 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) * (5:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1155_w4n7 : Real.log (((1155 : ℕ) : ℝ)) = (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((1155 : ℕ) : ℝ)) = (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1188_w4n7 : Real.log (((1188 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((1188 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1260_w4n7 : Real.log (((1260 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((1260 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1320_w4n7 : Real.log (((1320 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((1320 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1386_w4n7 : Real.log (((1386 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((1386 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1512_w4n7 : Real.log (((1512 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 := by
  have h : (((1512 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1540_w4n7 : Real.log (((1540 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((1540 : ℕ) : ℝ)) = (2:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1848_w4n7 : Real.log (((1848 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((1848 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1890_w4n7 : Real.log (((1890 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((1890 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_1980_w4n7 : Real.log (((1980 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((1980 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_2079_w4n7 : Real.log (((2079 : ℕ) : ℝ)) = (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((2079 : ℕ) : ℝ)) = (3:ℝ)^(3) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_2310_w4n7 : Real.log (((2310 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((2310 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_2376_w4n7 : Real.log (((2376 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 11 := by
  have h : (((2376 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_2520_w4n7 : Real.log (((2520 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((2520 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_2772_w4n7 : Real.log (((2772 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((2772 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_2970_w4n7 : Real.log (((2970 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((2970 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_3080_w4n7 : Real.log (((3080 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((3080 : ℕ) : ℝ)) = (2:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_3780_w4n7 : Real.log (((3780 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((3780 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_3960_w4n7 : Real.log (((3960 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((3960 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(2) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_4158_w4n7 : Real.log (((4158 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((4158 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_4620_w4n7 : Real.log (((4620 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((4620 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_5544_w4n7 : Real.log (((5544 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((5544 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(2) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_5940_w4n7 : Real.log (((5940 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 11 := by
  have h : (((5940 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (5:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_6930_w4n7 : Real.log (((6930 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((6930 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_7560_w4n7 : Real.log (((7560 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 := by
  have h : (((7560 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_8316_w4n7 : Real.log (((8316 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((8316 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_9240_w4n7 : Real.log (((9240 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (1:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((9240 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(1) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_13860_w4n7 : Real.log (((13860 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (2:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((13860 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(2) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_16632_w4n7 : Real.log (((16632 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((16632 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_20790_w4n7 : Real.log (((20790 : ℕ) : ℝ)) = (1:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((20790 : ℕ) : ℝ)) = (2:ℝ)^(1) * (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_41580_w4n7 : Real.log (((41580 : ℕ) : ℝ)) = (2:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((41580 : ℕ) : ℝ)) = (2:ℝ)^(2) * (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_log_83160_w4n7 : Real.log (((83160 : ℕ) : ℝ)) = (3:ℝ) * Real.log 2 + (3:ℝ) * Real.log 3 + (1:ℝ) * Real.log 5 + (1:ℝ) * Real.log 7 + (1:ℝ) * Real.log 11 := by
  have h : (((83160 : ℕ) : ℝ)) = (2:ℝ)^(3) * (3:ℝ)^(3) * (5:ℝ)^(1) * (7:ℝ)^(1) * (11:ℝ)^(1) := by norm_num
  rw [h]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring
private theorem cert_Aeq_w4n7 :
    -∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset,
        (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ)
      = (3469 / 8316 : ℝ) * Real.log 2 + (5927 / 27720 : ℝ) * Real.log 3 +
      (1943 / 16632 : ℝ) * Real.log 5 + (547 / 5940 : ℝ) * Real.log 7 +
      (457 / 7560 : ℝ) * Real.log 11 := by
  rw [cert_sumToFinset_w4n7 (fun s : ℕ × ℤ => (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ))]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [cert_log_1_w4n7, cert_log_2_w4n7, cert_log_3_w4n7, cert_log_5_w4n7, cert_log_6_w4n7, cert_log_7_w4n7, cert_log_10_w4n7, cert_log_11_w4n7, cert_log_15_w4n7, cert_log_18_w4n7, cert_log_20_w4n7, cert_log_21_w4n7, cert_log_22_w4n7, cert_log_24_w4n7, cert_log_28_w4n7, cert_log_30_w4n7, cert_log_35_w4n7, cert_log_36_w4n7, cert_log_42_w4n7, cert_log_44_w4n7, cert_log_54_w4n7, cert_log_60_w4n7, cert_log_63_w4n7, cert_log_70_w4n7, cert_log_84_w4n7, cert_log_88_w4n7, cert_log_90_w4n7, cert_log_99_w4n7, cert_log_105_w4n7, cert_log_108_w4n7, cert_log_110_w4n7, cert_log_120_w4n7, cert_log_126_w4n7, cert_log_132_w4n7, cert_log_168_w4n7, cert_log_180_w4n7, cert_log_189_w4n7, cert_log_198_w4n7, cert_log_210_w4n7, cert_log_216_w4n7, cert_log_220_w4n7, cert_log_231_w4n7, cert_log_252_w4n7, cert_log_264_w4n7, cert_log_270_w4n7, cert_log_297_w4n7, cert_log_315_w4n7, cert_log_330_w4n7, cert_log_378_w4n7, cert_log_385_w4n7, cert_log_396_w4n7, cert_log_420_w4n7, cert_log_440_w4n7, cert_log_462_w4n7, cert_log_495_w4n7, cert_log_504_w4n7, cert_log_540_w4n7, cert_log_594_w4n7, cert_log_616_w4n7, cert_log_630_w4n7, cert_log_660_w4n7, cert_log_693_w4n7, cert_log_756_w4n7, cert_log_770_w4n7, cert_log_792_w4n7, cert_log_840_w4n7, cert_log_924_w4n7, cert_log_945_w4n7, cert_log_1080_w4n7, cert_log_1155_w4n7, cert_log_1188_w4n7, cert_log_1260_w4n7, cert_log_1320_w4n7, cert_log_1386_w4n7, cert_log_1512_w4n7, cert_log_1540_w4n7, cert_log_1848_w4n7, cert_log_1890_w4n7, cert_log_1980_w4n7, cert_log_2079_w4n7, cert_log_2310_w4n7, cert_log_2376_w4n7, cert_log_2520_w4n7, cert_log_2772_w4n7, cert_log_2970_w4n7, cert_log_3080_w4n7, cert_log_3780_w4n7, cert_log_3960_w4n7, cert_log_4158_w4n7, cert_log_4620_w4n7, cert_log_5544_w4n7, cert_log_5940_w4n7, cert_log_6930_w4n7, cert_log_7560_w4n7, cert_log_8316_w4n7, cert_log_9240_w4n7, cert_log_13860_w4n7, cert_log_16632_w4n7, cert_log_20790_w4n7, cert_log_41580_w4n7, cert_log_83160_w4n7]
  norm_num
  ring

private theorem cert_pow3_w4n7 : (3 : ℕ) ^ 10000 ≤ 2 ^ 15850 := by decide +kernel
private theorem cert_pow5_w4n7 : (5 : ℕ) ^ 10000 ≤ 2 ^ 23220 := by decide +kernel
private theorem cert_pow7_w4n7 : (7 : ℕ) ^ 10000 ≤ 2 ^ 28074 := by decide +kernel
private theorem cert_pow11_w4n7 : (11 : ℕ) ^ 10000 ≤ 2 ^ 34595 := by decide +kernel
private theorem cert_log3_le_w4n7 :
    Real.log (3 : ℝ) ≤ (317 / 200 : ℝ) * Real.log 2 := by
  have h := cert_pow3_w4n7
  have hR : (3 : ℝ) ^ 10000 ≤ (2 : ℝ) ^ 15850 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ 10000) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith
private theorem cert_log5_le_w4n7 :
    Real.log (5 : ℝ) ≤ (1161 / 500 : ℝ) * Real.log 2 := by
  have h := cert_pow5_w4n7
  have hR : (5 : ℝ) ^ 10000 ≤ (2 : ℝ) ^ 23220 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (5 : ℝ) ^ 10000) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith
private theorem cert_log7_le_w4n7 :
    Real.log (7 : ℝ) ≤ (14037 / 5000 : ℝ) * Real.log 2 := by
  have h := cert_pow7_w4n7
  have hR : (7 : ℝ) ^ 10000 ≤ (2 : ℝ) ^ 28074 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (7 : ℝ) ^ 10000) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith
private theorem cert_log11_le_w4n7 :
    Real.log (11 : ℝ) ≤ (6919 / 2000 : ℝ) * Real.log 2 := by
  have h := cert_pow11_w4n7
  have hR : (11 : ℝ) ^ 10000 ≤ (2 : ℝ) ^ 34595 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (11 : ℝ) ^ 10000) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith
private theorem cert_Aup_w4n7 :
    (3469 / 8316 : ℝ) * Real.log 2 + (5927 / 27720 : ℝ) * Real.log 3 +
      (1943 / 16632 : ℝ) * Real.log 5 + (547 / 5940 : ℝ) * Real.log 7 +
      (457 / 7560 : ℝ) * Real.log 11 ≤ 1.036259 := by
  have h2 := Real.log_two_lt_d9
  have h3 := cert_log3_le_w4n7
  have h5 := cert_log5_le_w4n7
  have h7 := cert_log7_le_w4n7
  have h11 := cert_log11_le_w4n7
  linarith

private theorem cert_divList_eq_filter_w4n7 :
    (((List.range 83160).map (fun i => i + 1)).filter
        (fun d => Nat.beq (83160 % d) 0)) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 27, 28, 30, 33, 35, 36, 40, 42, 44, 45, 54, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 108, 110, 120, 126, 132, 135, 140, 154, 165, 168, 180, 189, 198, 210, 216, 220, 231, 252, 264, 270, 280, 297, 308, 315, 330, 360, 378, 385, 396, 420, 440, 462, 495, 504, 540, 594, 616, 630, 660, 693, 756, 770, 792, 840, 924, 945, 990, 1080, 1155, 1188, 1260, 1320, 1386, 1485, 1512, 1540, 1848, 1890, 1980, 2079, 2310, 2376, 2520, 2772, 2970, 3080, 3465, 3780, 3960, 4158, 4620, 5544, 5940, 6930, 7560, 8316, 9240, 10395, 11880, 13860, 16632, 20790, 27720, 41580, 83160] := by
  decide +kernel

private theorem cert_mem_divList_w4n7 (g : ℕ) (hg : g ∣ 83160) : g ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 27, 28, 30, 33, 35, 36, 40, 42, 44, 45, 54, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 108, 110, 120, 126, 132, 135, 140, 154, 165, 168, 180, 189, 198, 210, 216, 220, 231, 252, 264, 270, 280, 297, 308, 315, 330, 360, 378, 385, 396, 420, 440, 462, 495, 504, 540, 594, 616, 630, 660, 693, 756, 770, 792, 840, 924, 945, 990, 1080, 1155, 1188, 1260, 1320, 1386, 1485, 1512, 1540, 1848, 1890, 1980, 2079, 2310, 2376, 2520, 2772, 2970, 3080, 3465, 3780, 3960, 4158, 4620, 5544, 5940, 6930, 7560, 8316, 9240, 10395, 11880, 13860, 16632, 20790, 27720, 41580, 83160] := by
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg (by norm_num)
  have hgL : g ≤ 83160 := Nat.le_of_dvd (by norm_num) hg
  have hgmem : g ∈ (List.range 83160).map (fun i => i + 1) := by
    rw [List.mem_map]
    refine ⟨g - 1, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · omega
  have hbeq : Nat.beq (83160 % g) 0 = true := by
    rw [Nat.beq_eq]
    exact Nat.mod_eq_zero_of_dvd hg
  have hfmem : g ∈ (((List.range 83160).map (fun i => i + 1)).filter
      (fun d => Nat.beq (83160 % d) 0)) := List.mem_filter.mpr ⟨hgmem, hbeq⟩
  rwa [cert_divList_eq_filter_w4n7] at hfmem

private theorem cert_H_list_w4n7 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 27, 28, 30, 33, 35, 36, 40, 42, 44, 45, 54, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 108, 110, 120, 126, 132, 135, 140, 154, 165, 168, 180, 189, 198, 210, 216, 220, 231, 252, 264, 270, 280, 297, 308, 315, 330, 360, 378, 385, 396, 420, 440, 462, 495, 504, 540, 594, 616, 630, 660, 693, 756, 770, 792, 840, 924, 945, 990, 1080, 1155, 1188, 1260, 1320, 1386, 1485, 1512, 1540, 1848, 1890, 1980, 2079, 2310, 2376, 2520, 2772, 2970, 3080, 3465, 3780, 3960, 4158, 4620, 5544, 5940, 6930, 7560, 8316, 9240, 10395, 11880, 13860, 16632, 20790, 27720, 41580, 83160].all (fun g =>
      decide (((let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ))))))))); H g) : ℤ) =
        ((([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).map
          (fun s : ℕ × ℤ => if s.1 ∣ g then s.2 else 0)).sum) + 30)) = true := by
  decide +kernel

private theorem cert_H_correct_w4n7 (g : ℕ) (hg : g ∣ 83160) :
    ((let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ))))))))); H g) : ℤ) =
      (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, if s.1 ∣ g then s.2 else 0) + 30 := by
  have hmem := cert_mem_divList_w4n7 g hg
  have hval := List.all_eq_true.mp cert_H_list_w4n7 g hmem
  have hlist : ((let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ))))))))); H g) : ℤ) =
      ((([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).map
        (fun s : ℕ × ℤ => if s.1 ∣ g then s.2 else 0)).sum) + 30 :=
    of_decide_eq_true hval
  rw [cert_sumToFinset_w4n7 (fun s : ℕ × ℤ => if s.1 ∣ g then s.2 else 0)]
  exact hlist

private theorem cert_extra_w4n7 (k : ℕ) :
    1 - 1 / (500 - k + 1) = if k < 500 then 1 else 0 := by
  by_cases hk : k < 500
  · rw [if_pos hk]
    have hden : 1 < 500 - k + 1 := by omega
    have hdiv : 1 / (500 - k + 1) = 0 := Nat.div_eq_of_lt hden
    rw [hdiv]
  · rw [if_neg hk]
    have hsub : 500 - k = 0 := by omega
    rw [hsub]

private theorem cert_stepS_w4n7 (k : ℕ) (hk : 1 ≤ k) :
    (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ)) - (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k - 1) / s.1 : ℕ) : ℤ)) =
      ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (if s.1 ∣ k then (1 : ℤ) else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hpos : 0 < s.1 := by
    have h1 := cert_pos_list_w4n7 s (List.mem_toFinset.mp hs)
    omega
  have hdiv : (k / s.1 : ℕ) = (k - 1) / s.1 + (if s.1 ∣ k then 1 else 0) := by
    have hk' : k - 1 + 1 = k := by omega
    have hstep := Nat.succ_div (a := k - 1) (b := s.1)
    rw [hk'] at hstep
    exact hstep
  rw [hdiv]
  by_cases h : s.1 ∣ k
  · have hif1 : (if s.1 ∣ k then (1 : ℕ) else 0) = 1 := if_pos h
    have hif2 : (if s.1 ∣ k then (1 : ℤ) else 0) = 1 := if_pos h
    rw [hif1, hif2, Nat.cast_add, Nat.cast_one]
    ring
  · have hif1 : (if s.1 ∣ k then (1 : ℕ) else 0) = 0 := if_neg h
    have hif2 : (if s.1 ∣ k then (1 : ℤ) else 0) = 0 := if_neg h
    rw [hif1, hif2, Nat.cast_add, Nat.cast_zero, add_zero]
    ring

private theorem cert_stepgcd_w4n7 (k : ℕ) :
    (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (if s.1 ∣ k then (1 : ℤ) else 0)) =
      ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, (if s.1 ∣ Nat.gcd k 83160 then s.2 else 0) := by
  apply Finset.sum_congr rfl
  intro s hs
  have hden : s.1 ∣ 83160 := cert_den_list_w4n7 s (List.mem_toFinset.mp hs)
  have hiff : s.1 ∣ k ↔ s.1 ∣ Nat.gcd k 83160 := by
    constructor
    · intro hh; exact Nat.dvd_gcd hh hden
    · intro hh; exact Nat.dvd_trans hh (Nat.gcd_dvd_left k 83160)
  by_cases h : s.1 ∣ k
  · have h' : s.1 ∣ Nat.gcd k 83160 := hiff.mp h
    rw [if_pos h, if_pos h']
    simp
  · have h' : ¬ s.1 ∣ Nat.gcd k 83160 := fun hh => h (hiff.mpr hh)
    rw [if_neg h, if_neg h']
    simp

private theorem cert_stepval_w4n7 (k : ℕ) (hk : 1 ≤ k) :
    ((let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ))))))))); H (Nat.gcd k 83160)) : ℤ) =
      (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ)) - (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k - 1) / s.1 : ℕ) : ℤ)) + 30 := by
  have h1 := cert_stepS_w4n7 k hk
  have h2 := cert_stepgcd_w4n7 k
  have h3 := cert_H_correct_w4n7 (Nat.gcd k 83160) (Nat.gcd_dvd_right k 83160)
  have h4 : (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, (if s.1 ∣ Nat.gcd k 83160 then s.2 else 0)) =
      (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ)) - (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k - 1) / s.1 : ℕ) : ℤ)) := by
    rw [← h2, ← h1]
  rw [h4] at h3
  exact h3

private theorem cert_fold_bad_any_w4n7 {α : Type*} (f : α → ℕ → α) (bad : α → ℕ)
    (hmono : ∀ st i, bad st ≤ bad (f st i)) (st : α) :
    ∀ l : List ℕ, bad st ≤ bad (l.foldl f st)
  | [] => by simp
  | a :: l => by
      rw [List.foldl_cons]
      exact le_trans (hmono st a) (cert_fold_bad_any_w4n7 f bad hmono (f st a) l)

private theorem cert_range'_fold_bad_le_w4n7 {α : Type*} (f : α → ℕ → α) (bad : α → ℕ)
    (hmono : ∀ st i, bad st ≤ bad (f st i)) (st : α)
    (s j n : ℕ) (hjn : j ≤ n) :
    bad ((List.range' s j).foldl f st) ≤ bad ((List.range' s n).foldl f st) := by
  have hsplit : List.range' s n = List.range' s j ++ List.range' (s + j) (n - j) := by
    rw [List.range'_append_1]
    congr 1
    omega
  rw [hsplit, List.foldl_append]
  exact cert_fold_bad_any_w4n7 f bad hmono ((List.range' s j).foldl f st)
    (List.range' (s + j) (n - j))

private theorem cert_prefix_state_w4n7
    (f : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ)
    (G : ℕ → ℕ) (F : ℕ → ℤ)
    (h1 : ∀ st i, (f st i).1 = i + 1)
    (h2 : ∀ st i, (f st i).2.1 = st.2.1 + G (i + 1))
    (hG : ∀ m, 1 ≤ m → (G m : ℤ) = F m - F (m - 1) + 30) :
    ∀ (j s T bad : ℕ), (T : ℤ) = F s + 30 * (s : ℤ) →
      let st := (List.range' s j).foldl f (s, T, bad)
      st.1 = s + j ∧ (st.2.1 : ℤ) = F (s + j) + 30 * ((s + j : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero =>
      intro s T bad hT
      simp only [List.range'_zero, List.foldl_nil]
      exact ⟨by omega, by simpa using hT⟩
  | succ j ih =>
      intro s T bad hT
      rw [show j + 1 = Nat.succ j by omega, List.range'_succ, List.foldl_cons]
      let st1 : ℕ × ℕ × ℕ := f (s, T, bad) s
      have h1' : st1.1 = s + 1 := h1 (s, T, bad) s
      have h2' : st1.2.1 = T + G (s + 1) := h2 (s, T, bad) s
      have hT1 : (st1.2.1 : ℤ) = F (s + 1) + 30 * ((s + 1 : ℕ) : ℤ) := by
        have h2Z : (st1.2.1 : ℤ) = (T : ℤ) + (G (s + 1) : ℤ) := by
          rw [h2']; omega
        have hg := hG (s + 1) (by omega)
        have hs : s + 1 - 1 = s := by omega
        rw [hs] at hg
        omega
      have htuple : f (s, T, bad) s = (s + 1, st1.2.1, st1.2.2) := by
        change st1 = (s + 1, st1.2.1, st1.2.2)
        rw [show st1 = (st1.1, st1.2.1, st1.2.2) from rfl]
        rw [h1']
      rw [htuple]
      have hi := ih (s + 1) st1.2.1 st1.2.2 hT1
      dsimp only at hi
      rw [show s + (j + 1) = (s + 1) + j by omega]
      exact hi

private theorem cert_range_generic_w4n7
    (B s T : ℕ) (step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ)
    (G : ℕ → ℕ) (F : ℕ → ℤ)
    (h1 : ∀ st i, (step st i).1 = i + 1)
    (h2 : ∀ st i, (step st i).2.1 = st.2.1 + G (i + 1))
    (hG : ∀ m, 1 ≤ m → (G m : ℤ) = F m - F (m - 1) + 30)
    (hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1))
    (hchunk : ((List.range' s B).foldl step (s, T, 0)).2.2 = 0)
    (hT : (T : ℤ) = F s + 30 * (s : ℤ))
    (k : ℕ) (hlo : s < k) (hhi : k ≤ s + B) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let j := k - s
  have hj1 : 1 ≤ j := by omega
  have hjB : j ≤ B := by omega
  have hsk : s + j = k := by omega
  have hstate := cert_prefix_state_w4n7 step G F h1 h2 hG j s T 0 hT
  dsimp only at hstate
  let q := (List.range' s j).foldl step (s, T, 0)
  have hq1 : q.1 = k := by rw [← hsk]; exact hstate.1
  have hqt : (q.2.1 : ℤ) = F k + 30 * (k : ℤ) := by
    have ht := hstate.2
    rw [hsk] at ht
    exact ht
  have hbadmono : ∀ st i, st.2.2 ≤ (step st i).2.2 := by
    intro st i
    rw [hstepbad st i]
    exact Nat.le_add_right _ _
  have hqbad : q.2.2 = 0 := by
    have hle := cert_range'_fold_bad_le_w4n7 step (fun st => st.2.2) hbadmono
      (s, T, 0) s j B hjB
    change q.2.2 ≤ ((List.range' s B).foldl step (s, T, 0)).2.2 at hle
    rw [hchunk] at hle
    exact Nat.eq_zero_of_le_zero hle
  let p := (List.range' s (j - 1)).foldl step (s, T, 0)
  have hq_eq : q = step p (k - 1) := by
    have hsplit : List.range' s j = List.range' s (j - 1) ++ [k - 1] := by
      have h1r : List.range' s (j - 1) ++ List.range' (s + (j - 1)) 1 =
          List.range' s ((j - 1) + 1) := by
        simpa using (List.range'_append_1 (s := s) (m := j - 1) (n := 1))
      have h1s : List.range' (s + (j - 1)) 1 = [s + (j - 1)] := by simp
      have hjeq : (j - 1) + 1 = j := by omega
      have hseq : s + (j - 1) = k - 1 := by omega
      rw [h1s, hjeq, hseq] at h1r
      exact h1r.symm
    rw [show q = (List.range' s j).foldl step (s, T, 0) from rfl]
    rw [hsplit, List.foldl_append]
    simp [p]
  have hbad_eq : q.2.2 = p.2.2 + (30 * k +
      (1 - 1 / (500 - k + 1)) - q.2.1) := by
    rw [hq_eq]
    have hb := hstepbad p (k - 1)
    have hk' : (k - 1) + 1 = k := by omega
    rw [hk'] at hb
    exact hb
  have hD0 : 30 * k + (1 - 1 / (500 - k + 1)) - q.2.1 = 0 := by
    rw [hbad_eq] at hqbad
    omega
  have hle_nat : 30 * k + (1 - 1 / (500 - k + 1)) ≤ q.2.1 :=
    Nat.sub_eq_zero_iff_le.mp hD0
  rw [cert_extra_w4n7 k] at hle_nat
  constructor
  · intro hk500
    have hex : (if k < 500 then (1 : ℕ) else 0) = 1 := if_pos hk500
    rw [hex] at hle_nat
    have hleZ : ((30 * k + 1 : ℕ) : ℤ) ≤ (q.2.1 : ℤ) := by exact_mod_cast hle_nat
    rw [hqt] at hleZ
    push_cast at hleZ
    linarith
  · intro hk500
    have hex : (if k < 500 then (1 : ℕ) else 0) = 0 := if_neg (by omega)
    rw [hex] at hle_nat
    have hleZ : ((30 * k + 0 : ℕ) : ℤ) ≤ (q.2.1 : ℤ) := by exact_mod_cast hle_nat
    rw [hqt] at hleZ
    push_cast at hleZ
    linarith

private theorem cert_boundary_0_w4n7 :
    ((0 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((0) / s.1 : ℕ) : ℤ)) + 30 * ((0 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((0 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_1_w4n7 :
    ((249486 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((8316) / s.1 : ℕ) : ℤ)) + 30 * ((8316 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((8316 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_2_w4n7 :
    ((498969 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((16632) / s.1 : ℕ) : ℤ)) + 30 * ((16632 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((16632 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_3_w4n7 :
    ((748455 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((24948) / s.1 : ℕ) : ℤ)) + 30 * ((24948 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((24948 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_4_w4n7 :
    ((997938 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((33264) / s.1 : ℕ) : ℤ)) + 30 * ((33264 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((33264 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_5_w4n7 :
    ((1247413 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((41580) / s.1 : ℕ) : ℤ)) + 30 * ((41580 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((41580 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_6_w4n7 :
    ((1496885 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((49896) / s.1 : ℕ) : ℤ)) + 30 * ((49896 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((49896 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_7_w4n7 :
    ((1746373 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((58212) / s.1 : ℕ) : ℤ)) + 30 * ((58212 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((58212 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_8_w4n7 :
    ((1995854 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((66528) / s.1 : ℕ) : ℤ)) + 30 * ((66528 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((66528 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_9_w4n7 :
    ((2245342 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((74844) / s.1 : ℕ) : ℤ)) + 30 * ((74844 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((74844 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_boundary_10_w4n7 :
    ((2494800 : ℕ) : ℤ) = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((83160) / s.1 : ℕ) : ℤ)) + 30 * ((83160 : ℕ) : ℤ) := by
  rw [cert_sumToFinset_w4n7 (fun s' : ℕ × ℤ => s'.2 * ((83160 / s'.1 : ℕ) : ℤ))]
  decide +kernel
private theorem cert_range_0_w4n7 (k : ℕ) (hlo : 0 < k) (hhi : k ≤ 8316)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 0 8316).foldl step (0, 0, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((0 : ℕ) : ℤ) = F 0 + 30 * ((0 : ℕ) : ℤ) := by
    rw [hF 0]
    exact cert_boundary_0_w4n7
  exact cert_range_generic_w4n7 8316 0 0 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_1_w4n7 (k : ℕ) (hlo : 8316 < k) (hhi : k ≤ 16632)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 8316 8316).foldl step (8316, 249486, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((249486 : ℕ) : ℤ) = F 8316 + 30 * ((8316 : ℕ) : ℤ) := by
    rw [hF 8316]
    exact cert_boundary_1_w4n7
  exact cert_range_generic_w4n7 8316 8316 249486 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_2_w4n7 (k : ℕ) (hlo : 16632 < k) (hhi : k ≤ 24948)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 16632 8316).foldl step (16632, 498969, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((498969 : ℕ) : ℤ) = F 16632 + 30 * ((16632 : ℕ) : ℤ) := by
    rw [hF 16632]
    exact cert_boundary_2_w4n7
  exact cert_range_generic_w4n7 8316 16632 498969 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_3_w4n7 (k : ℕ) (hlo : 24948 < k) (hhi : k ≤ 33264)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 24948 8316).foldl step (24948, 748455, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((748455 : ℕ) : ℤ) = F 24948 + 30 * ((24948 : ℕ) : ℤ) := by
    rw [hF 24948]
    exact cert_boundary_3_w4n7
  exact cert_range_generic_w4n7 8316 24948 748455 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_4_w4n7 (k : ℕ) (hlo : 33264 < k) (hhi : k ≤ 41580)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 33264 8316).foldl step (33264, 997938, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((997938 : ℕ) : ℤ) = F 33264 + 30 * ((33264 : ℕ) : ℤ) := by
    rw [hF 33264]
    exact cert_boundary_4_w4n7
  exact cert_range_generic_w4n7 8316 33264 997938 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_5_w4n7 (k : ℕ) (hlo : 41580 < k) (hhi : k ≤ 49896)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 41580 8316).foldl step (41580, 1247413, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((1247413 : ℕ) : ℤ) = F 41580 + 30 * ((41580 : ℕ) : ℤ) := by
    rw [hF 41580]
    exact cert_boundary_5_w4n7
  exact cert_range_generic_w4n7 8316 41580 1247413 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_6_w4n7 (k : ℕ) (hlo : 49896 < k) (hhi : k ≤ 58212)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 49896 8316).foldl step (49896, 1496885, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((1496885 : ℕ) : ℤ) = F 49896 + 30 * ((49896 : ℕ) : ℤ) := by
    rw [hF 49896]
    exact cert_boundary_6_w4n7
  exact cert_range_generic_w4n7 8316 49896 1496885 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_7_w4n7 (k : ℕ) (hlo : 58212 < k) (hhi : k ≤ 66528)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 58212 8316).foldl step (58212, 1746373, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((1746373 : ℕ) : ℤ) = F 58212 + 30 * ((58212 : ℕ) : ℤ) := by
    rw [hF 58212]
    exact cert_boundary_7_w4n7
  exact cert_range_generic_w4n7 8316 58212 1746373 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_8_w4n7 (k : ℕ) (hlo : 66528 < k) (hhi : k ≤ 74844)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 66528 8316).foldl step (66528, 1995854, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((1995854 : ℕ) : ℤ) = F 66528 + 30 * ((66528 : ℕ) : ℤ) := by
    rw [hF 66528]
    exact cert_boundary_8_w4n7
  exact cert_range_generic_w4n7 8316 66528 1995854 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_range_9_w4n7 (k : ℕ) (hlo : 74844 < k) (hhi : k ≤ 83160)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  let H : ℕ → ℕ := (fun g : ℕ => (if g ≤ 280 then (if g ≤ 56 then (if g ≤ 20 then (if g ≤ 8 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (31 : ℕ) else (30 : ℕ)) else (if g ≤ 3 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 6 then (if g ≤ 5 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 7 then (30 : ℕ) else (30 : ℕ)))) else (if g ≤ 12 then (if g ≤ 10 then (if g ≤ 9 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 11 then (30 : ℕ) else (30 : ℕ))) else (if g ≤ 15 then (if g ≤ 14 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 18 then (29 : ℕ) else (29 : ℕ))))) else (if g ≤ 35 then (if g ≤ 27 then (if g ≤ 22 then (if g ≤ 21 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 24 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 30 then (if g ≤ 28 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 33 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 44 then (if g ≤ 40 then (if g ≤ 36 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 42 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 54 then (if g ≤ 45 then (30 : ℕ) else (30 : ℕ)) else (if g ≤ 55 then (29 : ℕ) else (30 : ℕ)))))) else (if g ≤ 132 then (if g ≤ 88 then (if g ≤ 70 then (if g ≤ 63 then (if g ≤ 60 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 66 then (30 : ℕ) else (29 : ℕ))) else (if g ≤ 77 then (if g ≤ 72 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 84 then (29 : ℕ) else (30 : ℕ)))) else (if g ≤ 108 then (if g ≤ 99 then (if g ≤ 90 then (30 : ℕ) else (31 : ℕ)) else (if g ≤ 105 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 120 then (if g ≤ 110 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 126 then (30 : ℕ) else (28 : ℕ))))) else (if g ≤ 198 then (if g ≤ 165 then (if g ≤ 140 then (if g ≤ 135 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 154 then (29 : ℕ) else (29 : ℕ))) else (if g ≤ 180 then (if g ≤ 168 then (29 : ℕ) else (27 : ℕ)) else (if g ≤ 189 then (30 : ℕ) else (28 : ℕ)))) else (if g ≤ 231 then (if g ≤ 216 then (if g ≤ 210 then (30 : ℕ) else (29 : ℕ)) else (if g ≤ 220 then (30 : ℕ) else (27 : ℕ))) else (if g ≤ 264 then (if g ≤ 252 then (27 : ℕ) else (30 : ℕ)) else (if g ≤ 270 then (29 : ℕ) else (29 : ℕ))))))) else (if g ≤ 1386 then (if g ≤ 616 then (if g ≤ 396 then (if g ≤ 330 then (if g ≤ 308 then (if g ≤ 297 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 315 then (30 : ℕ) else (31 : ℕ))) else (if g ≤ 378 then (if g ≤ 360 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 385 then (28 : ℕ) else (29 : ℕ)))) else (if g ≤ 495 then (if g ≤ 440 then (if g ≤ 420 then (29 : ℕ) else (29 : ℕ)) else (if g ≤ 462 then (28 : ℕ) else (29 : ℕ))) else (if g ≤ 540 then (if g ≤ 504 then (28 : ℕ) else (30 : ℕ)) else (if g ≤ 594 then (29 : ℕ) else (28 : ℕ))))) else (if g ≤ 924 then (if g ≤ 756 then (if g ≤ 660 then (if g ≤ 630 then (29 : ℕ) else (30 : ℕ)) else (if g ≤ 693 then (29 : ℕ) else (30 : ℕ))) else (if g ≤ 792 then (if g ≤ 770 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 840 then (29 : ℕ) else (29 : ℕ)))) else (if g ≤ 1155 then (if g ≤ 990 then (if g ≤ 945 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 1080 then (26 : ℕ) else (26 : ℕ))) else (if g ≤ 1260 then (if g ≤ 1188 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1320 then (28 : ℕ) else (32 : ℕ)))))) else (if g ≤ 3960 then (if g ≤ 2310 then (if g ≤ 1848 then (if g ≤ 1512 then (if g ≤ 1485 then (27 : ℕ) else (29 : ℕ)) else (if g ≤ 1540 then (27 : ℕ) else (27 : ℕ))) else (if g ≤ 1980 then (if g ≤ 1890 then (31 : ℕ) else (28 : ℕ)) else (if g ≤ 2079 then (27 : ℕ) else (27 : ℕ)))) else (if g ≤ 2970 then (if g ≤ 2520 then (if g ≤ 2376 then (29 : ℕ) else (31 : ℕ)) else (if g ≤ 2772 then (28 : ℕ) else (33 : ℕ))) else (if g ≤ 3465 then (if g ≤ 3080 then (28 : ℕ) else (29 : ℕ)) else (if g ≤ 3780 then (31 : ℕ) else (31 : ℕ))))) else (if g ≤ 9240 then (if g ≤ 5940 then (if g ≤ 4620 then (if g ≤ 4158 then (26 : ℕ) else (28 : ℕ)) else (if g ≤ 5544 then (28 : ℕ) else (28 : ℕ))) else (if g ≤ 7560 then (if g ≤ 6930 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 8316 then (28 : ℕ) else (20 : ℕ)))) else (if g ≤ 16632 then (if g ≤ 11880 then (if g ≤ 10395 then (24 : ℕ) else (28 : ℕ)) else (if g ≤ 13860 then (28 : ℕ) else (23 : ℕ))) else (if g ≤ 27720 then (if g ≤ 20790 then (23 : ℕ) else (30 : ℕ)) else (if g ≤ 41580 then (26 : ℕ) else (0 : ℕ)))))))))
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun (st : ℕ × ℕ × ℕ) (i : ℕ) =>
        let k := i + 1
        let t := st.2.1 + H (Nat.gcd k 83160)
        (k, t, st.2.2 + (30 * k + (1 - 1 / (500 - k + 1)) - t))
  have hchunk : ((List.range' 74844 8316).foldl step (74844, 2245342, 0)).2.2 = 0 := by
    decide +kernel
  have h1 : ∀ st i, (step st i).1 = i + 1 := by intro st i; rfl
  have h2 : ∀ st i, (step st i).2.1 = st.2.1 + (fun m => H (Nat.gcd m 83160)) (i + 1) := by
    intro st i; rfl
  have hG : ∀ m, 1 ≤ m → ((fun m => H (Nat.gcd m 83160)) m : ℤ) =
      F m - F (m - 1) + 30 := by
    intro m hm
    rw [hF m, hF (m - 1)]
    exact cert_stepval_w4n7 m hm
  have hstepbad : ∀ st i, (step st i).2.2 =
      st.2.2 + (30 * (i + 1) + (1 - 1 / (500 - (i + 1) + 1)) - (step st i).2.1) := by
    intro st i; rfl
  have hT : ((2245342 : ℕ) : ℤ) = F 74844 + 30 * ((74844 : ℕ) : ℤ) := by
    rw [hF 74844]
    exact cert_boundary_9_w4n7
  exact cert_range_generic_w4n7 8316 74844 2245342 step
    (fun m => H (Nat.gcd m 83160)) F
    h1 h2 hG hstepbad hchunk hT k hlo hhi
private theorem cert_bound_all_w4n7 (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ 83160)
    (F : ℕ → ℤ) (hF : ∀ m, F m = (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) :
    (k < 500 → (1 : ℤ) ≤ F k) ∧ (500 ≤ k → (0 : ℤ) ≤ F k) := by
  by_cases h0 : k ≤ 8316
  · exact cert_range_0_w4n7 k (by omega) h0 F hF
  · have h0' : 8316 < k := lt_of_not_ge h0
    by_cases h1 : k ≤ 16632
    · exact cert_range_1_w4n7 k (by omega) h1 F hF
    · have h1' : 16632 < k := lt_of_not_ge h1
      by_cases h2 : k ≤ 24948
      · exact cert_range_2_w4n7 k (by omega) h2 F hF
      · have h2' : 24948 < k := lt_of_not_ge h2
        by_cases h3 : k ≤ 33264
        · exact cert_range_3_w4n7 k (by omega) h3 F hF
        · have h3' : 33264 < k := lt_of_not_ge h3
          by_cases h4 : k ≤ 41580
          · exact cert_range_4_w4n7 k (by omega) h4 F hF
          · have h4' : 41580 < k := lt_of_not_ge h4
            by_cases h5 : k ≤ 49896
            · exact cert_range_5_w4n7 k (by omega) h5 F hF
            · have h5' : 49896 < k := lt_of_not_ge h5
              by_cases h6 : k ≤ 58212
              · exact cert_range_6_w4n7 k (by omega) h6 F hF
              · have h6' : 58212 < k := lt_of_not_ge h6
                by_cases h7 : k ≤ 66528
                · exact cert_range_7_w4n7 k (by omega) h7 F hF
                · have h7' : 66528 < k := lt_of_not_ge h7
                  by_cases h8 : k ≤ 74844
                  · exact cert_range_8_w4n7 k (by omega) h8 F hF
                  · have h8' : 74844 < k := lt_of_not_ge h8
                    exact cert_range_9_w4n7 k (by omega) hkL F hF
private theorem psi_le_large_concrete_w4n7 :
    ∀ n : ℕ, 100000000 ≤ n → Chebyshev.psi (n : ℝ) ≤ 1.03882 * (n : ℝ) := by
  have hpos : ∀ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, 1 ≤ s.1 := by
    intro s hs
    exact cert_pos_list_w4n7 s (List.mem_toFinset.mp hs)
  have hden : ∀ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.1 ∣ 83160 := by
    intro s hs
    exact cert_den_list_w4n7 s (List.mem_toFinset.mp hs)
  have hsumL : ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset,
      s.2 * ((83160 / s.1 : ℕ) : ℤ) = 0 := by
    rw [cert_sumToFinset_w4n7 (fun s : ℕ × ℤ => s.2 * ((83160 / s.1 : ℕ) : ℤ))]
    exact cert_sumL_list_w4n7
  have hcheck : ∀ k ∈ Finset.Icc 1 83160,
      (k < 500 → (1 : ℤ) ≤ (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ))) ∧
      (500 ≤ k → (0 : ℤ) ≤ (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact cert_bound_all_w4n7 k hk.1 hk.2 (fun m => (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((m) / s.1 : ℕ) : ℤ))) (fun m => rfl)
  have hSall : ∀ k : ℕ, 1 ≤ k →
      (k < 500 → (1 : ℤ) ≤ (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ))) ∧
      (500 ≤ k → (0 : ℤ) ≤ (∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, s.2 * (((k) / s.1 : ℕ) : ℤ))) := fun k hk =>
    combo_Sall_w4n7 (S := ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset) (q := 500) (L := 83160)
      (by norm_num) (by norm_num) hpos hden hsumL hcheck k hk
  have hB : ∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset, |(s.2 : ℝ)| = 270 := cert_B_w4n7
  have hAdef : (3469 / 8316 : ℝ) * Real.log 2 + (5927 / 27720 : ℝ) * Real.log 3 +
      (1943 / 16632 : ℝ) * Real.log 5 + (547 / 5940 : ℝ) * Real.log 7 +
      (457 / 7560 : ℝ) * Real.log 11 = -∑ s ∈ ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset,
      (s.2 : ℝ) * Real.log (s.1 : ℝ) / (s.1 : ℝ) := cert_Aeq_w4n7.symm
  have hAup : (3469 / 8316 : ℝ) * Real.log 2 + (5927 / 27720 : ℝ) * Real.log 3 +
      (1943 / 16632 : ℝ) * Real.log 5 + (547 / 5940 : ℝ) * Real.log 7 +
      (457 / 7560 : ℝ) * Real.log 11 ≤ 1.036259 := cert_Aup_w4n7
  exact psi_le_large_of_combo_w4n7 (S := ([(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (15, 1), (18, -1), (20, -1), (21, 1), (22, 1), (24, -1), (28, 1), (30, -2), (35, 1), (36, 1), (42, -1), (44, -1), (54, 1), (60, 1), (63, -1), (70, -1), (84, -1), (88, 1), (90, 2), (99, 2), (105, -3), (108, -2), (110, -1), (120, 1), (126, 3), (132, -1), (168, 1), (180, -4), (189, 1), (198, -3), (210, 5), (216, 1), (220, 3), (231, -2), (252, -4), (264, 2), (270, -2), (297, -2), (315, 3), (330, 3), (378, -3), (385, -1), (396, 2), (420, -1), (440, -2), (462, 1), (495, -2), (504, 1), (540, 6), (594, 2), (616, -2), (630, -7), (660, -2), (693, 1), (756, 6), (770, 1), (792, -2), (840, -1), (924, 3), (945, -3), (1080, -5), (1155, 2), (1188, -1), (1260, 8), (1320, -3), (1386, 3), (1512, -3), (1540, -3), (1848, -3), (1890, 8), (1980, 1), (2079, -1), (2310, -6), (2376, 1), (2520, 1), (2772, -4), (2970, 5), (3080, 4), (3780, -10), (3960, 7), (4158, -4), (4620, 3), (5544, 3), (5940, -7), (6930, -3), (7560, 2), (8316, 3), (9240, -5), (13860, 3), (16632, -4), (20790, -3), (41580, 4), (83160, -20)] : List (ℕ × ℤ)).toFinset)
    (A := (3469 / 8316 : ℝ) * Real.log 2 + (5927 / 27720 : ℝ) * Real.log 3 +
      (1943 / 16632 : ℝ) * Real.log 5 + (547 / 5940 : ℝ) * Real.log 7 +
      (457 / 7560 : ℝ) * Real.log 11) hpos hden hsumL hSall hB hAdef hAup


/-- LEAF: Rosser and Schoenfeld 1962, page 77, the range `2000 ≤ x` of Theorem 12,
`ψ(x) ≤ 1.03882 x`, from their Theorem 18, Table III and display 4.12, resting on the explicit
zeros of `ζ` below height 21 and an explicit zero free region.  HARD. -/
theorem psi_le_of_two_thousand_le (x : ℝ) (hx : 2000 ≤ x) :
    Chebyshev.psi x ≤ 1.03882 * x := by
  have h₁ : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor]
  have h₂ : Chebyshev.psi (⌊x⌋₊ : ℝ) ≤ 1.03882 * (⌊x⌋₊ : ℝ) := by
    by_cases hx8 : x ≤ 10 ^ 8
    · have hfloor_ge_nat : 2000 ≤ ⌊x⌋₊ := Nat.le_floor (n := 2000) (by simpa using hx)
      have hfloor_ge : (2000 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloor_ge_nat
      have hfloor_le : (⌊x⌋₊ : ℝ) ≤ 10 ^ 8 := by
        have hfx : (⌊x⌋₊ : ℝ) ≤ x := by
          have h₄₁ : 0 ≤ x := by linarith
          exact_mod_cast Nat.floor_le h₄₁
        linarith
      exact psi_le_of_le_1e8_w4n7 hfloor_ge hfloor_le
    · have hx8' : 10 ^ 8 < x := lt_of_not_ge hx8
      have hn8 : 100000000 ≤ ⌊x⌋₊ := Nat.le_floor (n := 100000000) (by
        have hpow : (10 ^ 8 : ℝ) = 100000000 := by norm_num
        have : ((100000000 : ℕ) : ℝ) ≤ x := by
          push_cast
          linarith
        exact this)
      exact psi_le_large_concrete_w4n7 ⌊x⌋₊ hn8
  have h₃ : Chebyshev.psi (⌊x⌋₊ : ℝ) ≤ 1.03882 * x := by
    calc
      Chebyshev.psi (⌊x⌋₊ : ℝ) ≤ 1.03882 * (⌊x⌋₊ : ℝ) := h₂
      _ ≤ 1.03882 * x := by
        have h₄ : (⌊x⌋₊ : ℝ) ≤ x := by
          have h₄₁ : 0 ≤ x := by linarith
          exact_mod_cast Nat.floor_le h₄₁
        have h₅ : 0 ≤ (1.03882 : ℝ) := by norm_num
        exact mul_le_mul_of_nonneg_left h₄ h₅
  calc
    Chebyshev.psi x ≤ 1.03882 * x := by
      calc
        Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) := by rw [h₁]
        _ ≤ 1.03882 * x := h₃
    _ ≤ 1.03882 * x := by linarith

/-- `ψ` is constant between integers: `ψ(x) = ψ(⌊x⌋)`, since Mathlib's `Chebyshev.psi x` is the sum
of `Λ(n)` over `0 < n ≤ ⌊x⌋`. -/
theorem psi_eq_psi_floor (x : ℝ) : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) := by
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast]

/-- The parent leaf `psi_le_rosser_schoenfeld`, verbatim, from the two range leaves. -/
theorem psi_le_rosser_schoenfeld_split (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x ≤ 1.03883 * x := by
  by_cases h : 2000 ≤ x
  · have := psi_le_of_two_thousand_le x h
    linarith
  · have h' : x ≤ 2000 := (not_le.mp h).le
    have hfl : ⌊x⌋₊ ≤ 2000 := by
      have := Nat.floor_le_floor h'
      simpa using this
    rw [psi_eq_psi_floor]
    refine (psi_le_of_le_two_thousand _ hfl).trans ?_
    have := Nat.floor_le hx.le
    linarith

end LeanLab.HelfgottMajor.SplitPsiRosserSchoenfeld

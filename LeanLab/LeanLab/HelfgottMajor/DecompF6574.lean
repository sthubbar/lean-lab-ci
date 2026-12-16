import LeanLab.HelfgottMajor.DecompF6528
import LeanLab.Ported.Prove2Me.LL_Decomp368b_primorial_c4

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6574

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid
open LeanLab.Ported.Prove2Me.Task664
open LeanLab.Ported.Prove2Me.Task664.ThetaSieve
open LeanLab.Ported.Prove2Me.Task664.PrimC3Cert

/-! ### Structural helpers for the four leaves.

Each leaf needs `θ(x) < x` on a million-scale interval. Mathlib supplies only
`θ(x) ≤ (log 4) · x` and the weak Chebyshev form of `π`, neither of which yields
the strict bound. DecompF6528 closed the same inequality through `10^4` by a
per-prime Taylor table of about 1230 primes. The four ranges below need the same
style of certified tabulation from `10^6` through `10^7`, about 5.86 · 10^5
primes. The helpers reduce each leaf to a natural-number check; the finite
certificate itself is the remaining gap.
-/

/-- `θ` depends only on the integer part. -/
private theorem theta_eq_floor_F6574 (x : ℝ) :
    Chebyshev.theta x = Chebyshev.theta (⌊x⌋₊ : ℝ) :=
  Chebyshev.theta_eq_theta_coe_floor x

/-- A largest prime `p ≤ n` exists for every `n ≥ 2`. -/
private theorem exists_largest_prime_le_F6574 (n : ℕ) (h : 2 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ n ∧ ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p := by
  classical
  have hne : (Nat.primesLE n).Nonempty :=
    ⟨2, Nat.mem_primesLE.mpr ⟨h, Nat.prime_two⟩⟩
  refine ⟨(Nat.primesLE n).max' hne, ?_, ?_, ?_⟩
  · exact Nat.prime_of_mem_primesLE (Finset.max'_mem _ hne)
  · exact Nat.le_of_mem_primesLE (Finset.max'_mem _ hne)
  · intro q hq hqn
    exact Finset.le_max' _ _ (Nat.mem_primesLE.mpr ⟨hqn, hq⟩)

/-- If `p ≤ n` and every prime `≤ n` is `≤ p`, then `θ(n) = θ(p)`. -/
private theorem theta_eq_of_largest_prime_F6574 (n p : ℕ) (hpn : p ≤ n)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) :
    Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log n, Chebyshev.theta_eq_sum_primesLE_log p]
  congr 1
  ext q
  simp only [Nat.mem_primesLE]
  constructor
  · rintro ⟨hqn, hq⟩
    exact ⟨h q hq hqn, hq⟩
  · rintro ⟨hqp, hq⟩
    exact ⟨le_trans hqp hpn, hq⟩

/-- From `θ(p) < p` at the largest prime `p ≤ n`, deduce `θ(n) < n`. -/
private theorem theta_nat_lt_of_prime_F6574 (n : ℕ) (hn : 2 ≤ n)
    (hprime : ∀ p : ℕ, Nat.Prime p → p ≤ n → Chebyshev.theta (p : ℝ) < (p : ℝ)) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  obtain ⟨p, hp, hpn, hmax⟩ := exists_largest_prime_le_F6574 n hn
  have heq : Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) :=
    theta_eq_of_largest_prime_F6574 n p hpn hmax
  have hlt : Chebyshev.theta (p : ℝ) < (p : ℝ) := hprime p hp hpn
  have hpnn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  linarith

/-- Real `x` in a closed interval reduces to the same bound at `⌊x⌋₊`. -/
private theorem theta_lt_of_floor_F6574 (x : ℝ) (hx0 : 0 ≤ x)
    (hfloor : Chebyshev.theta (⌊x⌋₊ : ℝ) < (⌊x⌋₊ : ℝ)) :
    Chebyshev.theta x < x := by
  rw [theta_eq_floor_F6574 x]
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  linarith

/-- The exact first block supplies the upper theta state at 917507. -/
private theorem lower_initial_F6574 :
    (Q : ℝ) * th (917507 - 1) ≤ (16906844048882946037829117 : ℕ) := by
  have hstart : Seg.hi PrimData0.s0 = LHi 2 ∧ Seg.L PrimData0.s0 = 3 := by
    decide +kernel
  have hI : (Q : ℝ) * th (Seg.L PrimData0.s0 - 1) ≤ Seg.hi PrimData0.s0 := by
    rw [hstart.1, hstart.2]
    exact HiInv_three
  have hc : chainOK (PrimData0.s0 :: PrimData0.segs.tail) = true := by
    decide +kernel
  have hok : ∀ s ∈ PrimData0.s0 :: PrimData0.segs.tail, Seg.bok s = true := by
    simpa only [PrimData0.segs, List.tail_cons] using PrimorialCert.block_0.1
  have h := bchain_hi_sound PrimData0.segs.tail PrimData0.s0 hc hok hI
  have he : Seg.hi' (chainEnd PrimData0.s0 PrimData0.segs.tail) =
      16906844048882946037829117 ∧
      Seg.L (chainEnd PrimData0.s0 PrimData0.segs.tail) +
        2 * Seg.W (chainEnd PrimData0.s0 PrimData0.segs.tail) = 917507 := by
    decide +kernel
  rw [he.1, he.2] at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cert_lower_test :
    primChain 18446559606268814520 999999 128 256 48 917507
      16906844048882946037829117 = true := by
  decide +kernel

/-- The shared lower primorial chain gives `θ n < n` throughout `(10^6, 4·10^6]`. -/
private theorem theta_lt_nat_lower_F6574 (n : ℕ) (hn : 1000000 ≤ n) (hn' : n ≤ 4000000) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  have h := primChain_sound 48 917507 16906844048882946037829117
    cert_lower_test lower_initial_F6574 n (by omega) (by omega) (by omega)
  have hC : (18446559606268814520 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : (Q : ℝ) * th n < (Q : ℝ) * (n : ℝ) := by
    calc
      (Q : ℝ) * th n < (n : ℝ) * (18446559606268814520 : ℕ) := h
      _ < (n : ℝ) * (Q : ℝ) := mul_lt_mul_of_pos_left hC hn0
      _ = (Q : ℝ) * (n : ℝ) := by ring
  have ht : th n < (n : ℝ) := lt_of_mul_lt_mul_left h' Q_pos.le
  simpa only [th] using ht

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cert_middle_test :
    primChain 18446744073709551615 3999999 64 256 128 3932163
      72501911950632556508439696 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cert_upper_test :
    primChain 18446744073709551615 7999999 32 256 128 7995395
      147436398244268766209164068 = true := by
  decide +kernel

/-- The refined middle chain gives `θ n < n` throughout `[4·10^6, 8·10^6]`. -/
private theorem theta_lt_nat_middle_F6574 (n : ℕ) (hn : 4000000 ≤ n) (hn' : n ≤ 8000000) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  have h := primChain_sound 128 3932163 72501911950632556508439696
    cert_middle_test hiInv_3932163 n (by omega) (by omega) (by omega)
  have hC : (18446744073709551615 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : (Q : ℝ) * th n < (Q : ℝ) * (n : ℝ) := by
    calc
      (Q : ℝ) * th n < (n : ℝ) * (18446744073709551615 : ℕ) := h
      _ < (n : ℝ) * (Q : ℝ) := mul_lt_mul_of_pos_left hC hn0
      _ = (Q : ℝ) * (n : ℝ) := by ring
  have ht : th n < (n : ℝ) := lt_of_mul_lt_mul_left h' Q_pos.le
  simpa only [th] using ht

/-- The refined upper chain gives `θ n < n` throughout `[8·10^6, 10^7]`. -/
private theorem theta_lt_nat_upper_F6574 (n : ℕ) (hn : 8000000 ≤ n) (hn' : n ≤ 10000000) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  have h := primChain_sound 128 7995395 147436398244268766209164068
    cert_upper_test PrimC4Cert.hiInv_7995395 n (by omega) (by omega) (by omega)
  have hC : (18446744073709551615 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : (Q : ℝ) * th n < (Q : ℝ) * (n : ℝ) := by
    calc
      (Q : ℝ) * th n < (n : ℝ) * (18446744073709551615 : ℕ) := h
      _ < (n : ℝ) * (Q : ℝ) := mul_lt_mul_of_pos_left hC hn0
      _ = (Q : ℝ) * (n : ℝ) := by ring
  have ht : th n < (n : ℝ) := lt_of_mul_lt_mul_left h' Q_pos.le
  simpa only [th] using ht

/-- The middle and upper chains join at eight million. -/
private theorem theta_lt_nat_high_F6574 (n : ℕ) (hn : 4000000 ≤ n) (hn' : n ≤ 10000000) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  by_cases h : n ≤ 8000000
  · exact theta_lt_nat_middle_F6574 n hn h
  · exact theta_lt_nat_upper_F6574 n (by omega) hn'

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `10^6 < x ≤ 2·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_two_million (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 2 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have h0 : 0 ≤ x := by linarith
  have hN1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le h0
  have hN2 : 1000000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN3 : ⌊x⌋₊ ≤ 2000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(2 * (10 : ℝ) ^ 6)⌋₊ = 2000000 := by norm_num
    omega
  have := theta_lt_nat_lower_F6574 _ hN2 (by omega)
  linarith

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `2·10^6 < x ≤ 4·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_four_million (x : ℝ) (hx : 2 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 4 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have h0 : 0 ≤ x := by linarith
  have hN1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le h0
  have hN2 : 2000000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN3 : ⌊x⌋₊ ≤ 4000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(4 * (10 : ℝ) ^ 6)⌋₊ = 4000000 := by norm_num
    omega
  have := theta_lt_nat_lower_F6574 _ (by omega) hN3
  linarith

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `4·10^6 < x ≤ 7·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_seven_million (x : ℝ) (hx : 4 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 7 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have h0 : 0 ≤ x := by linarith
  have hN1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le h0
  have hN2 : 4000000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN3 : ⌊x⌋₊ ≤ 7000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(7 * (10 : ℝ) ^ 6)⌋₊ = 7000000 := by norm_num
    omega
  have := theta_lt_nat_high_F6574 _ hN2 (by omega)
  linarith

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `7·10^6 < x ≤ 10^7`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_ten_million_final (x : ℝ) (hx : 7 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have h0 : 0 ≤ x := by linarith
  have hN1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le h0
  have hN2 : 7000000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN3 : ⌊x⌋₊ ≤ 10000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(10 : ℝ) ^ 7⌋₊ = 10000000 := by norm_num
    omega
  have := theta_lt_nat_high_F6574 _ (by omega) hN3
  linarith

/-- Assembly theorem: Rosser and Schoenfeld 1962, Theorem 18, right inequality:
`θ(x) < x` for `10^6 < x ≤ 10^7`. Copied character for character from `DecompF6528.lean`. -/
theorem theta_lt_of_le_ten_million_F6574 (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by
  by_cases h₁ : x ≤ 2 * (10 : ℝ) ^ 6
  · -- Case: 10^6 < x ≤ 2·10^6
    exact theta_lt_of_le_two_million x hx h₁
  · -- Case: x > 2·10^6
    by_cases h₂ : x ≤ 4 * (10 : ℝ) ^ 6
    · -- Subcase: 2·10^6 < x ≤ 4·10^6
      exact theta_lt_of_le_four_million x (by linarith) h₂
    · -- Subcase: x > 4·10^6
      by_cases h₃ : x ≤ 7 * (10 : ℝ) ^ 6
      · -- Subcase: 4·10^6 < x ≤ 7·10^6
        exact theta_lt_of_le_seven_million x (by linarith) h₃
      · -- Subcase: 7·10^6 < x ≤ 10^7
        have h₄ : x ≤ 10 ^ 7 := hx'
        have h₅ : 7 * (10 : ℝ) ^ 6 < x := by linarith
        exact theta_lt_of_le_ten_million_final x h₅ h₄

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6574

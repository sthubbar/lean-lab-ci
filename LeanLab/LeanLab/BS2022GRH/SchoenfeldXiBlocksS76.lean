/-
AI wrote this Lean code, Claude, ROUTE BURST S76, burst-20261122, step xi_1e8_split.
Schoenfeld 1976, Math. Comp. 30, p. 340 line 1: ξ = 10⁸ in display 6.19b.
This file splits the three numerical LEAFs of SchoenfeldXiS70 into smaller faithful
numerical LEAFs and proves the glue:
* π 10⁸ is a sum of 100 block prime counts over [k·10⁶, k·10⁶ + 10⁶), each a LEAF.
* θ 10⁸ is a sum of 100 block sums of log p over the same blocks, each an enclosure LEAF
  of width 10⁻⁶.
* li 10⁸ is li 2 plus ∫ dt / log t over [2, 10] and the decades [10^j, 10^(j+1)],
  j from 1 to 7, each an enclosure LEAF of width 10⁻⁶.
Block values computed with Python, numpy and mpmath at 40 digits, script in
notes/burst-20261122/BS2022GRH-xi_1e8_split.md. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.SchoenfeldXiS70
import LeanLab.BS2022GRH.SchoenfeldCount883
import LeanLab.BS2022GRH.SchoenfeldThetaLast887
import LeanLab.BS2022GRH.SchoenfeldThetaBlocksZ3v8
import LeanLab.BS2022GRH.Block68Z3v8
import LeanLab.BS2022GRH.Block69Z3v8
import LeanLab.BS2022GRH.Block70Z3v8
import LeanLab.BS2022GRH.Block71Z3v8
import LeanLab.BS2022GRH.Block72Z3v8
import LeanLab.BS2022GRH.Block73Z3v8
import LeanLab.BS2022GRH.Block74Z3v8
import LeanLab.BS2022GRH.Block75Z3v8
import LeanLab.BS2022GRH.Block76Z3v8
import LeanLab.BS2022GRH.Block77Z3v8
import LeanLab.BS2022GRH.Block78Z3v8
import LeanLab.BS2022GRH.Block79Z3v8
import LeanLab.BS2022GRH.Block80Z3v8
import LeanLab.BS2022GRH.Block81Z3v8
import LeanLab.BS2022GRH.Block82Z3v8
import LeanLab.BS2022GRH.Block83Z3v8
import LeanLab.BS2022GRH.Block84Z3v8
import LeanLab.BS2022GRH.Block85Z3v8
import LeanLab.BS2022GRH.Block86Z3v8
import LeanLab.BS2022GRH.Block87Z3v8
import LeanLab.BS2022GRH.Block88Z3v8
import LeanLab.BS2022GRH.Block89Z3v8
import LeanLab.BS2022GRH.Block90Z3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
open Real Finset LeanLab.BS2022GRH.PaperInputs148 LeanLab.BS2022GRH

/-- The number of primes `p` with `a ≤ p < b`, a block of the count π 10⁸ of
Schoenfeld 1976 p. 340 line 1. -/
def blockPrimes (a b : ℕ) : ℕ := ((Ico a b).filter Nat.Prime).card

/-- The sum of `log p` over primes `a ≤ p < b`, a block of θ 10⁸ of
Schoenfeld 1976 p. 340 line 1. -/
noncomputable def thetaBlock (a b : ℕ) : ℝ := ∑ p ∈ (Ico a b).filter Nat.Prime, log p

/-- PROVED: block counts are additive. -/
lemma blockPrimes_add {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    blockPrimes a b + blockPrimes b c = blockPrimes a c := by
  unfold blockPrimes
  rw [card_filter, card_filter, card_filter]
  exact Finset.sum_Ico_consecutive _ h1 h2

/-- PROVED: block log sums are additive. -/
lemma thetaBlock_add {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    thetaBlock a b + thetaBlock b c = thetaBlock a c := by
  unfold thetaBlock
  rw [sum_filter, sum_filter, sum_filter]
  exact Finset.sum_Ico_consecutive _ h1 h2

/-- PROVED: a sum of consecutive equal blocks. -/
lemma blockPrimes_sum (S n : ℕ) :
    ∑ k ∈ range n, blockPrimes (k * S) ((k + 1) * S) = blockPrimes 0 (n * S) := by
  induction n with
  | zero => simp [blockPrimes]
  | succ n ih =>
    rw [sum_range_succ, ih, blockPrimes_add (Nat.zero_le _) (Nat.mul_le_mul_right _ (by omega))]

/-- PROVED: a sum of consecutive equal blocks. -/
lemma thetaBlock_sum (S n : ℕ) :
    ∑ k ∈ range n, thetaBlock (k * S) ((k + 1) * S) = thetaBlock 0 (n * S) := by
  induction n with
  | zero => simp [thetaBlock]
  | succ n ih =>
    rw [sum_range_succ, ih, thetaBlock_add (Nat.zero_le _) (Nat.mul_le_mul_right _ (by omega))]

attribute [local irreducible] blockPrimes thetaBlock

/-- PROVED: `10⁸` is not prime. -/
lemma not_prime_1e8 : ¬ Nat.Prime 100000000 := by
  intro h
  have := h.eq_one_or_self_of_dvd 2 (by norm_num)
  omega

/-- PROVED: the singleton block at `10⁸` holds no prime. -/
lemma filter_last : (Ico 100000000 100000001).filter Nat.Prime = ∅ := by
  rw [Nat.Ico_succ_singleton, filter_singleton, if_neg not_prime_1e8]

/-- PROVED: arithmetic glue for the last singleton block. -/
lemma glue_last {B B1 L s : ℕ} (hall : B + L = B1) (hlast : L = 0) (hsum : s = B) : B1 = s := by
  subst hlast; subst hsum; simpa using hall.symm

/-- PROVED: `⌊10⁸⌋₊ = 10⁸`. -/
lemma floor_1e8 : ⌊(10 ^ 8 : ℝ)⌋₊ = 100000000 := by
  rw [show (10 ^ 8 : ℝ) = ((100000000 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]

private theorem blockPrimes_zero_eq_counting (n : ℕ) :
    blockPrimes 0 n = n.primeCounting' := by
  calc
    _ = (Nat.primesBelow n).card := by
      simp only [blockPrimes, Nat.Ico_zero_eq_range, Nat.primesBelow]
    _ = _ := Nat.primesBelow_card_eq_primeCounting' _

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 0: the number of
primes in [0, 1000000) is 78498, computed by sieve. MEDIUM -/
theorem blockPrimes_0 : blockPrimes 0 1000000 = 78498 := by
  rw [blockPrimes_zero_eq_counting]
  exact SchoenfeldCount883.primeCounting_lt_million

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 1: the number of
primes in [1000000, 2000000) is 70435, computed by sieve. MEDIUM -/
theorem blockPrimes_1 : blockPrimes 1000000 2000000 = 70435 := by
  have htotal : blockPrimes 0 2000000 = 148933 := by
    calc
      _ = (Nat.primesBelow 2000000).card := by
        simp only [blockPrimes, Nat.Ico_zero_eq_range, Nat.primesBelow]
      _ = Nat.primeCounting 1999999 := Nat.primesBelow_card_eq_primeCounting' _
      _ = _ := SchoenfeldCount883.primeCounting_lt_two_million
  have hsum := blockPrimes_add (a := 0) (b := 1000000) (c := 2000000) (by decide) (by decide)
  rw [blockPrimes_0, htotal] at hsum
  omega

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 2: the number of
primes in [2000000, 3000000) is 67883, computed by sieve. MEDIUM -/
theorem blockPrimes_2 : blockPrimes 2000000 3000000 = 67883 := by
  have hleft : blockPrimes 0 2000000 = 148933 :=
    (blockPrimes_zero_eq_counting 2000000).trans SchoenfeldCount883.primeCounting_lt_two_million
  have hright : blockPrimes 0 3000000 = 216816 :=
    (blockPrimes_zero_eq_counting 3000000).trans SchoenfeldCount883.primeCounting_lt_three_million
  have hsum := blockPrimes_add (a := 0) (b := 2000000) (c := 3000000) (by decide) (by decide)
  rw [hleft, hright] at hsum
  omega

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 3: the number of
primes in [3000000, 4000000) is 66330, computed by sieve. MEDIUM -/
theorem blockPrimes_3 : blockPrimes 3000000 4000000 = 66330 := by
  have hleft : blockPrimes 0 3000000 = 216816 :=
    (blockPrimes_zero_eq_counting 3000000).trans SchoenfeldCount883.primeCounting_lt_three_million
  have hright : blockPrimes 0 4000000 = 283146 :=
    (blockPrimes_zero_eq_counting 4000000).trans SchoenfeldCount883.primeCounting_lt_four_million
  have hsum := blockPrimes_add (a := 0) (b := 3000000) (c := 4000000) (by decide) (by decide)
  rw [hleft, hright] at hsum
  omega

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 4: the number of
primes in [4000000, 5000000) is 65367, computed by sieve. MEDIUM -/
theorem blockPrimes_4 : blockPrimes 4000000 5000000 = 65367 := by
  have hleft : blockPrimes 0 4000000 = 283146 :=
    (blockPrimes_zero_eq_counting 4000000).trans SchoenfeldCount883.primeCounting_lt_four_million
  have hright : blockPrimes 0 5000000 = 348513 :=
    (blockPrimes_zero_eq_counting 5000000).trans SchoenfeldCount883.primeCounting_lt_five_million
  have hsum := blockPrimes_add (a := 0) (b := 4000000) (c := 5000000) (by decide) (by decide)
  rw [hleft, hright] at hsum
  omega

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 5: the number of
primes in [5000000, 6000000) is 64336, computed by sieve. MEDIUM -/
theorem blockPrimes_5 : blockPrimes 5000000 6000000 = 64336 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_5

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 6: the number of
primes in [6000000, 7000000) is 63799, computed by sieve. MEDIUM -/
theorem blockPrimes_6 : blockPrimes 6000000 7000000 = 63799 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_6

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 7: the number of
primes in [7000000, 8000000) is 63129, computed by sieve. MEDIUM -/
theorem blockPrimes_7 : blockPrimes 7000000 8000000 = 63129 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_7

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 8: the number of
primes in [8000000, 9000000) is 62712, computed by sieve. MEDIUM -/
theorem blockPrimes_8 : blockPrimes 8000000 9000000 = 62712 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 9: the number of
primes in [9000000, 10000000) is 62090, computed by sieve. MEDIUM -/
theorem blockPrimes_9 : blockPrimes 9000000 10000000 = 62090 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_9

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 10: the number of
primes in [10000000, 11000000) is 61938, computed by sieve. MEDIUM -/
theorem blockPrimes_10 : blockPrimes 10000000 11000000 = 61938 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_10

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 11: the number of
primes in [11000000, 12000000) is 61543, computed by sieve. MEDIUM -/
theorem blockPrimes_11 : blockPrimes 11000000 12000000 = 61543 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_11

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 12: the number of
primes in [12000000, 13000000) is 61192, computed by sieve. MEDIUM -/
theorem blockPrimes_12 : blockPrimes 12000000 13000000 = 61192 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_12

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 13: the number of
primes in [13000000, 14000000) is 60825, computed by sieve. MEDIUM -/
theorem blockPrimes_13 : blockPrimes 13000000 14000000 = 60825 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_13

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 14: the number of
primes in [14000000, 15000000) is 60627, computed by sieve. MEDIUM -/
theorem blockPrimes_14 : blockPrimes 14000000 15000000 = 60627 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_14

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 15: the number of
primes in [15000000, 16000000) is 60426, computed by sieve. MEDIUM -/
theorem blockPrimes_15 : blockPrimes 15000000 16000000 = 60426 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_15

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 16: the number of
primes in [16000000, 17000000) is 60184, computed by sieve. MEDIUM -/
theorem blockPrimes_16 : blockPrimes 16000000 17000000 = 60184 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_16

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 17: the number of
primes in [17000000, 18000000) is 60053, computed by sieve. MEDIUM -/
theorem blockPrimes_17 : blockPrimes 17000000 18000000 = 60053 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_17

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 18: the number of
primes in [18000000, 19000000) is 59683, computed by sieve. MEDIUM -/
theorem blockPrimes_18 : blockPrimes 18000000 19000000 = 59683 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_18

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 19: the number of
primes in [19000000, 20000000) is 59557, computed by sieve. MEDIUM -/
theorem blockPrimes_19 : blockPrimes 19000000 20000000 = 59557 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_19

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 20: the number of
primes in [20000000, 21000000) is 59336, computed by sieve. MEDIUM -/
theorem blockPrimes_20 : blockPrimes 20000000 21000000 = 59336 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_20

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 21: the number of
primes in [21000000, 22000000) is 59318, computed by sieve. MEDIUM -/
theorem blockPrimes_21 : blockPrimes 21000000 22000000 = 59318 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_21

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 22: the number of
primes in [22000000, 23000000) is 58960, computed by sieve. MEDIUM -/
theorem blockPrimes_22 : blockPrimes 22000000 23000000 = 58960 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_22

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 23: the number of
primes in [23000000, 24000000) is 58901, computed by sieve. MEDIUM -/
theorem blockPrimes_23 : blockPrimes 23000000 24000000 = 58901 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_23

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 24: the number of
primes in [24000000, 25000000) is 58805, computed by sieve. MEDIUM -/
theorem blockPrimes_24 : blockPrimes 24000000 25000000 = 58805 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_24

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 25: the number of
primes in [25000000, 26000000) is 58600, computed by sieve. MEDIUM -/
theorem blockPrimes_25 : blockPrimes 25000000 26000000 = 58600 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_25

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 26: the number of
primes in [26000000, 27000000) is 58538, computed by sieve. MEDIUM -/
theorem blockPrimes_26 : blockPrimes 26000000 27000000 = 58538 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_26

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 27: the number of
primes in [27000000, 28000000) is 58365, computed by sieve. MEDIUM -/
theorem blockPrimes_27 : blockPrimes 27000000 28000000 = 58365 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_27

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 28: the number of
primes in [28000000, 29000000) is 58246, computed by sieve. MEDIUM -/
theorem blockPrimes_28 : blockPrimes 28000000 29000000 = 58246 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_28

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 29: the number of
primes in [29000000, 30000000) is 58183, computed by sieve. MEDIUM -/
theorem blockPrimes_29 : blockPrimes 29000000 30000000 = 58183 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_29

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 30: the number of
primes in [30000000, 31000000) is 58120, computed by sieve. MEDIUM -/
theorem blockPrimes_30 : blockPrimes 30000000 31000000 = 58120 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_30

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 31: the number of
primes in [31000000, 32000000) is 57836, computed by sieve. MEDIUM -/
theorem blockPrimes_31 : blockPrimes 31000000 32000000 = 57836 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_31

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 32: the number of
primes in [32000000, 33000000) is 57852, computed by sieve. MEDIUM -/
theorem blockPrimes_32 : blockPrimes 32000000 33000000 = 57852 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_32

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 33: the number of
primes in [33000000, 34000000) is 57712, computed by sieve. MEDIUM -/
theorem blockPrimes_33 : blockPrimes 33000000 34000000 = 57712 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_33

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 34: the number of
primes in [34000000, 35000000) is 57396, computed by sieve. MEDIUM -/
theorem blockPrimes_34 : blockPrimes 34000000 35000000 = 57396 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_34

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 35: the number of
primes in [35000000, 36000000) is 57487, computed by sieve. MEDIUM -/
theorem blockPrimes_35 : blockPrimes 35000000 36000000 = 57487 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_35

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 36: the number of
primes in [36000000, 37000000) is 57361, computed by sieve. MEDIUM -/
theorem blockPrimes_36 : blockPrimes 36000000 37000000 = 57361 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_36

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 37: the number of
primes in [37000000, 38000000) is 57343, computed by sieve. MEDIUM -/
theorem blockPrimes_37 : blockPrimes 37000000 38000000 = 57343 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_37

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 38: the number of
primes in [38000000, 39000000) is 57436, computed by sieve. MEDIUM -/
theorem blockPrimes_38 : blockPrimes 38000000 39000000 = 57436 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_38

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 39: the number of
primes in [39000000, 40000000) is 57252, computed by sieve. MEDIUM -/
theorem blockPrimes_39 : blockPrimes 39000000 40000000 = 57252 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_39

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 40: the number of
primes in [40000000, 41000000) is 57102, computed by sieve. MEDIUM -/
theorem blockPrimes_40 : blockPrimes 40000000 41000000 = 57102 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_40

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 41: the number of
primes in [41000000, 42000000) is 56864, computed by sieve. MEDIUM -/
theorem blockPrimes_41 : blockPrimes 41000000 42000000 = 56864 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_41

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 42: the number of
primes in [42000000, 43000000) is 56915, computed by sieve. MEDIUM -/
theorem blockPrimes_42 : blockPrimes 42000000 43000000 = 56915 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_42

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 43: the number of
primes in [43000000, 44000000) is 56849, computed by sieve. MEDIUM -/
theorem blockPrimes_43 : blockPrimes 43000000 44000000 = 56849 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_43

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 44: the number of
primes in [44000000, 45000000) is 56776, computed by sieve. MEDIUM -/
theorem blockPrimes_44 : blockPrimes 44000000 45000000 = 56776 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_44

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 45: the number of
primes in [45000000, 46000000) is 56893, computed by sieve. MEDIUM -/
theorem blockPrimes_45 : blockPrimes 45000000 46000000 = 56893 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_45

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 46: the number of
primes in [46000000, 47000000) is 56640, computed by sieve. MEDIUM -/
theorem blockPrimes_46 : blockPrimes 46000000 47000000 = 56640 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_46

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 47: the number of
primes in [47000000, 48000000) is 56451, computed by sieve. MEDIUM -/
theorem blockPrimes_47 : blockPrimes 47000000 48000000 = 56451 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_47

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 48: the number of
primes in [48000000, 49000000) is 56387, computed by sieve. MEDIUM -/
theorem blockPrimes_48 : blockPrimes 48000000 49000000 = 56387 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_48

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 49: the number of
primes in [49000000, 50000000) is 56603, computed by sieve. MEDIUM -/
theorem blockPrimes_49 : blockPrimes 49000000 50000000 = 56603 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_49

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 50: the number of
primes in [50000000, 51000000) is 56360, computed by sieve. MEDIUM -/
theorem blockPrimes_50 : blockPrimes 50000000 51000000 = 56360 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_50

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 51: the number of
primes in [51000000, 52000000) is 56349, computed by sieve. MEDIUM -/
theorem blockPrimes_51 : blockPrimes 51000000 52000000 = 56349 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_51

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 52: the number of
primes in [52000000, 53000000) is 56209, computed by sieve. MEDIUM -/
theorem blockPrimes_52 : blockPrimes 52000000 53000000 = 56209 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_52

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 53: the number of
primes in [53000000, 54000000) is 56151, computed by sieve. MEDIUM -/
theorem blockPrimes_53 : blockPrimes 53000000 54000000 = 56151 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_53

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 54: the number of
primes in [54000000, 55000000) is 55997, computed by sieve. MEDIUM -/
theorem blockPrimes_54 : blockPrimes 54000000 55000000 = 55997 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_54

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 55: the number of
primes in [55000000, 56000000) is 56130, computed by sieve. MEDIUM -/
theorem blockPrimes_55 : blockPrimes 55000000 56000000 = 56130 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_55

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 56: the number of
primes in [56000000, 57000000) is 56105, computed by sieve. MEDIUM -/
theorem blockPrimes_56 : blockPrimes 56000000 57000000 = 56105 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_56

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 57: the number of
primes in [57000000, 58000000) is 55901, computed by sieve. MEDIUM -/
theorem blockPrimes_57 : blockPrimes 57000000 58000000 = 55901 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_57

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 58: the number of
primes in [58000000, 59000000) is 55978, computed by sieve. MEDIUM -/
theorem blockPrimes_58 : blockPrimes 58000000 59000000 = 55978 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_58

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 59: the number of
primes in [59000000, 60000000) is 55801, computed by sieve. MEDIUM -/
theorem blockPrimes_59 : blockPrimes 59000000 60000000 = 55801 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_59

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 60: the number of
primes in [60000000, 61000000) is 55930, computed by sieve. MEDIUM -/
theorem blockPrimes_60 : blockPrimes 60000000 61000000 = 55930 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_60

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 61: the number of
primes in [61000000, 62000000) is 55555, computed by sieve. MEDIUM -/
theorem blockPrimes_61 : blockPrimes 61000000 62000000 = 55555 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_61

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 62: the number of
primes in [62000000, 63000000) is 55706, computed by sieve. MEDIUM -/
theorem blockPrimes_62 : blockPrimes 62000000 63000000 = 55706 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_62

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 63: the number of
primes in [63000000, 64000000) is 55780, computed by sieve. MEDIUM -/
theorem blockPrimes_63 : blockPrimes 63000000 64000000 = 55780 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_63

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 64: the number of
primes in [64000000, 65000000) is 55468, computed by sieve. MEDIUM -/
theorem blockPrimes_64 : blockPrimes 64000000 65000000 = 55468 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_64

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 65: the number of
primes in [65000000, 66000000) is 55569, computed by sieve. MEDIUM -/
theorem blockPrimes_65 : blockPrimes 65000000 66000000 = 55569 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_65

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 66: the number of
primes in [66000000, 67000000) is 55644, computed by sieve. MEDIUM -/
theorem blockPrimes_66 : blockPrimes 66000000 67000000 = 55644 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_66

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 67: the number of
primes in [67000000, 68000000) is 55575, computed by sieve. MEDIUM -/
theorem blockPrimes_67 : blockPrimes 67000000 68000000 = 55575 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_67

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 68: the number of
primes in [68000000, 69000000) is 55332, computed by sieve. MEDIUM -/
theorem blockPrimes_68 : blockPrimes 68000000 69000000 = 55332 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_68

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 69: the number of
primes in [69000000, 70000000) is 55390, computed by sieve. MEDIUM -/
theorem blockPrimes_69 : blockPrimes 69000000 70000000 = 55390 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_69

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 70: the number of
primes in [70000000, 71000000) is 55309, computed by sieve. MEDIUM -/
theorem blockPrimes_70 : blockPrimes 70000000 71000000 = 55309 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_70

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 71: the number of
primes in [71000000, 72000000) is 55285, computed by sieve. MEDIUM -/
theorem blockPrimes_71 : blockPrimes 71000000 72000000 = 55285 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_71

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 72: the number of
primes in [72000000, 73000000) is 55431, computed by sieve. MEDIUM -/
theorem blockPrimes_72 : blockPrimes 72000000 73000000 = 55431 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_72

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 73: the number of
primes in [73000000, 74000000) is 55165, computed by sieve. MEDIUM -/
theorem blockPrimes_73 : blockPrimes 73000000 74000000 = 55165 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_73

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 74: the number of
primes in [74000000, 75000000) is 55050, computed by sieve. MEDIUM -/
theorem blockPrimes_74 : blockPrimes 74000000 75000000 = 55050 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_74

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 75: the number of
primes in [75000000, 76000000) is 55307, computed by sieve. MEDIUM -/
theorem blockPrimes_75 : blockPrimes 75000000 76000000 = 55307 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_75

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 76: the number of
primes in [76000000, 77000000) is 54924, computed by sieve. MEDIUM -/
theorem blockPrimes_76 : blockPrimes 76000000 77000000 = 54924 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_76

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 77: the number of
primes in [77000000, 78000000) is 55009, computed by sieve. MEDIUM -/
theorem blockPrimes_77 : blockPrimes 77000000 78000000 = 55009 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_77

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 78: the number of
primes in [78000000, 79000000) is 54900, computed by sieve. MEDIUM -/
theorem blockPrimes_78 : blockPrimes 78000000 79000000 = 54900 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_78

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 79: the number of
primes in [79000000, 80000000) is 54938, computed by sieve. MEDIUM -/
theorem blockPrimes_79 : blockPrimes 79000000 80000000 = 54938 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_79

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 80: the number of
primes in [80000000, 81000000) is 55027, computed by sieve. MEDIUM -/
theorem blockPrimes_80 : blockPrimes 80000000 81000000 = 55027 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_80

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 81: the number of
primes in [81000000, 82000000) is 55021, computed by sieve. MEDIUM -/
theorem blockPrimes_81 : blockPrimes 81000000 82000000 = 55021 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_81

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 82: the number of
primes in [82000000, 83000000) is 54887, computed by sieve. MEDIUM -/
theorem blockPrimes_82 : blockPrimes 82000000 83000000 = 54887 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_82

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 83: the number of
primes in [83000000, 84000000) is 54822, computed by sieve. MEDIUM -/
theorem blockPrimes_83 : blockPrimes 83000000 84000000 = 54822 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_83

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 84: the number of
primes in [84000000, 85000000) is 54592, computed by sieve. MEDIUM -/
theorem blockPrimes_84 : blockPrimes 84000000 85000000 = 54592 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_84

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 85: the number of
primes in [85000000, 86000000) is 54739, computed by sieve. MEDIUM -/
theorem blockPrimes_85 : blockPrimes 85000000 86000000 = 54739 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_85

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 86: the number of
primes in [86000000, 87000000) is 54710, computed by sieve. MEDIUM -/
theorem blockPrimes_86 : blockPrimes 86000000 87000000 = 54710 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_86

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 87: the number of
primes in [87000000, 88000000) is 54652, computed by sieve. MEDIUM -/
theorem blockPrimes_87 : blockPrimes 87000000 88000000 = 54652 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_87

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 88: the number of
primes in [88000000, 89000000) is 54733, computed by sieve. MEDIUM -/
theorem blockPrimes_88 : blockPrimes 88000000 89000000 = 54733 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_88

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 89: the number of
primes in [89000000, 90000000) is 54389, computed by sieve. MEDIUM -/
theorem blockPrimes_89 : blockPrimes 89000000 90000000 = 54389 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_89

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 90: the number of
primes in [90000000, 91000000) is 54705, computed by sieve. MEDIUM -/
theorem blockPrimes_90 : blockPrimes 90000000 91000000 = 54705 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_90

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 91: the number of
primes in [91000000, 92000000) is 54578, computed by sieve. MEDIUM -/
theorem blockPrimes_91 : blockPrimes 91000000 92000000 = 54578 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_91

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 92: the number of
primes in [92000000, 93000000) is 54444, computed by sieve. MEDIUM -/
theorem blockPrimes_92 : blockPrimes 92000000 93000000 = 54444 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_92

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 93: the number of
primes in [93000000, 94000000) is 54423, computed by sieve. MEDIUM -/
theorem blockPrimes_93 : blockPrimes 93000000 94000000 = 54423 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_93

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 94: the number of
primes in [94000000, 95000000) is 54645, computed by sieve. MEDIUM -/
theorem blockPrimes_94 : blockPrimes 94000000 95000000 = 54645 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_94

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 95: the number of
primes in [95000000, 96000000) is 54452, computed by sieve. MEDIUM -/
theorem blockPrimes_95 : blockPrimes 95000000 96000000 = 54452 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_95

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 96: the number of
primes in [96000000, 97000000) is 54364, computed by sieve. MEDIUM -/
theorem blockPrimes_96 : blockPrimes 96000000 97000000 = 54364 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_96

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 97: the number of
primes in [97000000, 98000000) is 54431, computed by sieve. MEDIUM -/
theorem blockPrimes_97 : blockPrimes 97000000 98000000 = 54431 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_97

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 98: the number of
primes in [98000000, 99000000) is 54127, computed by sieve. MEDIUM -/
theorem blockPrimes_98 : blockPrimes 98000000 99000000 = 54127 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_98

/-- LEAF: Schoenfeld 1976 p. 340 line 1, π 10⁸ = 5761455, block 99: the number of
primes in [99000000, 100000000) is 54332, computed by sieve. MEDIUM -/
theorem blockPrimes_99 : blockPrimes 99000000 100000000 = 54332 := by
  simpa only [blockPrimes] using SchoenfeldWindowCounts883.blockCount_99

set_option maxRecDepth 100000 in
/-- PROVED from the 100 block LEAFs: `π 10⁸ = 5761455`. -/
theorem primeCount_1e8_S76 : primeCount (10 ^ 8) = 5761455 := by
  have hlast : blockPrimes 100000000 100000001 = 0 := by
    unfold blockPrimes; rw [filter_last]; rfl
  have hall : blockPrimes 0 100000000 + blockPrimes 100000000 100000001 =
      blockPrimes 0 100000001 := blockPrimes_add (by norm_num) (by norm_num)
  have s0 : blockPrimes 0 1000000 = 78498 := blockPrimes_0
  have s1 : blockPrimes 0 2000000 = 148933 := by
    have h : blockPrimes 0 1000000 + blockPrimes 1000000 2000000 = blockPrimes 0 2000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s0, blockPrimes_1]
  have s2 : blockPrimes 0 3000000 = 216816 := by
    have h : blockPrimes 0 2000000 + blockPrimes 2000000 3000000 = blockPrimes 0 3000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s1, blockPrimes_2]
  have s3 : blockPrimes 0 4000000 = 283146 := by
    have h : blockPrimes 0 3000000 + blockPrimes 3000000 4000000 = blockPrimes 0 4000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s2, blockPrimes_3]
  have s4 : blockPrimes 0 5000000 = 348513 := by
    have h : blockPrimes 0 4000000 + blockPrimes 4000000 5000000 = blockPrimes 0 5000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s3, blockPrimes_4]
  have s5 : blockPrimes 0 6000000 = 412849 := by
    have h : blockPrimes 0 5000000 + blockPrimes 5000000 6000000 = blockPrimes 0 6000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s4, blockPrimes_5]
  have s6 : blockPrimes 0 7000000 = 476648 := by
    have h : blockPrimes 0 6000000 + blockPrimes 6000000 7000000 = blockPrimes 0 7000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s5, blockPrimes_6]
  have s7 : blockPrimes 0 8000000 = 539777 := by
    have h : blockPrimes 0 7000000 + blockPrimes 7000000 8000000 = blockPrimes 0 8000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s6, blockPrimes_7]
  have s8 : blockPrimes 0 9000000 = 602489 := by
    have h : blockPrimes 0 8000000 + blockPrimes 8000000 9000000 = blockPrimes 0 9000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s7, blockPrimes_8]
  have s9 : blockPrimes 0 10000000 = 664579 := by
    have h : blockPrimes 0 9000000 + blockPrimes 9000000 10000000 = blockPrimes 0 10000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s8, blockPrimes_9]
  have s10 : blockPrimes 0 11000000 = 726517 := by
    have h : blockPrimes 0 10000000 + blockPrimes 10000000 11000000 = blockPrimes 0 11000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s9, blockPrimes_10]
  have s11 : blockPrimes 0 12000000 = 788060 := by
    have h : blockPrimes 0 11000000 + blockPrimes 11000000 12000000 = blockPrimes 0 12000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s10, blockPrimes_11]
  have s12 : blockPrimes 0 13000000 = 849252 := by
    have h : blockPrimes 0 12000000 + blockPrimes 12000000 13000000 = blockPrimes 0 13000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s11, blockPrimes_12]
  have s13 : blockPrimes 0 14000000 = 910077 := by
    have h : blockPrimes 0 13000000 + blockPrimes 13000000 14000000 = blockPrimes 0 14000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s12, blockPrimes_13]
  have s14 : blockPrimes 0 15000000 = 970704 := by
    have h : blockPrimes 0 14000000 + blockPrimes 14000000 15000000 = blockPrimes 0 15000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s13, blockPrimes_14]
  have s15 : blockPrimes 0 16000000 = 1031130 := by
    have h : blockPrimes 0 15000000 + blockPrimes 15000000 16000000 = blockPrimes 0 16000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s14, blockPrimes_15]
  have s16 : blockPrimes 0 17000000 = 1091314 := by
    have h : blockPrimes 0 16000000 + blockPrimes 16000000 17000000 = blockPrimes 0 17000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s15, blockPrimes_16]
  have s17 : blockPrimes 0 18000000 = 1151367 := by
    have h : blockPrimes 0 17000000 + blockPrimes 17000000 18000000 = blockPrimes 0 18000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s16, blockPrimes_17]
  have s18 : blockPrimes 0 19000000 = 1211050 := by
    have h : blockPrimes 0 18000000 + blockPrimes 18000000 19000000 = blockPrimes 0 19000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s17, blockPrimes_18]
  have s19 : blockPrimes 0 20000000 = 1270607 := by
    have h : blockPrimes 0 19000000 + blockPrimes 19000000 20000000 = blockPrimes 0 20000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s18, blockPrimes_19]
  have s20 : blockPrimes 0 21000000 = 1329943 := by
    have h : blockPrimes 0 20000000 + blockPrimes 20000000 21000000 = blockPrimes 0 21000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s19, blockPrimes_20]
  have s21 : blockPrimes 0 22000000 = 1389261 := by
    have h : blockPrimes 0 21000000 + blockPrimes 21000000 22000000 = blockPrimes 0 22000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s20, blockPrimes_21]
  have s22 : blockPrimes 0 23000000 = 1448221 := by
    have h : blockPrimes 0 22000000 + blockPrimes 22000000 23000000 = blockPrimes 0 23000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s21, blockPrimes_22]
  have s23 : blockPrimes 0 24000000 = 1507122 := by
    have h : blockPrimes 0 23000000 + blockPrimes 23000000 24000000 = blockPrimes 0 24000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s22, blockPrimes_23]
  have s24 : blockPrimes 0 25000000 = 1565927 := by
    have h : blockPrimes 0 24000000 + blockPrimes 24000000 25000000 = blockPrimes 0 25000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s23, blockPrimes_24]
  have s25 : blockPrimes 0 26000000 = 1624527 := by
    have h : blockPrimes 0 25000000 + blockPrimes 25000000 26000000 = blockPrimes 0 26000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s24, blockPrimes_25]
  have s26 : blockPrimes 0 27000000 = 1683065 := by
    have h : blockPrimes 0 26000000 + blockPrimes 26000000 27000000 = blockPrimes 0 27000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s25, blockPrimes_26]
  have s27 : blockPrimes 0 28000000 = 1741430 := by
    have h : blockPrimes 0 27000000 + blockPrimes 27000000 28000000 = blockPrimes 0 28000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s26, blockPrimes_27]
  have s28 : blockPrimes 0 29000000 = 1799676 := by
    have h : blockPrimes 0 28000000 + blockPrimes 28000000 29000000 = blockPrimes 0 29000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s27, blockPrimes_28]
  have s29 : blockPrimes 0 30000000 = 1857859 := by
    have h : blockPrimes 0 29000000 + blockPrimes 29000000 30000000 = blockPrimes 0 30000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s28, blockPrimes_29]
  have s30 : blockPrimes 0 31000000 = 1915979 := by
    have h : blockPrimes 0 30000000 + blockPrimes 30000000 31000000 = blockPrimes 0 31000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s29, blockPrimes_30]
  have s31 : blockPrimes 0 32000000 = 1973815 := by
    have h : blockPrimes 0 31000000 + blockPrimes 31000000 32000000 = blockPrimes 0 32000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s30, blockPrimes_31]
  have s32 : blockPrimes 0 33000000 = 2031667 := by
    have h : blockPrimes 0 32000000 + blockPrimes 32000000 33000000 = blockPrimes 0 33000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s31, blockPrimes_32]
  have s33 : blockPrimes 0 34000000 = 2089379 := by
    have h : blockPrimes 0 33000000 + blockPrimes 33000000 34000000 = blockPrimes 0 34000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s32, blockPrimes_33]
  have s34 : blockPrimes 0 35000000 = 2146775 := by
    have h : blockPrimes 0 34000000 + blockPrimes 34000000 35000000 = blockPrimes 0 35000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s33, blockPrimes_34]
  have s35 : blockPrimes 0 36000000 = 2204262 := by
    have h : blockPrimes 0 35000000 + blockPrimes 35000000 36000000 = blockPrimes 0 36000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s34, blockPrimes_35]
  have s36 : blockPrimes 0 37000000 = 2261623 := by
    have h : blockPrimes 0 36000000 + blockPrimes 36000000 37000000 = blockPrimes 0 37000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s35, blockPrimes_36]
  have s37 : blockPrimes 0 38000000 = 2318966 := by
    have h : blockPrimes 0 37000000 + blockPrimes 37000000 38000000 = blockPrimes 0 38000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s36, blockPrimes_37]
  have s38 : blockPrimes 0 39000000 = 2376402 := by
    have h : blockPrimes 0 38000000 + blockPrimes 38000000 39000000 = blockPrimes 0 39000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s37, blockPrimes_38]
  have s39 : blockPrimes 0 40000000 = 2433654 := by
    have h : blockPrimes 0 39000000 + blockPrimes 39000000 40000000 = blockPrimes 0 40000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s38, blockPrimes_39]
  have s40 : blockPrimes 0 41000000 = 2490756 := by
    have h : blockPrimes 0 40000000 + blockPrimes 40000000 41000000 = blockPrimes 0 41000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s39, blockPrimes_40]
  have s41 : blockPrimes 0 42000000 = 2547620 := by
    have h : blockPrimes 0 41000000 + blockPrimes 41000000 42000000 = blockPrimes 0 42000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s40, blockPrimes_41]
  have s42 : blockPrimes 0 43000000 = 2604535 := by
    have h : blockPrimes 0 42000000 + blockPrimes 42000000 43000000 = blockPrimes 0 43000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s41, blockPrimes_42]
  have s43 : blockPrimes 0 44000000 = 2661384 := by
    have h : blockPrimes 0 43000000 + blockPrimes 43000000 44000000 = blockPrimes 0 44000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s42, blockPrimes_43]
  have s44 : blockPrimes 0 45000000 = 2718160 := by
    have h : blockPrimes 0 44000000 + blockPrimes 44000000 45000000 = blockPrimes 0 45000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s43, blockPrimes_44]
  have s45 : blockPrimes 0 46000000 = 2775053 := by
    have h : blockPrimes 0 45000000 + blockPrimes 45000000 46000000 = blockPrimes 0 46000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s44, blockPrimes_45]
  have s46 : blockPrimes 0 47000000 = 2831693 := by
    have h : blockPrimes 0 46000000 + blockPrimes 46000000 47000000 = blockPrimes 0 47000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s45, blockPrimes_46]
  have s47 : blockPrimes 0 48000000 = 2888144 := by
    have h : blockPrimes 0 47000000 + blockPrimes 47000000 48000000 = blockPrimes 0 48000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s46, blockPrimes_47]
  have s48 : blockPrimes 0 49000000 = 2944531 := by
    have h : blockPrimes 0 48000000 + blockPrimes 48000000 49000000 = blockPrimes 0 49000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s47, blockPrimes_48]
  have s49 : blockPrimes 0 50000000 = 3001134 := by
    have h : blockPrimes 0 49000000 + blockPrimes 49000000 50000000 = blockPrimes 0 50000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s48, blockPrimes_49]
  have s50 : blockPrimes 0 51000000 = 3057494 := by
    have h : blockPrimes 0 50000000 + blockPrimes 50000000 51000000 = blockPrimes 0 51000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s49, blockPrimes_50]
  have s51 : blockPrimes 0 52000000 = 3113843 := by
    have h : blockPrimes 0 51000000 + blockPrimes 51000000 52000000 = blockPrimes 0 52000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s50, blockPrimes_51]
  have s52 : blockPrimes 0 53000000 = 3170052 := by
    have h : blockPrimes 0 52000000 + blockPrimes 52000000 53000000 = blockPrimes 0 53000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s51, blockPrimes_52]
  have s53 : blockPrimes 0 54000000 = 3226203 := by
    have h : blockPrimes 0 53000000 + blockPrimes 53000000 54000000 = blockPrimes 0 54000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s52, blockPrimes_53]
  have s54 : blockPrimes 0 55000000 = 3282200 := by
    have h : blockPrimes 0 54000000 + blockPrimes 54000000 55000000 = blockPrimes 0 55000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s53, blockPrimes_54]
  have s55 : blockPrimes 0 56000000 = 3338330 := by
    have h : blockPrimes 0 55000000 + blockPrimes 55000000 56000000 = blockPrimes 0 56000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s54, blockPrimes_55]
  have s56 : blockPrimes 0 57000000 = 3394435 := by
    have h : blockPrimes 0 56000000 + blockPrimes 56000000 57000000 = blockPrimes 0 57000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s55, blockPrimes_56]
  have s57 : blockPrimes 0 58000000 = 3450336 := by
    have h : blockPrimes 0 57000000 + blockPrimes 57000000 58000000 = blockPrimes 0 58000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s56, blockPrimes_57]
  have s58 : blockPrimes 0 59000000 = 3506314 := by
    have h : blockPrimes 0 58000000 + blockPrimes 58000000 59000000 = blockPrimes 0 59000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s57, blockPrimes_58]
  have s59 : blockPrimes 0 60000000 = 3562115 := by
    have h : blockPrimes 0 59000000 + blockPrimes 59000000 60000000 = blockPrimes 0 60000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s58, blockPrimes_59]
  have s60 : blockPrimes 0 61000000 = 3618045 := by
    have h : blockPrimes 0 60000000 + blockPrimes 60000000 61000000 = blockPrimes 0 61000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s59, blockPrimes_60]
  have s61 : blockPrimes 0 62000000 = 3673600 := by
    have h : blockPrimes 0 61000000 + blockPrimes 61000000 62000000 = blockPrimes 0 62000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s60, blockPrimes_61]
  have s62 : blockPrimes 0 63000000 = 3729306 := by
    have h : blockPrimes 0 62000000 + blockPrimes 62000000 63000000 = blockPrimes 0 63000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s61, blockPrimes_62]
  have s63 : blockPrimes 0 64000000 = 3785086 := by
    have h : blockPrimes 0 63000000 + blockPrimes 63000000 64000000 = blockPrimes 0 64000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s62, blockPrimes_63]
  have s64 : blockPrimes 0 65000000 = 3840554 := by
    have h : blockPrimes 0 64000000 + blockPrimes 64000000 65000000 = blockPrimes 0 65000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s63, blockPrimes_64]
  have s65 : blockPrimes 0 66000000 = 3896123 := by
    have h : blockPrimes 0 65000000 + blockPrimes 65000000 66000000 = blockPrimes 0 66000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s64, blockPrimes_65]
  have s66 : blockPrimes 0 67000000 = 3951767 := by
    have h : blockPrimes 0 66000000 + blockPrimes 66000000 67000000 = blockPrimes 0 67000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s65, blockPrimes_66]
  have s67 : blockPrimes 0 68000000 = 4007342 := by
    have h : blockPrimes 0 67000000 + blockPrimes 67000000 68000000 = blockPrimes 0 68000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s66, blockPrimes_67]
  have s68 : blockPrimes 0 69000000 = 4062674 := by
    have h : blockPrimes 0 68000000 + blockPrimes 68000000 69000000 = blockPrimes 0 69000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s67, blockPrimes_68]
  have s69 : blockPrimes 0 70000000 = 4118064 := by
    have h : blockPrimes 0 69000000 + blockPrimes 69000000 70000000 = blockPrimes 0 70000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s68, blockPrimes_69]
  have s70 : blockPrimes 0 71000000 = 4173373 := by
    have h : blockPrimes 0 70000000 + blockPrimes 70000000 71000000 = blockPrimes 0 71000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s69, blockPrimes_70]
  have s71 : blockPrimes 0 72000000 = 4228658 := by
    have h : blockPrimes 0 71000000 + blockPrimes 71000000 72000000 = blockPrimes 0 72000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s70, blockPrimes_71]
  have s72 : blockPrimes 0 73000000 = 4284089 := by
    have h : blockPrimes 0 72000000 + blockPrimes 72000000 73000000 = blockPrimes 0 73000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s71, blockPrimes_72]
  have s73 : blockPrimes 0 74000000 = 4339254 := by
    have h : blockPrimes 0 73000000 + blockPrimes 73000000 74000000 = blockPrimes 0 74000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s72, blockPrimes_73]
  have s74 : blockPrimes 0 75000000 = 4394304 := by
    have h : blockPrimes 0 74000000 + blockPrimes 74000000 75000000 = blockPrimes 0 75000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s73, blockPrimes_74]
  have s75 : blockPrimes 0 76000000 = 4449611 := by
    have h : blockPrimes 0 75000000 + blockPrimes 75000000 76000000 = blockPrimes 0 76000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s74, blockPrimes_75]
  have s76 : blockPrimes 0 77000000 = 4504535 := by
    have h : blockPrimes 0 76000000 + blockPrimes 76000000 77000000 = blockPrimes 0 77000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s75, blockPrimes_76]
  have s77 : blockPrimes 0 78000000 = 4559544 := by
    have h : blockPrimes 0 77000000 + blockPrimes 77000000 78000000 = blockPrimes 0 78000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s76, blockPrimes_77]
  have s78 : blockPrimes 0 79000000 = 4614444 := by
    have h : blockPrimes 0 78000000 + blockPrimes 78000000 79000000 = blockPrimes 0 79000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s77, blockPrimes_78]
  have s79 : blockPrimes 0 80000000 = 4669382 := by
    have h : blockPrimes 0 79000000 + blockPrimes 79000000 80000000 = blockPrimes 0 80000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s78, blockPrimes_79]
  have s80 : blockPrimes 0 81000000 = 4724409 := by
    have h : blockPrimes 0 80000000 + blockPrimes 80000000 81000000 = blockPrimes 0 81000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s79, blockPrimes_80]
  have s81 : blockPrimes 0 82000000 = 4779430 := by
    have h : blockPrimes 0 81000000 + blockPrimes 81000000 82000000 = blockPrimes 0 82000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s80, blockPrimes_81]
  have s82 : blockPrimes 0 83000000 = 4834317 := by
    have h : blockPrimes 0 82000000 + blockPrimes 82000000 83000000 = blockPrimes 0 83000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s81, blockPrimes_82]
  have s83 : blockPrimes 0 84000000 = 4889139 := by
    have h : blockPrimes 0 83000000 + blockPrimes 83000000 84000000 = blockPrimes 0 84000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s82, blockPrimes_83]
  have s84 : blockPrimes 0 85000000 = 4943731 := by
    have h : blockPrimes 0 84000000 + blockPrimes 84000000 85000000 = blockPrimes 0 85000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s83, blockPrimes_84]
  have s85 : blockPrimes 0 86000000 = 4998470 := by
    have h : blockPrimes 0 85000000 + blockPrimes 85000000 86000000 = blockPrimes 0 86000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s84, blockPrimes_85]
  have s86 : blockPrimes 0 87000000 = 5053180 := by
    have h : blockPrimes 0 86000000 + blockPrimes 86000000 87000000 = blockPrimes 0 87000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s85, blockPrimes_86]
  have s87 : blockPrimes 0 88000000 = 5107832 := by
    have h : blockPrimes 0 87000000 + blockPrimes 87000000 88000000 = blockPrimes 0 88000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s86, blockPrimes_87]
  have s88 : blockPrimes 0 89000000 = 5162565 := by
    have h : blockPrimes 0 88000000 + blockPrimes 88000000 89000000 = blockPrimes 0 89000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s87, blockPrimes_88]
  have s89 : blockPrimes 0 90000000 = 5216954 := by
    have h : blockPrimes 0 89000000 + blockPrimes 89000000 90000000 = blockPrimes 0 90000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s88, blockPrimes_89]
  have s90 : blockPrimes 0 91000000 = 5271659 := by
    have h : blockPrimes 0 90000000 + blockPrimes 90000000 91000000 = blockPrimes 0 91000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s89, blockPrimes_90]
  have s91 : blockPrimes 0 92000000 = 5326237 := by
    have h : blockPrimes 0 91000000 + blockPrimes 91000000 92000000 = blockPrimes 0 92000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s90, blockPrimes_91]
  have s92 : blockPrimes 0 93000000 = 5380681 := by
    have h : blockPrimes 0 92000000 + blockPrimes 92000000 93000000 = blockPrimes 0 93000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s91, blockPrimes_92]
  have s93 : blockPrimes 0 94000000 = 5435104 := by
    have h : blockPrimes 0 93000000 + blockPrimes 93000000 94000000 = blockPrimes 0 94000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s92, blockPrimes_93]
  have s94 : blockPrimes 0 95000000 = 5489749 := by
    have h : blockPrimes 0 94000000 + blockPrimes 94000000 95000000 = blockPrimes 0 95000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s93, blockPrimes_94]
  have s95 : blockPrimes 0 96000000 = 5544201 := by
    have h : blockPrimes 0 95000000 + blockPrimes 95000000 96000000 = blockPrimes 0 96000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s94, blockPrimes_95]
  have s96 : blockPrimes 0 97000000 = 5598565 := by
    have h : blockPrimes 0 96000000 + blockPrimes 96000000 97000000 = blockPrimes 0 97000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s95, blockPrimes_96]
  have s97 : blockPrimes 0 98000000 = 5652996 := by
    have h : blockPrimes 0 97000000 + blockPrimes 97000000 98000000 = blockPrimes 0 98000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s96, blockPrimes_97]
  have s98 : blockPrimes 0 99000000 = 5707123 := by
    have h : blockPrimes 0 98000000 + blockPrimes 98000000 99000000 = blockPrimes 0 99000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s97, blockPrimes_98]
  have s99 : blockPrimes 0 100000000 = 5761455 := by
    have h : blockPrimes 0 99000000 + blockPrimes 99000000 100000000 = blockPrimes 0 100000000 :=
      blockPrimes_add (by norm_num) (by norm_num)
    rw [← h, s98, blockPrimes_99]
  have htot : blockPrimes 0 100000001 = 5761455 := glue_last hall hlast s99.symm
  have e : primeCount (10 ^ 8) = ((blockPrimes 0 100000001 : ℕ) : ℝ) := by
    unfold primeCount blockPrimes
    rw [floor_1e8, card_filter, card_filter]
    refine congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_congr (by rw [range_eq_Ico]) ?_)
    intro i _
    split_ifs <;> rfl
  rw [e]
  exact_mod_cast htot

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 0: the sum
of log p over primes p in [0, 1000000) is 998484.1750256343 to ten places. MEDIUM -/
theorem thetaBlock_0 : (998484.175025 : ℝ) ≤ thetaBlock 0 1000000 ∧
    thetaBlock 0 1000000 ≤ 998484.175026 := by
  simpa only [thetaBlock] using thetaBlock_0_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 1: the sum
of log p over primes p in [1000000, 2000000) is 1000103.5471116545 to ten places. MEDIUM -/
theorem thetaBlock_1 : (1000103.547111 : ℝ) ≤ thetaBlock 1000000 2000000 ∧
    thetaBlock 1000000 2000000 ≤ 1000103.547112 := by
  simpa only [thetaBlock] using thetaBlock_1_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 2: the sum
of log p over primes p in [2000000, 3000000) is 999519.8083143822 to ten places. MEDIUM -/
theorem thetaBlock_2 : (999519.808314 : ℝ) ≤ thetaBlock 2000000 3000000 ∧
    thetaBlock 2000000 3000000 ≤ 999519.808315 := by
  simpa only [thetaBlock] using thetaBlock_2_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 3: the sum
of log p over primes p in [3000000, 4000000) is 999215.9616322073 to ten places. MEDIUM -/
theorem thetaBlock_3 : (999215.961632 : ℝ) ≤ thetaBlock 3000000 4000000 ∧
    thetaBlock 3000000 4000000 ≤ 999215.961633 := by
  simpa only [thetaBlock] using thetaBlock_3_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 4: the sum
of log p over primes p in [4000000, 5000000) is 1001247.5947166981 to ten places. MEDIUM -/
theorem thetaBlock_4 : (1001247.594716 : ℝ) ≤ thetaBlock 4000000 5000000 ∧
    thetaBlock 4000000 5000000 ≤ 1001247.594717 := by
  simpa only [thetaBlock] using thetaBlock_4_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 5: the sum
of log p over primes p in [5000000, 6000000) is 998412.7051978914 to ten places. MEDIUM -/
theorem thetaBlock_5 : (998412.705197 : ℝ) ≤ thetaBlock 5000000 6000000 ∧
    thetaBlock 5000000 6000000 ≤ 998412.705198 := by
  simpa only [thetaBlock] using thetaBlock_5_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 6: the sum
of log p over primes p in [6000000, 7000000) is 1000768.2065365707 to ten places. MEDIUM -/
theorem thetaBlock_6 : (1000768.206536 : ℝ) ≤ thetaBlock 6000000 7000000 ∧
    thetaBlock 6000000 7000000 ≤ 1000768.206537 := by
  simpa only [thetaBlock] using thetaBlock_6_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 7: the sum
of log p over primes p in [7000000, 8000000) is 999305.2477564705 to ten places. MEDIUM -/
theorem thetaBlock_7 : (999305.247756 : ℝ) ≤ thetaBlock 7000000 8000000 ∧
    thetaBlock 7000000 8000000 ≤ 999305.247757 := by
  simpa only [thetaBlock] using thetaBlock_7_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 8: the sum
of log p over primes p in [8000000, 9000000) is 1000568.3237739253 to ten places. MEDIUM -/
theorem thetaBlock_8 : (1000568.323773 : ℝ) ≤ thetaBlock 8000000 9000000 ∧
    thetaBlock 8000000 9000000 ≤ 1000568.323774 := by
  simpa only [thetaBlock] using thetaBlock_8_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 9: the sum
of log p over primes p in [9000000, 10000000) is 997553.7477908776 to ten places. MEDIUM -/
theorem thetaBlock_9 : (997553.74779 : ℝ) ≤ thetaBlock 9000000 10000000 ∧
    thetaBlock 9000000 10000000 ≤ 997553.747791 := by
  simpa only [thetaBlock] using thetaBlock_9_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 10: the sum
of log p over primes p in [10000000, 11000000) is 1001317.9226571966 to ten places. MEDIUM -/
theorem thetaBlock_10 : (1001317.922657 : ℝ) ≤ thetaBlock 10000000 11000000 ∧
    thetaBlock 10000000 11000000 ≤ 1001317.922658 := by
  simpa only [thetaBlock] using thetaBlock_10_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 11: the sum
of log p over primes p in [11000000, 12000000) is 1000536.5208256307 to ten places. MEDIUM -/
theorem thetaBlock_11 : (1000536.520825 : ℝ) ≤ thetaBlock 11000000 12000000 ∧
    thetaBlock 11000000 12000000 ≤ 1000536.520826 := by
  simpa only [thetaBlock] using thetaBlock_11_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 12: the sum
of log p over primes p in [12000000, 13000000) is 999934.1104398302 to ten places. MEDIUM -/
theorem thetaBlock_12 : (999934.110439 : ℝ) ≤ thetaBlock 12000000 13000000 ∧
    thetaBlock 12000000 13000000 ≤ 999934.110440 := by
  simpa only [thetaBlock] using thetaBlock_12_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 13: the sum
of log p over primes p in [13000000, 14000000) is 998623.4920801491 to ten places. MEDIUM -/
theorem thetaBlock_13 : (998623.49208 : ℝ) ≤ thetaBlock 13000000 14000000 ∧
    thetaBlock 13000000 14000000 ≤ 998623.492081 := by
  simpa only [thetaBlock] using thetaBlock_13_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 14: the sum
of log p over primes p in [14000000, 15000000) is 999703.4266492258 to ten places. MEDIUM -/
theorem thetaBlock_14 : (999703.426649 : ℝ) ≤ thetaBlock 14000000 15000000 ∧
    thetaBlock 14000000 15000000 ≤ 999703.426650 := by
  simpa only [thetaBlock] using thetaBlock_14_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 15: the sum
of log p over primes p in [15000000, 16000000) is 1000423.8493834756 to ten places. MEDIUM -/
theorem thetaBlock_15 : (1000423.849383 : ℝ) ≤ thetaBlock 15000000 16000000 ∧
    thetaBlock 15000000 16000000 ≤ 1000423.849384 := by
  simpa only [thetaBlock] using thetaBlock_15_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 16: the sum
of log p over primes p in [16000000, 17000000) is 1000183.2266342126 to ten places. MEDIUM -/
theorem thetaBlock_16 : (1000183.226634 : ℝ) ≤ thetaBlock 16000000 17000000 ∧
    thetaBlock 16000000 17000000 ≤ 1000183.226635 := by
  simpa only [thetaBlock] using thetaBlock_16_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 17: the sum
of log p over primes p in [17000000, 18000000) is 1001538.7211669477 to ten places. MEDIUM -/
theorem thetaBlock_17 : (1001538.721166 : ℝ) ≤ thetaBlock 17000000 18000000 ∧
    thetaBlock 17000000 18000000 ≤ 1001538.721167 := by
  simpa only [thetaBlock] using thetaBlock_17_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 18: the sum
of log p over primes p in [18000000, 19000000) is 998686.5149922697 to ten places. MEDIUM -/
theorem thetaBlock_18 : (998686.514992 : ℝ) ≤ thetaBlock 18000000 19000000 ∧
    thetaBlock 18000000 19000000 ≤ 998686.514993 := by
  simpa only [thetaBlock] using thetaBlock_18_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 19: the sum
of log p over primes p in [19000000, 20000000) is 999713.7794677012 to ten places. MEDIUM -/
theorem thetaBlock_19 : (999713.779467 : ℝ) ≤ thetaBlock 19000000 20000000 ∧
    thetaBlock 19000000 20000000 ≤ 999713.779468 := by
  simpa only [thetaBlock] using thetaBlock_19_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 20: the sum
of log p over primes p in [20000000, 21000000) is 998970.4931691671 to ten places. MEDIUM -/
theorem thetaBlock_20 : (998970.493169 : ℝ) ≤ thetaBlock 20000000 21000000 ∧
    thetaBlock 20000000 21000000 ≤ 998970.493170 := by
  simpa only [thetaBlock] using thetaBlock_20_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 21: the sum
of log p over primes p in [21000000, 22000000) is 1001494.4399860739 to ten places. MEDIUM -/
theorem thetaBlock_21 : (1001494.439986 : ℝ) ≤ thetaBlock 21000000 22000000 ∧
    thetaBlock 21000000 22000000 ≤ 1001494.439987 := by
  simpa only [thetaBlock] using thetaBlock_21_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 22: the sum
of log p over primes p in [22000000, 23000000) is 998132.0605352160 to ten places. MEDIUM -/
theorem thetaBlock_22 : (998132.060535 : ℝ) ≤ thetaBlock 22000000 23000000 ∧
    thetaBlock 22000000 23000000 ≤ 998132.060536 := by
  simpa only [thetaBlock] using thetaBlock_22_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 23: the sum
of log p over primes p in [23000000, 24000000) is 999692.1310789097 to ten places. MEDIUM -/
theorem thetaBlock_23 : (999692.131078 : ℝ) ≤ thetaBlock 23000000 24000000 ∧
    thetaBlock 23000000 24000000 ≤ 999692.131079 := by
  simpa only [thetaBlock] using thetaBlock_23_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 24: the sum
of log p over primes p in [24000000, 25000000) is 1000513.1410773732 to ten places. MEDIUM -/
theorem thetaBlock_24 : (1000513.141077 : ℝ) ≤ thetaBlock 24000000 25000000 ∧
    thetaBlock 24000000 25000000 ≤ 1000513.141078 := by
  simpa only [thetaBlock] using thetaBlock_24_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 25: the sum
of log p over primes p in [25000000, 26000000) is 999372.7869393146 to ten places. MEDIUM -/
theorem thetaBlock_25 : (999372.786939 : ℝ) ≤ thetaBlock 25000000 26000000 ∧
    thetaBlock 25000000 26000000 ≤ 999372.786940 := by
  simpa only [thetaBlock] using thetaBlock_25_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 26: the sum
of log p over primes p in [26000000, 27000000) is 1000566.7577925899 to ten places. MEDIUM -/
theorem thetaBlock_26 : (1000566.757792 : ℝ) ≤ thetaBlock 26000000 27000000 ∧
    thetaBlock 26000000 27000000 ≤ 1000566.757793 := by
  simpa only [thetaBlock] using thetaBlock_26_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 27: the sum
of log p over primes p in [27000000, 28000000) is 999771.2740179797 to ten places. MEDIUM -/
theorem thetaBlock_27 : (999771.274017 : ℝ) ≤ thetaBlock 27000000 28000000 ∧
    thetaBlock 27000000 28000000 ≤ 999771.274018 := by
  simpa only [thetaBlock] using thetaBlock_27_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 28: the sum
of log p over primes p in [28000000, 29000000) is 999812.5882427904 to ten places. MEDIUM -/
theorem thetaBlock_28 : (999812.588242 : ℝ) ≤ thetaBlock 28000000 29000000 ∧
    thetaBlock 28000000 29000000 ≤ 999812.588243 := by
  simpa only [thetaBlock] using thetaBlock_28_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 29: the sum
of log p over primes p in [29000000, 30000000) is 1000740.6851595751 to ten places. MEDIUM -/
theorem thetaBlock_29 : (1000740.685159 : ℝ) ≤ thetaBlock 29000000 30000000 ∧
    thetaBlock 29000000 30000000 ≤ 1000740.685160 := by
  simpa only [thetaBlock] using thetaBlock_29_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 30: the sum
of log p over primes p in [30000000, 31000000) is 1001591.4471108076 to ten places. MEDIUM -/
theorem thetaBlock_30 : (1001591.44711 : ℝ) ≤ thetaBlock 30000000 31000000 ∧
    thetaBlock 30000000 31000000 ≤ 1001591.447111 := by
  simpa only [thetaBlock] using thetaBlock_30_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 31: the sum
of log p over primes p in [31000000, 32000000) is 998566.0312590071 to ten places. MEDIUM -/
theorem thetaBlock_31 : (998566.031259 : ℝ) ≤ thetaBlock 31000000 32000000 ∧
    thetaBlock 31000000 32000000 ≤ 998566.031260 := by
  simpa only [thetaBlock] using thetaBlock_31_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 32: the sum
of log p over primes p in [32000000, 33000000) is 1000649.5817441864 to ten places. MEDIUM -/
theorem thetaBlock_32 : (1000649.581744 : ℝ) ≤ thetaBlock 32000000 33000000 ∧
    thetaBlock 32000000 33000000 ≤ 1000649.581745 := by
  simpa only [thetaBlock] using thetaBlock_32_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 33: the sum
of log p over primes p in [33000000, 34000000) is 999976.3598494799 to ten places. MEDIUM -/
theorem thetaBlock_33 : (999976.359849 : ℝ) ≤ thetaBlock 33000000 34000000 ∧
    thetaBlock 33000000 34000000 ≤ 999976.359850 := by
  simpa only [thetaBlock] using thetaBlock_33_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 34: the sum
of log p over primes p in [34000000, 35000000) is 996191.5494695490 to ten places. MEDIUM -/
theorem thetaBlock_34 : (996191.549469 : ℝ) ≤ thetaBlock 34000000 35000000 ∧
    thetaBlock 34000000 35000000 ≤ 996191.549470 := by
  simpa only [thetaBlock] using thetaBlock_34_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 35: the sum
of log p over primes p in [35000000, 36000000) is 999412.1345463400 to ten places. MEDIUM -/
theorem thetaBlock_35 : (999412.134546 : ℝ) ≤ thetaBlock 35000000 36000000 ∧
    thetaBlock 35000000 36000000 ≤ 999412.134547 := by
  simpa only [thetaBlock] using thetaBlock_35_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 36: the sum
of log p over primes p in [36000000, 37000000) is 998813.8823735330 to ten places. MEDIUM -/
theorem thetaBlock_36 : (998813.882373 : ℝ) ≤ thetaBlock 36000000 37000000 ∧
    thetaBlock 36000000 37000000 ≤ 998813.882374 := by
  simpa only [thetaBlock] using thetaBlock_36_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 37: the sum
of log p over primes p in [37000000, 38000000) is 1000050.1432096160 to ten places. MEDIUM -/
theorem thetaBlock_37 : (1000050.143209 : ℝ) ≤ thetaBlock 37000000 38000000 ∧
    thetaBlock 37000000 38000000 ≤ 1000050.143210 := by
  simpa only [thetaBlock] using thetaBlock_37_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 38: the sum
of log p over primes p in [38000000, 39000000) is 1003184.3707555212 to ten places. MEDIUM -/
theorem thetaBlock_38 : (1003184.370755 : ℝ) ≤ thetaBlock 38000000 39000000 ∧
    thetaBlock 38000000 39000000 ≤ 1003184.370756 := by
  simpa only [thetaBlock] using thetaBlock_38_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 39: the sum
of log p over primes p in [39000000, 40000000) is 1001438.2737178375 to ten places. MEDIUM -/
theorem thetaBlock_39 : (1001438.273717 : ℝ) ≤ thetaBlock 39000000 40000000 ∧
    thetaBlock 39000000 40000000 ≤ 1001438.273718 := by
  simpa only [thetaBlock] using thetaBlock_39_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 40: the sum
of log p over primes p in [40000000, 41000000) is 1000243.0866651839 to ten places. MEDIUM -/
theorem thetaBlock_40 : (1000243.086665 : ℝ) ≤ thetaBlock 40000000 41000000 ∧
    thetaBlock 40000000 41000000 ≤ 1000243.086666 := by
  simpa only [thetaBlock] using thetaBlock_40_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 41: the sum
of log p over primes p in [41000000, 42000000) is 997460.7596723534 to ten places. MEDIUM -/
theorem thetaBlock_41 : (997460.759672 : ℝ) ≤ thetaBlock 41000000 42000000 ∧
    thetaBlock 41000000 42000000 ≤ 997460.759673 := by
  simpa only [thetaBlock] using thetaBlock_41_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 42: the sum
of log p over primes p in [42000000, 43000000) is 999710.0536499260 to ten places. MEDIUM -/
theorem thetaBlock_42 : (999710.053649 : ℝ) ≤ thetaBlock 42000000 43000000 ∧
    thetaBlock 42000000 43000000 ≤ 999710.053650 := by
  simpa only [thetaBlock] using thetaBlock_42_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 43: the sum
of log p over primes p in [43000000, 44000000) is 999874.4654441304 to ten places. MEDIUM -/
theorem thetaBlock_43 : (999874.465444 : ℝ) ≤ thetaBlock 43000000 44000000 ∧
    thetaBlock 43000000 44000000 ≤ 999874.465445 := by
  simpa only [thetaBlock] using thetaBlock_43_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 44: the sum
of log p over primes p in [44000000, 45000000) is 999881.0867996115 to ten places. MEDIUM -/
theorem thetaBlock_44 : (999881.086799 : ℝ) ≤ thetaBlock 44000000 45000000 ∧
    thetaBlock 44000000 45000000 ≤ 999881.086800 := by
  simpa only [thetaBlock] using thetaBlock_44_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 45: the sum
of log p over primes p in [45000000, 46000000) is 1003204.8478867699 to ten places. MEDIUM -/
theorem thetaBlock_45 : (1003204.847886 : ℝ) ≤ thetaBlock 45000000 46000000 ∧
    thetaBlock 45000000 46000000 ≤ 1003204.847887 := by
  simpa only [thetaBlock] using thetaBlock_45_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 46: the sum
of log p over primes p in [46000000, 47000000) is 999976.5196550004 to ten places. MEDIUM -/
theorem thetaBlock_46 : (999976.519655 : ℝ) ≤ thetaBlock 46000000 47000000 ∧
    thetaBlock 46000000 47000000 ≤ 999976.519656 := by
  simpa only [thetaBlock] using thetaBlock_46_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 47: the sum
of log p over primes p in [47000000, 48000000) is 997840.2599369369 to ten places. MEDIUM -/
theorem thetaBlock_47 : (997840.259936 : ℝ) ≤ thetaBlock 47000000 48000000 ∧
    thetaBlock 47000000 48000000 ≤ 997840.259937 := by
  simpa only [thetaBlock] using thetaBlock_47_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 48: the sum
of log p over primes p in [48000000, 49000000) is 997884.1090161343 to ten places. MEDIUM -/
theorem thetaBlock_48 : (997884.109016 : ℝ) ≤ thetaBlock 48000000 49000000 ∧
    thetaBlock 48000000 49000000 ≤ 997884.109017 := by
  simpa only [thetaBlock] using thetaBlock_48_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 49: the sum
of log p over primes p in [49000000, 50000000) is 1002861.6588058724 to ten places. MEDIUM -/
theorem thetaBlock_49 : (1002861.658805 : ℝ) ≤ thetaBlock 49000000 50000000 ∧
    thetaBlock 49000000 50000000 ≤ 1002861.658806 := by
  simpa only [thetaBlock] using thetaBlock_49_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 50: the sum
of log p over primes p in [50000000, 51000000) is 999683.8153583489 to ten places. MEDIUM -/
theorem thetaBlock_50 : (999683.815358 : ℝ) ≤ thetaBlock 50000000 51000000 ∧
    thetaBlock 50000000 51000000 ≤ 999683.815359 := by
  simpa only [thetaBlock] using thetaBlock_50_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 51: the sum
of log p over primes p in [51000000, 52000000) is 1000594.0746704464 to ten places. MEDIUM -/
theorem thetaBlock_51 : (1000594.07467 : ℝ) ≤ thetaBlock 51000000 52000000 ∧
    thetaBlock 51000000 52000000 ≤ 1000594.074671 := by
  simpa only [thetaBlock] using thetaBlock_51_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 52: the sum
of log p over primes p in [52000000, 53000000) is 999188.7479076886 to ten places. MEDIUM -/
theorem thetaBlock_52 : (999188.747907 : ℝ) ≤ thetaBlock 52000000 53000000 ∧
    thetaBlock 52000000 53000000 ≤ 999188.747908 := by
  simpa only [thetaBlock] using thetaBlock_52_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 53: the sum
of log p over primes p in [53000000, 54000000) is 999216.9976231337 to ten places. MEDIUM -/
theorem thetaBlock_53 : (999216.997623 : ℝ) ≤ thetaBlock 53000000 54000000 ∧
    thetaBlock 53000000 54000000 ≤ 999216.997624 := by
  simpa only [thetaBlock] using thetaBlock_53_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 54: the sum
of log p over primes p in [54000000, 55000000) is 997513.9150744383 to ten places. MEDIUM -/
theorem thetaBlock_54 : (997513.915074 : ℝ) ≤ thetaBlock 54000000 55000000 ∧
    thetaBlock 54000000 55000000 ≤ 997513.915075 := by
  simpa only [thetaBlock] using thetaBlock_54_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 55: the sum
of log p over primes p in [55000000, 56000000) is 1000903.2991617160 to ten places. MEDIUM -/
theorem thetaBlock_55 : (1000903.299161 : ℝ) ≤ thetaBlock 55000000 56000000 ∧
    thetaBlock 55000000 56000000 ≤ 1000903.299162 := by
  simpa only [thetaBlock] using thetaBlock_55_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 56: the sum
of log p over primes p in [56000000, 57000000) is 1001459.3258477646 to ten places. MEDIUM -/
theorem thetaBlock_56 : (1001459.325847 : ℝ) ≤ thetaBlock 56000000 57000000 ∧
    thetaBlock 56000000 57000000 ≤ 1001459.325848 := by
  simpa only [thetaBlock] using thetaBlock_56_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 57: the sum
of log p over primes p in [57000000, 58000000) is 998797.9739412555 to ten places. MEDIUM -/
theorem thetaBlock_57 : (998797.973941 : ℝ) ≤ thetaBlock 57000000 58000000 ∧
    thetaBlock 57000000 58000000 ≤ 998797.973942 := by
  simpa only [thetaBlock] using thetaBlock_57_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 58: the sum
of log p over primes p in [58000000, 59000000) is 1001139.5984437956 to ten places. MEDIUM -/
theorem thetaBlock_58 : (1001139.598443 : ℝ) ≤ thetaBlock 58000000 59000000 ∧
    thetaBlock 58000000 59000000 ≤ 1001139.598444 := by
  simpa only [thetaBlock] using thetaBlock_58_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 59: the sum
of log p over primes p in [59000000, 60000000) is 998920.5244259466 to ten places. MEDIUM -/
theorem thetaBlock_59 : (998920.524425 : ℝ) ≤ thetaBlock 59000000 60000000 ∧
    thetaBlock 59000000 60000000 ≤ 998920.524426 := by
  simpa only [thetaBlock] using thetaBlock_59_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 60: the sum
of log p over primes p in [60000000, 61000000) is 1002162.3421422760 to ten places. MEDIUM -/
theorem thetaBlock_60 : (1002162.342142 : ℝ) ≤ thetaBlock 60000000 61000000 ∧
    thetaBlock 60000000 61000000 ≤ 1002162.342143 := by
  simpa only [thetaBlock] using thetaBlock_60_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 61: the sum
of log p over primes p in [61000000, 62000000) is 996353.8960123640 to ten places. MEDIUM -/
theorem thetaBlock_61 : (996353.896012 : ℝ) ≤ thetaBlock 61000000 62000000 ∧
    thetaBlock 61000000 62000000 ≤ 996353.896013 := by
  simpa only [thetaBlock] using thetaBlock_61_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 62: the sum
of log p over primes p in [62000000, 63000000) is 999959.4741933208 to ten places. MEDIUM -/
theorem thetaBlock_62 : (999959.474193 : ℝ) ≤ thetaBlock 62000000 63000000 ∧
    thetaBlock 62000000 63000000 ≤ 999959.474194 := by
  simpa only [thetaBlock] using thetaBlock_62_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 63: the sum
of log p over primes p in [63000000, 64000000) is 1002174.0289879606 to ten places. MEDIUM -/
theorem thetaBlock_63 : (1002174.028987 : ℝ) ≤ thetaBlock 63000000 64000000 ∧
    thetaBlock 63000000 64000000 ≤ 1002174.028988 := by
  simpa only [thetaBlock] using thetaBlock_63_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 64: the sum
of log p over primes p in [64000000, 65000000) is 997434.4441155430 to ten places. MEDIUM -/
theorem thetaBlock_64 : (997434.444115 : ℝ) ≤ thetaBlock 64000000 65000000 ∧
    thetaBlock 64000000 65000000 ≤ 997434.444116 := by
  simpa only [thetaBlock] using thetaBlock_64_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 65: the sum
of log p over primes p in [65000000, 66000000) is 1000106.2140201709 to ten places. MEDIUM -/
theorem thetaBlock_65 : (1000106.21402 : ℝ) ≤ thetaBlock 65000000 66000000 ∧
    thetaBlock 65000000 66000000 ≤ 1000106.214021 := by
  simpa only [thetaBlock] using thetaBlock_65_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 66: the sum
of log p over primes p in [66000000, 67000000) is 1002298.1033095358 to ten places. MEDIUM -/
theorem thetaBlock_66 : (1002298.103309 : ℝ) ≤ thetaBlock 66000000 67000000 ∧
    thetaBlock 66000000 67000000 ≤ 1002298.103310 := by
  simpa only [thetaBlock] using thetaBlock_66_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 67: the sum
of log p over primes p in [67000000, 68000000) is 1001885.5219314111 to ten places. MEDIUM -/
theorem thetaBlock_67 : (1001885.521931 : ℝ) ≤ thetaBlock 67000000 68000000 ∧
    thetaBlock 67000000 68000000 ≤ 1001885.521932 := by
  simpa only [thetaBlock] using thetaBlock_67_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 68: the sum
of log p over primes p in [68000000, 69000000) is 998318.5954157563 to ten places. MEDIUM -/
theorem thetaBlock_68 : (998318.595415 : ℝ) ≤ thetaBlock 68000000 69000000 ∧
    thetaBlock 68000000 69000000 ≤ 998318.595416 := by
  simpa only [thetaBlock] using thetaBlock_68_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 69: the sum
of log p over primes p in [69000000, 70000000) is 1000167.5946775121 to ten places. MEDIUM -/
theorem thetaBlock_69 : (1000167.594677 : ℝ) ≤ thetaBlock 69000000 70000000 ∧
    thetaBlock 69000000 70000000 ≤ 1000167.594678 := by
  simpa only [thetaBlock] using thetaBlock_69_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 70: the sum
of log p over primes p in [70000000, 71000000) is 999494.8812099165 to ten places. MEDIUM -/
theorem thetaBlock_70 : (999494.881209 : ℝ) ≤ thetaBlock 70000000 71000000 ∧
    thetaBlock 70000000 71000000 ≤ 999494.881210 := by
  simpa only [thetaBlock] using thetaBlock_70_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 71: the sum
of log p over primes p in [71000000, 72000000) is 999839.7518547045 to ten places. MEDIUM -/
theorem thetaBlock_71 : (999839.751854 : ℝ) ≤ thetaBlock 71000000 72000000 ∧
    thetaBlock 71000000 72000000 ≤ 999839.751855 := by
  simpa only [thetaBlock] using thetaBlock_71_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 72: the sum
of log p over primes p in [72000000, 73000000) is 1003250.1550543783 to ten places. MEDIUM -/
theorem thetaBlock_72 : (1003250.155054 : ℝ) ≤ thetaBlock 72000000 73000000 ∧
    thetaBlock 72000000 73000000 ≤ 1003250.155055 := by
  simpa only [thetaBlock] using thetaBlock_72_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 73: the sum
of log p over primes p in [73000000, 74000000) is 999192.3710611035 to ten places. MEDIUM -/
theorem thetaBlock_73 : (999192.371061 : ℝ) ≤ thetaBlock 73000000 74000000 ∧
    thetaBlock 73000000 74000000 ≤ 999192.371062 := by
  simpa only [thetaBlock] using thetaBlock_73_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 74: the sum
of log p over primes p in [74000000, 75000000) is 997853.5236496970 to ten places. MEDIUM -/
theorem thetaBlock_74 : (997853.523649 : ℝ) ≤ thetaBlock 74000000 75000000 ∧
    thetaBlock 74000000 75000000 ≤ 997853.523650 := by
  simpa only [thetaBlock] using thetaBlock_74_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 75: the sum
of log p over primes p in [75000000, 76000000) is 1003249.1085991833 to ten places. MEDIUM -/
theorem thetaBlock_75 : (1003249.108599 : ℝ) ≤ thetaBlock 75000000 76000000 ∧
    thetaBlock 75000000 76000000 ≤ 1003249.108600 := by
  simpa only [thetaBlock] using thetaBlock_75_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 76: the sum
of log p over primes p in [76000000, 77000000) is 997024.4597583873 to ten places. MEDIUM -/
theorem thetaBlock_76 : (997024.459758 : ℝ) ≤ thetaBlock 76000000 77000000 ∧
    thetaBlock 76000000 77000000 ≤ 997024.459759 := by
  simpa only [thetaBlock] using thetaBlock_76_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 77: the sum
of log p over primes p in [77000000, 78000000) is 999281.3665147131 to ten places. MEDIUM -/
theorem thetaBlock_77 : (999281.366514 : ℝ) ≤ thetaBlock 77000000 78000000 ∧
    thetaBlock 77000000 78000000 ≤ 999281.366515 := by
  simpa only [thetaBlock] using thetaBlock_77_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 78: the sum
of log p over primes p in [78000000, 79000000) is 998005.1564512302 to ten places. MEDIUM -/
theorem thetaBlock_78 : (998005.156451 : ℝ) ≤ thetaBlock 78000000 79000000 ∧
    thetaBlock 78000000 79000000 ≤ 998005.156452 := by
  simpa only [thetaBlock] using thetaBlock_78_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 79: the sum
of log p over primes p in [79000000, 80000000) is 999391.0743273432 to ten places. MEDIUM -/
theorem thetaBlock_79 : (999391.074327 : ℝ) ≤ thetaBlock 79000000 80000000 ∧
    thetaBlock 79000000 80000000 ≤ 999391.074328 := by
  simpa only [thetaBlock] using thetaBlock_79_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 80: the sum
of log p over primes p in [80000000, 81000000) is 1001698.6988344647 to ten places. MEDIUM -/
theorem thetaBlock_80 : (1001698.698834 : ℝ) ≤ thetaBlock 80000000 81000000 ∧
    thetaBlock 80000000 81000000 ≤ 1001698.698835 := by
  simpa only [thetaBlock] using thetaBlock_80_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 81: the sum
of log p over primes p in [81000000, 82000000) is 1002267.8757284292 to ten places. MEDIUM -/
theorem thetaBlock_81 : (1002267.875728 : ℝ) ≤ thetaBlock 81000000 82000000 ∧
    thetaBlock 81000000 82000000 ≤ 1002267.875729 := by
  simpa only [thetaBlock] using thetaBlock_81_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 82: the sum
of log p over primes p in [82000000, 83000000) is 1000497.3566065721 to ten places. MEDIUM -/
theorem thetaBlock_82 : (1000497.356606 : ℝ) ≤ thetaBlock 82000000 83000000 ∧
    thetaBlock 82000000 83000000 ≤ 1000497.356607 := by
  simpa only [thetaBlock] using thetaBlock_82_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 83: the sum
of log p over primes p in [83000000, 84000000) is 999973.6902130720 to ten places. MEDIUM -/
theorem thetaBlock_83 : (999973.690213 : ℝ) ≤ thetaBlock 83000000 84000000 ∧
    thetaBlock 83000000 84000000 ≤ 999973.690214 := by
  simpa only [thetaBlock] using thetaBlock_83_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 84: the sum
of log p over primes p in [84000000, 85000000) is 996427.5554332209 to ten places. MEDIUM -/
theorem thetaBlock_84 : (996427.555433 : ℝ) ≤ thetaBlock 84000000 85000000 ∧
    thetaBlock 84000000 85000000 ≤ 996427.555434 := by
  simpa only [thetaBlock] using thetaBlock_84_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 85: the sum
of log p over primes p in [85000000, 86000000) is 999754.4216825970 to ten places. MEDIUM -/
theorem thetaBlock_85 : (999754.421682 : ℝ) ≤ thetaBlock 85000000 86000000 ∧
    thetaBlock 85000000 86000000 ≤ 999754.421683 := by
  simpa only [thetaBlock] using thetaBlock_85_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 86: the sum
of log p over primes p in [86000000, 87000000) is 999860.6363604067 to ten places. MEDIUM -/
theorem thetaBlock_86 : (999860.63636 : ℝ) ≤ thetaBlock 86000000 87000000 ∧
    thetaBlock 86000000 87000000 ≤ 999860.636361 := by
  simpa only [thetaBlock] using thetaBlock_86_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 87: the sum
of log p over primes p in [87000000, 88000000) is 999429.0647713324 to ten places. MEDIUM -/
theorem thetaBlock_87 : (999429.064771 : ℝ) ≤ thetaBlock 87000000 88000000 ∧
    thetaBlock 87000000 88000000 ≤ 999429.064772 := by
  simpa only [thetaBlock] using thetaBlock_87_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 88: the sum
of log p over primes p in [88000000, 89000000) is 1001532.1318132852 to ten places. MEDIUM -/
theorem thetaBlock_88 : (1001532.131813 : ℝ) ≤ thetaBlock 88000000 89000000 ∧
    thetaBlock 88000000 89000000 ≤ 1001532.131814 := by
  simpa only [thetaBlock] using thetaBlock_88_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 89: the sum
of log p over primes p in [89000000, 90000000) is 995848.3116772657 to ten places. MEDIUM -/
theorem thetaBlock_89 : (995848.311677 : ℝ) ≤ thetaBlock 89000000 90000000 ∧
    thetaBlock 89000000 90000000 ≤ 995848.311678 := by
  simpa only [thetaBlock] using thetaBlock_89_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 90: the sum
of log p over primes p in [90000000, 91000000) is 1002241.8410319417 to ten places. MEDIUM -/
theorem thetaBlock_90 : (1002241.841031 : ℝ) ≤ thetaBlock 90000000 91000000 ∧
    thetaBlock 90000000 91000000 ≤ 1002241.841032 := by
  simpa only [thetaBlock] using thetaBlock_90_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 91: the sum
of log p over primes p in [91000000, 92000000) is 1000515.1800977151 to ten places. MEDIUM -/
theorem thetaBlock_91 : (1000515.180097 : ℝ) ≤ thetaBlock 91000000 92000000 ∧
    thetaBlock 91000000 92000000 ≤ 1000515.180098 := by
  simpa only [thetaBlock] using thetaBlock_91_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 92: the sum
of log p over primes p in [92000000, 93000000) is 998650.5876426485 to ten places. MEDIUM -/
theorem thetaBlock_92 : (998650.587642 : ℝ) ≤ thetaBlock 92000000 93000000 ∧
    thetaBlock 92000000 93000000 ≤ 998650.587643 := by
  simpa only [thetaBlock] using thetaBlock_92_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 93: the sum
of log p over primes p in [93000000, 94000000) is 998850.7648799694 to ten places. MEDIUM -/
theorem thetaBlock_93 : (998850.764879 : ℝ) ≤ thetaBlock 93000000 94000000 ∧
    thetaBlock 93000000 94000000 ≤ 998850.764880 := by
  simpa only [thetaBlock] using thetaBlock_93_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 94: the sum
of log p over primes p in [94000000, 95000000) is 1003506.8547716066 to ten places. MEDIUM -/
theorem thetaBlock_94 : (1003506.854771 : ℝ) ≤ thetaBlock 94000000 95000000 ∧
    thetaBlock 94000000 95000000 ≤ 1003506.854772 := by
  simpa only [thetaBlock] using thetaBlock_94_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 95: the sum
of log p over primes p in [95000000, 96000000) is 1000535.8453449993 to ten places. MEDIUM -/
theorem thetaBlock_95 : (1000535.845344 : ℝ) ≤ thetaBlock 95000000 96000000 ∧
    thetaBlock 95000000 96000000 ≤ 1000535.845345 := by
  simpa only [thetaBlock] using thetaBlock_95_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 96: the sum
of log p over primes p in [96000000, 97000000) is 999485.3768047778 to ten places. MEDIUM -/
theorem thetaBlock_96 : (999485.376804 : ℝ) ≤ thetaBlock 96000000 97000000 ∧
    thetaBlock 96000000 97000000 ≤ 999485.376805 := by
  simpa only [thetaBlock] using thetaBlock_96_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 97: the sum
of log p over primes p in [97000000, 98000000) is 1001278.1122462954 to ten places. MEDIUM -/
theorem thetaBlock_97 : (1001278.112246 : ℝ) ≤ thetaBlock 97000000 98000000 ∧
    thetaBlock 97000000 98000000 ≤ 1001278.112247 := by
  simpa only [thetaBlock] using thetaBlock_97_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 98: the sum
of log p over primes p in [98000000, 99000000) is 996237.6052237299 to ten places. MEDIUM -/
theorem thetaBlock_98 : (996237.605223 : ℝ) ≤ thetaBlock 98000000 99000000 ∧
    thetaBlock 98000000 99000000 ≤ 996237.605224 := by
  simpa only [thetaBlock] using thetaBlock_98_z3v8

/-- LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 99: the sum
of log p over primes p in [99000000, 100000000) is 1000559.9093968951 to ten places. MEDIUM -/
theorem thetaBlock_99 : (1000559.909396 : ℝ) ≤ thetaBlock 99000000 100000000 ∧
    thetaBlock 99000000 100000000 ≤ 1000559.909397 := by
  unfold thetaBlock
  exact SchoenfeldTheta887.theta_window_99

set_option maxRecDepth 100000 in
/-- PROVED from the 100 block LEAFs: `99987730.01 ≤ θ 10⁸ ≤ 99987730.03`. -/
theorem theta_1e8_S76 : 99987730.01 ≤ Chebyshev.theta (10 ^ 8) ∧
    Chebyshev.theta (10 ^ 8) ≤ 99987730.03 := by
  have hsum := thetaBlock_sum 1000000 100
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceMul, Nat.reduceAdd] at hsum
  have hlast : thetaBlock 100000000 100000001 = 0 := by
    unfold thetaBlock; rw [filter_last]; rfl
  have hall : thetaBlock 0 100000000 + thetaBlock 100000000 100000001 =
      thetaBlock 0 100000001 := thetaBlock_add (by norm_num) (by norm_num)
  rw [hlast, add_zero] at hall
  have heq : Chebyshev.theta (10 ^ 8) = thetaBlock 0 100000001 := by
    rw [Chebyshev.theta_eq_sum_Icc, floor_1e8]
    unfold thetaBlock
    congr 1
  rw [heq, ← hall, ← hsum]
  have L := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (thetaBlock_0.1) thetaBlock_1.1) thetaBlock_2.1) thetaBlock_3.1) thetaBlock_4.1) thetaBlock_5.1) thetaBlock_6.1) thetaBlock_7.1) thetaBlock_8.1) thetaBlock_9.1) thetaBlock_10.1) thetaBlock_11.1) thetaBlock_12.1) thetaBlock_13.1) thetaBlock_14.1) thetaBlock_15.1) thetaBlock_16.1) thetaBlock_17.1) thetaBlock_18.1) thetaBlock_19.1) thetaBlock_20.1) thetaBlock_21.1) thetaBlock_22.1) thetaBlock_23.1) thetaBlock_24.1) thetaBlock_25.1) thetaBlock_26.1) thetaBlock_27.1) thetaBlock_28.1) thetaBlock_29.1) thetaBlock_30.1) thetaBlock_31.1) thetaBlock_32.1) thetaBlock_33.1) thetaBlock_34.1) thetaBlock_35.1) thetaBlock_36.1) thetaBlock_37.1) thetaBlock_38.1) thetaBlock_39.1) thetaBlock_40.1) thetaBlock_41.1) thetaBlock_42.1) thetaBlock_43.1) thetaBlock_44.1) thetaBlock_45.1) thetaBlock_46.1) thetaBlock_47.1) thetaBlock_48.1) thetaBlock_49.1) thetaBlock_50.1) thetaBlock_51.1) thetaBlock_52.1) thetaBlock_53.1) thetaBlock_54.1) thetaBlock_55.1) thetaBlock_56.1) thetaBlock_57.1) thetaBlock_58.1) thetaBlock_59.1) thetaBlock_60.1) thetaBlock_61.1) thetaBlock_62.1) thetaBlock_63.1) thetaBlock_64.1) thetaBlock_65.1) thetaBlock_66.1) thetaBlock_67.1) thetaBlock_68.1) thetaBlock_69.1) thetaBlock_70.1) thetaBlock_71.1) thetaBlock_72.1) thetaBlock_73.1) thetaBlock_74.1) thetaBlock_75.1) thetaBlock_76.1) thetaBlock_77.1) thetaBlock_78.1) thetaBlock_79.1) thetaBlock_80.1) thetaBlock_81.1) thetaBlock_82.1) thetaBlock_83.1) thetaBlock_84.1) thetaBlock_85.1) thetaBlock_86.1) thetaBlock_87.1) thetaBlock_88.1) thetaBlock_89.1) thetaBlock_90.1) thetaBlock_91.1) thetaBlock_92.1) thetaBlock_93.1) thetaBlock_94.1) thetaBlock_95.1) thetaBlock_96.1) thetaBlock_97.1) thetaBlock_98.1) thetaBlock_99.1
  have U := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (thetaBlock_0.2) thetaBlock_1.2) thetaBlock_2.2) thetaBlock_3.2) thetaBlock_4.2) thetaBlock_5.2) thetaBlock_6.2) thetaBlock_7.2) thetaBlock_8.2) thetaBlock_9.2) thetaBlock_10.2) thetaBlock_11.2) thetaBlock_12.2) thetaBlock_13.2) thetaBlock_14.2) thetaBlock_15.2) thetaBlock_16.2) thetaBlock_17.2) thetaBlock_18.2) thetaBlock_19.2) thetaBlock_20.2) thetaBlock_21.2) thetaBlock_22.2) thetaBlock_23.2) thetaBlock_24.2) thetaBlock_25.2) thetaBlock_26.2) thetaBlock_27.2) thetaBlock_28.2) thetaBlock_29.2) thetaBlock_30.2) thetaBlock_31.2) thetaBlock_32.2) thetaBlock_33.2) thetaBlock_34.2) thetaBlock_35.2) thetaBlock_36.2) thetaBlock_37.2) thetaBlock_38.2) thetaBlock_39.2) thetaBlock_40.2) thetaBlock_41.2) thetaBlock_42.2) thetaBlock_43.2) thetaBlock_44.2) thetaBlock_45.2) thetaBlock_46.2) thetaBlock_47.2) thetaBlock_48.2) thetaBlock_49.2) thetaBlock_50.2) thetaBlock_51.2) thetaBlock_52.2) thetaBlock_53.2) thetaBlock_54.2) thetaBlock_55.2) thetaBlock_56.2) thetaBlock_57.2) thetaBlock_58.2) thetaBlock_59.2) thetaBlock_60.2) thetaBlock_61.2) thetaBlock_62.2) thetaBlock_63.2) thetaBlock_64.2) thetaBlock_65.2) thetaBlock_66.2) thetaBlock_67.2) thetaBlock_68.2) thetaBlock_69.2) thetaBlock_70.2) thetaBlock_71.2) thetaBlock_72.2) thetaBlock_73.2) thetaBlock_74.2) thetaBlock_75.2) thetaBlock_76.2) thetaBlock_77.2) thetaBlock_78.2) thetaBlock_79.2) thetaBlock_80.2) thetaBlock_81.2) thetaBlock_82.2) thetaBlock_83.2) thetaBlock_84.2) thetaBlock_85.2) thetaBlock_86.2) thetaBlock_87.2) thetaBlock_88.2) thetaBlock_89.2) thetaBlock_90.2) thetaBlock_91.2) thetaBlock_92.2) thetaBlock_93.2) thetaBlock_94.2) thetaBlock_95.2) thetaBlock_96.2) thetaBlock_97.2) thetaBlock_98.2) thetaBlock_99.2
  constructor
  · refine le_trans ?_ L; norm_num
  · refine le_trans U ?_; norm_num

section S76li
open MeasureTheory intervalIntegral Set

/-- `1 / log t` is interval integrable on `[u, v]` when `2 ≤ u, v`. -/
lemma iiIPP {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      rw [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact (Real.log_pos this).ne'

/-- Change of variables `t = exp s` in `∫ dt / log t`. -/
lemma integral_inv_log_eq_L {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, 1 / log t) = ∫ s in log a..log b, exp s / s := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := log a) (b := log b)
    (f := exp) (f' := exp) (g := fun t => 1 / log t) continuous_exp.continuousOn
    (fun x _ => Real.hasDerivAt_exp x) (fun x _ => (Real.exp_pos x).le)
  rw [Real.exp_log ha, Real.exp_log hb] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [Function.comp, Real.log_exp]
  ring

lemma exp_upper_L {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u / (n.succ : ℝ) ≤ 1 / 2) :
    exp u ≤ (∑ m ∈ Finset.range n, u ^ m / m.factorial) + u ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (u : ℂ)) (n := n)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]; exact hn)
  have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range n, (u : ℂ) ^ m / (m.factorial : ℂ)
      = ((exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu] at h
  have := (abs_le.mp h).2
  linarith

lemma G_hasDerivAt_L (N : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => log (log x) +
        ∑ k ∈ Finset.range N, (log x) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ((∑ m ∈ Finset.range (N + 1), (log t) ^ m / m.factorial) / (t * log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have hL : HasDerivAt log t⁻¹ t := Real.hasDerivAt_log ht0
  have h1 : HasDerivAt (fun x => log (log x)) ((log t)⁻¹ * t⁻¹) t :=
    (Real.hasDerivAt_log hl.ne').comp t hL
  have h2 : HasDerivAt (fun x => ∑ k ∈ Finset.range N,
      (log x) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      (∑ k ∈ Finset.range N, ((↑(k + 1) : ℝ) * (log t) ^ k * t⁻¹) /
        ((k + 1) * ((k + 1).factorial : ℝ))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    have := (hL.pow (k + 1)).div_const ((k + 1) * ((k + 1).factorial : ℝ))
    simpa using this
  refine (h1.add h2).congr_deriv ?_
  rw [Finset.sum_range_succ', add_div, Finset.sum_div]
  have hs : ∀ k ∈ Finset.range N, ((↑(k + 1) : ℝ) * (log t) ^ k * t⁻¹) /
        ((k + 1) * ((k + 1).factorial : ℝ)) =
      (log t) ^ (k + 1) / ((k + 1).factorial : ℝ) / (t * log t) := by
    intro k _
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hs]
  field_simp
  ring

/-- Reusable: for `1 < a ≤ b`, `log b ≤ U`, `U / (N + 2) ≤ 1 / 2`, with
`G x = log (log x) + ∑_{k < N} (log x)^(k+1) / ((k+1) (k+1)!)`:
`G b - G a ≤ ∫_a^b dt / log t ≤ G b - G a + (b - a) * (2 U^N / ((N+1)! a))`. -/
lemma li_piece_L (N : ℕ) {a b U : ℝ} (ha : 1 < a) (hab : a ≤ b) (hU : log b ≤ U)
    (hUN : U / ((N + 1 : ℕ).succ : ℝ) ≤ 1 / 2) :
    ((log (log b) + ∑ k ∈ Finset.range N, (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))))
      ≤ ∫ t in a..b, 1 / log t ∧
    ∫ t in a..b, 1 / log t ≤
    ((log (log b) + ∑ k ∈ Finset.range N, (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))))
      + (b - a) * (2 * U ^ N / (((N + 1).factorial : ℝ) * a)) := by
  set g : ℝ → ℝ := fun t => (∑ m ∈ Finset.range (N + 1), (log t) ^ m / m.factorial) / (t * log t)
    with hg
  have hpos : ∀ t ∈ Icc a b, 1 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hcont : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.div
    · apply continuousOn_finsetSum
      intro m _
      apply ContinuousOn.div_const
      apply ContinuousOn.pow
      exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · apply ContinuousOn.mul continuousOn_id
      exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht
      have h1 := hpos t ht
      exact (mul_pos (by linarith) (Real.log_pos h1)).ne'
  have hgi : IntervalIntegrable g volume a b :=
    (hcont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hFTC : ∫ t in a..b, g t =
      ((log (log b) + ∑ k ∈ Finset.range N,
          (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hgi
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact G_hasDerivAt_L N (hpos t ht)
  have hfi : IntervalIntegrable (fun t => 1 / log t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht; exact (Real.log_pos (hpos t ht)).ne'
  -- pointwise
  have hpt : ∀ t ∈ Icc a b, g t ≤ 1 / log t ∧
      1 / log t ≤ g t + 2 * U ^ N / (((N + 1).factorial : ℝ) * a) := by
    intro t ht
    have h1 := hpos t ht
    have ht0 : 0 < t := by linarith
    have hu : 0 < log t := Real.log_pos h1
    have hub : log t ≤ U := (Real.log_le_log ht0 ht.2).trans hU
    have het : exp (log t) = t := Real.exp_log ht0
    set u := log t
    set S := ∑ m ∈ Finset.range (N + 1), u ^ m / m.factorial
    have hS : S ≤ t := het ▸ Real.sum_le_exp_of_nonneg hu.le (N + 1)
    have hS2 : t ≤ S + u ^ (N + 1) / ((N + 1).factorial : ℝ) * 2 :=
      het ▸ exp_upper_L hu.le (le_trans (by gcongr) hUN)
    have htu : 0 < t * u := mul_pos ht0 hu
    have hgt : g t = S / (t * u) := rfl
    have hf : 0 < ((N + 1).factorial : ℝ) := by positivity
    rw [hgt]
    constructor
    · rw [div_le_div_iff₀ htu hu]; nlinarith
    · have hUu : u ^ N ≤ U ^ N := pow_le_pow_left₀ hu.le hub N
      have hU0 : 0 ≤ U := hu.le.trans hub
      have key : 1 / u ≤ S / (t * u) + 2 * u ^ N / (((N + 1).factorial : ℝ) * t) := by
        rw [show S / (t * u) + 2 * u ^ N / (((N + 1).factorial : ℝ) * t)
            = (S + u ^ (N + 1) / ((N + 1).factorial : ℝ) * 2) / (t * u) by
              field_simp; ring]
        rw [div_le_div_iff₀ hu htu]; nlinarith
      have h3 : 2 * u ^ N / (((N + 1).factorial : ℝ) * t) ≤
          2 * U ^ N / (((N + 1).factorial : ℝ) * a) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left ht.1 hf.le
      linarith
  constructor
  · rw [← hFTC]
    exact intervalIntegral.integral_mono_on hab hgi hfi (fun t ht => (hpt t ht).1)
  · have hci : IntervalIntegrable (fun t => g t + 2 * U ^ N / (((N + 1).factorial : ℝ) * a))
        volume a b := hgi.add intervalIntegrable_const
    have := intervalIntegral.integral_mono_on hab hfi hci (fun t ht => (hpt t ht).2)
    rw [intervalIntegral.integral_add hgi intervalIntegrable_const, hFTC,
      intervalIntegral.integral_const, smul_eq_mul] at this
    exact this


/-! ## Rational enclosures of the logarithms used by the `[2, 10]` piece -/

/-- From `exp c ≤ r` and `0 < r`: `c ≤ log r`. -/
lemma le_log_of_exp_le {r c : ℝ} (hr : 0 < r) (h : exp c ≤ r) : c ≤ log r :=
  (Real.le_log_iff_exp_le hr).2 h

/-- From `r ≤ exp d` and `0 < r`: `log r ≤ d`. -/
lemma log_le_of_le_exp {r d : ℝ} (hr : 0 < r) (h : r ≤ exp d) : log r ≤ d :=
  (Real.log_le_iff_le_exp hr).2 h

/-- `exp 2.3025850929 ≤ 10`. -/
lemma exp_lo10 : exp (2.3025850929 : ℝ) ≤ 10 := by
  have h := exp_upper_L (u := (2.3025850929 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have h2 : (∑ m ∈ Finset.range 26, (2.3025850929 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.3025850929 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  linarith

/-- `10 ≤ exp 2.3025850931`. -/
lemma exp_hi10 : (10 : ℝ) ≤ exp (2.3025850931 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.3025850931 : ℝ) by norm_num) 26
  have h2 : (10 : ℝ) ≤ ∑ m ∈ Finset.range 26, (2.3025850931 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  linarith

/-- `2.3025850929 ≤ log 10 ≤ 2.3025850931`. -/
lemma log10_encl : (2.3025850929 : ℝ) ≤ log 10 ∧ log 10 ≤ 2.3025850931 :=
  ⟨le_log_of_exp_le (by norm_num) exp_lo10, log_le_of_le_exp (by norm_num) exp_hi10⟩

/-- `exp 0.8340324450 ≤ 2.3025850929`. -/
lemma exp_g1 : exp (0.8340324450 : ℝ) ≤ 2.3025850929 := by
  have h := exp_upper_L (u := (0.8340324450 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have h2 : (∑ m ∈ Finset.range 26, (0.8340324450 : ℝ) ^ m / (m.factorial : ℝ))
      + (0.8340324450 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 2.3025850929 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  linarith

/-- `2.3025850931 ≤ exp 0.8340324454`. -/
lemma exp_g2 : (2.3025850931 : ℝ) ≤ exp (0.8340324454 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (0.8340324454 : ℝ) by norm_num) 26
  have h2 : (2.3025850931 : ℝ)
      ≤ ∑ m ∈ Finset.range 26, (0.8340324454 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  linarith

/-- `0.8340324450 ≤ log (log 10) ≤ 0.8340324454`. -/
lemma loglog10_encl :
    (0.8340324450 : ℝ) ≤ log (log 10) ∧ log (log 10) ≤ 0.8340324454 := by
  obtain ⟨h1, h2⟩ := log10_encl
  have hpos : (0 : ℝ) < 2.3025850929 := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) exp_g1) (Real.log_le_log hpos h1)
  · refine le_trans (Real.log_le_log (by linarith) h2) (log_le_of_le_exp (by norm_num) exp_g2)

/-- `0.6931471803 ≤ log 2`. -/
lemma log_2_lo : (0.6931471803 : ℝ) ≤ log 2 := by
  have h := Real.log_two_gt_d9
  linarith

/-- `log 2 ≤ 0.6931471808`. -/
lemma log_2_hi : log 2 ≤ (0.6931471808 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith

/-- `exp (-0.3665129220) ≤ 0.6931471803`. -/
lemma exp_n1 : exp (-0.3665129220 : ℝ) ≤ 0.6931471803 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (0.3665129220 : ℝ) by norm_num) 26
  have h2 : (1 : ℝ) ≤ 0.6931471803 *
      ∑ m ∈ Finset.range 26, (0.3665129220 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have h3 : (0.6931471803 : ℝ) *
      (∑ m ∈ Finset.range 26, (0.3665129220 : ℝ) ^ m / (m.factorial : ℝ))
      ≤ 0.6931471803 * exp (0.3665129220 : ℝ) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  rw [show (-0.3665129220 : ℝ) = -(0.3665129220) by norm_num, Real.exp_neg, ← one_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- `0.6931471808 ≤ exp (-0.3665129198)`. -/
lemma exp_n2 : (0.6931471808 : ℝ) ≤ exp (-0.3665129198 : ℝ) := by
  have h := exp_upper_L (u := (0.3665129198 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have h2 : (0.6931471808 : ℝ) *
      ((∑ m ∈ Finset.range 26, (0.3665129198 : ℝ) ^ m / (m.factorial : ℝ))
        + (0.3665129198 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2) ≤ 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have h3 : (0.6931471808 : ℝ) * exp (0.3665129198 : ℝ) ≤ 1 := by linarith
  rw [show (-0.3665129198 : ℝ) = -(0.3665129198) by norm_num, Real.exp_neg, ← one_div,
    le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- `-0.3665129220 ≤ log (log 2) ≤ -0.3665129198`. -/
lemma loglog2_encl :
    (-0.3665129220 : ℝ) ≤ log (log 2) ∧ log (log 2) ≤ -0.3665129198 := by
  have h1 : (0 : ℝ) < 0.6931471803 := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) exp_n1) (Real.log_le_log h1 log_2_lo)
  · refine le_trans (Real.log_le_log (by have h := log_2_lo; linarith) log_2_hi) (log_le_of_le_exp (by norm_num) exp_n2)

/-! ## Bounding the difference of the two Taylor sums termwise -/

/-- Termwise upper bound for the difference of the two Taylor sums. -/
lemma sum_sub_le_sum (N : ℕ) {x X y Y : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) (hY0 : 0 ≤ Y)
    (hYy : Y ≤ y) :
    (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ ∑ k ∈ Finset.range N,
          (X ^ (k + 1) - Y ^ (k + 1)) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h1 : x ^ (k + 1) ≤ X ^ (k + 1) := pow_le_pow_left₀ hx0 hxX _
  have h2 : Y ^ (k + 1) ≤ y ^ (k + 1) := pow_le_pow_left₀ hY0 hYy _
  have hf : (0 : ℝ) ≤ ((k + 1) * ((k + 1).factorial : ℝ)) := by positivity
  rw [div_sub_div_same]
  exact div_le_div_of_nonneg_right (by linarith) hf

/-- Termwise lower bound for the difference of the two Taylor sums. -/
lemma le_sum_sub_sum (N : ℕ) {x X y Y : ℝ} (hX0 : 0 ≤ X) (hXx : X ≤ x) (hy0 : 0 ≤ y)
    (hyY : y ≤ Y) :
    (∑ k ∈ Finset.range N,
        (X ^ (k + 1) - Y ^ (k + 1)) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h1 : X ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hX0 hXx _
  have h2 : y ^ (k + 1) ≤ Y ^ (k + 1) := pow_le_pow_left₀ hy0 hyY _
  have hf : (0 : ℝ) ≤ ((k + 1) * ((k + 1).factorial : ℝ)) := by positivity
  rw [div_sub_div_same]
  exact div_le_div_of_nonneg_right (by linarith) hf

/-! ## The `[2, 10]` piece of `li 10⁸` -/

/-- `exp 2.302585092994045 ≤ 10`. -/
lemma exp_lo10b : exp (2.302585092994045 : ℝ) ≤ 10 := by
  have h := exp_upper_L (u := (2.302585092994045 : ℝ)) (by norm_num) (n := 30) (by norm_num)
  have h2 : (∑ m ∈ Finset.range 30, (2.302585092994045 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.302585092994045 : ℝ) ^ 30 / ((30).factorial : ℝ) * 2 ≤ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  linarith

/-- `10 ≤ exp 2.302585092994047`. -/
lemma exp_hi10b : (10 : ℝ) ≤ exp (2.302585092994047 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.302585092994047 : ℝ) by norm_num) 30
  have h2 : (10 : ℝ) ≤ ∑ m ∈ Finset.range 30, (2.302585092994047 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  linarith

/-- `2.302585092994045 ≤ log 10 ≤ 2.302585092994047`, sixteen digits. -/
lemma log10_encl17 : (2.302585092994045 : ℝ) ≤ log 10 ∧ log 10 ≤ 2.302585092994047 :=
  ⟨le_log_of_exp_le (by norm_num) exp_lo10b, log_le_of_le_exp (by norm_num) exp_hi10b⟩
/-- `0.8340324446 ≤ log (log (10 ^ 1)) ≤ 0.8340324459`. -/
lemma loglogB1_encl :
    (0.8340324446 : ℝ) ≤ log (log ((10 : ℝ) ^ 1)) ∧ log (log ((10 : ℝ) ^ 1)) ≤ 0.8340324459 := by
  have h1 := exp_upper_L (u := (0.8340324446 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (0.8340324446 : ℝ) ^ m / (m.factorial : ℝ))
      + (0.8340324446 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 2.30258509299404500 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (0.8340324459 : ℝ) by norm_num) 26
  have hd2 : (2.30258509299404700 : ℝ) ≤ ∑ m ∈ Finset.range 26, (0.8340324459 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (2.30258509299404500 : ℝ) ≤ log ((10 : ℝ) ^ 1) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 1) ≤ (2.30258509299404700 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (2.30258509299404500 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `1.5271796252 ≤ log (log (10 ^ 2)) ≤ 1.5271796265`. -/
lemma loglogB2_encl :
    (1.5271796252 : ℝ) ≤ log (log ((10 : ℝ) ^ 2)) ∧ log (log ((10 : ℝ) ^ 2)) ≤ 1.5271796265 := by
  have h1 := exp_upper_L (u := (1.5271796252 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (1.5271796252 : ℝ) ^ m / (m.factorial : ℝ))
      + (1.5271796252 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 4.60517018598809000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (1.5271796265 : ℝ) by norm_num) 26
  have hd2 : (4.60517018598809400 : ℝ) ≤ ∑ m ∈ Finset.range 26, (1.5271796265 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (4.60517018598809000 : ℝ) ≤ log ((10 : ℝ) ^ 2) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 2) ≤ (4.60517018598809400 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (4.60517018598809000 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `1.9326447333 ≤ log (log (10 ^ 3)) ≤ 1.9326447346`. -/
lemma loglogB3_encl :
    (1.9326447333 : ℝ) ≤ log (log ((10 : ℝ) ^ 3)) ∧ log (log ((10 : ℝ) ^ 3)) ≤ 1.9326447346 := by
  have h1 := exp_upper_L (u := (1.9326447333 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (1.9326447333 : ℝ) ^ m / (m.factorial : ℝ))
      + (1.9326447333 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 6.90775527898213500 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (1.9326447346 : ℝ) by norm_num) 26
  have hd2 : (6.90775527898214100 : ℝ) ≤ ∑ m ∈ Finset.range 26, (1.9326447346 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (6.90775527898213500 : ℝ) ≤ log ((10 : ℝ) ^ 3) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 3) ≤ (6.90775527898214100 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (6.90775527898213500 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `2.2203268057 ≤ log (log (10 ^ 4)) ≤ 2.2203268070`. -/
lemma loglogB4_encl :
    (2.2203268057 : ℝ) ≤ log (log ((10 : ℝ) ^ 4)) ∧ log (log ((10 : ℝ) ^ 4)) ≤ 2.2203268070 := by
  have h1 := exp_upper_L (u := (2.2203268057 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (2.2203268057 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.2203268057 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 9.21034037197618000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.2203268070 : ℝ) by norm_num) 26
  have hd2 : (9.21034037197618800 : ℝ) ≤ ∑ m ∈ Finset.range 26, (2.2203268070 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (9.21034037197618000 : ℝ) ≤ log ((10 : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 4) ≤ (9.21034037197618800 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (9.21034037197618000 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `2.4434703570 ≤ log (log (10 ^ 5)) ≤ 2.4434703583`. -/
lemma loglogB5_encl :
    (2.4434703570 : ℝ) ≤ log (log ((10 : ℝ) ^ 5)) ∧ log (log ((10 : ℝ) ^ 5)) ≤ 2.4434703583 := by
  have h1 := exp_upper_L (u := (2.4434703570 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (2.4434703570 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.4434703570 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 11.51292546497022500 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.4434703583 : ℝ) by norm_num) 26
  have hd2 : (11.51292546497023500 : ℝ) ≤ ∑ m ∈ Finset.range 26, (2.4434703583 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (11.51292546497022500 : ℝ) ≤ log ((10 : ℝ) ^ 5) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 5) ≤ (11.51292546497023500 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (11.51292546497022500 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `2.6257919138 ≤ log (log (10 ^ 6)) ≤ 2.6257919151`. -/
lemma loglogB6_encl :
    (2.6257919138 : ℝ) ≤ log (log ((10 : ℝ) ^ 6)) ∧ log (log ((10 : ℝ) ^ 6)) ≤ 2.6257919151 := by
  have h1 := exp_upper_L (u := (2.6257919138 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (2.6257919138 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.6257919138 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 13.81551055796427000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.6257919151 : ℝ) by norm_num) 26
  have hd2 : (13.81551055796428200 : ℝ) ≤ ∑ m ∈ Finset.range 26, (2.6257919151 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (13.81551055796427000 : ℝ) ≤ log ((10 : ℝ) ^ 6) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 6) ≤ (13.81551055796428200 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (13.81551055796427000 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `2.7799425937 ≤ log (log (10 ^ 7)) ≤ 2.7799425950`. -/
lemma loglogB7_encl :
    (2.7799425937 : ℝ) ≤ log (log ((10 : ℝ) ^ 7)) ∧ log (log ((10 : ℝ) ^ 7)) ≤ 2.7799425950 := by
  have h1 := exp_upper_L (u := (2.7799425937 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (2.7799425937 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.7799425937 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 16.11809565095831500 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.7799425950 : ℝ) by norm_num) 26
  have hd2 : (16.11809565095832900 : ℝ) ≤ ∑ m ∈ Finset.range 26, (2.7799425950 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (16.11809565095831500 : ℝ) ≤ log ((10 : ℝ) ^ 7) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 7) ≤ (16.11809565095832900 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (16.11809565095831500 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))
/-- `2.9134739863 ≤ log (log (10 ^ 8)) ≤ 2.9134739876`. -/
lemma loglogB8_encl :
    (2.9134739863 : ℝ) ≤ log (log ((10 : ℝ) ^ 8)) ∧ log (log ((10 : ℝ) ^ 8)) ≤ 2.9134739876 := by
  have h1 := exp_upper_L (u := (2.9134739863 : ℝ)) (by norm_num) (n := 26) (by norm_num)
  have hc : (∑ m ∈ Finset.range 26, (2.9134739863 : ℝ) ^ m / (m.factorial : ℝ))
      + (2.9134739863 : ℝ) ^ 26 / ((26).factorial : ℝ) * 2 ≤ 18.42068074395236000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hd := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2.9134739876 : ℝ) by norm_num) 26
  have hd2 : (18.42068074395237600 : ℝ) ≤ ∑ m ∈ Finset.range 26, (2.9134739876 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hlo : (18.42068074395236000 : ℝ) ≤ log ((10 : ℝ) ^ 8) := by
    rw [Real.log_pow]; push_cast; linarith
  have hhi : log ((10 : ℝ) ^ 8) ≤ (18.42068074395237600 : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have hpos : (0 : ℝ) < (18.42068074395236000 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_trans (le_log_of_exp_le (by norm_num) (by linarith)) (Real.log_le_log hpos hlo)
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (log_le_of_le_exp (by norm_num) (by linarith))

end S76li


section LiTwoGammaProof
open MeasureTheory Filter
open scoped Topology

/-- `log (1 + u) ≤ u (2 + u) / (2 (1 + u))` for `u ≥ 0`. -/
private lemma log_le_trapP {u : ℝ} (hu : 0 ≤ u) : log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => s * (2 + s) / (2 * (1 + s)) - log (1 + s))
        (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le hu] at ht
      exact ht.1
    have hnum : HasDerivAt (fun s : ℝ => s * (2 + s)) (2 + 2 * t) t := by
      have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
      refine h.congr_deriv ?_
      show 1 * (2 + t) + t * 1 = 2 + 2 * t
      ring
    have hden : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
      have h := ((hasDerivAt_id t).const_add 1).const_mul 2
      simpa using h
    have hden0 : (2 * (1 + t)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s * (2 + s) / (2 * (1 + s)))
        (((2 + 2 * t) * (2 * (1 + t)) - t * (2 + t) * 2) / (2 * (1 + t)) ^ 2) t :=
      hnum.div hden hden0
    have h2 : HasDerivAt (fun s : ℝ => log (1 + s)) (1 / (1 + t)) t := by
      have hne : (1 + t) ≠ 0 := by positivity
      have hid : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have h := (Real.hasDerivAt_log hne).comp t hid
      refine h.congr_deriv ?_
      rw [mul_one, one_div]
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hii : IntervalIntegrable (fun t : ℝ => t ^ 2 / (2 * (1 + t) ^ 2)) volume 0 u := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [Set.uIcc_of_le hu] at hx
    have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, t ^ 2 / (2 * (1 + t) ^ 2) := by
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    positivity
  have h0 : 0 * (2 + 0) / (2 * (1 + 0)) - log (1 + 0) = 0 := by norm_num
  rw [h0] at hftc
  linarith

/-- `u (2 + u) / (2 (1 + u)) - u ^ 3 (2 + u) / (12 (1 + u) ^ 2) ≤ log (1 + u)` for `u ≥ 0`. -/
private lemma trapP_sub_le_log {u : ℝ} (hu : 0 ≤ u) :
    u * (2 + u) / (2 * (1 + u)) - u ^ 3 * (2 + u) / (12 * (1 + u) ^ 2) ≤ log (1 + u) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => log (1 + s) - s * (2 + s) / (2 * (1 + s))
        + s ^ 3 * (2 + s) / (12 * (1 + s) ^ 2)) (t ^ 4 / (6 * (1 + t) ^ 3)) t := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le hu] at ht
      exact ht.1
    have hne : (1 + t) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun s : ℝ => log (1 + s)) (1 / (1 + t)) t := by
      have hid : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have h := (Real.hasDerivAt_log hne).comp t hid
      refine h.congr_deriv ?_
      rw [mul_one, one_div]
    have hnum1 : HasDerivAt (fun s : ℝ => s * (2 + s)) (2 + 2 * t) t := by
      have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
      refine h.congr_deriv ?_
      show 1 * (2 + t) + t * 1 = 2 + 2 * t
      ring
    have hden1 : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
      simpa using ((hasDerivAt_id t).const_add 1).const_mul 2
    have hden10 : (2 * (1 + t)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s * (2 + s) / (2 * (1 + s)))
        (((2 + 2 * t) * (2 * (1 + t)) - t * (2 + t) * 2) / (2 * (1 + t)) ^ 2) t :=
      hnum1.div hden1 hden10
    have hnum3 : HasDerivAt (fun s : ℝ => s ^ 3 * (2 + s)) (3 * t ^ 2 * (2 + t) + t ^ 3) t := by
      have h := ((hasDerivAt_id t).pow 3).mul ((hasDerivAt_id t).const_add 2)
      refine h.congr_deriv ?_
      simp only [id, Pi.pow_apply, Nat.reduceSub, mul_one]
      ring
    have hden3 : HasDerivAt (fun s : ℝ => 12 * (1 + s) ^ 2) (12 * (2 * (1 + t))) t := by
      have h : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + t) ^ (2 - 1) * 1) t := by
        have hid : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add 1
        exact hid.pow 2
      have h2 := h.const_mul 12
      refine h2.congr_deriv ?_
      norm_num
    have hden30 : (12 * (1 + t) ^ 2) ≠ 0 := by positivity
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 * (2 + s) / (12 * (1 + s) ^ 2))
        (((3 * t ^ 2 * (2 + t) + t ^ 3) * (12 * (1 + t) ^ 2)
          - t ^ 3 * (2 + t) * (12 * (2 * (1 + t)))) / (12 * (1 + t) ^ 2) ^ 2) t :=
      hnum3.div hden3 hden30
    have h4 := hlog.sub h1 |>.add h3
    refine h4.congr_deriv ?_
    have h1' : (1 + t) ≠ 0 := hne
    field_simp
    ring
  have hii : IntervalIntegrable (fun t : ℝ => t ^ 4 / (6 * (1 + t) ^ 3)) volume 0 u := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [Set.uIcc_of_le hu] at hx
    have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, t ^ 4 / (6 * (1 + t) ^ 3) := by
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
    positivity
  have h0 : log (1 + 0) - 0 * (2 + 0) / (2 * (1 + 0)) + 0 ^ 3 * (2 + 0) / (12 * (1 + 0) ^ 2) = 0 := by
    norm_num
  rw [h0] at hftc
  linarith

/-- The increment of `H n - log n - 1/(2n)` in terms of `u = 1/n`. -/
private lemma A_step_eq (n : ℕ) (hn : 1 ≤ n) :
    ((harmonic (n + 1) : ℝ) - log (n + 1) - 1 / (2 * (n + 1)))
        - ((harmonic n : ℝ) - log n - 1 / (2 * n))
      = (1 / n) * (2 + 1 / n) / (2 * (1 + 1 / n)) - log (1 + 1 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  rw [show (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) by
    rw [harmonic_succ]; push_cast; ring]
  rw [show log (1 + 1 / (n : ℝ)) = log (n + 1) - log n by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp]
  field_simp
  ring

/-- `H n - log n - 1/(2n)` is increasing. -/
private lemma A_mono_step (n : ℕ) :
    (harmonic n : ℝ) - log n - 1 / (2 * n)
      ≤ (harmonic (n + 1) : ℝ) - log (n + 1) - 1 / (2 * (n + 1)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [harmonic_zero]
    norm_num
  · rw [← sub_nonneg, A_step_eq n hn]
    have h := log_le_trapP (u := 1 / (n : ℝ)) (by positivity)
    linarith

/-- The increment of `H n - log n - 1/(2n)` is at most `1/12 (1/n² - 1/(n+1)²)`. -/
private lemma A_step_le (n : ℕ) (hn : 1 ≤ n) :
    ((harmonic (n + 1) : ℝ) - log (n + 1) - 1 / (2 * (n + 1)))
        - ((harmonic n : ℝ) - log n - 1 / (2 * n))
      ≤ (1 / 12) * (1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [A_step_eq n hn]
  have h := trapP_sub_le_log (u := 1 / (n : ℝ)) (by positivity)
  have hid : (1 / (n : ℝ)) ^ 3 * (2 + 1 / (n : ℝ)) / (12 * (1 + 1 / (n : ℝ)) ^ 2)
      = (1 / 12) * (1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  linarith

/-- The companion term `C n = H n - log n - 1/(2n) + 1/(12n²)` decreases. -/
private lemma C_anti_step (n : ℕ) (hn : 1 ≤ n) :
    ((harmonic (n + 1) : ℝ) - log (n + 1) - 1 / (2 * (n + 1)) + 1 / (12 * ((n : ℝ) + 1) ^ 2))
      ≤ ((harmonic n : ℝ) - log n - 1 / (2 * n) + 1 / (12 * (n : ℝ) ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : ((harmonic (n + 1) : ℝ) - log (n + 1) - 1 / (2 * (n + 1)) + 1 / (12 * ((n : ℝ) + 1) ^ 2))
      - ((harmonic n : ℝ) - log n - 1 / (2 * n) + 1 / (12 * (n : ℝ) ^ 2))
      = (((harmonic (n + 1) : ℝ) - log (n + 1) - 1 / (2 * (n + 1)))
        - ((harmonic n : ℝ) - log n - 1 / (2 * n))) + 1 / (12 * ((n : ℝ) + 1) ^ 2)
        - 1 / (12 * (n : ℝ) ^ 2) := by ring
  rw [← sub_nonpos, hsub]
  have h := A_step_le n hn
  have e : (1 / 12) * (1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) + 1 / (12 * ((n : ℝ) + 1) ^ 2)
      - 1 / (12 * (n : ℝ) ^ 2) = 0 := by
    field_simp
    ring
  linarith

/-- `n ↦ H n - log n - 1/(2n)` is monotone on `n ≥ 1`. -/
private lemma A_le_of_le : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
    (harmonic m : ℝ) - log m - 1 / (2 * m)
      ≤ (harmonic n : ℝ) - log n - 1 / (2 * n)
  | m, 0, hm, hmn => by omega
  | m, n + 1, hm, hmn => by
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · have h1 : m ≤ n := by omega
      have hb : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hb]
      exact (A_le_of_le hm h1).trans (A_mono_step n)
    · have h1 : m = n + 1 := by omega
      rw [h1]

/-- `n ↦ H n - log n - 1/(2n) + 1/(12n²)` is antitone on `n ≥ 1`. -/
private lemma C_le_of_le : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
    (harmonic n : ℝ) - log n - 1 / (2 * n) + 1 / (12 * (n : ℝ) ^ 2)
      ≤ (harmonic m : ℝ) - log m - 1 / (2 * m) + 1 / (12 * (m : ℝ) ^ 2)
  | m, 0, hm, hmn => by omega
  | m, n + 1, hm, hmn => by
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · have h1 : m ≤ n := by omega
      have hb : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hb]
      exact (C_anti_step n (by omega)).trans (C_le_of_le hm h1)
    · have h1 : m = n + 1 := by omega
      rw [h1]

/-- `H n - log n - 1/(2n) → γ`. -/
private lemma tendsto_A :
    Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - 1 / (2 * n)) Filter.atTop
      (nhds Real.eulerMascheroniConstant) := by
  have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat ((1 : ℝ) / 2)
    refine h1.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast h
      field_simp
  have h2 := Real.tendsto_harmonic_sub_log.sub h0
  simpa [sub_sub_sub_cancel_right] using h2

/-- `H n - log n - 1/(2n) + 1/(12n²) → γ`. -/
private lemma tendsto_C :
    Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - 1 / (2 * n) + 1 / (12 * (n : ℝ) ^ 2))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (12 * (n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) * ((1 / 12) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h1.mul (tendsto_const_div_atTop_nhds_zero_nat (1 / 12) : Filter.Tendsto
        (fun n : ℕ => (1 : ℝ) / 12 / (n : ℝ)) Filter.atTop (nhds 0))
    refine h2.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast h
      field_simp
  have h3 := tendsto_A.add h0
  simpa [add_assoc] using h3

/-- **Lower γ bound**: `H N - log N - 1/(2N) ≤ γ` for `N ≥ 1`. -/
private lemma gamma_ge (N : ℕ) (hN : 1 ≤ N) :
    (harmonic N : ℝ) - log N - 1 / (2 * N) ≤ Real.eulerMascheroniConstant :=
  ge_of_tendsto tendsto_A (Filter.eventually_atTop.mpr ⟨N, fun n hn => A_le_of_le hN hn⟩)

/-- **Upper γ bound**: `γ ≤ H N - log N - 1/(2N) + 1/(12N²)` for `N ≥ 1`. -/
private lemma gamma_le (N : ℕ) (hN : 1 ≤ N) :
    Real.eulerMascheroniConstant
      ≤ (harmonic N : ℝ) - log N - 1 / (2 * N) + 1 / (12 * (N : ℝ) ^ 2) :=
  le_of_tendsto tendsto_C (Filter.eventually_atTop.mpr ⟨N, fun n hn => C_le_of_le hN hn⟩)

/-- `t ↦ (e^t - 1)/t` is interval integrable on `[0, L]` for `L ≥ 0`. -/
private lemma intervalIntegrable_expDiv (L : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (fun t : ℝ => (exp t - 1) / t) volume 0 L := by
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) L, ‖(exp t - 1) / t‖ ≤ exp L := by
    intro t ht
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      simp only [Real.exp_zero, sub_self, zero_div, norm_zero, abs_zero]
      exact (Real.exp_pos L).le
    · have ht0 : 0 < t := h
      have hexp : ∫ s in (0 : ℝ)..t, exp s = exp t - 1 := by
        rw [integral_exp, Real.exp_zero]
      have hmono : ∫ s in (0 : ℝ)..t, exp s ≤ ∫ s in (0 : ℝ)..t, exp t := by
        refine intervalIntegral.integral_mono_on ht0.le ?_ intervalIntegrable_const ?_
        · exact Continuous.intervalIntegrable (Real.continuous_exp) _ _
        · intro s hs
          exact Real.exp_le_exp.mpr (by linarith [hs.2])
      rw [intervalIntegral.integral_const, sub_zero, hexp, smul_eq_mul] at hmono
      have hnn : 0 ≤ exp t - 1 := by
        have := Real.one_le_exp ht0.le
        linarith
      have hdiv : (exp t - 1) / t ≤ exp t := by
        rw [div_le_iff₀ ht0]
        linarith
      have hLt : exp t ≤ exp L := Real.exp_le_exp.mpr ht.2
      rw [abs_of_nonneg (div_nonneg hnn ht0.le)]
      linarith
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (exp t - 1) / t) volume := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  refine (Measure.integrableOn_of_bounded (s := Set.uIcc (0 : ℝ) L)
    (f := fun t : ℝ => (exp t - 1) / t) (M := exp L) ?_ hmeas ?_).intervalIntegrable
  · rw [Set.uIcc_of_le hL]
    exact measure_Icc_lt_top.ne
  · rw [Set.uIcc_of_le hL, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall hb

/-- `F x = log (log x) + ∫₀^{log x} (e^t - 1)/t dt` has derivative `1/log x` for `x > 1`. -/
private lemma F_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => log (log y) + ∫ t in (0 : ℝ)..log y, (exp t - 1) / t) (1 / log x) x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < log x := log_pos hx
  have h1 : HasDerivAt (fun y : ℝ => log y) (1 / x) x := by
    simpa using Real.hasDerivAt_log hx0.ne'
  have hg : HasDerivAt (fun y : ℝ => log (log y)) (1 / (x * log x)) x := by
    have h2 := (Real.hasDerivAt_log hlogx.ne').comp x h1
    refine h2.congr_deriv ?_
    field_simp
  have hcont : ContinuousAt (fun t : ℝ => (exp t - 1) / t) (log x) := by
    have hlogne : log x ≠ 0 := hlogx.ne'
    fun_prop (disch := assumption)
  have hii := intervalIntegrable_expDiv (log x) hlogx.le
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => (exp t - 1) / t) (𝓝 (log x)) := by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [Measure.restrict_univ]
    exact (by fun_prop : Measurable fun t : ℝ => (exp t - 1) / t).aestronglyMeasurable
  have hInt : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, (exp t - 1) / t)
      ((exp (log x) - 1) / log x) (log x) :=
    intervalIntegral.integral_hasDerivAt_right hii hmeas hcont
  have hcomp := hInt.comp x h1
  have hsum := hg.add hcomp
  refine hsum.congr_deriv ?_
  rw [Real.exp_log hx0]
  have hlx : log x ≠ 0 := hlogx.ne'
  field_simp
  ring

/-- `1 + e → 1` along `e → 0⁺`. -/
private lemma tendsto_one_add : Tendsto (fun e : ℝ => 1 + e) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun e : ℝ => 1 + e) 0 := by fun_prop
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- `log (1 + e) → 0` along `e → 0⁺`. -/
private lemma tendsto_log_one_add : Tendsto (fun e : ℝ => log (1 + e)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun y : ℝ => log y) (𝓝 1) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
    simpa using h
  exact hlog.comp tendsto_one_add

/-- `log (1+e)/e → 1` as `e → 0⁺`. -/
private lemma tendsto_log_one_add_div :
    Tendsto (fun e : ℝ => log (1 + e) / e) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlo : Tendsto (fun e : ℝ => 1 / (1 + e)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun e : ℝ => 1 / (1 + e)) 0 := by
      fun_prop (disch := norm_num)
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have hup : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
    have h1 : 1 - (1 + e)⁻¹ ≤ log (1 + e) := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : 1 - (1 + e)⁻¹ = e / (1 + e) := by
      field_simp
      ring
    rw [h2] at h1
    rw [le_div_iff₀ he]
    have h3 : 1 / (1 + e) * e = e / (1 + e) := by
      field_simp
    rw [h3]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
    rw [div_le_iff₀ he]
    have h := Real.log_le_sub_one_of_pos (x := 1 + e) (by linarith)
    linarith

/-- `log (log (1+e)/e) → 0` as `e → 0⁺`. -/
private lemma tendsto_log_log_div :
    Tendsto (fun e : ℝ => log (log (1 + e) / e)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun y : ℝ => log y) (𝓝 1) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
    simpa using h
  exact hlog.comp tendsto_log_one_add_div

/-- `∫₀^{log (1+e)} (e^t - 1)/t → 0` as `e → 0⁺`. -/
private lemma tendsto_integral_expDiv :
    Tendsto (fun e : ℝ => ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hup : Tendsto (fun e : ℝ => 2 * log (1 + e)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_log_one_add.const_mul 2
  have hlo : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
    refine intervalIntegral.integral_nonneg (log_pos (by linarith)).le ?_
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | ht0
    · rw [← h]; simp
    · have h1 : 0 ≤ exp t - 1 := by
        have := Real.one_le_exp ht0.le
        linarith
      exact div_nonneg h1 ht0.le
  · have hlt : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, hlt] with e (he : (0 : ℝ) < e) he1
    have hlogpos : 0 < log (1 + e) := log_pos (by linarith)
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) (log (1 + e)), ‖(exp t - 1) / t‖ ≤ 2 := by
      intro t ht
      rw [Set.uIoc_of_le hlogpos.le] at ht
      rw [Real.norm_eq_abs]
      rcases eq_or_lt_of_le ht.1.le with h | h
      · subst h
        simp
      · have ht0 : 0 < t := h
        have h1 : 0 ≤ exp t - 1 := by
          have := Real.one_le_exp ht0.le
          linarith
        rw [abs_of_nonneg (div_nonneg h1 ht0.le)]
        have hexp : ∫ s in (0 : ℝ)..t, exp s = exp t - 1 := by
          rw [integral_exp, Real.exp_zero]
        have hmono : ∫ s in (0 : ℝ)..t, exp s ≤ ∫ s in (0 : ℝ)..t, exp t := by
          refine intervalIntegral.integral_mono_on ht0.le ?_ intervalIntegrable_const ?_
          · exact Continuous.intervalIntegrable (Real.continuous_exp) _ _
          · intro s hs
            exact Real.exp_le_exp.mpr (by linarith [hs.2])
        rw [intervalIntegral.integral_const, sub_zero, hexp, smul_eq_mul] at hmono
        have hdiv : (exp t - 1) / t ≤ exp t := by
          rw [div_le_iff₀ ht0]
          linarith
        have hlog2 : log (1 + e) ≤ log 2 := by
          apply Real.log_le_log (by linarith)
          linarith
        have hexp2 : exp t ≤ 2 := by
          have h2 : exp t ≤ exp (log 2) := Real.exp_le_exp.mpr (by linarith [ht.2])
          rwa [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h2
        linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := log (1 + e))
      (C := 2) (f := fun t : ℝ => (exp t - 1) / t) hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlogpos] at h
    have habs : ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t
        ≤ |∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t| := le_abs_self _
    linarith

/-- `F (1+e) - log e → 0` as `e → 0⁺`, where `F x = log (log x) + ∫₀^{log x} (e^t-1)/t`. -/
private lemma tendsto_F_sub_log :
    Tendsto (fun e : ℝ => (log (log (1 + e)) + ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t) - log e)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum : Tendsto
      (fun e : ℝ => log (log (1 + e) / e) + ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_log_log_div.add tendsto_integral_expDiv
  refine Tendsto.congr' ?_ hsum
  filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
  have hlogpos : 0 < log (1 + e) := log_pos (by linarith)
  rw [Real.log_div hlogpos.ne' he.ne']
  ring

/-! ### `∫₀¹ gli = γ`: the Fubini computation of the middle term -/

/-- `∫₀^N t^s ds = (t^N - 1)/log t` for `0 < t < 1`. -/
private lemma int_rpow_eq (N : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∫ s in (0 : ℝ)..(N : ℝ), t ^ s = (t ^ N - 1) / log t := by
  have hl : log t ≠ 0 := (log_neg ht ht1).ne
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt (fun s => t ^ s / log t) (t ^ s) s := by
    intro s _
    have h := ((Real.hasStrictDerivAt_const_rpow ht s).hasDerivAt).div_const (log t)
    refine h.congr_deriv ?_
    field_simp
  have hc : IntervalIntegrable (fun s : ℝ => t ^ s) volume 0 (N : ℝ) := by
    apply Continuous.intervalIntegrable
    exact continuous_const.rpow continuous_id (fun _ => Or.inl ht.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
  rw [Real.rpow_natCast, Real.rpow_zero]
  field_simp

private lemma integrableOn_rpow_rect (N : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ p.2) (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) (N : ℝ)) := by
  rw [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le (Nat.cast_nonneg N)]
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · refine ne_of_lt (lt_of_le_of_lt (measure_mono
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)) ?_)
    exact (isCompact_Icc.prod (isCompact_Icc)).measure_lt_top
  · exact (measurable_fst.pow measurable_snd).aestronglyMeasurable
  · rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall (fun p hp => ?_)
    obtain ⟨⟨h0, h1⟩, ⟨s0, _⟩⟩ := hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact Real.rpow_le_one h0.le h1 s0.le

private lemma inner_rpow {s : ℝ} (hs : 0 ≤ s) : ∫ t in (0 : ℝ)..1, t ^ s = (s + 1)⁻¹ := by
  rw [integral_rpow (Or.inl (by linarith))]
  have h : s + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow h, sub_zero, one_div]

/-- **Fubini**: `∫₀¹ ∫₀^N t^s ds dt = log (N+1)`. -/
private lemma integral_F (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..(N : ℝ), t ^ s) = log ((N : ℝ) + 1) := by
  rw [intervalIntegral_intervalIntegral_swap (integrableOn_rpow_rect N)]
  have hc : Set.EqOn (fun s : ℝ => ∫ t in (0 : ℝ)..1, t ^ s) (fun s => (s + 1)⁻¹)
      (Set.uIcc 0 (N : ℝ)) := by
    intro s hs
    rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hs
    exact inner_rpow hs.1
  rw [intervalIntegral.integral_congr hc,
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (a := (0:ℝ)) (b := (N:ℝ)) 1,
    integral_inv_of_pos (by norm_num) (by positivity)]
  norm_num

/-- `∫₀¹ (1 - t^N)/log t dt = -log (N+1)`. -/
private lemma integral_mfun (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ N) / log t = -log ((N : ℝ) + 1) := by
  have h1 : ∫ t in (0 : ℝ)..1, (1 - t ^ N) / log t
      = ∫ t in (0 : ℝ)..1, -(∫ s in (0 : ℝ)..(N : ℝ), t ^ s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    rw [int_rpow_eq N ht.1 ht.2]
    field_simp
    ring
  rw [h1, intervalIntegral.integral_neg, integral_F]

private lemma mfun_abs_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t ^ N) / log t| ≤ N := by
  rcases eq_or_lt_of_le ht with h0 | h0
  · subst h0
    have : (1 : ℝ) ^ N = 1 := one_pow N
    simp [this]
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · subst h1
    simp
  have e : (1 - t ^ N) / log t = -(∫ s in (0 : ℝ)..(N : ℝ), t ^ s) := by
    rw [int_rpow_eq N h0 h1]
    field_simp
    ring
  rw [e, abs_neg]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (N : ℝ))
    (C := 1) (f := fun s : ℝ => t ^ s) (fun s hs => by
      rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
      exact Real.rpow_le_one ht ht1 hs.1.le)
  rw [Real.norm_eq_abs] at hb
  simpa using hb

/-- `(1 - t^N)/log t` is interval integrable on `[0,1]`. -/
private lemma mfun_ii (N : ℕ) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ N) / log t) volume 0 1 := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 - t ^ N) / log t) volume := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t ^ N) / log t‖ ≤ (N : ℝ) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact mfun_abs_le N ht.1 ht.2
  refine (Measure.integrableOn_of_bounded (s := Set.uIcc (0 : ℝ) 1)
    (f := fun t : ℝ => (1 - t ^ N) / log t) (M := (N : ℝ)) ?_ hmeas ?_).intervalIntegrable
  · rw [Set.uIcc_of_le zero_le_one]
    exact measure_Icc_lt_top.ne
  · rw [Set.uIcc_of_le zero_le_one, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall hb

/-- The geometric decomposition of `gli` on `(0,1)`. -/
private lemma gli_decomp {N : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    gli t = (∑ k ∈ Finset.range N, t ^ k) + (1 - t ^ N) / log t + t ^ N * gli t := by
  have hgeom : (∑ k ∈ Finset.range N, t ^ k) = (1 - t ^ N) / (1 - t) := by
    rw [geom_sum_eq (by linarith : t ≠ 1), div_eq_div_iff (by linarith) (by linarith)]
    ring
  have ht0 : t ≠ 0 := ht.ne'
  have ht1' : t - 1 ≠ 0 := by linarith
  have h1t : 1 - t ≠ 0 := by linarith
  have hl : log t ≠ 0 := (log_neg ht ht1).ne
  rw [hgeom]
  unfold gli
  field_simp
  ring

/-- `t^N * gli t` is interval integrable on `[0,1]`. -/
private lemma tail_ii (N : ℕ) : IntervalIntegrable (fun t : ℝ => t ^ N * gli t) volume 0 1 := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ N * gli t) volume := by
    apply Measurable.aestronglyMeasurable
    unfold gli
    fun_prop
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t ^ N * gli t‖ ≤ 1 := by
    intro t ht
    have h1 := gli_bounds ht.1
    have h2 : t ^ N ≤ 1 := by
      calc t ^ N ≤ 1 ^ N := by
            apply pow_le_pow_left₀ ht.1 ht.2
        _ = 1 := one_pow N
    have h3 : 0 ≤ t ^ N := pow_nonneg ht.1 N
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 h1.1)]
    nlinarith
  refine (Measure.integrableOn_of_bounded (s := Set.uIcc (0 : ℝ) 1)
    (f := fun t : ℝ => t ^ N * gli t) (M := 1) ?_ hmeas ?_).intervalIntegrable
  · rw [Set.uIcc_of_le zero_le_one]
    exact measure_Icc_lt_top.ne
  · rw [Set.uIcc_of_le zero_le_one, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall hb

/-- The harmonic sum as a real sum. -/
private lemma harmonic_cast (N : ℕ) :
    (harmonic N : ℝ) = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [one_div]

/-- `∫₀¹ gli = H_N - log (N+1) + ∫₀¹ t^N gli`. -/
private lemma integral_gli_eq (N : ℕ) :
    ∫ t in (0 : ℝ)..1, gli t
      = ((harmonic N : ℝ) - log ((N : ℝ) + 1)) + ∫ t in (0 : ℝ)..1, t ^ N * gli t := by
  have hcongr : ∫ t in (0 : ℝ)..1, gli t
      = ∫ t in (0 : ℝ)..1,
          ((∑ k ∈ Finset.range N, t ^ k) + (1 - t ^ N) / log t + t ^ N * gli t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    exact gli_decomp ht.1 ht.2
  rw [hcongr]
  have hP : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range N, t ^ k) volume 0 1 :=
    (continuous_finsetSum _ (fun k _ => continuous_pow k)).intervalIntegrable 0 1
  have hM := mfun_ii N
  have hT := tail_ii N
  rw [intervalIntegral.integral_add (hP.add hM) hT, intervalIntegral.integral_add hP hM]
  have hpoly : ∫ t in (0 : ℝ)..1, (∑ k ∈ Finset.range N, t ^ k)
      = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (continuous_pow k).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_pow]
    norm_num
  rw [hpoly, integral_mfun, harmonic_cast N]
  ring

private lemma tail_nonneg (N : ℕ) : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ N * gli t := by
  refine intervalIntegral.integral_nonneg zero_le_one ?_
  intro t ht
  have h1 := gli_bounds ht.1
  exact mul_nonneg (pow_nonneg ht.1 N) h1.1

private lemma tail_le (N : ℕ) : ∫ t in (0 : ℝ)..1, t ^ N * gli t ≤ 1 / ((N : ℝ) + 1) := by
  have h1 : ∫ t in (0 : ℝ)..1, t ^ N * gli t ≤ ∫ t in (0 : ℝ)..1, t ^ N := by
    refine intervalIntegral.integral_mono_on zero_le_one (tail_ii N)
      ((continuous_pow N).intervalIntegrable 0 1) ?_
    intro t ht
    have hg := gli_bounds ht.1
    have hp : 0 ≤ t ^ N := pow_nonneg ht.1 N
    calc t ^ N * gli t ≤ t ^ N * 1 := by
          apply mul_le_mul_of_nonneg_left hg.2 hp
      _ = t ^ N := by ring
  have h2 : ∫ t in (0 : ℝ)..1, t ^ N = 1 / ((N : ℝ) + 1) := by
    rw [integral_pow]
    norm_num
  linarith

private lemma tendsto_tail :
    Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, t ^ N * gli t) atTop (𝓝 0) := by
  have hup : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.Eventually.of_forall tail_nonneg) (Filter.Eventually.of_forall tail_le)

/-- **`∫₀¹ gli = γ`**, the classical integral representation of Euler's constant. -/
private theorem integral_gli_zero_one : ∫ t in (0 : ℝ)..1, gli t = Real.eulerMascheroniConstant := by
  have h1 : Tendsto (fun N : ℕ => ((harmonic N : ℝ) - log ((N : ℝ) + 1)))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using Real.tendsto_harmonic_sub_log_add_one
  have hlim : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - log ((N : ℝ) + 1)) + ∫ t in (0 : ℝ)..1, t ^ N * gli t)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using h1.add tendsto_tail
  have heq : (fun N : ℕ => ((harmonic N : ℝ) - log ((N : ℝ) + 1))
        + ∫ t in (0 : ℝ)..1, t ^ N * gli t)
      =ᶠ[atTop] (fun _ : ℕ => ∫ t in (0 : ℝ)..1, gli t) := by
    filter_upwards [eventually_ge_atTop 1] with N _
    exact (integral_gli_eq N).symm
  exact tendsto_nhds_unique tendsto_const_nhds (Tendsto.congr' heq hlim)

/-- `F` is an antiderivative of `1/log t` on `(1,∞)`. -/
private lemma integral_inv_log_eq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / log t
      = (log (log b) + ∫ t in (0 : ℝ)..log b, (exp t - 1) / t)
        - (log (log a) + ∫ t in (0 : ℝ)..log a, (exp t - 1) / t) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => log (log t) + ∫ s in (0 : ℝ)..log t, (exp s - 1) / s) ?_ ?_
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact F_hasDerivAt (by linarith [ht.1])
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_) ?_
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hx.1]
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact (log_pos (by linarith [ht.1])).ne'

/-- Splitting `li 2` at `1 + e`. -/
private lemma liPV_two_split (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    liPV 2 = (∫ t in (0 : ℝ)..(1 + e), gli t) + ∫ t in (1 + e)..2, gli t := by
  rw [liPV_two, ← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1 + e)
    (c := 2) (gli_ii (a := (0:ℝ)) (b := 1 + e) le_rfl (by linarith))
    (gli_ii (a := 1 + e) (b := 2) (by linarith) (by norm_num))]

/-- The right half `∫_{1+e}^2 gli = F 2 - F (1+e) + log e`. -/
private lemma integral_gli_piece (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∫ t in (1 + e)..2, gli t
      = ((log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t)
        - (log (log (1 + e)) + ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t)) + log e := by
  have hlt : 1 < 1 + e := by linarith
  have hii1 : IntervalIntegrable (fun t : ℝ => 1 / log t) volume (1 + e) 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_) ?_
    · intro x hx
      rw [Set.uIcc_of_le (by linarith : (1 + e) ≤ 2)] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hx.1]
    · intro t ht
      rw [Set.uIcc_of_le (by linarith : (1 + e) ≤ 2)] at ht
      exact (log_pos (by linarith [ht.1])).ne'
  have hii2 : IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume (1 + e) 2 := by
    refine inv_sub_one_ii ?_
    rw [Set.uIcc_of_le (by linarith : (1 + e) ≤ 2)]
    intro hmem
    have : (1 : ℝ) < 1 + e := hlt
    linarith [hmem.1]
  have hsplit : ∫ t in (1 + e)..2, gli t
      = (∫ t in (1 + e)..2, 1 / log t) - ∫ t in (1 + e)..2, 1 / (t - 1) := by
    rw [← intervalIntegral.integral_sub hii1 hii2]
    exact intervalIntegral.integral_congr (fun t _ => rfl)
  rw [hsplit, integral_inv_log_eq hlt (by linarith), integral_inv_sub_one (by
    rw [Set.uIcc_of_le (by linarith : (1 + e) ≤ 2)]
    intro hmem
    linarith [hmem.1])]
  have hdiv : (2 - 1) / ((1 + e) - 1) = 1 / e := by
    field_simp
    ring
  rw [hdiv, Real.log_div one_ne_zero he.ne', Real.log_one, zero_sub, sub_neg_eq_add]

/-- `∫₁^{1+e} gli → 0` as `e → 0⁺`. -/
private lemma tendsto_gli_tail_zero :
    Tendsto (fun e : ℝ => ∫ t in (1 : ℝ)..(1 + e), gli t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hb : ∀ e ∈ Set.Ioi (0 : ℝ), |∫ t in (1 : ℝ)..(1 + e), gli t| ≤ e := by
    intro e he
    have he0 : (0 : ℝ) < e := he
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 1 + e) (C := 1)
      (f := gli) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith : (1:ℝ) ≤ 1 + e)] at ht
        rw [Real.norm_eq_abs]
        have h3 := gli_bounds (by linarith [ht.1] : (0 : ℝ) ≤ t)
        rw [abs_of_nonneg h3.1]
        exact h3.2)
    rw [Real.norm_eq_abs] at h2
    have h3 : |1 + e - 1| = e := by
      rw [show (1 : ℝ) + e - 1 = e by ring, abs_of_pos he]
    rw [h3, one_mul] at h2
    exact h2
  have hval : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e) 0 := continuousAt_id
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun e : ℝ => -e)
    (h := fun e : ℝ => e) ?_ hval ?_ ?_
  · simpa using hval.neg
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (abs_le.mp (hb e he)).1
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (abs_le.mp (hb e he)).2

/-- `∫₀^{1+e} gli → γ` as `e → 0⁺`. -/
private lemma tendsto_integral_gli_prefix :
    Tendsto (fun e : ℝ => ∫ t in (0 : ℝ)..(1 + e), gli t) (𝓝[>] (0 : ℝ))
      (𝓝 Real.eulerMascheroniConstant) := by
  have hlim : Tendsto
      (fun e : ℝ => (∫ t in (0 : ℝ)..1, gli t) + (∫ t in (1 : ℝ)..(1 + e), gli t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, gli t)) := by
    simpa using (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, gli t)).add tendsto_gli_tail_zero
  have hsplit : Tendsto (fun e : ℝ => ∫ t in (0 : ℝ)..(1 + e), gli t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in (0 : ℝ)..1, gli t)) := by
    refine Tendsto.congr' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with e he
    have he0 : (0 : ℝ) < e := he
    exact intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := 1) (c := 1 + e)
      (gli_ii (a := (0:ℝ)) (b := 1) le_rfl zero_le_one)
      (gli_ii (a := (1:ℝ)) (b := 1 + e) zero_le_one (by linarith))
  simpa [integral_gli_zero_one] using hsplit

/-- **`li 2 = γ + F 2`**, with `F x = log (log x) + ∫₀^{log x} (e^t-1)/t`. -/
private theorem liPV_two_eq_gamma_add :
    liPV 2 = Real.eulerMascheroniConstant
      + (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) := by
  have hlim : Tendsto (fun e : ℝ => (∫ t in (0 : ℝ)..(1 + e), gli t)
      + ((log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t)
        - ((log (log (1 + e)) + ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t) - log e)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.eulerMascheroniConstant
        + (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t))) := by
    have h3 : Tendsto (fun e : ℝ => (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t)
        - ((log (log (1 + e)) + ∫ t in (0 : ℝ)..log (1 + e), (exp t - 1) / t) - log e))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) - 0)) :=
      tendsto_const_nhds.sub tendsto_F_sub_log
    have h4 := tendsto_integral_gli_prefix.add h3
    have h5 : Real.eulerMascheroniConstant
          + ((log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) - 0)
        = Real.eulerMascheroniConstant
          + (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) := by ring
    rw [h5] at h4
    exact h4
  have htend : Tendsto (fun _ : ℝ => liPV 2) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.eulerMascheroniConstant
        + (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t))) := by
    have hlt : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine Tendsto.congr' ?_ hlim
    filter_upwards [self_mem_nhdsWithin, hlt] with e he he1
    have he0 : (0 : ℝ) < e := he
    rw [liPV_two_split e he0 he1, integral_gli_piece e he0 he1]
    ring
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- Two-sided Taylor enclosure of `exp`: `Σ_{m<n} t^m/m! ≤ e^t ≤ Σ + 2t^n/n!` on `[0,1]`. -/
private lemma exp_encl {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)) ≤ exp t ∧
      exp t ≤ (∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)) + 2 * t ^ n / (n.factorial : ℝ) := by
  have hn0 : 0 < n := hn
  refine ⟨Real.sum_le_exp_of_nonneg ht0 n, ?_⟩
  have h := Real.exp_bound' ht0 ht1 (n := n) hn0
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : t ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) ≤ 2 * t ^ n / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hfac]
    have hpos : (0 : ℝ) ≤ t ^ n := pow_nonneg ht0 n
    have h2 : (0 : ℝ) ≤ (n.factorial : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg hfac.le (by linarith)
    nlinarith [hpos, hfac, hn1, h2]
  linarith

/-- Pointwise Taylor enclosure of `(e^t - 1)/t` with `M` terms. -/
private lemma expDiv_taylor {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ (exp t - 1) / t - ∑ k ∈ Finset.range M, t ^ k / ((k + 1).factorial : ℝ) ∧
      (exp t - 1) / t - ∑ k ∈ Finset.range M, t ^ k / ((k + 1).factorial : ℝ)
        ≤ 2 * t ^ M / ((M + 1).factorial : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_encl ht0.le ht1 (n := M + 1) (by omega)
  have hfac : (0 : ℝ) < ((M + 1).factorial : ℝ) := by positivity
  have hsum : (∑ m ∈ Finset.range (M + 1), t ^ m / (m.factorial : ℝ))
      = 1 + ∑ k ∈ Finset.range M, t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, pow_zero, div_one]
    ring
  have hmul : t * ∑ k ∈ Finset.range M, t ^ k / ((k + 1).factorial : ℝ)
      = ∑ k ∈ Finset.range M, t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    field_simp
    ring
  rw [hsum] at hlo hhi
  constructor
  · rw [sub_nonneg, le_div_iff₀ ht0]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ ht0]
    have h3 : (2 * t ^ M / ((M + 1).factorial : ℝ)
          + ∑ k ∈ Finset.range M, t ^ k / ((k + 1).factorial : ℝ)) * t
        = (∑ k ∈ Finset.range M, t ^ (k + 1) / ((k + 1).factorial : ℝ))
          + 2 * t ^ (M + 1) / ((M + 1).factorial : ℝ) := by
      rw [← hmul]
      field_simp
      ring
    rw [h3]
    linarith

/-- Enclosure of `∫₀^L (e^t - 1)/t` by the integrated Taylor polynomial. -/
private lemma integral_expDiv_encl {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.range M, L ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))))
        ≤ ∫ t in (0 : ℝ)..L, (exp t - 1) / t ∧
      ∫ t in (0 : ℝ)..L, (exp t - 1) / t
        ≤ (∑ k ∈ Finset.range M, L ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))))
          + 2 * L ^ (M + 1) / (((M : ℝ) + 1) * (((M + 1).factorial : ℝ))) := by
  set g : ℝ → ℝ := fun t => ∑ k ∈ Finset.range M, t ^ k / ((k + 1).factorial : ℝ) with hg
  set h : ℝ → ℝ := fun t => 2 * t ^ M / ((M + 1).factorial : ℝ) with hh
  have hgii : IntervalIntegrable g volume 0 L := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro k _
    fun_prop
  have hhii : IntervalIntegrable h volume 0 L := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hfii : IntervalIntegrable (fun t : ℝ => (exp t - 1) / t) volume 0 L :=
    intervalIntegrable_expDiv L hL0.le
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL0.le hgii hfii
    (fun t ht => by
      have := expDiv_taylor ht.1 (by linarith [ht.2, hL1]) hM
      simpa [hg] using this.1)
  have hmono2 := intervalIntegral.integral_mono_on_of_le_Ioo hL0.le hfii (hgii.add hhii)
    (fun t ht => by
      have h1 := expDiv_taylor ht.1 (by linarith [ht.2, hL1]) hM
      simp only [hg, hh]
      linarith [h1.2])
  -- value of the integrated polynomial
  have hgval : ∫ t in (0 : ℝ)..L, g t
      = ∑ k ∈ Finset.range M, L ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))) := by
    have hterm : ∀ k ∈ Finset.range M, ∫ t in (0 : ℝ)..L, t ^ k / ((k + 1).factorial : ℝ)
        = L ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))) := by
      intro k _
      rw [intervalIntegral.integral_div, integral_pow]
      have : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
      field_simp
      ring
    simp only [hg]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_pow k).div_const _ |>.intervalIntegrable 0 L)]
    exact Finset.sum_congr rfl hterm
  have hhval : ∫ t in (0 : ℝ)..L, h t = 2 * L ^ (M + 1) / (((M : ℝ) + 1) * (((M + 1).factorial : ℝ))) := by
    simp only [hh]
    rw [show (fun t : ℝ => 2 * t ^ M / ((M + 1).factorial : ℝ))
        = fun t : ℝ => (2 / ((M + 1).factorial : ℝ)) * t ^ M by
      funext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hfac : (0 : ℝ) < ((M + 1).factorial : ℝ) := by positivity
    have : (0 : ℝ) < ((M : ℝ) + 1) := by positivity
    field_simp
    ring
  rw [hgval] at hmono
  rw [intervalIntegral.integral_add hgii hhii, hgval, hhval] at hmono2
  exact ⟨hmono, hmono2⟩

/-- **`li 2 = γ + F 2`**, with `F x = log (log x) + ∫₀^{log x} (e^t-1)/t`. -/
private theorem liPV_two_eq_gamma_add_local :
    liPV 2 = Real.eulerMascheroniConstant
      + (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) :=
  liPV_two_eq_gamma_add

end LiTwoGammaProof

set_option maxRecDepth 10000 in
/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the start value
li 2 = 1.045163780117 to twelve places, li the principal value of [10]. MEDIUM -/
theorem liPV_two_encl : (1.045163 : ℝ) ≤ liPV 2 ∧ liPV 2 ≤ 1.045164 := by
  have hkey : liPV 2 = Real.eulerMascheroniConstant
      + (log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) := liPV_two_eq_gamma_add
  have hlog2pos : (0 : ℝ) < log 2 := log_pos (by norm_num)
  -- gamma bounds
  have hgam1 : (0.57721564382 : ℝ) ≤ Real.eulerMascheroniConstant := by
    have h := gamma_ge 2000 (by norm_num)
    have hH : (8.17836810361 : ℝ) ≤ (harmonic 2000 : ℝ) := by
      rw [harmonic_cast]; norm_num
    have hlog : log (2000 : ℝ) ≤ 7.60090245979 := by
      have h2 := log_2_hi
      have h10 := log10_encl17.2
      have he : log (2000 : ℝ) = log 2 + 3 * log 10 := by
        rw [show (2000 : ℝ) = 2 * 10 ^ 3 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      rw [he]; linarith
    linarith
  have hgam2 : Real.eulerMascheroniConstant ≤ (0.57721566518 : ℝ) := by
    have h := gamma_le 2000 (by norm_num)
    have hH : (harmonic 2000 : ℝ) ≤ 8.17836810362 := by
      rw [harmonic_cast]; norm_num
    have hlog : (7.60090245928 : ℝ) ≤ log (2000 : ℝ) := by
      have h2 := log_2_lo
      have h10 := log10_encl17.1
      have he : log (2000 : ℝ) = log 2 + 3 * log 10 := by
        rw [show (2000 : ℝ) = 2 * 10 ^ 3 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      rw [he]; linarith
    linarith
  -- the integral bracket
  have hI1 : (0.8344610354 : ℝ) ≤ ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t := by
    have h := (integral_expDiv_encl (L := log 2) hlog2pos (by
      have := log_2_hi; linarith) (M := 12) (by norm_num)).1
    have h2 : (0.8344610354 : ℝ) ≤ ∑ k ∈ Finset.range 12,
        (0.6931471803 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h3 : (∑ k ∈ Finset.range 12,
        (0.6931471803 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))))
        ≤ ∑ k ∈ Finset.range 12,
          (log 2) ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hp : (0.6931471803 : ℝ) ^ (k + 1) ≤ (log 2) ^ (k + 1) :=
        pow_le_pow_left₀ (by norm_num) log_2_lo _
      have hd : (0 : ℝ) < ((k : ℝ) + 1) * (((k + 1).factorial : ℝ)) := by positivity
      gcongr
    linarith
  have hI2 : ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t ≤ (0.8344610362 : ℝ) := by
    have h := (integral_expDiv_encl (L := log 2) hlog2pos (by
      have := log_2_hi; linarith) (M := 12) (by norm_num)).2
    have h2 : (∑ k ∈ Finset.range 12,
          (log 2) ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))))
        ≤ ∑ k ∈ Finset.range 12,
          (0.6931471808 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hp : (log 2) ^ (k + 1) ≤ (0.6931471808 : ℝ) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith) log_2_hi _
      have hd : (0 : ℝ) < ((k : ℝ) + 1) * (((k + 1).factorial : ℝ)) := by positivity
      gcongr
    have h3 : (∑ k ∈ Finset.range 12,
          (0.6931471808 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * (((k + 1).factorial : ℝ))))
        + 2 * (0.6931471808 : ℝ) ^ (12 + 1) / (((12 : ℝ) + 1) * (((12 + 1).factorial : ℝ)))
        ≤ 0.8344610362 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h4 : 2 * (log 2) ^ (12 + 1) / (((12 : ℝ) + 1) * (((12 + 1).factorial : ℝ)))
        ≤ 2 * (0.6931471808 : ℝ) ^ (12 + 1) / (((12 : ℝ) + 1) * (((12 + 1).factorial : ℝ))) := by
      have hp : (log 2) ^ (12 + 1) ≤ (0.6931471808 : ℝ) ^ (12 + 1) :=
        pow_le_pow_left₀ (by linarith) log_2_hi _
      have hd : (0 : ℝ) < ((12 : ℝ) + 1) * (((12 + 1).factorial : ℝ)) := by positivity
      gcongr
    linarith
  -- assemble
  have hF1 : (0.4679481134 : ℝ) ≤ log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t := by
    have h := loglog2_encl.1
    linarith
  have hF2 : log (log 2) + ∫ t in (0 : ℝ)..log 2, (exp t - 1) / t ≤ (0.4679481164 : ℝ) := by
    have h := loglog2_encl.2
    linarith
  constructor <;> linarith


/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [2, 10], value 5.120435724670 to twelve places. MEDIUM -/
theorem liPiece_0 : (5.120435 : ℝ) ≤ ∫ t in (2 : ℝ)..10, 1 / log t ∧
    ∫ t in (2 : ℝ)..10, 1 / log t ≤ 5.120436 := by
  obtain ⟨hl10, hh10⟩ := log10_encl
  obtain ⟨hll10, hhl10⟩ := loglog10_encl
  obtain ⟨hll2, hhl2⟩ := loglog2_encl
  have hA0 : (0 : ℝ) ≤ log 10 := by linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 16 (a := 2) (b := 10) (U := 2.3025850931)
    (by norm_num) (by norm_num) hh10 (by norm_num)
  have hSU : (∑ k ∈ Finset.range 16, (log 10) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 16, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 3.91989036 := by
    refine le_trans (sum_sub_le_sum 16 (x := log 10) (X := 2.3025850931) (y := log 2)
      (Y := 0.6931471803) hA0 hh10 (by norm_num) log_2_lo) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have hSL : (3.919890357 : ℝ) ≤
      (∑ k ∈ Finset.range 16, (log 10) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 16, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 16 (x := log 10) (X := 2.3025850929) (y := log 2)
      (Y := 0.6931471808) (by norm_num) hl10 (by have h := log_2_lo; linarith) log_2_hi)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    norm_num
  have herr : (10 - 2 : ℝ) * (2 * (2.3025850931 : ℝ) ^ 16 / (((16 + 1).factorial : ℝ) * 2))
      ≤ 1.5e-8 := by
    norm_num [Nat.factorial]
  constructor
  · have hG : (5.120435 : ℝ) ≤
        (log (log 10) + ∑ k ∈ Finset.range 16, (log 10) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log 2) + ∑ k ∈ Finset.range 16, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log 10) + ∑ k ∈ Finset.range 16, (log 10) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log 2) + ∑ k ∈ Finset.range 16, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 3.91989036 + 0.8340324454 + 0.3665129220 := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [10, 100], value 23.960542079292 to twelve places. MEDIUM -/
theorem liPiece_1 : (23.960542 : ℝ) ≤ ∫ t in (10 : ℝ)..100, 1 / log t ∧
    ∫ t in (10 : ℝ)..100, 1 / log t ≤ 23.960543 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (100 : ℝ) ≤ 4.60517018598809400 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 23 (a := (10 : ℝ)) (b := (100 : ℝ)) (U := 4.60517018598809400)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 23, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 23, (log (10 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 23.267394898059 := by
    refine le_trans (sum_sub_le_sum 23 (x := log (100 : ℝ)) (X := 4.60517018598809400) (y := log (10 : ℝ))
      (Y := 2.30258509299404500) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (10 : ℝ) = (10 : ℝ) ^ 1 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (23.267394898058 : ℝ) ≤
      (∑ k ∈ Finset.range 23, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 23, (log (10 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 23 (x := log (100 : ℝ)) (X := 4.60517018598809000) (y := log (10 : ℝ))
      (Y := 2.30258509299404700) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (10 : ℝ) = (10 : ℝ) ^ 1 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((100 : ℝ) - 10) * (2 * (4.60517018598809400 : ℝ) ^ 23 / (((23 + 1).factorial : ℝ) * 10))
      ≤ 0.000000052145589 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB2_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB1_encl
  constructor
  · have hG : (11980271/500000 : ℝ) ≤
        (log (log (100 : ℝ)) + ∑ k ∈ Finset.range 23, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (10 : ℝ)) + ∑ k ∈ Finset.range 23, (log (10 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (100 : ℝ)) + ∑ k ∈ Finset.range 23, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (10 : ℝ)) + ∑ k ∈ Finset.range 23, (log (10 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 23.267394898059 + 1.5271796265 + (-(0.8340324446)) := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [100, 1000], value 147.483516406073 to twelve places. MEDIUM -/
theorem liPiece_2 : (147.483516 : ℝ) ≤ ∫ t in (100 : ℝ)..1000, 1 / log t ∧
    ∫ t in (100 : ℝ)..1000, 1 / log t ≤ 147.483517 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (1000 : ℝ) ≤ 6.90775527898214100 := by
    rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 30 (a := (100 : ℝ)) (b := (1000 : ℝ)) (U := 6.90775527898214100)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 30, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 30, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 147.078051297448 := by
    refine le_trans (sum_sub_le_sum 30 (x := log (1000 : ℝ)) (X := 6.90775527898214100) (y := log (100 : ℝ))
      (Y := 4.60517018598809000) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (147.078051297446 : ℝ) ≤
      (∑ k ∈ Finset.range 30, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 30, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 30 (x := log (1000 : ℝ)) (X := 6.90775527898213500) (y := log (100 : ℝ))
      (Y := 4.60517018598809400) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((1000 : ℝ) - 100) * (2 * (6.90775527898214100 : ℝ) ^ 30 / (((30 + 1).factorial : ℝ) * 100))
      ≤ 0.000000033140499 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB3_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB2_encl
  constructor
  · have hG : (36870879/250000 : ℝ) ≤
        (log (log (1000 : ℝ)) + ∑ k ∈ Finset.range 30, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (100 : ℝ)) + ∑ k ∈ Finset.range 30, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (1000 : ℝ)) + ∑ k ∈ Finset.range 30, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (100 : ℝ)) + ∑ k ∈ Finset.range 30, (log (100 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 147.078051297448 + 1.9326447346 + (-(1.5271796252)) := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [1000, 10000], value 1068.527557909236 to twelve places. MEDIUM -/
theorem liPiece_3 : (1068.527557 : ℝ) ≤ ∫ t in (1000 : ℝ)..10000, 1 / log t ∧
    ∫ t in (1000 : ℝ)..10000, 1 / log t ≤ 1068.527558 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (10000 : ℝ) ≤ 9.21034037197618800 := by
    rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 36 (a := (1000 : ℝ)) (b := (10000 : ℝ)) (U := 9.21034037197618800)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 36, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 36, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 1068.239875835569 := by
    refine le_trans (sum_sub_le_sum 36 (x := log (10000 : ℝ)) (X := 9.21034037197618800) (y := log (1000 : ℝ))
      (Y := 6.90775527898213500) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (1068.239875835558 : ℝ) ≤
      (∑ k ∈ Finset.range 36, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 36, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 36 (x := log (10000 : ℝ)) (X := 9.21034037197618000) (y := log (1000 : ℝ))
      (Y := 6.90775527898214100) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((10000 : ℝ) - 1000) * (2 * (9.21034037197618800 : ℝ) ^ 36 / (((36 + 1).factorial : ℝ) * 1000))
      ≤ 0.000000067679964 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB4_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB3_encl
  constructor
  · have hG : (1068527557/1000000 : ℝ) ≤
        (log (log (10000 : ℝ)) + ∑ k ∈ Finset.range 36, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (1000 : ℝ)) + ∑ k ∈ Finset.range 36, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (10000 : ℝ)) + ∑ k ∈ Finset.range 36, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (1000 : ℝ)) + ∑ k ∈ Finset.range 36, (log (1000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 1068.239875835569 + 2.2203268070 + (-(1.9326447333)) := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [10000, 100000], value 8383.671785151410 to twelve places. MEDIUM -/
theorem liPiece_4 : (8383.671785 : ℝ) ≤ ∫ t in (10000 : ℝ)..100000, 1 / log t ∧
    ∫ t in (10000 : ℝ)..100000, 1 / log t ≤ 8383.671786 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (100000 : ℝ) ≤ 11.51292546497023500 := by
    rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 43 (a := (10000 : ℝ)) (b := (100000 : ℝ)) (U := 11.51292546497023500)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 43, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 43, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 8383.448641599596 := by
    refine le_trans (sum_sub_le_sum 43 (x := log (100000 : ℝ)) (X := 11.51292546497023500) (y := log (10000 : ℝ))
      (Y := 9.21034037197618000) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (8383.448641599500 : ℝ) ≤
      (∑ k ∈ Finset.range 43, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 43, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 43 (x := log (100000 : ℝ)) (X := 11.51292546497022500) (y := log (10000 : ℝ))
      (Y := 9.21034037197618800) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((100000 : ℝ) - 10000) * (2 * (11.51292546497023500 : ℝ) ^ 43 / (((43 + 1).factorial : ℝ) * 10000))
      ≤ 0.000000028950626 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB5_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB4_encl
  constructor
  · have hG : (1676734357/200000 : ℝ) ≤
        (log (log (100000 : ℝ)) + ∑ k ∈ Finset.range 43, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (10000 : ℝ)) + ∑ k ∈ Finset.range 43, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (100000 : ℝ)) + ∑ k ∈ Finset.range 43, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (10000 : ℝ)) + ∑ k ∈ Finset.range 43, (log (10000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 8383.448641599596 + 2.4434703583 + (-(2.2203268057)) := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [100000, 1000000], value 68997.740158411384 to twelve places. MEDIUM -/
theorem liPiece_5 : (68997.740158 : ℝ) ≤ ∫ t in (100000 : ℝ)..1000000, 1 / log t ∧
    ∫ t in (100000 : ℝ)..1000000, 1 / log t ≤ 68997.740159 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (1000000 : ℝ) ≤ 13.81551055796428200 := by
    rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 49 (a := (100000 : ℝ)) (b := (1000000 : ℝ)) (U := 13.81551055796428200)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 49, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 49, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 68997.557836854260 := by
    refine le_trans (sum_sub_le_sum 49 (x := log (1000000 : ℝ)) (X := 13.81551055796428200) (y := log (100000 : ℝ))
      (Y := 11.51292546497022500) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (68997.557836853303 : ℝ) ≤
      (∑ k ∈ Finset.range 49, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 49, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 49 (x := log (1000000 : ℝ)) (X := 13.81551055796427000) (y := log (100000 : ℝ))
      (Y := 11.51292546497023500) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((1000000 : ℝ) - 100000) * (2 * (13.81551055796428200 : ℝ) ^ 49 / (((49 + 1).factorial : ℝ) * 100000))
      ≤ 0.000000044686635 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB6_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB5_encl
  constructor
  · have hG : (34498870079/500000 : ℝ) ≤
        (log (log (1000000 : ℝ)) + ∑ k ∈ Finset.range 49, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (100000 : ℝ)) + ∑ k ∈ Finset.range 49, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (1000000 : ℝ)) + ∑ k ∈ Finset.range 49, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (100000 : ℝ)) + ∑ k ∈ Finset.range 49, (log (100000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 68997.557836854260 + 2.6257919151 + (-(2.4434703570)) := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [1000000, 10000000], value 586290.855889106730 to twelve places. MEDIUM -/
theorem liPiece_6 : (586290.855889 : ℝ) ≤ ∫ t in (1000000 : ℝ)..10000000, 1 / log t ∧
    ∫ t in (1000000 : ℝ)..10000000, 1 / log t ≤ 586290.855890 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (10000000 : ℝ) ≤ 16.11809565095832900 := by
    rw [show (10000000 : ℝ) = (10 : ℝ) ^ 7 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 55 (a := (1000000 : ℝ)) (b := (10000000 : ℝ)) (U := 16.11809565095832900)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 55, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 55, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 586290.701738431504 := by
    refine le_trans (sum_sub_le_sum 55 (x := log (10000000 : ℝ)) (X := 16.11809565095832900) (y := log (1000000 : ℝ))
      (Y := 13.81551055796427000) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (10000000 : ℝ) = (10 : ℝ) ^ 7 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (586290.701738421949 : ℝ) ≤
      (∑ k ∈ Finset.range 55, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 55, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 55 (x := log (10000000 : ℝ)) (X := 16.11809565095831500) (y := log (1000000 : ℝ))
      (Y := 13.81551055796428200) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (10000000 : ℝ) = (10 : ℝ) ^ 7 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((10000000 : ℝ) - 1000000) * (2 * (16.11809565095832900 : ℝ) ^ 55 / (((55 + 1).factorial : ℝ) * 1000000))
      ≤ 0.000000063923250 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB7_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB6_encl
  constructor
  · have hG : (586290855889/1000000 : ℝ) ≤
        (log (log (10000000 : ℝ)) + ∑ k ∈ Finset.range 55, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (1000000 : ℝ)) + ∑ k ∈ Finset.range 55, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (10000000 : ℝ)) + ∑ k ∈ Finset.range 55, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (1000000 : ℝ)) + ∑ k ∈ Finset.range 55, (log (1000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 586290.701738431504 + 2.7799425950 + (-(2.6257919138)) := by
      linarith
    linarith

/-- LEAF: Schoenfeld 1976 p. 340 line 1, li 10⁸ = 5762209.3754, the piece
∫ dt / log t over [10000000, 100000000], value 5097290.970399462555 to twelve places. MEDIUM -/
theorem liPiece_7 : (5097290.970399 : ℝ) ≤ ∫ t in (10000000 : ℝ)..100000000, 1 / log t ∧
    ∫ t in (10000000 : ℝ)..100000000, 1 / log t ≤ 5097290.970400 := by
  obtain ⟨hLx, hHx⟩ := log10_encl17
  have hbU : log (100000000 : ℝ) ≤ 18.42068074395237600 := by
    rw [show (100000000 : ℝ) = (10 : ℝ) ^ 8 by norm_num, Real.log_pow]
    push_cast
    linarith
  obtain ⟨hLo, hHi⟩ := li_piece_L 61 (a := (10000000 : ℝ)) (b := (100000000 : ℝ)) (U := 18.42068074395237600)
    (by norm_num) (by norm_num) hbU (by norm_num)
  have hSU : (∑ k ∈ Finset.range 61, (log (100000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 61, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ≤ 5097290.836868128036 := by
    refine le_trans (sum_sub_le_sum 61 (x := log (100000000 : ℝ)) (X := 18.42068074395237600) (y := log (10000000 : ℝ))
      (Y := 16.11809565095831500) (Real.log_pos (by norm_num)).le ?_ (by norm_num) ?_) ?_
    · rw [show (100000000 : ℝ) = (10 : ℝ) ^ 8 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (10000000 : ℝ) = (10 : ℝ) ^ 7 by norm_num, Real.log_pow]; push_cast; linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
  have hSL : (5097290.836868032491 : ℝ) ≤
      (∑ k ∈ Finset.range 61, (log (100000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (∑ k ∈ Finset.range 61, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
    refine le_trans ?_ (le_sum_sub_sum 61 (x := log (100000000 : ℝ)) (X := 18.42068074395236000) (y := log (10000000 : ℝ))
      (Y := 16.11809565095832900) (by norm_num) ?_ (Real.log_pos (by norm_num)).le ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      norm_num
    · rw [show (100000000 : ℝ) = (10 : ℝ) ^ 8 by norm_num, Real.log_pow]; push_cast; linarith
    · rw [show (10000000 : ℝ) = (10 : ℝ) ^ 7 by norm_num, Real.log_pow]; push_cast; linarith
  have herr : ((100000000 : ℝ) - 10000000) * (2 * (18.42068074395237600 : ℝ) ^ 61 / (((61 + 1).factorial : ℝ) * 10000000))
      ≤ 0.000000087301630 := by
    norm_num [Nat.factorial]
  obtain ⟨hb_lo, hb_hi⟩ := loglogB8_encl
  obtain ⟨ha_lo, ha_hi⟩ := loglogB7_encl
  constructor
  · have hG : (5097290970399/1000000 : ℝ) ≤
        (log (log (100000000 : ℝ)) + ∑ k ∈ Finset.range 61, (log (100000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (10000000 : ℝ)) + ∑ k ∈ Finset.range 61, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))) := by
      linarith
    linarith
  · have hG :
        (log (log (100000000 : ℝ)) + ∑ k ∈ Finset.range 61, (log (100000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        - (log (log (10000000 : ℝ)) + ∑ k ∈ Finset.range 61, (log (10000000 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
        ≤ 5097290.836868128036 + 2.9134739876 + (-(2.7799425937)) := by
      linarith
    linarith

/-- PROVED: `1 / log t` is interval integrable on any interval inside `[2, ∞)`. -/
lemma ii (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  have h2 : ∀ t ∈ Set.uIcc a b, 2 ≤ t := fun t ht => le_trans (le_min ha hb) ht.1
  apply ContinuousOn.div continuousOn_const
  · exact continuousOn_log.mono (fun t ht => by
      have := h2 t ht
      exact Set.mem_compl_singleton_iff.mpr (by linarith : (0 : ℝ) < t).ne')
  · intro t ht
    have := h2 t ht
    exact (log_pos (by linarith)).ne'

/-- PROVED from the nine LEAFs: `5762209.37 ≤ li 10⁸ ≤ 5762209.38`. -/
theorem liPV_1e8_S76 : 5762209.37 ≤ liPV (10 ^ 8) ∧ liPV (10 ^ 8) ≤ 5762209.38 := by
  rw [show (10 : ℝ) ^ 8 = 100000000 by norm_num, liPV_eq_add (by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 10000000 (by norm_num) (by norm_num))
      (ii 10000000 _ (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 1000000 (by norm_num) (by norm_num))
      (ii 1000000 _ (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 100000 (by norm_num) (by norm_num))
      (ii 100000 _ (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 10000 (by norm_num) (by norm_num))
      (ii 10000 _ (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 1000 (by norm_num) (by norm_num))
      (ii 1000 _ (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 100 (by norm_num) (by norm_num))
      (ii 100 _ (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 2 10 (by norm_num) (by norm_num))
      (ii 10 _ (by norm_num) (by norm_num))]
  have := liPV_two_encl
  have := liPiece_0
  have := liPiece_1
  have := liPiece_2
  have := liPiece_3
  have := liPiece_4
  have := liPiece_5
  have := liPiece_6
  have := liPiece_7
  constructor <;> linarith

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.primeCount_1e8_S76
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.theta_1e8_S76
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.liPV_1e8_S76

#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_0
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_1
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_2
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_3
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_4
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_zero_eq_counting
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_5
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_6
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_7
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_8
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_9
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_10
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_11
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_12
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_13
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_14
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_15
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_16
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_17
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_18
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_19
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_20
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_21
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_22
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_23
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_24
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_25
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_26
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_27
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_28
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_29
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_30
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_31
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_32
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_33
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_34
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_35
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_36
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_37
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_38
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_39
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_40
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_41
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_42
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_43
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_44
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_45
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_46
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_47
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_48
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_49
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_50
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_51
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_52
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_53
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_54
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_55
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_56
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_57
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_58
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_59
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_60
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_61
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_62
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_63
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_64
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_65
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_66
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_67
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_68
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_69
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_70
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_71
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_72
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_73
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_74
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_75
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_76
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_77
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_78
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_79
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_80
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_81
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_82
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_83
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_84
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_85
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_86
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_87
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_88
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_89
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_90
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_91
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_92
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_93
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_94
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_95
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_96
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_97
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_98
#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.blockPrimes_99

#print axioms LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_99
